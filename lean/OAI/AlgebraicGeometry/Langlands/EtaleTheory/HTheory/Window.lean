module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Change
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ProjectiveBundle
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Transporting projections with finite étale windows
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false


variable {R S : Type} [CommRing R] [CommRing S]
variable {K L : Type} [Field K] [Field L]
variable {d : ℕ}


abbrev pro (R : Type) [CommRing R] (n : ℕ) : Over (spec R) :=
  Over.mk (ProjSpace.π (spec R) (Fin n))

abbrev proL (R : Type) [CommRing R] (n : ℕ) : Pic (pro R n).left :=
  (ProjSpace.O1 _ _).cls

lemma change_pro (φ : R →+* S) (n : ℕ) :
    ∃ b : Change φ (pro R n) (pro S n), Pic.pull b.top (proL R n) = proL S n :=
  let ⟨_,s,e⟩ := projSpaceSquare (sp φ) n
  ⟨⟨_,s⟩,e⟩

lemma IsHyperplane.change
    {X : Over (spec K)} {Y : Over (spec L)} {l} {φ}
    (h : IsHyperplane X l) (a : Change φ X Y) :
    IsHyperplane Y (Pic.pull a.top l) := by
  obtain ⟨n,f,hf,rfl⟩ := h
  obtain ⟨b,e⟩ := change_pro φ n
  change Pic.pull b.top (projO K n) = projO L n at e
  refine ⟨n,a.map b f,hf.base (a.map_sq b f), ?_⟩
  rw [← e, ← Pic.pull_comp, a.map_top, Pic.pull_comp]


lemma probe_sq {X P X' P' V V' : Space ℤ} {f : X ⟶ P} {f' : X' ⟶ P'}
    {i g} (s : IsPullback i f' f g)
    {v : V ⟶ P} {v' : V' ⟶ P'} {φ} (e : v' ≫ g = φ ≫ v) :
    ∃ j, IsPullback j (pb.snd f' v') (pb.snd f v) φ := by
  have h := (pb.isPullback f' v').paste_horiz s
  rw [e] at h
  exact ⟨_, h.of_right' (pb.isPullback ..)⟩


/-- Finite étale sections agree. -/
def PreservesWindows (φ : R →+* S) : Prop :=
  ∀ ⦃P : Space ℤ⦄ ⦃f : P ⟶ spec R⦄, FiniteMap f → Etale f →
  ∀ (x : spec S ⟶ P), x ≫ f = sp φ →
    ∃! y, y ≫ f = 𝟙 _ ∧ sp φ ≫ y = x

lemma PreservesWindows.iso (φ : R →+* S) [IsIso (sp φ)] : PreservesWindows φ := by
  intro P f _ _ x e
  exact ⟨inv (sp φ) ≫ x, ⟨by simp [e], by simp⟩, fun y ey => by rw [← ey.2]; simp⟩

structure Window (X : Over (spec R)) (d : ℕ) where
  f : X ⟶ pro R (d+1)
  finite : FiniteMap f.left
  v : apex R ⟶ pro R (d+1)
  etale : Etale (pb.snd f.left v.left)

def Window.front {X : Over (spec K)} (p : Window X d) : Front X d :=
  ⟨p.f,p.finite,p.v,p.etale⟩

def Front.window {X : Over (spec K)} (p : Front X d) : Window X d :=
  ⟨p.f,p.finite,p.v,p.etale⟩

namespace Window

variable {X : Over (spec R)} {Y : Over (spec S)}
  (p : Window X d) {φ : R →+* S}

def Dots := {x : apex R ⟶ X // x ≫ p.f = p.v}

def line : Pic X.left := Pic.pull p.f.left (proL R (d+1))

lemma descend (h : PreservesWindows φ) (y : spec S ⟶ X.left)
    (e : y ≫ p.f.left = sp φ ≫ p.v.left) :
    ∃! x : p.Dots, sp φ ≫ x.1.left = y := by
  have s := pb.isPullback p.f.left p.v.left
  obtain ⟨x,⟨hx,ex⟩,u⟩ := h (p.finite.base s) p.etale
    (s.lift y (sp φ) e) (s.lift_snd ..)
  let z := x ≫ pb.fst p.f.left p.v.left
  have hz : z ≫ p.f.left = p.v.left := by
    erw [show z = _ from rfl,Category.assoc,s.w,← Category.assoc,hx,Category.id_comp]
  have kz : z ≫ X.hom = (apex R).hom := by
    rw [← Over.w p.f,← Category.assoc,hz]; exact Over.w _
  refine ⟨⟨Over.homMk z kz,Over.OverMorphism.ext hz⟩, ?_, ?_⟩
  · change sp φ ≫ x ≫ _ = _
    rw [← Category.assoc,ex,s.lift_fst]

  · intro v ev
    have k := u (s.lift v.1.left (𝟙 _) (congrArg (·.left) v.2))
      ⟨s.lift_snd ..,s.hom_ext (by rw [Category.assoc,s.lift_fst,s.lift_fst]; exact ev)
        (by rw [Category.assoc,s.lift_snd,s.lift_snd]; rfl)⟩
    refine Subtype.ext (Over.OverMorphism.ext ?_)
    change _ = x ≫ _
    rw [← k,s.lift_fst]

theorem change (a : Change φ X Y) :
    ∃ q : Window Y d, Pic.pull a.top p.line = q.line ∧
    (PreservesWindows φ → ∃ e : p.Dots ≃ q.Dots,
      ∀ x, (e x).1.left ≫ a.top = sp φ ≫ x.1.left) := by
  obtain ⟨b,t⟩ := change_pro φ (d+1)
  have s := a.map_sq b p.f
  let c := Change.apex φ
  obtain ⟨_,s'⟩ := probe_sq s (c.map_top b p.v)
  let q : Window Y d :=
    ⟨_, p.finite.base s, _, p.etale.base s'⟩
  refine ⟨q,?_,?_⟩
  · unfold line
    rw [← t,← Pic.pull_comp,← Pic.pull_comp,s.w]
  intro h
  have k : q.f.left ≫ b.top = a.top ≫ p.f.left := s.w.symm
  have l : q.v.left ≫ b.top = c.top ≫ p.v.left := c.map_top ..
  let f (x : p.Dots) : q.Dots :=
    ⟨c.map a x.1,b.hom_ext (by
      change (c.map a x.1).left ≫ (q.f.left ≫ b.top) = _
      rw [k,l,← Category.assoc,c.map_top]
      exact congrArg (fun z => c.top ≫ z.left) x.2)⟩
  have hf (x) : (f x).1.left ≫ a.top = c.top ≫ x.1.left := c.map_top ..
  suffices Function.Bijective f from ⟨Equiv.ofBijective f this,hf⟩
  have u (y : q.Dots) := p.descend h (y.1.left ≫ a.top) (by
    change y.1.left ≫ (a.top ≫ p.f.left) = c.top ≫ p.v.left
    rw [← k,← l]
    exact congrArg (fun z => z.left ≫ b.top) y.2)
  constructor
  · intro x y e
    exact (u (f x)).unique (hf x).symm (by rw [e]; exact (hf y).symm)
  · intro y
    obtain ⟨x,hx,-⟩ := u y
    exact ⟨x,Subtype.ext (a.hom_ext ((hf x).trans hx))⟩

end Window

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
