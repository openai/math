module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Grid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ac
import OAI.NumberTheory.Langlands.AbelSb

/-!
# Frames in the Point palette
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

open Point.ac
open scoped Ac

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ]
variable {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ}

variable (b S)

/-- A concrete quotient frame for W/Z, in Point's small measured category
with palette `R` and scalar action. -/
structure Frame (C : I → Γ) where
  X : E.ac K0 R
  put : b.W C →ₗ[E.R] El X
  onto : Function.Surjective put
  ker (x : b.W C) : put x = 0 ↔ (x : R) ∈ S.Z C
  scale (c : K0) (x : b.W C) :
    ∃ y : b.W C, (y : R) = c • (x : R) ∧ put y = scalar c X (put x)

variable {b S}

theorem Track.frame [Lattice Γ] [Division] [TorsionData] [TorsionLaws] [Division.Laws]
    (t : b.Track S) (h : b.Valid) (C) : Nonempty (b.Frame S C) := by
  let := h.commutes
  let W := packSub K0 (b.W C) (fun c _ e => h.supports.smul_mem h c e)
    (h.stone.submodule (h.supports.compact _)) (h.w_length _).finite
  let Z := packSub K0 (S.Z C) (fun c _ e => (t.supports h).smul_mem h c e)
    (h.stone.submodule ((t.supports h).compact _)) (h.z_finite t _)
  let i : Mor Z W :=
    morMk Z W (show S.Z C →ₗ[E.R] b.W C from Submodule.inclusion (t.le C)) (fun _ _ => rfl)
  obtain ⟨X,p,hp,k⟩ := i.exists_coker
  refine ⟨⟨X,linear p,hp,?_,?_⟩⟩
  · intro x
    refine (k x).trans ⟨?_,fun hx => ⟨(⟨x.val,hx⟩ : S.Z C),rfl⟩⟩
    rintro ⟨(y : S.Z C),e⟩
    exact (show (y : R) = x from congrArg (fun u : b.W C => u.val) e) ▸ y.property
  · intro c x
    exact ⟨_,rfl,intertwine p c x⟩

namespace Frame

private theorem descend {K : Type} [Ring K] {X Y Z : Type}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    (p : X →ₗ[K] Y) (q : X →ₗ[K] Z) (s : Function.Surjective p)
    (e : ∀ x, p x = 0 → q x = 0) :
    ∃ g : Y →ₗ[K] Z, ∀ x, g (p x) = q x := by
  let f (y : Y) := q (s y).choose
  have t (x : X) : f (p x) = q x := sub_eq_zero.mp (by
    dsimp only [f]
    rw [← map_sub,e _ (by rw [map_sub,(s _).choose_spec,sub_self])])
  exact ⟨⟨⟨f,by
      rintro a b
      obtain ⟨x,rfl⟩ := s a
      obtain ⟨y,rfl⟩ := s b
      rw [← map_add,t,map_add,t,t]⟩,
    by
      intro c a
      obtain ⟨x,rfl⟩ := s a
      change f _ = c • f _
      rw [← map_smul,t,map_smul,t]⟩, t⟩

variable {A B : I → Γ} {T : Slot E R Γ} (a : b.Frame S A) (d : b.Frame T B)

def Models (p : R) (f : Mor a.X d.X) :=
  ∀ (x : b.W A) (y : b.W B), p * x = (y : R) → f (a.put x) = d.put y

theorem models (p : R) (eqv : E.Equivar (p * ·))
    (w : ∀ x ∈ b.W A, p * x ∈ b.W B)
    (z : ∀ x ∈ S.Z A, p * x ∈ T.Z B) : ∃ f, a.Models d p f := by
  let l : R →+ R := ⟨⟨(p * ·),mul_zero _⟩,mul_add _⟩
  let m := (Point.Equivar.linear (f := l) eqv).restrict (p := b.W A) (q := b.W B)
    (fun x h => w x h)
  obtain ⟨g,t⟩ := descend a.put (d.put.comp m) a.onto
    (fun x h => (d.ker _).mpr (z _ ((a.ker _).mp h)))
  change ∀ x, g (a.put x) = d.put (m x) at t
  have hg (c : K0) (u : El a.X) :
      g (scalar c _ u) = scalar c _ (g u) := by
    obtain ⟨x,rfl⟩ := a.onto u
    obtain ⟨x',ex,hx⟩ := a.scale c x
    obtain ⟨y,ey,hy⟩ := d.scale c (m x)
    have k : m x' = y := Subtype.ext ((congrArg (p * ·) ex).trans
      ((mul_smul_comm c p x.val).trans ey.symm))
    rw [← hx,t,t,← hy,k]
  refine ⟨morMk _ _ g hg,fun x y e => (t x).trans ?_⟩
  exact congrArg d.put (Subtype.ext e)

theorem short [Lattice Γ] [IsOrderedAddMonoid Γ] [Division] [TorsionData] [TorsionLaws]
    (d : b.Frame S B) (c : b.Frame S C)
    (t : b.Track S) (h : b.Valid) (i : I)
    (e : B = A + b.cost i 2) (e' : C = B + b.cost i 2)
    (ha : b.Wide S A) (hb : b.Wide S B) (hc : b.Wide S C)
    {f₀ f₁ : Mor a.X d.X} {g₀ g₁ : Mor d.X c.X}
    (f : a.Models d (b.ink i false) f₀) (f' : a.Models d (b.ink i true) f₁)
    (g : d.Models c (b.ink i false) g₀) (g' : d.Models c (b.ink i true) g₁) :
    ShortExactA (bip.lift f₀ f₁) (bip.desc (-g₁) g₀) := by
  let pair (x y : b.W B) := bip.pair (d.put x) (d.put y)
  let m j (x : b.W A) : b.W B := ⟨_, h.supports.ink_mem e x.property j⟩
  let n j (x : b.W B) : b.W C := ⟨_, h.supports.ink_mem e' x.property j⟩
  have p (x : b.W A) : bip.lift f₀ f₁ (a.put x) = pair (m false x) (m true x) := by
    rw [bip.lift_apply, f x (m false x) rfl, f' x (m true x) rfl]
  have q (x y : b.W B) : bip.desc (-g₁) g₀ (pair x y) = c.put (n false y - n true x) := by
    dsimp only [pair]
    rw [bip.desc_apply,bip.fst_pair,bip.snd_pair,Mor.neg_apply,
      g y (n false y) rfl, g' x (n true x) rfl,map_sub,sub_eq_add_neg,add_comm]
  constructor
  · intro u v k
    obtain ⟨x,hx⟩ := a.onto (u-v)
    have z : pair (m false x) (m true x) = 0 := by rw [← p,hx,Mor.map_sub,k,sub_self]
    have l : d.put (m false x) = 0 := by
      simpa [pair] using congrArg (fun p => bip.fst.act p) z
    have r : d.put (m true x) = 0 := by
      simpa [pair] using congrArg (fun p => bip.snd.act p) z
    apply sub_eq_zero.mp
    rw [← hx,a.ker]
    exact t.slot_inj h e _ ((d.ker _).mp l) ((d.ker _).mp r)
  · intro v
    constructor
    · obtain ⟨x,hx⟩ := d.onto (bip.fst.act v)
      obtain ⟨y,hy⟩ := d.onto (bip.snd.act v)
      have hv : pair x y = v := by dsimp only [pair]; rw [hx,hy,bip.pair_eta]
      rw [← hv,q,c.ker]
      intro k
      obtain ⟨z,hz,u,v⟩ := t.slot_lift h e e' ha hb hc x.property y.property k
      let w : b.W A := ⟨z,hz⟩
      have l := (d.ker (x - m false w)).mpr u
      have r := (d.ker (y - m true w)).mpr v
      rw [map_sub,sub_eq_zero] at l r
      refine ⟨a.put w,(p _).trans ?_⟩
      dsimp only [pair]
      rw [l,r]
    · rintro ⟨u,rfl⟩
      obtain ⟨x,rfl⟩ := a.onto u
      have z : n false (m true x) = n true (m false x) := Subtype.ext (mul_left_comm ..)
      rw [p,q,z,sub_self,map_zero]
  · intro v
    obtain ⟨z,rfl⟩ := c.onto v
    obtain ⟨x,hx,y,hy,k⟩ := t.fill h e e' ha hb hc z.property
    refine ⟨pair ⟨x,hx⟩ ⟨y,hy⟩, (q ..).trans (congrArg c.put (Subtype.ext k))⟩

end Frame

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
