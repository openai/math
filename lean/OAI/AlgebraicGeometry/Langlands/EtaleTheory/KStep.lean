module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Journey
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafStep

/-!
# From steps to journeys

A step induces a journey without any additional hypotheses on the site.
Moreover paths on any probe's space are unique, by a splitting criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory Site Filter Topology Sh

/-- A point through which all neighborhoods admit a global section. -/
def Site.Radial (S : Site) (X : Spc) : Prop :=
  ∃ p : S.Pt X, ∀ {U} {u : U ⟶ X}, S.Chart u → ∀ q, Pt.map q u = p →
    ∃ s, s ≫ u = 𝟙 X

variable {S : Site} {X : Spc}

namespace Site.Radial

lemma constant (h : Radial S X) {P : S.Pt X → Prop}
    (c : ∀ q, ∀ᶠ r in 𝓝 q, P r ↔ P q) (q r : S.Pt X) :
    P q ↔ P r := by
  obtain ⟨p,g⟩ := h
  obtain ⟨_,u,hu,k,x,e⟩ := Pt.eventually_iff.mp (c p)
  obtain ⟨s,t⟩ := g hu x e
  have m a : P a ↔ P p := by
    have ha : P (a.map (s ≫ u)) ↔ P p := k (a.map s)
    rw [t] at ha
    exact ha
  exact (m q).trans (m r).symm

lemma stalk_eval (h : Radial S X) {F : Sh S X} (l : F.FinLisse)
    (p : S.Pt X) : Function.Bijective (fun s : F.Γ => s.val p) := by
  constructor
  · intro s t e
    exact Subtype.ext (funext fun q =>
      (constant h (l.apart.eventually_iff s.2 t.2) p q).mp e)
  · obtain ⟨q,g⟩ := h
    obtain ⟨_,u,hu,k,x,e⟩ := finLisse_iff.mp l q
    obtain ⟨s,t⟩ := g hu x e
    have k' := k.base s
    rw [t] at k'
    obtain ⟨I,_,s,hs,f⟩ := k'
    intro a
    obtain ⟨i,rfl⟩ := (f p).2 a
    exact ⟨⟨s i, hs i⟩, rfl⟩

lemma journeys (h : Radial S X) (p q : S.Pt X) :
    Nonempty (Journey p q) ∧ Subsingleton (Journey p q) := by
  let e {F : Sh S X} (l : F.FinLisse) (r) := Equiv.ofBijective _ (stalk_eval h l r)
  constructor
  · refine ⟨⟨fun l => (e l p).symm.trans (e l q), ?_⟩⟩
    intro F G H f g k P d x y z
    obtain ⟨x,rfl⟩ := (e f p).surjective x
    obtain ⟨y,rfl⟩ := (e g p).surjective y
    obtain ⟨z,rfl⟩ := (e k p).surjective z
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact constant h (d x.2 y.2 z.2) q p
  · exact ⟨fun a b => Journey.ext fun l x => by
      obtain ⟨s,rfl⟩ := (stalk_eval h l p).2 x
      rw [a.section_eq l s.2, b.section_eq l s.2]⟩

lemma probe (i : S.Probe) : Radial S (S.space i) := by
  refine ⟨Pt.origin i, ?_⟩
  rintro U u _ ⟨j,x⟩ e
  obtain ⟨rfl,h⟩ := Pt.mk.inj e
  exact ⟨x,eq_of_heq h⟩

end Site.Radial

variable {p q r : S.Pt X}

lemma Sh.FinLisse.step_bijective {F : Sh S X} (l : F.FinLisse) (a : Pt.Step p q) :
    Function.Bijective (F.step a) := by
  induction a using Pt.Step.induction with
  | h t =>
    exact ((Radial.probe _).stalk_eval (l.pull p.x) t).comp (F.evalEquiv p).symm.bijective

namespace Site.Pt.Step

def journey (a : Step p q) : Journey p q where
  equiv l := Equiv.ofBijective _ (l.step_bijective a)
  preserves {F G H} _ _ _ P d x y z := by
    change P q (F.step a x) (G.step a y) (H.step a z) ↔ _
    induction a using induction with
    | h t =>
      obtain ⟨x,rfl⟩ := (F.evalEquiv p).surjective x
      obtain ⟨y,rfl⟩ := (G.evalEquiv p).surjective y
      obtain ⟨z,rfl⟩ := (H.evalEquiv p).surjective z
      rw [step_into, step_into, step_into]
      exact (Radial.probe _).constant (d x.2 y.2 z.2) t (Pt.origin _)

lemma journey_map {F : Sh S X} (l : F.FinLisse) (a : Step p q) (x) :
    a.journey.map l x = F.step a x := rfl

@[simp] lemma journey_trans (a : Step p q) (b : Step q r) :
    (a.trans b).journey = a.journey.trans b.journey :=
  Journey.ext fun {F} _ => F.step_trans a b

@[simp] lemma journey_refl : (refl p).journey = .refl p :=
  Journey.ext fun {F} _ x => DFunLike.congr_fun (F.step_refl p) x

@[simp] lemma map_journey {Y} (a : Step p q) (u : X ⟶ Y) :
    (a.map u).journey = a.journey.push u :=
  Journey.ext fun {G} _ x => DFunLike.congr_fun (step_map a u G) x

def loop (p : S.Pt X) : Step p p →* Loop p where
  toFun := journey
  map_one' := journey_refl
  map_mul' a b := journey_trans b a

end Site.Pt.Step

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
