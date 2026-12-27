module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RawOps

/-!
# Tautological maps

Over a normal domain, parameterize fiber homomorphisms by a finite
étale cover. Allows restricting to a transport-invariant class,
such as injective homomorphisms.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

open Plate

namespace Tautological

section
variable {X : Land} {A B : Box X}
  {P : ∀ x, (A.stalk x →+ B.stalk x) → Prop}

private abbrev Maps (P : ∀ x, (A.stalk x →+ B.stalk x) → Prop) (x) :=
  {u // P x u}

private structure Travel (P : ∀ x, (A.stalk x →+ B.stalk x) → Prop) where
  a : A.Lives
  b : B.Lives
  go : ∀ ⦃x y⦄ (_ : Jet x y), Maps P x ≃ Maps P y
  eval : ∀ ⦃x y⦄ (t : Jet x y) u α, (go t u).val (A.fly t α) = B.fly t (u.val α)

private theorem travel (a : A.Lives) (b : B.Lives)
    (inv : ∀ ⦃x y⦄ (t : Jet x y) (u v),
      (∀ α, B.fly t (u α) = v (A.fly t α)) → (P x u ↔ P y v)) :
    Nonempty (Travel P) := by
  suffices ∀ x y (t : Jet x y), ∃ e : Maps P x ≃ Maps P y,
      ∀ u α, (e u).val (A.fly t α) = B.fly t (u.val α) by
    choose e h using this
    exact ⟨a, b, e, h⟩
  intro x y t
  let f := AddEquiv.ofBijective (A.fly t) (a t)
  let g := AddEquiv.ofBijective (B.fly t) (b t)
  let e := f.addMonoidHomCongrLeftEquiv.trans g.addMonoidHomCongrRightEquiv
  have w u α : B.fly t (u α) = e u (A.fly t α) := by
    change g (u α) = g (u (f.symm (f α)))
    rw [f.symm_apply_apply]
  exact ⟨e.subtypeEquiv (fun u => inv t _ _ (w u)), fun u α => (w u.val α).symm⟩

private theorem Travel.eq (d : Travel P) {x y} (t : Jet x y) (u v)
    (h : ∀ α, B.fly t (u.val α) = v.val (A.fly t α)) :
    d.go t u = v := by
  refine Subtype.ext (AddMonoidHom.ext fun β => ?_)
  obtain ⟨α, rfl⟩ := (d.a t).2 β
  rw [d.eval, h]

end

variable {R K : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [Field K] [Countable K] [Algebra R K] (p : Pin K)
  {A B : Box (spec R)}
  {P : ∀ x, (A.stalk x →+ B.stalk x) → Prop}
  (d : Travel P)

private abbrev Gal (A : Box (spec R)) (σ : Gabs K) :=
  (pull (germPt R K) A).gal p σ

private abbrev t (R) [CommRing R] [Countable R] [IsNoetherianRing R]
    [Algebra R K] (σ : Gabs K) :=
  (p.jet p σ).map (germPt R K)

private theorem fly_t (A : Box (spec R)) (σ : Gabs K) :
    A.fly (t p R σ) = Gal p A σ := fly_map ..

private theorem travel_gal (σ) (u : Maps P (germPt R K p.pt)) (α) :
    (d.go (t p R σ) u).val (Gal p A σ α) = Gal p B σ (u.val α) := by
  rw [← fly_t, ← fly_t]
  exact d.eval (t p R σ) u α

include d in
private theorem eq_gal (σ : Gabs K) (u v)
    (h : ∀ α, Gal p B σ (u.val α) = v.val (Gal p A σ α)) :
    d.go (t p R σ) u = v := by
  apply d.eq
  rw [fly_t, fly_t]
  exact h

private def rho : Gabs K →* Equiv.Perm (Maps P (germPt R K p.pt)) where
  toFun σ := d.go (t p R σ)
  map_one' := Equiv.ext fun u => eq_gal p d 1 u u (fun α => by simp [Gal])
  map_mul' σ τ := Equiv.ext fun u => eq_gal p d _ u (d.go _ (d.go _ u)) fun α => by
    rw [gal_mul_apply, gal_mul_apply, travel_gal, travel_gal]

open Filter Topology

private theorem lc [Finite (Maps P (germPt R K p.pt))] (u) :
    IsLocallyConstant (fun σ => rho p d σ u) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  suffices ∀ᶠ τ in 𝓝 σ, ∀ v, rho p d τ u = v → rho p d σ u = v from
    this.mono fun τ h => (h _ rfl).symm
  rw [eventually_all]
  intro v
  by_cases e : rho p d σ u = v
  · exact Eventually.of_forall fun _ _ => e
  obtain ⟨α, hα⟩ : ∃ α, Gal p B σ (u.val α) ≠ v.val (Gal p A σ α) :=
    not_forall.mp (mt (eq_gal p d σ u v) e)
  filter_upwards [((pull (germPt R K) A).gal_lc p α).eventually_eq σ,
    ((pull (germPt R K) B).gal_lc p (u.val α)).eventually_eq σ] with τ h k r
  subst v
  exact (hα (by rw [← h, ← k]; exact (travel_gal p d τ u α).symm)).elim

variable [IsFractionRing R K]

private theorem unram (σ : Gabs K) (h : Inertial R σ) (u) : rho p d σ u = u :=
  eq_gal p d σ u u fun α => by rw [d.a.inertial p σ h, d.b.inertial p σ h]

private theorem act {x} (c : Branch K x) (σ) (u) :
    rho p d σ (d.go (plusJet p (c.act σ)) u) = d.go (plusJet p c) u :=
  eq_gal p d _ _ _ fun α => by
    obtain ⟨β, rfl⟩ := (d.a (plusJet p (c.act σ))).2 α
    rw [d.eval, fly_plus_act, fly_plus_act]
    simp [Gal, ← gal_mul_apply, d.eval]

private theorem jet {x y} (t : Jet x y) (c : JetBranch K t) (u) :
    d.go (plusJet p c.right) (d.go t u) = d.go (plusJet p c.left) u := by
  apply d.eq
  intro α
  obtain ⟨β, rfl⟩ := (d.a t).2 α
  rw [d.eval, A.fly_plus p c, B.fly_plus p c, d.eval]

variable [IsIntegrallyClosed R]

private theorem chart [Finite (Maps P (germPt R K p.pt))] :
    ∃ (Y : Land) (f : Y ⟶ spec R), FinMap f ∧ Et f ∧
      ∃ e : ∀ x, {y // f y = x} ≃ Maps P x,
        ∀ y z (s : Jet y z), d.go (s.map f) (e _ ⟨y, rfl⟩) = e _ ⟨z, rfl⟩ := by
  obtain ⟨Y, f, ⟨chart⟩⟩ := normal_cover R (rho p d) (lc p d) (unram p d)
  have fiber (x) : ∃ e : {y // f y = x} ≃ Maps P x,
      ∀ y (c : Branch K x), d.go (plusJet p c) (e y) = chart.label c y := by
    obtain ⟨b⟩ : Nonempty (Branch K x) := inferInstance
    refine ⟨(chart.label b).trans (d.go (plusJet p b)).symm, fun y c => ?_⟩
    obtain ⟨σ, rfl⟩ := b.transitive c
    apply (rho p d σ).injective
    rw [act, chart.act, Equiv.trans_apply, Equiv.apply_symm_apply]
  choose e w using fiber
  refine ⟨_, f, chart.fin, chart.et, e, fun y z s => ?_⟩
  obtain ⟨c⟩ : Nonempty (JetBranch K (s.map f)) := inferInstance
  apply (d.go (plusJet p c.right)).injective
  rw [jet p d _ c, w, w, chart.jet s c]

end Tautological
open Tautological

variable {i : ℤ}

private def asHom {A B : DG} (a : A.Single i) (b : B.Single i) (u : A →+ B) : A.Hom B :=
  .mkZero u (fun _ x hx => by
    rcases a.deg_eq_or_zero hx with rfl|rfl
    · exact b _
    · simp) (fun x => by rw [a.d, b.d, map_zero])

variable {R : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [IsDomain R] [IsIntegrallyClosed R] {A B : Box (spec R)}

/-- Tautological map over a finite étale cover representing a
finite invariant family of fiber maps. -/
public theorem normal_tautological (a : A.Lives) (b : B.Lives)
    (a' : A.RawSingle i) (b' : B.RawSingle i)
    (P : ∀ x, (A.stalk x →+ B.stalk x) → Prop)
    (inv : ∀ ⦃x y⦄ (t : Jet x y) (u v),
      (∀ α, B.fly t (u α) = v (A.fly t α)) → (P x u ↔ P y v))
    (fin : ∀ x, Finite {u // P x u}) :
    ∃ (Y : Land) (f : Y ⟶ spec R), FinMap f ∧ Et f ∧
      ∃ (e : ∀ x, {y // f y = x} ≃ {u // P x u})
        (u : (pull f A).raw (pull f B)),
        u.Closed 0 ∧ ∀ y α, u y α = (e _ ⟨y, rfl⟩).val α := by
  have : Countable (FractionRing R) := (IsLocalization.mk'_surjective (nonZeroDivisors R)).countable
  obtain ⟨d⟩ := travel a b inv
  obtain ⟨Y, f, hf, et, e, w⟩ := chart (Pin.std (FractionRing R)) d
  let u (y) : ((pull f A).stalk y).Hom ((pull f B).stalk y) :=
    asHom (a' _) (b' _) (e _ ⟨y, rfl⟩).val
  refine ⟨Y, f, hf, et, e, raw.ofHom u ?_, raw.closed_ofHom .., fun y α => rfl⟩
  refine (b.pull f).glMap (z := fun y => DG.iHom.ofHom (u y)) ?_
  intro y z s α
  rw [← fly_map, ← fly_map]
  change B.fly _ ((e _ _).val α) = (e _ _).val _
  rw [← d.eval, w y z s]
  rfl

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
