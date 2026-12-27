module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Interface
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Assembly of the certificate machine
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
open BSD FP

/-- A natural number decodes into this form of certificate. -/
private abbrev Packet := (ℕ × Table × Rows × Docket) × (ℕ × Stamps × ℕ)

private def ok (p : ℕ) (c : Packet) : Prop :=
  let n := c.1.1
  let t := c.1.2.1
  let r := c.1.2.2.1
  let s := c.2.2.1
  c.2.1 = p ∧
  NumberOK n t r c.1.2.2.2 ∧ IdealOK p n t s ∧ Geo p n t r s c.2.2.2

private def pool (c : Packet) :=
  inert c.2.1 c.1.1 c.1.2.1 c.1.2.2.1 c.2.2.1

private abbrev Understand (v : FPlace ℚ) (c : Packet) :=
  View v (addV c.1.1) (mulV c.1.1 c.1.2.1) (constV c.1.1 c.1.2.1) (EqV c.1.1)
    (pool c) c.2.2.2 (row c.1.1 c.1.2.2.1)

private theorem sound (v : FPlace ℚ) (c : Packet) (h : ok v.p c) :
    Nonempty (Understand v c) := by
  rcases c with ⟨⟨n, t, r, d⟩, p, s, j⟩
  unfold ok at h
  dsimp only at h
  obtain ⟨rfl, hn, hi, hg⟩ := h
  obtain ⟨F, _, _, _, b, e, hb, ht, hr⟩ := hn.sound
  let := Places.canonical F
  obtain ⟨a, hm⟩ := hi.sound hb ht
  exact ⟨(view_exists hb ht hr hm hg).choose⟩

private theorem supply (v : FPlace ℚ)
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (a : F →ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ c, ok v.p c ∧ ∃ w : Understand v c, Set.range a ⊆ Set.range w.read := by
  obtain ⟨n, t, r, d, hn, b, e, hb, ht, hr⟩ := number_complete F
  let := Places.canonical F
  obtain ⟨s, hm⟩ := match_exists v a hb
  obtain ⟨j, hg⟩ := geo_exists hb ht hr hm
  exact ⟨((n, t, r, d), v.p, s, j), ⟨rfl, hn, hm.ok hb ht, hg⟩, view_exists hb ht hr hm hg⟩

private theorem contains (K : Type) [Field K] [CharZero K]
    (S : Finset (AlgebraicClosure K)) :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Algebra K F, FiniteDimensional K F ∧ IsGalois K F ∧
      ∃ a : F →ₐ[K] AlgebraicClosure K, ↑S ⊆ Set.range a := by
  let M := FiniteGaloisIntermediateField.adjoin K (S : Set (AlgebraicClosure K))
  exact ⟨M, _, _, inferInstance, M.isGalois, M.toIntermediateField.val,
    fun _ hx => ⟨⟨_, FiniteGaloisIntermediateField.subset_adjoin K _ hx⟩, rfl⟩⟩

private theorem full (v : FPlace ℚ) (S : Finset (AlgebraicClosure ℚ)) :
    ∃ c, ok v.p c ∧ ∃ w : Understand v c, ↑S ⊆ Set.range w.read := by
  obtain ⟨F, field, A, fin, gal, a, ha⟩ := contains ℚ S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  have := NumberField.of_module_finite ℚ F
  obtain ⟨c, h, w, g⟩ := supply v a
  exact ⟨c, h, w, ha.trans g⟩

private def unpack : ℕ → Packet := enum Packet

@[local fun_prop]
private theorem r_unpack {α : Type} [Code α] {d : α → ℕ} (hd : R d) :
    R (fun s => unpack (d s)) :=
  (F.ident.enumF (β := Packet)).r.comp hd

theorem construct_machine : Nonempty Machine := by
  refine ⟨{
    valid := fun p d => ok p (unpack d)
    plus := fun d => addV (unpack d).1.1
    times := fun d => mulV (unpack d).1.1 (unpack d).1.2.1
    coeff := fun d => constV (unpack d).1.1 (unpack d).1.2.1
    same := fun d => EqV (unpack d).1.1
    inertia := fun d => pool (unpack d)
    geo := fun d => (unpack d).2.2.2
    act := fun d => row (unpack d).1.1 (unpack d).1.2.2.1
    sound := fun v d => sound v (unpack d)
    full := ?_
    r_valid := ?_
    r_plus := ?_
    r_times := ?_
    r_coeff := ?_
    r_same := ?_
    r_inertia := ?_
    r_geo := ?_
    r_act := ?_
  }⟩
  · intro v S
    obtain ⟨c, h, g⟩ := full v S
    obtain ⟨d, rfl⟩ := enum_surjective _ c
    exact ⟨d, h, g⟩
  all_goals
    intros
    try unfold ok
    try unfold pool
    with_reducible_and_instances fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
