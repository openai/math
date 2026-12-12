module

public import OAI.NumberTheory.EffectiveVojta.PrimitiveNormalization
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Homogeneous contact

Contact is independent of the chosen primitive vectors. Points off
the divisor have contact at only finitely many places.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

open OAI.NumberTheory.Transcendence.Arith Filter

variable [NumberField K] {F : Type} [Field F] [NumberField F] {D : Set X}
variable {c : HomogContact π D} {x : X.pt F} {w : FinPlace F}

/-- At a contact, each nonzero equation vanishes on reduction in
**any** locally primitive normalization of the coordinates and coefficients.
See `eval_reduction_eq_zero_iff` for the literal residue field reading. -/
theorem reduction_of_hit (h : c.hit x w)
    {u} (hr : c.embedding.Rep x u) (hu : Primitive (w.valuation F) u)
    {p} (hp : p ∈ c.equations) (hne : p ≠ 0) {a : F}
    (ha : PrimitiveScale (w.valuation F) (π.pt x).toRingHom p a) :
    w.valuation F (a * p.eval₂ (π.pt x).toRingHom u) < 1 := by
  obtain ⟨-, u', hr', hu', h⟩ := h
  obtain ⟨b, hb, hlt⟩ := h p hp hne
  obtain ⟨d, hd⟩ := c.cuts.1 p hp
  rw [map_mul, ha.val_eq hb, primitive_eval_val_eq hr hr' hu hu' hd, ← map_mul]
  exact hlt

/-- The choice-independent reading of homogeneous contact, including
existence of all the normalizations. -/
theorem foundations (c : HomogContact π D) (x : X.pt F) (w : FinPlace F)
    (hw : w.comap (π.pt x).toRingHom ∉ c.S) :
    let r := (π.pt x).toRingHom
    let v := w.valuation F
    (∃ u, c.embedding.Rep x u ∧ Primitive v u) ∧
    (∀ p ∈ c.equations, p ≠ 0 → ∃ a, PrimitiveScale v r p a) ∧
    (∀ u, c.embedding.Rep x u → Primitive v u →
      ∀ a : MvPolynomial (Fin c.embedding.n) K → F,
      (∀ p ∈ c.equations, p ≠ 0 → PrimitiveScale v r p (a p)) →
      (c.hit x w ↔ ∀ p ∈ c.equations, p ≠ 0 → v (a p * p.eval₂ r u) < 1)) := by
  intro r v
  refine ⟨exists_primitive_rep v _ _, fun p _ hp => ?_, fun u hr hu a ha => ?_⟩
  · obtain ⟨a, ha⟩ := exists_primitiveScale v r hp
    exact ⟨_, ha⟩
  · exact ⟨fun h p hp hn => reduction_of_hit h hr hu hp hn (ha p hp hn),
      fun h => ⟨hw, u, hr, hu, fun p hp hn => ⟨a p, ha p hp hn, h p hp hn⟩⟩⟩

private lemma eventually_val_one {a : F} (ha : a ≠ 0) :
    ∀ᶠ w : FinPlace F in cofinite, w.valuation F a = 1 := by
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one ha)] with w hw
  rw [← map_one (w.valuation F), le_antisymm_iff, ← w.abv_le_iff, ← w.abv_le_iff,
    ← le_antisymm_iff, map_one]
  exact hw

private lemma eventually_primitive_rep {n : ℕ} {u : Fin n → F}
    (h : ∃ i, u i = 1) :
    ∀ᶠ w : FinPlace F in cofinite, Primitive (w.valuation F) u := by
  have h' : ∀ᶠ w : FinPlace F in cofinite, ∀ i, w.abv (u i) ≤ 1 :=
    eventually_all.mpr fun i => Place.eventually_iff_fin.mp (Place.eventually_le_one (u i))
  obtain ⟨i, hi⟩ := h
  filter_upwards [h'] with w hw
  exact ⟨fun j => (w.abv_le_one_iff _).mp (hw j), i, by rw [hi, map_one]⟩

omit [NumberField K] in
private lemma eventually_primitiveScale_one {ι : Type} {p : MvPolynomial ι K}
    (r : K →+* F) (hp : p ≠ 0) :
    ∀ᶠ w : FinPlace F in cofinite, PrimitiveScale (w.valuation F) r p 1 := by
  have h' : ∀ᶠ w : FinPlace F in cofinite,
      ∀ m ∈ p.support, w.valuation F (r (p.coeff m)) = 1 :=
    p.support.finite_toSet.eventually_all.mpr fun m hm =>
      eventually_val_one ((map_ne_zero r).mpr (MvPolynomial.mem_support_iff.mp hm))
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
  filter_upwards [h'] with w hw
  simp only [PrimitiveScale, Primitive, one_mul]
  refine ⟨fun i => ?_, m, hw m hm⟩
  by_cases hi : p.coeff i = 0
  · simp [hi]
  · exact (hw i (MvPolynomial.mem_support_iff.mpr hi)).le

theorem finite_hit (c : HomogContact π D) (x : X.pt F) (hx : x.support ∉ D) :
    {w | c.hit x w}.Finite := by
  obtain ⟨u, hr, hu⟩ := c.embedding.exists_rep_eq_one x
  rw [c.cuts.2 x u hr] at hx
  push Not at hx
  obtain ⟨p, hp, hne⟩ := hx
  have hp' : p ≠ 0 := by rintro rfl; simp at hne
  rw [← compl_compl {w | c.hit x w}]
  apply (eventually_cofinite (p := fun w => ¬ c.hit x w)).mp
  filter_upwards [eventually_primitive_rep hu,
    eventually_primitiveScale_one (π.pt x).toRingHom hp', eventually_val_one hne]
    with w hu' hscale hv h
  have hlt := reduction_of_hit h hr hu' hp hp' hscale
  rw [one_mul, hv] at hlt
  exact lt_irrefl _ hlt

end HomogContact

end OAI.NumberTheory.EffectiveVojta
