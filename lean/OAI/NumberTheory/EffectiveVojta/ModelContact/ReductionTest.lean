module

public import OAI.NumberTheory.EffectiveVojta.ContactCode.Exclusions
public import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
import OAI.NumberTheory.EffectiveVojta.AffinePatchCover

/-!
# Detecting contact in a model

Reduction exists and is unique at each nonexcluded finite place. Lifting
in a patch disjoint from the closed target proves finiteness of the
contacts. When the guards pass, `Presented.test_iff` characterizes
contact by evaluating coordinates and polynomials at the original point.
This argument works for arbitrary valuations.
-/

public section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta.ModelContact

open ContactCode

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}
  {F : Type} [Field F] {R : ValuationSubring F}

private theorem base_mem {A : Type} [CommRing A] (f : X ⟶ Sp A)
    {x : X.pt F} (y : X.pt R) (hy : y.map R.subtype = x) (a : A) :
    (f.pt x).toRingHom a ∈ R := by
  rw [← hy, Scheme.pt.pt_map, Sp.toRingHom_map]
  exact ((f.pt y).toRingHom a).property

/-- Membership in a patch via integrality of coordinates. -/
private theorem patch_iff {A : Type} [CommRing A] {f : X ⟶ Sp A} [IsProper f]
    (q : Patch f) {x : X.pt F} (y : X.pt R) (hy : y.map R.subtype = x) :
    y.support ∈ q.U ↔ x.support ∈ q.U ∧ Integral (· ∈ R) (q.coord x) := by
  constructor
  · intro h
    rw [← hy, q.coord_map h]
    refine ⟨(y.specializes_support_map _).mem_open q.U.isOpen h, fun a ha => ?_⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.property
  · rintro ⟨hx, h⟩
    let a (i : Fin q.n) : R := ⟨q.ev x i, h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
    have hb := base_mem f y hy
    obtain ⟨z, hz, hz'⟩ := q.chart.lift R.subtype Subtype.val_injective
      ((f.pt x).toRingHom.codRestrict R hb) a x
      ⟨fun t => (x.specializes_support t).mem_open q.U.isOpen hx, rfl,
       fun i => x.reads_of_reg (q.reg i _ hx)⟩
    rw [(extends_affine R f x hb).unique hy hz']
    exact hz.mem _

section std

variable [NumberField F]

/-- Reduction over a nonexcluded place. -/
theorem reduction (m : ModelContact π D) (x : X.pt F) (w : FinPlace F)
    (hw : w.comap (π.pt x).toRingHom ∉ m.S) :
    ∃! y : m.Y.pt (finRing w), y.map (finRing w).subtype = m.j.pt x :=
  m.extension x hw

/-- The extension necessarily lies over the expected arithmetic base map:
this map from S-integers into the valuation ring, composed with
the inclusion, is the restriction of the base field embedding into F. -/
theorem reduction_base (m : ModelContact π D) (x : X.pt F) (w : FinPlace F)
    (y : m.Y.pt (finRing w)) (hy : y.map (finRing w).subtype = m.j.pt x)
    (a : countingBase m.S) :
    ((m.model.pt y).toRingHom a : F) = (π.pt x).toRingHom a := by
  rw [← m.base_j, ← hy, Scheme.pt.pt_map, Sp.toRingHom_map]
  rfl

private theorem ev_integral (ys : List F) :
    ∀ᶠ (w : FinPlace F) in cofinite, Integral (· ∈ finRing w) ys := by
  induction ys with
  | nil => simp [Integral]
  | cons a ys ih =>
    have : ∀ᶠ (w : FinPlace F) in cofinite, w.abv a ≤ 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one a)
    filter_upwards [this, ih] with w hw hw'
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (mem_finRing ..).mpr hw
    · exact hw' _ ht

theorem finite_hit (m : ModelContact π D) (x : X.pt F) (hx : x.support ∉ D) :
    {w | m.hit x w}.Finite := by
  let U : m.Y.Opens := ⟨_, m.closed.isOpen_compl⟩
  have : (m.j.pt x).support ∈ U := by
    rw [Scheme.pt.support_pt]
    change x.support ∉ m.j ⁻¹' m.target
    rw [m.preimage]
    exact hx
  obtain ⟨q, hq, hle⟩ := Patch.exists_mem_patch_le m.model this
  suffices ∀ᶠ w in cofinite, ¬ m.hit x w by simpa [eventually_cofinite]
  filter_upwards [ev_integral (q.coord (m.j.pt x))] with w hw
  rintro ⟨_, y, hy, h⟩
  exact hle ((patch_iff q y hy).mpr ⟨hq, hw⟩) h

end std

variable {m : ModelContact π D} {α : k} {p : Patch π} {C : ContactCode}

private theorem eqns_iff {q : Patch m.model} {piece : Recipe × List Poly}
    (h : m.ChartAt α p q piece) (x : X.pt F)
    (y : m.Y.pt R) (hy : y.map R.subtype = m.j.pt x) (hq : y.support ∈ q.U) :
    (∀ b ∈ piece.2, Check false ((π.pt x).toRingHom α) (· ∈ R)
      (q.coord (m.j.pt x)) b) ↔ y.support ∈ m.target := by
  obtain ⟨B, hB, he⟩ := h.2
  let Bad (b : MvPolynomial (Fin q.n) k) :=
    Maximal (· ∈ R) (b.eval₂ (π.pt x).toRingHom (q.ev (m.j.pt x)))
  have HC (b : Poly) : Check false ((π.pt x).toRingHom α) (· ∈ R) (q.coord (m.j.pt x)) b ↔
      Bad (b.val α q.n) := by
    simp [Check, Patch.coord, Poly.eval_ofFn', Bad]
  simp_rw [HC]
  change (∀ b ∈ piece.2, Bad ((fun b : Poly => b.val α q.n) b)) ↔ _
  rw [← List.forall_mem_map, he, List.forall_mem_map, hB _ hq]
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  have hb : (m.model.pt (m.j.pt x)).toRingHom =
      (π.pt x).toRingHom.comp (countingBase m.S).val.toRingHom :=
    RingHom.ext (m.base_j x)
  unfold Bad
  rw [MvPolynomial.eval₂_map, ← hb, ← q.chart.eval_ev, ← hy,
    y.eval_map_of_reg _ _ (q.chart.reg_eval _ _ hq)]
  rw [show (R.subtype (y.eval (q.eval b)) : F) = ↑(y.eval (q.eval b)) from rfl,
    maximal_val, Scheme.pt.eval_def, isUnit_map_iff]

/-- Detection on a reduction by the model test. -/
theorem Presented.test_iff (h : m.Presented α p C)
    (x : X.pt F) (hx : x.support ∈ p.U)
    (y : m.Y.pt R) (hy : y.map R.subtype = m.j.pt x) :
    C.Test ((π.pt x).toRingHom α) (p.coord x) (· ∈ R) ↔
      C.Pass ((π.pt x).toRingHom α) (· ∈ R) ∧ y.support ∈ m.target := by
  rw [Test, h.flag]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t, ht, ys, hys, zs, hz, hi, hb⟩
    change zs = ys at hz
    subst zs
    obtain ⟨q, hq⟩ := h.chart t ht
    obtain ⟨hq', rfl⟩ := (hq.1 x hx ys).mp hys
    exact (eqns_iff hq x y hy ((patch_iff q y hy).mpr ⟨hq', hi⟩)).mp hb
  · intro hm
    obtain ⟨t, ht, q, hq, hyq⟩ := h.cover y.support
    obtain ⟨hq', hi⟩ := (patch_iff q y hy).mp hyq
    exact ⟨t, ht, _, (hq.1 x hx _).mpr ⟨hq', rfl⟩, _,
      show _ = _ from rfl, hi, (eqns_iff hq x y hy hyq).mpr hm⟩

theorem Presented.testCorrect (h : m.Presented α p C) :
    TestCorrect π D m.hit α p C where
  std x hx w ht := by
    have hw := ht.1.std h.omits
    obtain ⟨y, hy, -⟩ := m.reduction x w hw
    refine ⟨hw, y, hy, ((h.test_iff x hx y hy).mp ?_).2⟩
    simpa only [mem_finRing]
  val x hx R y hy hD := by
    refine (h.test_iff x hx (m.j.pt y) ?_).mpr ⟨pass_val (base_mem π y hy), ?_⟩
    · rw [← hy, Scheme.pt.pt_map]
    · rw [Scheme.pt.support_pt]
      change y.support ∈ m.j ⁻¹' m.target
      rwa [m.preimage]

end OAI.NumberTheory.EffectiveVojta.ModelContact
