module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal

/-!
# Inertia and geometric Frobenius

Given a Galois number field F in integral-basis coordinates,
its complete automorphism table, and markings of a prime over p,
we can list inertia (`inert`) and tell whether an index represents
geometric Frobenius (`Geo`). Just check x ≡ (g x)^k at the prime
for all integral x, i.e. on 𝓞/p𝓞, with k=1 or k=p respectively.
Given such a Frobenius index and an embedding corresponding to
the prime, obtain a reading via `LocalGlobal`, covering the entire
embedded field (`view_exists`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
open Module NumberField FP BSD GalAbs

/-- Test a power relation on residues: x ≡ (g x) ^ k. -/
def test (p n : ℕ) (t : Table) (r : Rows) (s : Stamps) (i k : ℕ) : Prop :=
  AllIn (boxV n 1 p) fun x => mark p n s (subV n x (powerV n t (row n r i x) k))

open scoped Classical in
def inert (p n : ℕ) (t : Table) (r : Rows) (s : Stamps) : List ℕ :=
  (List.range n).filter fun i => test p n t r s i 1

def Geo (p n : ℕ) (t : Table) (r : Rows) (s : Stamps) (i : ℕ) : Prop :=
  i < n ∧ test p n t r s i p

section
variable {α : Type} [Code α]

@[fun_prop] theorem r_test {p n i k : α → ℕ} {t : α → Table} {r : α → Rows} {z : α → Stamps}
    (hp : R p) (hn : R n) (ht : R t) (hr : R r) (hz : R z) (hi : R i) (hk : R k) :
    R (fun s => test (p s) (n s) (t s) (r s) (z s) (i s) (k s)) := by
  unfold test; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_inert {p n : α → ℕ} {t : α → Table} {r : α → Rows} {z : α → Stamps}
    (hp : R p) (hn : R n) (ht : R t) (hr : R r) (hz : R z) :
    R (fun s => inert (p s) (n s) (t s) (r s) (z s)) := by
  unfold inert; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_Geo {p n i : α → ℕ} {t : α → Table} {r : α → Rows} {z : α → Stamps}
    (hp : R p) (hn : R n) (ht : R t) (hr : R r) (hz : R z) (hi : R i) :
    R (fun s => Geo (p s) (n s) (t s) (r s) (z s) (i s)) := by
  unfold Geo; with_reducible_and_instances fun_prop

end

variable {F : Type} [Field F] [NumberField F] [Places F]
  {n : ℕ} {t : Table} {r : Rows} {s : Stamps}
  {v : FPlace ℚ} {a : F →ₐ[ℚ] AlgebraicClosure ℚ}
  {b : Basis (Fin n) ℚ F} {e : Fin n ≃ Gal(F/ℚ)}

variable (hb : IntegralBasis b) (ht : Fits b t)
  (hr : RowFit b (fun i => (e i).toAlgHom) r) (hm : Match v a b s)

include hb ht hr hm

lemma test_iff (i : Fin n) (k : ℕ) :
    test v.p n t r s i k ↔
      ∀ x : 𝓞 F, x - (e i • x) ^ k ∈ (v.over a).asIdeal := by
  unfold Match at hm
  unfold RowFit at hr
  simp only [test, box_int hb, mark_iff hb, decode_subV, ht.power, hr, decode_encode, ← hm]
  refine ⟨fun h x => ?_, fun h x _ => h x⟩
  have hp := v.p.prop.pos
  obtain ⟨y, hy, g⟩ := has_small hp hb x
  exact ((g.sub ((g.gal _).pow k)).badge hp).mpr (h y hy)

omit hb ht hr hm in
lemma inert_lt {i : ℕ} (h : i ∈ inert v.p n t r s) : i < n :=
  List.mem_range.mp (List.mem_filter.mp h).1

lemma inert_iff (i : Fin n) :
    i.val ∈ inert v.p n t r s ↔ e i ∈ (v.over a).inertiaOver ℚ := by
  simp only [inert, List.mem_filter, List.mem_range, Fin.is_lt, true_and, decide_eq_true_eq,
    test_iff hb ht hr hm, pow_one]
  exact forall_congr' fun x => by
    rw [← neg_sub, neg_mem_iff]
    rfl

variable [IsGalois ℚ F]

lemma geo_iff (i : Fin n) :
    Geo v.p n t r s i ↔ IsArithFrobAt (𝓞 ℚ) (e i)⁻¹ (v.over a).asIdeal := by
  rw [Geo, and_iff_right i.isLt, test_iff hb ht hr hm, FPlace.isArithFrobAt_iff,
    v.below_over, show v.q = v.p from rfl]
  constructor
  · intro h x
    simpa using h ((e i)⁻¹ • x)
  · intro h x
    simpa using h (e i • x)

lemma geo_exists : ∃ j, Geo v.p n t r s j := by
  obtain ⟨i, hi⟩ := e.surjective (quotient a v.arithFrob)⁻¹
  refine ⟨i, (geo_iff hb ht hr hm i).mpr ?_⟩
  rw [hi, inv_inv]
  exact v.quotient_arithFrob_spec a

lemma geo_lift (i : Fin n) (hi : Geo v.p n t r s i) :
    ∃ σ ∈ v.inertia, e i = quotient a (v.arithFrob⁻¹ * σ) := by
  have h : quotient a v.arithFrob * e i ∈ (v.over a).inertiaOver ℚ := by
    simpa only [inv_inv, FPlace.inertiaOver] using
      (v.quotient_arithFrob_spec a).mul_inv_mem_inertia ((geo_iff hb ht hr hm i).mp hi)
  rw [← v.map_inertia a] at h
  obtain ⟨σ, hσ, h⟩ := h
  change quotient a σ = _ at h
  exact ⟨σ, hσ, by rw [map_mul, map_inv, h, inv_mul_cancel_left]⟩

/-- Building a reading. -/
lemma view_exists {j : ℕ} (hj : Geo v.p n t r s j) :
    ∃ w : View v (addV n) (mulV n t) (constV n t) (EqV n)
        (inert v.p n t r s) j (row n r),
      Set.range a ⊆ Set.range w.read := by
  have act (i : Fin n) (σ) (eq : e i = quotient a σ) (x) :
      a (decode b (row n r i x)) = σ (a (decode b x)) := by
    rw [hr]
    dsimp only
    rw [eq]
    exact quotient_apply ..
  refine ⟨⟨fun x => a (decode b x), by simp, by simp, by simp [ht.mul],
    by simp [ht.const], fun x y => (eqV_iff b x y).trans a.injective.eq_iff.symm, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    let k : Fin n := ⟨i, inert_lt hi⟩
    have h := (inert_iff hb ht hr hm k).mp hi
    rw [← v.map_inertia a] at h
    obtain ⟨σ, hσ, eq⟩ := h
    exact ⟨σ, hσ, act k σ eq.symm⟩
  · intro σ hσ
    obtain ⟨i, hi⟩ := e.surjective (quotient a σ)
    refine ⟨i, (inert_iff hb ht hr hm i).mpr ?_, act i σ hi⟩
    rw [hi, ← v.map_inertia a]
    exact ⟨σ, hσ, rfl⟩
  · let i : Fin n := ⟨j, hj.1⟩
    obtain ⟨σ, hσ, eq⟩ := geo_lift hb ht hr hm i hj
    exact ⟨σ, hσ, act i _ eq⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨encode b x, congrArg a (decode_encode ..)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
