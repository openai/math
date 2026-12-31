module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Basin
public import OAI.NumberTheory.Langlands.TiltOfCp
public import Mathlib.FieldTheory.AlgebraicClosure

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.BasinExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.Fog
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Two specific Gauss-type extensions

Supplement to Hues on the fields for H1.7. Elaborating that if desired one
can use the completed algebraic closure of a Gauss extension, and even
the analogous field over Cp followed by tilting. This last option gets
exactly the field shape described at the beginning of the scalar Jensen
section (cf. MS proof of T:disk).
-/

set_option autoImplicit false

open Filter Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

variable {K : Type} [NontriviallyNormedField K]

@[expose] public def Basin.gaussUnit (b : Basin K) (t : b.L) : Prop :=
  ∀ a : K, ‖t - b.same.i a‖ = max ‖a‖ 1

/-- A realisation of completed-algebraic-closure over K(t), by giving
an inclusion into an ambient alg closed field with range exactly the
topological closure of the relative algebraic closure. -/
@[expose] public def Basin.isHull (b : Basin K) (t : b.L) : Prop :=
  ∃ (c : Basin K) (j : b.L →+* c.L),
    (∀ x, ‖j x‖ = ‖x‖) ∧ j.comp b.same.i = c.same.i ∧
    Set.range j = closure ((algebraicClosure
      (Subfield.closure (insert (j t) (Set.range c.same.i))) c.L : Set c.L))

open Mist in
private lemma gaussUnit_exists [IsUltrametricDist K] [IsAlgClosed K] :
    ∃ (b : Basin K) (t : b.L), b.gaussUnit t := by
  let d : BLine.Disk K := ⟨0, 1, one_pos, 1, norm_one⟩
  let s : Same K (Fog d) := ⟨algebraMap _ _, norm_embed _, same_value_group _⟩
  obtain ⟨b⟩ := Basin.exists s
  refine ⟨b.pre s, b.same.i (eta d), fun a ↦ ?_⟩
  change ‖b.same.i (eta d) - b.same.i (algebraMap _ _ a)‖ = _
  rw [← map_sub, b.same.iso, eta_norm]
  change max (dist (0 : K) a) 1 = _
  simp

private lemma of_subfield (b : Basin K) (S : Subfield b.L) [IsAlgClosed S]
    (hs : ∀ a, b.same.i a ∈ S) :
    ∃ (c : Basin K) (j : c.L →+* b.L),
      (∀ x, ‖j x‖ = ‖x‖) ∧ j.comp c.same.i = b.same.i ∧ Set.range j = closure (S : Set b.L) := by
  let D := S.topologicalClosure
  have : CompleteSpace D := S.isClosed_topologicalClosure.isComplete.completeSpace_coe
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
  let : NontriviallyNormedField S :=
    { (inferInstance : NormedField S) with
      non_trivial := ⟨⟨_, hs a⟩, ha.trans_eq (b.same.iso a).symm⟩ }
  have hD a := S.le_topologicalClosure (hs a)
  let : NontriviallyNormedField D :=
    { (inferInstance : NormedField D) with
      non_trivial := ⟨⟨_, hD a⟩, ha.trans_eq (b.same.iso a).symm⟩ }
  have : IsAlgClosed D := by
    refine closed_of_dense (Subfield.inclusion S.le_topologicalClosure) (fun _ ↦ rfl) ?_
    intro y
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨x, hx, h⟩ := Metric.mem_closure_iff.mp y.property ε hε
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, h⟩
  let s : Same K D :=
    ⟨b.same.i.codRestrict D hD, b.same.iso, fun x ↦ b.same.value x⟩
  exact ⟨⟨D, s⟩, D.subtype, fun _ ↦ rfl, RingHom.ext fun _ ↦ rfl, Subtype.range_val⟩

variable (K) in
public theorem Basin.exists_hull [IsUltrametricDist K] [IsAlgClosed K] :
    ∃ (b : Basin K) (t : b.L), b.gaussUnit t ∧ b.isHull t := by
  obtain ⟨b, t, ht⟩ := gaussUnit_exists (K := K)
  let S := Subfield.closure (insert t (Set.range b.same.i))
  let A := algebraicClosure S b.L
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed S
  have : IsAlgClosed A.toSubfield := inferInstanceAs (IsAlgClosed A)
  have h (x : b.L) (hx : x ∈ insert t (Set.range b.same.i)) : x ∈ A :=
    A.algebraMap_mem (⟨x, Subfield.subset_closure hx⟩ : S)
  obtain ⟨c, j, hj, hjc, hr⟩ := of_subfield b A.toSubfield
    (fun a ↦ h _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩))
  obtain ⟨u, rfl⟩ : t ∈ Set.range j := by
    rw [hr]
    exact subset_closure (h t (Set.mem_insert ..))
  refine ⟨c, u, fun a ↦ ?_, b, j, hj, hjc, hr⟩
  rw [← hj, map_sub, ← RingHom.comp_apply, hjc]
  exact ht _

private lemma norm_add_tilt_of_sharp {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] [CompleteSpace K] (x y : Tilt p K)
    (h : ‖x.sharp + y.sharp‖ = max ‖x‖ ‖y‖) (hx : 0 < ‖x‖) :
    ‖x+y‖ = max ‖x‖ ‖y‖ := by
  rw [← Tilt.norm_sharp (x+y), ← h, ← norm_neg (x.sharp + y.sharp)]
  apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
  refine lt_max_of_lt_right ?_
  rw [norm_neg, h, ← sub_eq_add_neg]
  refine (Tilt.norm_sharp_add_sub_le ..).trans_lt ?_
  exact mul_lt_of_lt_one_left (lt_max_of_lt_left hx)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))

variable {p : ℕ} [Fact p.Prime]

local notation "T" => Tilt p (Cp p)

private abbrev padicAlgebra (b : Basin (Cp p)) : NormedAlgebra ℚ_[p] b.L :=
  let i := b.same.i.comp (algebraMap ℚ_[p] (Cp p))
  letI := i.toAlgebra
  { norm_smul_le := fun a x => by
      rw [Algebra.smul_def, norm_mul]
      change ‖b.same.i (algebraMap _ _ a)‖ * _ ≤ _
      rw [b.same.iso, norm_algebraMap'] }

/-- A Gauss realisation also survives tilting. We spell out which field and which
point. -/
public theorem Basin.gaussUnit_tilt (b : Basin (Cp p)) (t : b.L) (ht : b.gaussUnit t) :
    ∃ (c : Basin T) (u : c.L), c.gaussUnit u ∧
      ∃ v : c.L → ℕ → b.L, Function.Injective v ∧
      Set.range v = {x | ∀ n, x (n+1) ^ p = x n} ∧
      (∀ x, ‖x‖ = ‖v x 0‖) ∧ (∀ x y n, v (x * y) n = v x n * v y n) ∧
      (∀ x y n, Tendsto (fun k => (v x (n+k) + v y (n+k)) ^ (p ^ k))
        atTop (𝓝 (v (x+y) n))) ∧
      (∀ x : T, ∀ n, v (c.same.i x) n = b.same.i (x.val n)) ∧ v u 0 = t := by
  let := padicAlgebra b
  have : Perfectoid p b.L := Tilt.perfectoid_of_isAlgClosed
  let j : T →+* Tilt p b.L :=
    Tilt.map p b.same.i (AddMonoidHomClass.isometry_of_norm _ b.same.iso).continuous
  have sh x : (j x).sharp = b.same.i x.sharp := Tilt.sharp_map ..
  have iso (x : T) : ‖j x‖ = ‖x‖ := by
    rw [← Tilt.norm_sharp, sh, b.same.iso, Tilt.norm_sharp]
  have same (x : Tilt p b.L) : ∃ a : T, ‖a‖ = ‖x‖ := by
    obtain ⟨z, hz⟩ := b.same.value x.sharp
    obtain ⟨y, rfl⟩ := Tilt.surjective_sharp (p := p) z
    exact ⟨y, by simpa only [Tilt.norm_sharp] using hz⟩
  obtain ⟨u, hu⟩ := Tilt.surjective_sharp (p := p) t
  have eu : ‖u‖ = 1 := by rw [← Tilt.norm_sharp, hu]; simpa using ht 0
  have h (x : T) : ‖u - j x‖ = max ‖x‖ 1 := by
    have hr : ‖u.sharp + (j (-x)).sharp‖ = max ‖u‖ ‖j (-x)‖ := by
      rw [iso, eu, sh, hu, ← sub_neg_eq_add, ← map_neg, ht, norm_neg, Tilt.norm_sharp,
        max_comm]
    rw [sub_eq_add_neg, ← map_neg, norm_add_tilt_of_sharp _ _ hr (eu.symm ▸ one_pos),
      iso, norm_neg, eu, max_comm]
  have inj : Function.Injective (Tilt.val (A := b.L) (p := p)) :=
    fun _ _ e => Tilt.ext (congrFun e)
  refine ⟨⟨Tilt p b.L, j, iso, same⟩, u, h, Tilt.val, inj, ?_,
    fun x => (Tilt.norm_val_zero x).symm, Tilt.val_mul, Tilt.tendsto_pow_add,
    fun _ _ => rfl, hu⟩
  refine Set.Subset.antisymm ?_ (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  rintro _ ⟨x, rfl⟩
  exact Tilt.val_pow_p x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
