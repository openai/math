module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Coordinate
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.TropBasic
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul

/-!
# Tropical coordinate cost

Independence from generating sections is by the valuative criterion of properness:
a section is a combination over the test valuation ring, bounding its coordinate after
passage to the generic point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open CategoryTheory AG Space

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}
  {X : Space k} {L : QC.Line X} {x : X R}

open Trop

/-- The only valuative criterion input here. It suffices to extend the generic target point
to an unspecified integral subalgebra. -/
class ProperTest (k : Type) [Field k] : Prop where
  extend {R : CommAlgCat.{0} k} {X : Space k} (hp : Proper (toPt X)) (x : X R)
    (v : Test k R) :
    ∃ (A : CommAlgCat.{0} k) (φ : A ⟶ CommAlgCat.of k v.F), (∀ a, v.ν (φ a) ≤ 1) ∧
      ∃ y : X A, X.map φ y = X.map (CommAlgCat.ofHom v.pt) x

variable {ι κ : Type*} [Finite ι] [Finite κ]

def cost (e : L.Frame x) {s : ι → L.sheaf.Sec} (hs : QC.Generates s) : Trop k R :=
  of_tuple k (vec e s) (span_vec e hs)

lemma section_le [ProperTest k] (hp : Proper (toPt X)) (e : L.Frame x)
    {s : ι → L.sheaf.Sec} (hs : QC.Generates s) (v : Test k R) (t : L.sheaf.Sec) :
    v.val (e.coeff (t.eval x)) ≤ WithZero.exp (eval v (cost e hs)) := by
  cases nonempty_fintype ι
  obtain ⟨A, φ, hv, y, h⟩ := ProperTest.extend hp x v
  let d := e.map (CommAlgCat.ofHom v.pt) rfl
  have eq (u : L.sheaf.Sec) :
      v.ν (d.coeff (L.sheaf.map φ h (u.eval y))) = v.val (e.coeff (u.eval x)) := by
    rw [u.naturality, ← u.naturality (CommAlgCat.ofHom v.pt) (x := x) _]
    · unfold d
      rw [e.coeff_map]
      rfl
    · rfl
  rw [← eq]
  suffices ∀ m, v.ν (d.coeff (L.sheaf.map φ h m)) ≤ WithZero.exp (eval v (cost e hs)) from
    this _
  intro m
  induction m using hs.induction with
  | mem i =>
    rw [eq, cost, exp_eval_of_tuple]
    exact Finset.le_sup (f := fun i => v.val (vec e s i)) (Finset.mem_univ i)
  | zero => simp
  | add a b ha hb =>
    rw [QC.map_add', d.coeff_add]
    exact (v.ν.map_add ..).trans (max_le ha hb)
  | smul a m hm =>
    rw [QC.map_smul', d.coeff_smul, map_mul]
    exact (mul_le_mul' (hv a) hm).trans (by simp)
variable {s : ι → L.sheaf.Sec} {t : κ → L.sheaf.Sec}

lemma cost_le [ProperTest k] (hp : Proper (toPt X)) (e : L.Frame x)
    (hs : QC.Generates s) (ht : QC.Generates t) : cost e hs ≤ cost e ht := by
  cases nonempty_fintype ι
  refine le_of_exp fun v => ?_
  rw [cost, exp_eval_of_tuple]
  exact Finset.sup_le (fun i _ => section_le hp e ht v (s i))

lemma cost_eq [ProperTest k] (hp : Proper (toPt X)) (e : L.Frame x)
    (hs : QC.Generates s) (ht : QC.Generates t) : cost e hs = cost e ht :=
  le_antisymm (cost_le hp e hs ht) (cost_le hp e ht hs)

lemma cost_coord_le (e : L.Frame x) (hs : QC.Generates s) (v : Test k R) (i : ι) :
    v.val (vec e s i) ≤ WithZero.exp (eval v (cost e hs)) := by
  cases nonempty_fintype ι
  rw [cost, exp_eval_of_tuple]
  exact Finset.le_sup (f := fun i => v.val (vec e s i)) (Finset.mem_univ _)

lemma cost_attained (e : L.Frame x) (hs : QC.Generates s) (v : Test k R) :
    ∃ i, WithZero.exp (eval v (cost e hs)) = v.val (vec e s i) := by
  cases nonempty_fintype ι
  unfold cost
  cases isEmpty_or_nonempty ι
  · exfalso
    apply (WithZero.exp_ne_zero : WithZero.exp (eval v (cost e hs)) ≠ 0)
    rw [cost, exp_eval_of_tuple]
    simp
  rw [exp_eval_of_tuple]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => v.val (vec e s i))
  exact ⟨_, hi⟩

lemma cost_scale (e : L.Frame x) (hs : QC.Generates s) (u : Rˣ) :
    cost (e.scale u) hs = prin k (u⁻¹) + cost e hs := by
  ext v
  apply WithZero.exp_inj.mp
  rw [map_add, WithZero.exp_add, exp_eval_prin]
  have h (i) : v.val (vec (e.scale u) s i) = v.val ↑(u⁻¹) * v.val (vec e s i) := by
    simp [vec, e.coeff_scale]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := cost_attained (e.scale u) hs v
    rw [hi, h]
    exact mul_le_mul' le_rfl (cost_coord_le ..)
  · obtain ⟨i, hi⟩ := cost_attained e hs v
    rw [hi, ← h]
    exact cost_coord_le ..

lemma cost_pull {Y : Space k} (f : Y ⟶ X) {y : Y R}
    (e : L.Frame (f.app y)) (hs : QC.Generates s) :
    cost (e.pull f) (hs.pull f) = cost e hs := rfl

variable {L' : QC.Line X} {s' : κ → L'.sheaf.Sec}

lemma cost_transport (e : L.Frame x) (hs : QC.Generates s) (f : L.sheaf ≅ L'.sheaf) :
    cost (e.transport f) (hs.map (.of_isIso f.hom)) = cost e hs := by
  unfold cost
  congr 1
  ext i
  simp [vec, e.coeff_transport]

omit [Finite ι] [Finite κ] in
lemma generates_tensor {M N : QC X} {s : ι → M.Sec} {t : κ → N.Sec}
    (hs : QC.Generates s) (ht : QC.Generates t) :
    QC.Generates (fun i : ι × κ => (s i.1).tensor (t i.2)) := by
  intro A x
  apply top_unique
  intro m hm; clear hm
  induction m using TensorProduct.inductionOn with
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul a b =>
    induction a using hs.induction with
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add a b ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
    | smul r a ha =>
      rw [← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ ha
    | mem i =>
      induction b using ht.induction with
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add a b ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
      | smul r a ha => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ _ ha
      | mem j => exact Submodule.subset_span ⟨(i, j), rfl⟩

lemma cost_mul (e : L.Frame x) (d : L'.Frame x) (hs : QC.Generates s) (hs' : QC.Generates s') :
    cost (e.mul d) (generates_tensor hs hs') = cost e hs + cost d hs' := by
  ext v
  apply WithZero.exp_inj.mp
  rw [map_add, WithZero.exp_add]
  have h (i) (j) : v.val (vec (e.mul d)
      (fun p : ι × κ => (s p.1).tensor (s' p.2)) (i, j)) =
      v.val (vec e s i) * v.val (vec d s' j) := by simp [vec]
  apply le_antisymm
  · obtain ⟨⟨i, j⟩, hij⟩ := cost_attained (e.mul d) (generates_tensor hs hs') v
    rw [hij, h]
    exact mul_le_mul' (cost_coord_le ..) (cost_coord_le ..)
  · obtain ⟨i, hi⟩ := cost_attained e hs v
    obtain ⟨j, hj⟩ := cost_attained d hs' v
    rw [hi, hj, ← h]
    exact cost_coord_le ..

def oneSec (X : Space k) : Unit → (QC.Line.one X).sheaf.Sec :=
  fun _ => .ofHom (𝟙 (QC.unit X))

lemma oneGen (X : Space k) : QC.Generates (oneSec X) := by
  intro A x
  change Ideal.span (Set.range fun _ : Unit => (1 : A)) = ⊤
  exact (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨(), rfl⟩)

lemma cost_one (x : X R) : cost (.one x) (oneGen X) = 0 := by
  ext v
  apply WithZero.exp_inj.mp
  obtain ⟨i, hi⟩ := cost_attained (.one x) (oneGen X) v
  rw [hi, map_zero, WithZero.exp_zero]
  exact map_one _

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
