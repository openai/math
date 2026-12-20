module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Cell
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Ambient
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowAPI

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

open Length
open scoped TensorProduct

variable {p : Nat.Primes} {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  {a b : ℝ}

namespace Row

variable (r : Row p D)

lemma read_tmul (a : ℝ) (s : Ainf p) (x : D) :
    r.readLin a (s ⊗ₜ[ℤ] x) = cell p r.k a (s * r.val x) := by
  rw [readLin, LinearMap.liftBaseChange_tmul, cell_mul]
  rfl

lemma read_sum {ι : Type*} [Fintype ι] (s : ι → Ainf p) (x : ι → D) :
    r.readLin a (∑ i, s i ⊗ₜ[ℤ] x i) = cell p r.k a (∑ i, s i * r.val (x i)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => r.read_tmul ..)

lemma mem_ker_sum {ι : Type*} [Fintype ι] (s : ι → Ainf p) (x : ι → D) :
    (∑ i, s i ⊗ₜ[ℤ] x i) ∈ r.ker a ↔ W.Deep r.k a (∑ i, s i * r.val (x i)) := by
  rw [ker, LinearMap.mem_ker, read_sum, cell_eq_zero]

lemma read_down (hab : a ≤ b) (z : Amb p D) :
    cellDown p (le_refl r.k) hab (r.readLin b z) = r.readLin a z := by
  obtain ⟨ι,inst,s,x,rfl⟩ := amb_sum z
  rw [read_sum, read_sum, cellDown_cell]

lemma ker_anti (hab : a ≤ b) : r.ker b ≤ r.ker a := by
  intro z hz
  rw [ker, LinearMap.mem_ker] at hz ⊢
  rw [← read_down _ hab, hz, map_zero]

lemma ker_nonpos (ha : a ≤ 0) : r.ker a = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨ι,inst,s,x,rfl⟩ := amb_sum z
  exact (r.mem_ker_sum ..).mpr (W.deep_nonpos ha)

lemma ker_cut (a : ℝ) (k : ℕ) : r.ker a ≤ (r.cut k).ker a := by
  intro z hz
  obtain ⟨ι,inst,s,x,rfl⟩ := amb_sum z
  rw [mem_ker_sum] at hz ⊢
  exact hz.shorten (min_le_right ..)

lemma ker_comp (f : E →+ D) (a : ℝ) :
    (r.comp f).ker a = (r.ker a).comap (ambMap p f) := by
  ext z
  obtain ⟨ι,inst,s,x,rfl⟩ := amb_sum z
  rw [Submodule.mem_comap, map_sum]
  simp only [ambMap_tmul]
  rw [mem_ker_sum, mem_ker_sum]
  rfl

lemma smul_mem (ha : Attain p a) (z : Amb p D) :
    theta p a • z ∈ r.ker b ↔ z ∈ r.ker (b - a) := by
  obtain ⟨ι,inst,s,x,rfl⟩ := amb_sum z
  rw [mem_ker_sum, ker, LinearMap.mem_ker, map_smul, read_sum,
    ← cell_mul, cell_eq_zero, ha.deep_mul]

lemma shift_le (ha : Attain p a) (hba : b ≤ a) : shift ⊤ a ≤ r.ker b := by
  apply shift_le_iff.mpr
  intro z _
  rw [r.smul_mem ha, r.ker_nonpos (sub_nonpos.mpr hba)]
  trivial

lemma mem_of_lt {z : Amb p D} (h : ∀ a, Attain p a → a < b → z ∈ r.ker a) :
    z ∈ r.ker b := by
  obtain ⟨ι,inst,s,x,rfl⟩ := amb_sum z
  rw [mem_ker_sum]
  exact deep_of_lt (fun a ha hab => (r.mem_ker_sum ..).mp (h a ha hab))

lemma sized (a : ℝ) : Sized (r.ker a) ⊤ :=
  cell_sized.comap _

lemma tight [Module.Finite (Ainf p) (Amb p D)] (ha : Attain p a) :
    Tight (r.ker a) ⊤ :=
  (cell_tight ha).comap _

lemma gap (hab : a ≤ b) : len (r.ker b) (r.ker a) ≤ r.k * (b - a) := by
  refine le_trans ?_ (cell_gap p r.k hab)
  refine ((cell_sized.below bot_le).embed (r.readLin b) (r.ker_anti hab) ?_
    (fun _ _ h => h)).2
  intro z hz
  rw [LinearMap.mem_ker, read_down]
  exact hz

end Row

namespace Rows

variable (l : Rows p D)

lemma sized : Sized l.ker ⊤ := by
  induction l with
  | nil => rw [ker_nil]; exact .refl _
  | cons r l ih =>
    rcases r with ⟨r,a⟩
    rw [ker_cons]
    exact (r.sized a).inf ih

lemma tight [Module.Finite (Ainf p) (Amb p D)] (h : ∀ z ∈ l, Attain p z.2) :
    Tight l.ker ⊤ := by
  induction l with
  | nil => rw [ker_nil]; exact .refl _
  | cons r l ih =>
    rcases r with ⟨r,a⟩
    rw [ker_cons]
    exact (r.tight (h (r,a) List.mem_cons_self)).inf
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

lemma ker_comp (f : E →+ D) :
    (l.comp f).ker = l.ker.comap (ambMap p f) := by
  ext
  simp only [Submodule.mem_comap, mem_ker, comp, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Row.ker_comp]

lemma len_comp_le (f : E →+ D) :
    (l.comp f).len ≤ l.len := by
  rw [len, ker_comp]
  exact l.sized.comap_le _

lemma len_comp_surj (f : E →+ D) (hf : Function.Surjective f) :
    (l.comp f).len = l.len := by
  rw [len, ker_comp]
  exact l.sized.comap_eq _ (ambMap_surj p f hf)

lemma len_prod (k : Rows p E) : (l.prod k).len = l.len + k.len := by
  rw [len, prod, ker_append, ker_comp, ker_comp]
  exact l.sized.prodLat_eq k.sized

lemma len_nil : Rows.len ([] : Rows p D) = 0 := by
  rw [len, ker_nil, colength_top]

lemma len_append (k : Rows p D) :
    Rows.len (l ++ k) + colength (l.ker ⊔ k.ker) = l.len + k.len := by
  rw [len, ker_append]
  exact l.sized.modular k.sized

lemma len_cons (r : Row p D) (a b : ℝ) :
    |Rows.len ((r,a) :: l) - Rows.len ((r,b) :: l)| ≤ r.k * |a-b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this b a (le_of_not_ge hab)
  have h := r.ker_anti hab
  rw [len, len, ker_cons, ker_cons, ((r.sized a).inf l.sized).colength_sub
    (inf_le_inf h le_rfl), abs_of_nonneg (sub_nonneg.mpr hab)]
  obtain ⟨hs,hb⟩ := ((r.sized a).below h).inf_mono l.ker
  rw [abs_of_nonneg hs.nonneg]
  exact hb.trans (r.gap hab)

/-- Directed length difference bounds from colength difference bounds. -/
lemma dir_gap (k : Rows p D) (h : (k.shift b).ker ≤ (k.shift a).ker) :
    0 ≤ l.dir k a - l.dir k b ∧
      l.dir k a - l.dir k b ≤ (k.shift b).len - (k.shift a).len := by
  have eq (a : ℝ) :
      l.dir k a = l.len - colength ((k.shift a).ker ⊔ l.ker) := by
    rw [dir, sup_comm, sub_eq_sub_iff_add_eq_add]
    exact l.len_append _
  have hs := (k.shift b).sized
  obtain ⟨hs',hb⟩ := (hs.below h).sup_mono l.ker
  rw [eq, eq, sub_sub_sub_cancel_left, (hs.up le_sup_left).colength_sub hs'.le,
    len, len, hs.colength_sub h]
  exact ⟨hs'.nonneg,hb⟩

lemma mem_plus {x : Amb p D} :
    x ∈ (l.plus a).ker ↔ ∀ r ∈ l, x ∈ r.1.ker (r.2 + a) := by
  simp only [mem_ker, plus, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

lemma plus_anti (hab : a ≤ b) :
    (l.plus b).ker ≤ (l.plus a).ker := by
  intro x hx
  rw [mem_plus] at hx ⊢
  exact fun r hr => r.1.ker_anti (by gcongr) (hx r hr)

lemma plus_smul (ha : Attain p a) (x : Amb p D) :
    theta p a • x ∈ (l.plus a).ker ↔ x ∈ l.ker := by
  rw [mem_plus, mem_ker]
  simp only [Row.smul_mem _ ha, add_sub_cancel_right]

variable (rs : List (Row p D))

lemma mem_uniform {x : Amb p D} :
    x ∈ (uniform rs a).ker ↔ ∀ r ∈ rs, x ∈ r.ker a := by
  simp only [mem_ker, uniform, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

lemma uniform_anti (hab : a ≤ b) :
    (uniform rs b).ker ≤ (uniform rs a).ker := by
  intro x hx
  rw [mem_uniform] at hx ⊢
  exact fun r hr => r.ker_anti hab (hx r hr)

lemma uniform_smul (ha : Attain p a) (x : Amb p D) :
    theta p a • x ∈ (uniform rs b).ker ↔ x ∈ (uniform rs (b - a)).ker := by
  simp only [mem_uniform, Row.smul_mem _ ha]

lemma uniform_of_lt {x : Amb p D}
    (h : ∀ a, Attain p a → a < b → x ∈ (uniform rs a).ker) :
    x ∈ (uniform rs b).ker := by
  rw [mem_uniform]
  intro r hr
  exact r.mem_of_lt (fun a ha hab => (mem_uniform rs).mp (h a ha hab) r hr)

lemma shift_anti (hab : a ≤ b) : (l.shift b).ker ≤ (l.shift a).ker := by
  rw [shift, shift, ker_append, ker_append]
  exact inf_le_inf (l.plus_anti hab) (uniform_anti _ hab)

end Rows

lemma Sized.inf_bound {M : Type*} [AddCommGroup M] [Module (Ainf p) M]
    {L U L' U' : Submodule (Ainf p) M} (h : Sized L U) (h' : Sized L' U') :
    len (L ⊓ L') (U ⊓ U') ≤ len L U + len L' U' := by
  obtain ⟨hs,hb⟩ := h.inf_mono L'
  obtain ⟨hs',hb'⟩ := h'.inf_mono U
  rw [inf_comm L', inf_comm U'] at hs' hb'
  rw [hs.add hs']
  exact add_le_add hb hb'

lemma Rows.uniform_gap (rs : List (Row p D)) (hab : a ≤ b) :
    Witt.len (Rows.uniform rs b).ker (Rows.uniform rs a).ker ≤
      (rs.map fun r => (r.k : ℝ)).sum * (b - a) := by
  induction rs with
  | nil => simp [Rows.uniform, len_self]
  | cons r rs ih =>
    rw [Rows.uniform, Rows.uniform, List.map_cons, List.map_cons,
      Rows.ker_cons, Rows.ker_cons, List.map_cons, List.sum_cons, add_mul]
    exact (((r.sized b).below (r.ker_anti hab)).inf_bound
      ((Rows.uniform rs b).sized.below (Rows.uniform_anti rs hab))).trans
        (add_le_add (r.gap hab) ih)

end OAI.NumberTheory.BSD.RADCOM.Witt
