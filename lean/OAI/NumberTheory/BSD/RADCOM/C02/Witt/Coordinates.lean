module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowLength
import OAI.LinearAlgebra.TensorProduct.Induction

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

open Length
open scoped TensorProduct

variable {p : Nat.Primes} {D : Type} [AddCommGroup D] {a : ℝ}

namespace Cyclic

variable (c : Cyclic p D)

/-- Standard generator. -/
def basis (i : Fin c.d) : D :=
  c.toAddEquiv.symm (Pi.single i 1)

lemma coord_basis (i : Fin c.d) :
    c.toAddEquiv (c.basis i) = Pi.single i 1 :=
  c.toAddEquiv.apply_symm_apply _

lemma kill_basis (i : Fin c.d) : p.val ^ c.k i • c.basis i = 0 := by
  apply c.toAddEquiv.injective
  rw [map_nsmul, coord_basis, map_zero]
  ext j
  by_cases h : j = i
  · subst j
    rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
  · rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]; rfl

lemma sum_basis (x : D) : ∑ i, (c.toAddEquiv x i).val • c.basis i = x := by
  apply c.toAddEquiv.injective
  simp only [map_sum, map_nsmul, coord_basis]
  refine Eq.trans ?_ (Finset.univ_sum_single (c.toAddEquiv x))
  refine Finset.sum_congr rfl fun i _ => ?_
  have : NeZero (p.val ^ c.k i) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

def gen (i : Fin c.d) : Amb p D :=
  (1 : Ainf p) ⊗ₜ[ℤ] c.basis i

lemma kill_gen (i : Fin c.d) :
    (p.val : Ainf p) ^ c.k i • c.gen i = 0 := by
  rw [gen, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← TensorProduct.tmul_smul, kill_basis,
    TensorProduct.tmul_zero]

lemma sum_gen (x : D) :
    ∑ i, (c.row i).val x • c.gen i = (1 : Ainf p) ⊗ₜ[ℤ] x := by
  simp only [row, gen, Nat.cast_smul_eq_nsmul]
  simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, sum_basis]

lemma exists_sum (z : Amb p D) :
    ∃ s : Fin c.d → Ainf p, z = ∑ i, s i • c.gen i := by
  induction z using TensorProduct.inductionWithZero with
  | zero => exact ⟨0,by simp⟩
  | tmul r x =>
    refine ⟨fun i => r * (c.row i).val x, ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, sum_gen]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add _ _ ih ih' =>
    obtain ⟨s,rfl⟩ := ih
    obtain ⟨s',rfl⟩ := ih'
    exact ⟨fun i => s i + s' i, by simp only [add_smul, Finset.sum_add_distrib]⟩

lemma read_gen_self (i : Fin c.d) (a : ℝ) :
    (c.row i).readLin a (c.gen i) = cell p (c.row i).k a 1 := by
  rw [gen, Row.read_tmul, one_mul]
  suffices (p.val : Ainf p) ^ c.k i ∣ (c.row i).val (c.basis i) - 1 by
    rw [← sub_eq_zero, ← map_sub, cell_eq_zero]
    exact W.deep_of_p_pow_dvd this
  simp only [row, coord_basis, Pi.single_eq_same]
  have : NeZero (p.val ^ c.k i) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  have h : ((p.val ^ c.k i : ℕ) : ℤ) ∣ (1 : ZMod (p.val ^ c.k i)).val - (1 : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  simpa using map_dvd (Int.castRingHom (Ainf p)) h

lemma read_gen_ne {i j : Fin c.d} (h : i ≠ j) (a : ℝ) :
    (c.row i).readLin a (c.gen j) = 0 := by
  rw [gen, Row.read_tmul, one_mul]
  rw [show (c.row i).val (c.basis j) = 0 by simp [row, coord_basis,h], map_zero]

lemma read_sum (s : Fin c.d → Ainf p) (i : Fin c.d) (a : ℝ) :
    (c.row i).readLin a (∑ j, s j • c.gen j) = cell p (c.row i).k a (s i) := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, read_gen_self, ← cell_mul, mul_one]
  · intro j _ h
    rw [map_smul, c.read_gen_ne (Ne.symm h), smul_zero]
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

lemma ker_rows (a : ℝ) :
    (Rows.uniform c.rows a).ker = ⨅ i, (c.row i).ker a := by
  ext
  simp [Rows.mem_uniform, rows]

lemma mem_ker (s : Fin c.d → Ainf p) :
    (∑ i, s i • c.gen i) ∈ (Rows.uniform c.rows a).ker ↔
      ∀ i, W.Deep (c.k i) a (s i) := by
  rw [ker_rows, Submodule.mem_iInf]
  simp only [Row.ker, LinearMap.mem_ker, read_sum, cell_eq_zero]
  rfl

lemma chain {t : Prop} (ha : t → Attain p a) :
    Chain t (Rows.uniform c.rows a).ker ⊤ (weight p D * max a 0) := by
  rw [ker_rows, c.weight_eq, Finset.sum_mul]
  refine Chain.independent (fun i => (c.row i).readLin a)
    (fun i => cell_chain (c.row i).k ha) ?_
  intro i y
  obtain ⟨s,rfl⟩ := cell_surj y
  refine ⟨s • c.gen i, ?_, ?_⟩
  · rw [map_smul, read_gen_self, ← cell_mul, mul_one, sub_self]
    exact Submodule.zero_mem _
  · intro j h
    rw [map_smul, c.read_gen_ne h, smul_zero]
    exact Submodule.zero_mem _

lemma ker_eq (ha : Attain p a) :
    (Rows.uniform c.rows a).ker = shift ⊤ a := by
  apply le_antisymm
  · intro z hz
    obtain ⟨s,rfl⟩ := c.exists_sum z
    rw [mem_ker] at hz
    refine Submodule.sum_mem _ (fun i _ => ?_)
    obtain ⟨u,v,hu⟩ := ha.deep_factor (hz i)
    rw [hu, add_smul, mul_smul, mul_comm _ v, mul_smul, kill_gen, smul_zero, add_zero]
    exact smul_mem_shift trivial
  · intro z hz
    rw [Rows.mem_uniform]
    exact fun r _ => r.shift_le ha le_rfl hz

lemma separated (z : Amb p D) (hz : ∀ a, z ∈ (Rows.uniform c.rows a).ker) : z = 0 := by
  obtain ⟨s,rfl⟩ := c.exists_sum z
  refine Finset.sum_eq_zero (fun i _ => ?_)
  obtain ⟨u,hu⟩ := dvd_of_all_deep (fun a => (c.mem_ker _).mp (hz a) i)
  rw [hu, mul_comm, mul_smul, kill_gen, smul_zero]

lemma kill_amb {k : ℕ} (hk : ∀ i, c.k i ≤ k) (z : Amb p D) :
    (p.val : Ainf p) ^ k • z = 0 := by
  obtain ⟨s,rfl⟩ := c.exists_sum z
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  obtain ⟨u,hu⟩ := pow_dvd_pow (p.val : Ainf p) (hk i)
  rw [smul_comm, hu, mul_comm, mul_smul, kill_gen, smul_zero, smul_zero]

end Cyclic

variable [Finite D]

lemma Primary.shift_inj (hD : Primary p D) (ha : Attain p a) :
    Function.Injective (theta p a • (LinearMap.id : Amb p D →ₗ[Ainf p] Amb p D)) := by
  obtain ⟨c⟩ := hD.exists_cyclic
  intro x y h
  apply sub_eq_zero.mp
  apply c.separated
  intro b
  rw [← add_sub_cancel_right b a, ← Rows.uniform_smul _ ha, smul_sub]
  change theta p a • x = theta p a • y at h
  rw [h, sub_self]
  exact Submodule.zero_mem _

lemma Rows.len_full (hD : Primary p D) (a : ℝ) :
    (full p D a).len = weight p D * max a 0 := by
  obtain ⟨c,hc⟩ := exists_coords hD
  rw [full, hc]
  exact (c.chain False.elim).len_eq

lemma Rows.full_eq (hD : Primary p D) (ha : Attain p a) :
    (full p D a).ker = Witt.shift ⊤ a := by
  obtain ⟨c,hc⟩ := exists_coords hD
  rw [full, hc]
  exact c.ker_eq ha

variable {L U : Lat p D}

lemma Length.Chain.shift {t : Prop} {b : ℝ} (h : Chain t L ⊤ b)
    (hD : Primary p D) (ha : Attain p a) :
    Chain t (Witt.shift L a) ⊤ (b + weight p D * a) := by
  obtain ⟨c⟩ := hD.exists_cyclic
  refine Chain.trans (V := ⊤) (U := Witt.shift (⊤ : Lat p D) a)
    ((Link.map _ (hD.shift_inj ha) le_top).chain h) ?_
  simpa only [max_eq_left ha.nonneg, c.ker_eq ha] using c.chain (fun _ : t => ha)

lemma Sized.shift_eq (h : Sized L ⊤) (hD : Primary p D) (ha : Attain p a) :
    colength (Witt.shift L a) = colength L + weight p D * a :=
  (h.len_spec.shift hD ha).len_eq

lemma Tight.shift (h : Tight L ⊤) (hD : Primary p D) (ha : Attain p a) :
    Tight (Witt.shift L a) ⊤ :=
  (h.len_spec.shift hD ha).tight

lemma shift_inf (hD : Primary p D) (ha : Attain p a) :
    shift (L ⊓ U) a = shift L a ⊓ shift U a :=
  Submodule.map_inf _ (hD.shift_inj ha)

/-- A useful criterion: bounded f.g. lattice. -/
lemma tight_of_fg (hD : Primary p D) (ha : Attain p a)
    (hle : shift ⊤ a ≤ L) (hfg : L.FG) : Tight L ⊤ :=
  ((Tight.refl ⊤).shift hD ha).upper hle le_top hfg

namespace Rows

lemma full_le (hD : Primary p D) (l : Rows p D) (a : ℝ)
    (ha : ∀ r ∈ l, r.2 ≤ a) :
    (full p D a).ker ≤ l.ker := by
  intro z hz
  rw [mem_ker]
  intro r hr
  apply r.1.mem_of_lt
  intro b hb hlt
  apply r.1.shift_le hb le_rfl
  rw [← full_eq hD hb]
  exact uniform_anti _ (hlt.le.trans (ha r hr)) hz

lemma ker_shift (hD : Primary p D) (l : Rows p D) (ha : Attain p a) :
    (l.shift a).ker = Witt.shift l.ker a := by
  rw [shift, ker_append, full_eq hD ha]
  ext z
  rw [Submodule.mem_inf, mem_shift, mem_shift]
  constructor
  · rintro ⟨h,x,_,rfl⟩
    exact ⟨x,(l.plus_smul ha x).mp h,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(l.plus_smul ha x).mpr hx,x,trivial,rfl⟩

end Rows

/-! ## Approximation by attained depths -/

open Filter Topology

namespace Attain

lemma tendsto_above (p : Nat.Primes) (ha : 0 ≤ a) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 a) ∧ ∀ n, Attain p (f n) ∧ a ≤ f n := by
  obtain ⟨g,_,hg,hlim⟩ := exists_seq_strictAnti_tendsto a
  choose f hf hlo hhi using fun n => between p ha (hg n)
  exact ⟨f,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (hlo n).le) (fun n => (hhi n).le),
    fun n => ⟨hf n,(hlo n).le⟩⟩

lemma tendsto_below (p : Nat.Primes) (ha : 0 ≤ a) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 a) ∧ ∀ n, Attain p (f n) ∧ f n ≤ a := by
  rcases ha.eq_or_lt with rfl|ha
  · exact ⟨_, tendsto_const_nhds, fun _ => ⟨zero p, le_rfl⟩⟩
  obtain ⟨g,_,hg,hlim⟩ := exists_seq_strictMono_tendsto a
  choose f hf hlo hhi using fun n =>
    between p (le_max_left 0 (g n)) (max_lt ha (hg n))
  exact ⟨f,tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => (le_max_right ..).trans (hlo n).le) (fun n => (hhi n).le),
    fun n => ⟨hf n,(hhi n).le⟩⟩

lemma mono_ext (p : Nat.Primes) {f g : ℝ → ℝ} (hf : Monotone f)
    (hg : Continuous g) (h : ∀ x, Attain p x → f x = g x)
    (ha : 0 ≤ a) : f a = g a := by
  apply le_antisymm
  · obtain ⟨x,hx,hx'⟩ := tendsto_above p ha
    apply ge_of_tendsto' (hg.continuousAt.tendsto.comp hx)
    exact fun n => (hf (hx' n).2).trans (h _ (hx' n).1).le
  · obtain ⟨x,hx,hx'⟩ := tendsto_below p ha
    apply le_of_tendsto' (hg.continuousAt.tendsto.comp hx)
    exact fun n => (h _ (hx' n).1).ge.trans (hf (hx' n).2)

end Attain

lemma Rows.len_shift (hD : Primary p D) (l : Rows p D) (ha : 0 ≤ a) :
    (l.shift a).len = l.len + weight p D * a := by
  refine Attain.mono_ext p (f := fun x => (l.shift x).len)
    (g := fun x => l.len + weight p D * x) ?_ (by fun_prop) ?_ ha
  · exact fun x y h => (l.shift y).sized.colength_le (l.shift_anti h)
  · intro x hx
    rw [len, ker_shift hD l hx]
    exact l.sized.shift_eq hD hx

lemma Rows.dir_step (hD : Primary p D) (l k : Rows p D) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ l.dir k a - l.dir k b ∧
      l.dir k a - l.dir k b ≤ weight p D * (b-a) := by
  have := l.dir_gap k (k.shift_anti hab)
  rwa [len_shift hD _ (ha.trans hab), len_shift hD _ ha, add_sub_add_left_eq_sub,
    ← mul_sub] at this

end OAI.NumberTheory.BSD.RADCOM.Witt
