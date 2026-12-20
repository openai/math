module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.LocLen

/-!
# Many sections: kernels are independent
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
variable {u d : HMat ℕ} {ι : Type*} {s : ι → T.A}

namespace Separated

variable (hf : F.Separated) (hon : d.On F.supp) (hd : d.Step)
include hf hon hd

private lemma map_ker_step' (hu : u ∈ F.dom) {s t : T.A} (hs : s ∈ T.H d) (ht : t ∈ T.H d) :
    (F.map u (u+d) t).map (F.map u (u+d) s).ker ≤ (F.map (u+d) (u+d+d) s).ker := by
  rw [Arr.map_le_iff]
  intro x hx
  have hv := hf.add_step hu hon hd
  have hw := hf.add_step hv hon hd
  rw [Arr.mem_ker, src_map]
  refine ⟨(F.map_on ..).apply_mem _, ?_⟩
  have s' (w) : s ∈ T.H (w+d-w) := by simpa
  have t' (w) : t ∈ T.H (w+d-w) := by simpa
  rw [hf.map_comp_apply hu hv hw (t' _) (s' _), mul_comm,
    ← hf.map_comp_apply hu hv hw (s' _) (t' _),
    (Arr.mem_ker.mp hx).2, map_zero]

lemma disjoint_ker (hu : u ∈ F.dom) {s : T.A} {t : ι → T.A}
    {I : Finset ι} (hp : ∀ i ∈ I, T.Pencil d s (t i)) :
    (F.map u (u+d) s).ker ⊓ I.sup (fun i => (F.map u (u+d) (t i)).ker) ≤ ⊥ := by
  classical
  induction I using Finset.induction_on generalizing u with
  | empty => simp
  | @insert j I hj ih =>
    intro x hx
    obtain ⟨hs, ht⟩ := Cut.mem_inf.mp hx
    have hpj := hp j (Finset.mem_insert_self ..)
    have hpi i hi := hp i (Finset.mem_insert_of_mem hi)
    have hm := Arr.mem_ker.mp hs
    rw [src_map] at hm
    rw [Cut.mem_bot]
    apply (col_mono_iff.mp (hf.mono hu hon hd hpj)) _ hm.1 hm.2
    rw [← Cut.mem_bot]
    apply ih (hf.add_step hu hon hd) hpi
    constructor
    · exact hf.map_ker_step' hon hd hu hpj.left hpj.right (Arr.mem_map_of_mem _ hs)
    · refine Arr.map_le_iff.mp ?_ _ ht
      rw [Finset.sup_insert, Arr.map_sup, Arr.map_ker, bot_sup_eq, Arr.map_finset_sup]
      exact Finset.sup_mono_fun (fun i hi => hf.map_ker_step' hon hd hu
        (hpi i hi).right hpj.right)

lemma supIndep_ker (hu : u ∈ F.dom) {I : Finset ι}
    (hp : (I : Set ι).Pairwise (fun i j => T.Pencil d (s i) (s j))) :
    I.SupIndep (fun i => (F.map u (u+d) (s i)).ker) := by
  intro J hJ i hi hij
  exact disjoint_iff_inf_le.mpr (hf.disjoint_ker hon hd hu
    (fun _ hj => hp hi (hJ hj) (ne_of_mem_of_not_mem hj hij).symm))

lemma sum_ker_le (hu : u ∈ F.dom) (hl : ℓ.Local (F.obj u).full) {I : Finset ι}
    (hp : (I : Set ι).Pairwise (fun i j => T.Pencil d (s i) (s j))) :
    ∑ i ∈ I, ℓ (F.map u (u+d) (s i)).ker ≤ ℓ.obj (F.obj u) := by
  have hle : I.sup (fun i => (F.map u (u+d) (s i)).ker) ≤ (F.obj u).full :=
    Finset.sup_le fun _ _ => by wt
  rw [← (hf.supIndep_ker hon hd hu hp).loc_sup ℓ (hl.of_le hle)]
  exact ℓ.mono hl hle

lemma sum_ker_le_univ [Fintype ι] (hu : u ∈ F.dom) (hl : ℓ.Local (F.obj u).full)
    (hp : Pairwise (fun i j => T.Pencil d (s i) (s j))) :
    ∑ i, ℓ (F.map u (u+d) (s i)).ker ≤ ℓ.obj (F.obj u) :=
  hf.sum_ker_le hon hd hu hl (fun _ _ _ _ hij => hp hij)

open Filter

lemma summable_ker (hu : u ∈ F.dom) (hl : ℓ.Local (F.obj u).full)
    (hp : Pairwise (fun i j => T.Pencil d (s i) (s j))) :
    Summable (fun i => ℓ (F.map u (u+d) (s i)).ker) :=
  summable_of_sum_le (fun _ => ℓ.nonneg (hl.of_le (by wt)))
    (fun _ => hf.sum_ker_le hon hd hu hl (fun _ _ _ _ hij => hp hij))

lemma tendsto_ker (hu : u ∈ F.dom) (hl : ℓ.Local (F.obj u).full)
    (hp : Pairwise (fun i j => T.Pencil d (s i) (s j))) :
    Tendsto (fun i => ℓ (F.map u (u+d) (s i)).ker) cofinite (nhds 0) :=
  (hf.summable_ker hon hd hu hl hp).tendsto_cofinite_zero

end Separated
end OAI.NumberTheory.BSD.RADCOM.Pen

/-! ## Infinite pencil families -/

namespace OAI.NumberTheory.BSD.RADCOM.Tower

lemma Pencil.shear {T : Tower} {d : HMat ℕ} {s t : T.A} (hp : T.Pencil d s t)
    {a b : KB} (hne : a ≠ b) :
    T.Pencil d (s + a • t) (s + b • t) where
  left := (T.H d).add_mem hp.left ((T.H d).smul_mem a hp.right)
  right := (T.H d).add_mem hp.left ((T.H d).smul_mem b hp.right)
  bpf := by
    intro p h
    simp only [map_add, map_smul, smul_eq_mul]
    by_cases hz : p t = 0
    · exact .inl (by simpa [hz] using hp.bpf p h)
    · exact or_iff_not_imp_left.mpr fun hh hh' => hne (mul_right_cancel₀ hz
        (add_left_cancel ((not_not.mp hh).trans hh'.symm)))

lemma exists_pencil_seq (T : Tower) [T.Laws] {d : HMat ℕ} (hd : d.Step) :
    ∃ s : ℕ → T.A, (∀ i, s i ∈ T.H d) ∧ Pairwise (fun i j => T.Pencil d (s i) (s j)) := by
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  exact ⟨(fun i => s + (i : KB) • t),
    fun _ => (T.H d).add_mem hp.left ((T.H d).smul_mem _ hp.right),
    fun _ _ hij => hp.shear (by exact_mod_cast hij)⟩

end OAI.NumberTheory.BSD.RADCOM.Tower
