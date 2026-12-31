module

public import OAI.NumberTheory.Langlands.CubeChart.Tiling.TilingGrid
import OAI.NumberTheory.Langlands.MaskBounds
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Algebra.BigOperators.Fin

/-!
# Gluing local constructions on patches

Upper cost of the net by its packing at the shrunken scale (inside a
small thickening of each patch). Conversely pack well inside each patch,
lower bound by expenditure covering an inner approximation.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.CubeChart.Tiling

open MeasureTheory.Langlands

variable {H : Type} {d : ℕ} {I T : Type}

section Append

private def join (P Q : Cloud H) : Cloud H :=
  ⟨P.n + Q.n, Fin.append P.center Q.center⟩

variable {fast slow : ℝ} {side : T → ℝ}

private def append (N M : Net H d fast side) : Net H d fast side :=
  ⟨join N.toCloud M.toCloud, fun t => Fin.append (N.branch t) (M.branch t)⟩

private lemma count_append (N M : Net H d fast side) (t : T) (b) :
    (append N M).count t b = N.count t b + M.count t b := by
  unfold append join
  simp only [Net.count,Finset.card_filter]
  rw [Fin.sum_univ_add (a := N.n) (b := M.n)]
  simp only [Fin.append_left,Fin.append_right]

def first (d : ℕ) (a b : ℝ) : Fin (branches d a b) :=
  ⟨0,branches_pos d a b⟩

lemma count_self {f : T} (N : Net H d (side f) side) (b) :
    N.count f b = N.n := by
  have : Subsingleton (Fin (branches d (side f) (side f))) := by
    rw [branches_self]
    infer_instance
  simp [Net.count, Subsingleton.elim (N.branch f _) b]

variable [Group H] {C : CubeChart H d} {A B : Set H}

private lemma fits_append {N M : Net H d fast side}
    (h : C.Fits A slow N) (h' : C.Fits B slow M) :
    C.Fits (A ∪ B) slow (append N M) where
  mem := by
    simp only [append,join,union_mul]
    refine Fin.addCases (fun k => ?_) (fun k => ?_)
    · rw [Fin.append_left]
      exact Or.inl (h.mem k)
    · rw [Fin.append_right]
      exact Or.inr (h'.mem k)
  cover t b x hx := by
    simp only [append,join]
    rw [union_mul] at hx
    rcases hx with hx|hx
    · obtain ⟨k,hk⟩ := h.cover t b x hx
      exact ⟨Fin.castAdd _ k, by simpa using hk⟩
    · obtain ⟨k,hk⟩ := h'.cover t b x hx
      exact ⟨Fin.natAdd _ k, by simpa using hk⟩

variable [TopologicalSpace H]

structure Packed (C : CubeChart H d) (A : Set H) (a : ℝ) (P : Cloud H) : Prop where
  sub (k) : P.center k • C.cube a ⊆ interior A
  disj : Pairwise fun i j => Disjoint (P.center i • C.cube a) (P.center j • C.cube a)

private lemma packed_join {a : ℝ} {P Q : Cloud H} (d : Disjoint A B)
    (h : Packed C A a P) (h' : Packed C B a Q) :
    Packed C (A ∪ B) a (join P Q) where
  sub := by
    simp only [join]
    refine Fin.addCases (fun k => ?_) (fun k => ?_)
    · rw [Fin.append_left]
      exact (h.sub k).trans (interior_mono subset_union_left)
    · rw [Fin.append_right]
      exact (h'.sub k).trans (interior_mono subset_union_right)
  disj := by
    simp only [join]
    have cross (i j) := d.mono ((h.sub i).trans interior_subset)
      ((h'.sub j).trans interior_subset)
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      intro ne <;> simp only [Fin.append_left,Fin.append_right]
    · exact h.disj (ne ∘ congrArg _)
    · exact cross _ _
    · exact (cross _ _).symm
    · exact h'.disj (ne ∘ congrArg _)

end Append

variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {C : CubeChart H d} (h : C.Local) {l : Filter I}
include h

lemma widen {K U : Set H} (k : IsCompact K) (op : IsOpen U) (sub : K ⊆ U) :
    ∀ᶠ a in 𝓝 0, K * C.cube a ⊆ U := by
  have aux (x) (hx : x ∈ K) : ∃ V ∈ 𝓝 x,
      ∀ᶠ a in 𝓝 0, ∀ y ∈ V, ∀ z ∈ C.cube a, y*z ∈ U := by
    have m := (continuous_mul.tendsto (x,1))
      (op.mem_nhds (by simpa using sub hx))
    rw [nhds_prod_eq] at m
    obtain ⟨V,hV,W,hW,f⟩ := mem_prod_iff.mp m
    refine ⟨_,hV,?_⟩
    filter_upwards [h.near_cube (eventually_mem_set.mpr hW)] with a g y hy z hz
    exact @f (y,z) ⟨hy,g z hz⟩
  filter_upwards [Plaque.eventually_compact _ _ k aux] with a ha
  rintro _ ⟨x,hx,z,hz,rfl⟩
  exact ha x hx z hz

private lemma bounded {K U : Set H} (k : IsCompact K) (op : IsOpen U) (sub : K ⊆ U)
    {slow : I → ℝ} (hs : Tendsto slow l (𝓝[>] 0)) :
    ∀ᶠ i in l, ∀ x ∈ K * C.cube (10 * slow i), ∀ a ≤ slow i,
      x • C.cube a ⊆ U := by
  filter_upwards [h.recenter (stretch hs (show (0:ℝ) < 10 by norm_num)) hs,
    (toZero (stretch hs (show (0:ℝ) < 12 by norm_num))).eventually (widen h k op sub)]
    with i rc wide x hx a ha
  obtain ⟨y,hy,z,hz,rfl⟩ := hx
  rintro _ ⟨w,hw,rfl⟩
  have m := rc.2 (mul_mem_mul hz (Or.inl (C.cube_mono ha hw)))
  exact wide ⟨y,hy,z*w,C.cube_mono (by linarith) m,(mul_assoc ..).symm⟩

variable [MeasurableSpace H]

lemma lower (ν : Measure H) [ν.IsHaarMeasure] [AEMeasurableLeftTranslations ν]
    {s : Set H} {fast slow : ℝ} {side : T → ℝ}
    {N : Net H d fast side} (fit : C.Fits s slow N) (hs : 0 < slow)
    (t : T) (k : IsCompact (C.cube (side t))) (b) :
    ν.real s ≤ N.count t b * ν.real (C.cube (side t)) := by
  rw [show N.count t b = Fintype.card {j // N.branch t j = b}
    from (Fintype.card_subtype _).symm]
  apply measure_cover ν k (fun j : {j // N.branch t j = b} => N.center j)
  intro x hx
  obtain ⟨j,e,m⟩ := fit.cover t b x ⟨x,hx,1,h.one_mem (by positivity),mul_one x⟩
  exact ⟨⟨j,e⟩,mem_smul_set_iff_inv_smul_mem.mpr m⟩

variable [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [BorelSpace H] {ν : Measure H} [ν.IsHaarMeasure]
  {r : ℝ}

private lemma patch {R : ℝ} (hR : 0 < R) (P : Jordan ν → Prop)
    (small : ∀ (A : Jordan ν) (g : H), (A : Set H) ⊆ g • C.cube R → P A)
    (glue : ∀ A B, Disjoint A B → P A → P B → P (A ⊔ B))
    (Ω : Jordan ν) : P Ω := by
  classical
  have mem (g : H) : g • C.cube R ∈ 𝓝 g := by
    have t : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
      have : Continuous (g⁻¹ * ·) := by fun_prop
      simpa using this.tendsto g
    filter_upwards [t (h.cube_mem_nhds hR)] with x hx using
      mem_smul_set_iff_inv_smul_mem.mpr hx
  obtain ⟨p,hp⟩ := (Ω.eventually_small _ (fun g _ => mem g)).exists
  suffices ∀ s ⊆ p.parts, P (s.sup id) by
    simpa [p.sup_parts] using this _ Finset.Subset.rfl
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sup_empty]
      exact small _ 1 (empty_subset _)
  | @insert A s ha ih =>
      rw [Finset.sup_insert]
      obtain ⟨m,n⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨g,_,sub⟩ := hp A m
      refine glue _ _ ?_ (small A g (subset_closure.trans sub)) (ih n)
      exact Finset.disjoint_sup_right.mpr fun _ hb =>
        p.disjoint m (n hb) (by rintro rfl; exact ha hb)

lemma global_grid (hr : 1 < r) [Finite T]
    {f : T} {side : I → T → ℝ} {slow : I → ℝ} (σ : Scales l f side slow)
    (Ω : Jordan ν) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      ∃ N : Net H d (side i f) (side i), C.Fits Ω (slow i) N ∧
        ∀ t b, N.count t b * ν.real (C.cube (side i t / r^3)) ≤ ν.real Ω + ε := by
  obtain ⟨R,τ⟩ := (tiny h hr).exists
  induction Ω using patch (ν := ν) h (half_pos τ.pos) with
  | small A g hA =>
      intro ε he
      obtain ⟨U,sub,op,fin,le⟩ := Plaque.outer
        (μ := ν) A.isJordan.compact.measure_ne_top he
      rw [Measure.real,Measure.real,A.isJordan.toRegularSet.closure_mass_eq] at le
      have k (t) : ∀ᶠ i in l, IsCompact (C.cube (side i t / r^3)) :=
        (show Tendsto (fun i => side i t / r^3) l (𝓝 0) by
          simpa using (toZero (σ.tendsto_side t)).div_const (r^3)).eventually h.compact_cube
      filter_upwards [local_grid σ τ h hA,
        bounded h A.isJordan.compact op sub σ.tendsto,
        eventually_all.mpr k,eventually_all.mpr σ.small]
        with i ⟨N,fit,sep⟩ bound k sm
      refine ⟨N,fit,fun t b => le_trans ?_ (show ν.real U ≤ _ from le)⟩
      rw [show N.count t b = Fintype.card {j // N.branch t j = b}
        from (Fintype.card_subtype _).symm]
      apply measure_pack (k t) fin (fun j : {j // N.branch t j = b} => N.center j)
      · intro j
        exact bound _ (mul_subset_mul subset_closure Subset.rfl (fit.mem j)) _
          ((div_le_self (sm t).1.le (one_le_pow₀ hr.le)).trans (sm t).2)
      · exact fun {j j'} ne => sep t (Subtype.val_injective.ne ne)
          (j.property.trans j'.property.symm)
  | glue A B disj ia ib =>
      intro ε he
      filter_upwards [ia _ (half_pos he),ib _ (half_pos he)]
        with i ⟨N,hN,u⟩ ⟨M,hM,v⟩
      refine ⟨_,fits_append hN hM,fun t b => ?_⟩
      rw [count_append,Nat.cast_add]
      linarith [u t b,v t b,(Jordan.maskAdd_real ν).add disj]

lemma global_pack (hr : 1 < r) (Ω : Jordan ν) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∃ P : Cloud H, Packed C Ω a P ∧
        ν.real Ω ≤ P.n * ν.real (C.cube (r^3 * a)) + ε := by
  obtain ⟨R,τ⟩ := (tiny h hr).exists
  induction Ω using patch (ν := ν) h (half_pos τ.pos) with
  | small A g hA =>
      intro ε he
      have fin : ν (interior (A : Set H)) ≠ ⊤ := by
        rw [A.isJordan.toRegularSet.interior_mass_eq]
        exact A.isJordan.measure_lt_top.ne
      obtain ⟨K,sub,k,le⟩ := Plaque.inner isOpen_interior.measurableSet fin he
      rw [Measure.real,A.isJordan.toRegularSet.interior_mass_eq] at le
      have t : Tendsto (fun a : ℝ => r^3*a) (𝓝[>] 0) (𝓝[>] 0) :=
        stretch tendsto_id (pow_pos τ.rpos 3)
      filter_upwards [local_grid (Scales.single t) τ h
        (sub.trans (interior_subset.trans hA)),
        bounded h k isOpen_interior sub t,pos t,
        self_mem_nhdsWithin,(toZero t).eventually h.compact_cube]
        with a ⟨N,fit,sep⟩ bound side_pos ha ka
      have low := lower h ν fit side_pos () ka (first ..)
      rw [count_self] at low
      refine ⟨N.toCloud, ⟨fun j => bound _ (fit.mem j) _
        (le_mul_of_one_le_left (show 0 < a from ha).le (one_le_pow₀ hr.le)), ?_⟩,
        le_trans le (by gcongr)⟩
      intro i j ne
      have eq : N.branch () i = N.branch () j := by
        have : Subsingleton (Fin (branches d (r^3*a) (r^3*a))) := by
          rw [branches_self]; infer_instance
        exact Subsingleton.elim _ _
      simpa [mul_div_cancel_left₀ _ (pow_pos τ.rpos 3).ne'] using sep () ne eq
  | glue A B disj ia ib =>
      intro ε he
      filter_upwards [ia _ (half_pos he),ib _ (half_pos he)]
        with a ⟨P,hP,u⟩ ⟨Q,hQ,v⟩
      refine ⟨_, packed_join (Jordan.disjoint.mp disj) hP hQ, ?_⟩
      simp only [join,Nat.cast_add]
      linarith [(Jordan.maskAdd_real ν).add disj]

end OAI.NumberTheory.Langlands.CubeChart.Tiling
