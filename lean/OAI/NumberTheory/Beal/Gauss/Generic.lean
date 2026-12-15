module
public import OAI.NumberTheory.Beal.Gauss.Monomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Set

private theorem generic {X I : Type} [TopologicalSpace X] {f : I → X} (hf : DenseRange f)
    (x : X) :
    ∃ u : Ultrafilter I, Tendsto f u (𝓝 x) ∧
      ∀ s, IsOpen s → Dense s → ∀ᶠ i in u, f i ∈ s := by
  let l : Filter I := {
    sets := {p | ∃ s t, IsOpen s ∧ Dense s ∧ IsOpen t ∧ x ∈ t ∧
      ∀ i, f i ∈ s → f i ∈ t → i ∈ p}
    univ_sets := ⟨univ,univ,isOpen_univ,dense_univ,isOpen_univ,trivial,fun _ _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ h
      exact ⟨s,t,a,b,c,d,fun i hs ht => h (e i hs ht)⟩
    inter_sets := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ ⟨s',t',a',b',c',d',e'⟩
      exact ⟨s ∩ s', t ∩ t', a.inter a', b.inter_of_isOpen_left b' a, c.inter c',
        ⟨d,d'⟩, fun i hs ht => ⟨e i hs.1 ht.1, e' i hs.2 ht.2⟩⟩
  }
  have : l.NeBot := by
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    rintro ⟨s,t,a,b,c,d,e⟩
    obtain ⟨i,ht,hs⟩ := hf.exists_mem_open (c.inter a) (b.inter_open_nonempty _ c ⟨x,d⟩)
    exact e i hs ht
  refine ⟨Ultrafilter.of l, ?_, ?_⟩
  · intro s hs
    rw [mem_map]
    obtain ⟨t,ht,ho,hx⟩ := mem_nhds_iff.mp hs
    exact Ultrafilter.of_le l ⟨univ,t,isOpen_univ,dense_univ,ho,hx,fun _ _ h => ht h⟩
  · intro s ho hd
    exact Ultrafilter.of_le l ⟨s,univ,ho,hd,isOpen_univ,trivial,fun _ h _ => h⟩

variable {ν ι : Type}

private theorem dense_neq {d d' : ν →₀ ℕ} (hne : d ≠ d') (c c' : ℝ)
    {e : ν → ι} (he : Function.Injective e) :
    Dense {x | wt d (x ∘ e) + c ≠ wt d' (x ∘ e) + c'} := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ d' j := by
    by_contra! h
    exact hne (Finsupp.ext h)
  let y : ι → ℝ := fun i => if e j = i then 1 else 0
  have hy (d : ν →₀ ℕ) : wt d (y ∘ e) = d j := by
    simp [wt, y, he.eq_iff, mul_ite, Finsupp.sum_ite_eq]
    intro hz; simp [hz]
  apply dense_iff_inter_open.mpr
  rintro s hs ⟨x,hx⟩
  by_cases h : wt d (x ∘ e) + c = wt d' (x ∘ e) + c'
  · have hlim : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using ((h.smul_const y).const_add x)
    obtain ⟨t,ht,hts⟩ := ((eventually_mem_nhdsWithin).and (hlim.eventually (hs.mem_nhds hx))).exists
    refine ⟨x + t • y,hts,?_⟩
    change wt d (x ∘ e + t • (y ∘ e)) + c ≠ wt d' (x ∘ e + t • (y ∘ e)) + c'
    simp only [map_add,map_smul,hy,smul_eq_mul]
    rw [add_right_comm _ (t * (d j : ℝ)), add_right_comm _ (t * (d' j : ℝ)), h]
    simp [(show 0 < t from ht).ne', hj]
  exact ⟨x,hx,h⟩

variable {A : Type} [Field A] {I : Type}

public structure Orthogonal (v : AbsoluteValue A ℝ) (u : Filter I)
    (x : I → ν → A) (w : ν → ℝ) : Prop where
  variable_lim (j : ν) : Tendsto (fun i => v (x i j)) u (𝓝 (Real.exp (w j)))
  mon_lim (d : ν →₀ ℕ) : Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d w)))
  dom (D : Finset (ν →₀ ℕ)) (a : D → A) (d : D)
      (c : ℝ) (hc : c < Real.exp (wt d w) * v (a d)) :
    ∀ᶠ i in u, c < v (∑ t, mon t.val (x i) * a t)

public theorem orthogonal_eval (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
    (hd : DenseRange (fun a : Aˣ => Real.log (v a))) (w : ι → ℝ) :
    ∃ u : Ultrafilter (ι → Aˣ),
      ∀ {ν : Type} (e : ν → ι), Function.Injective e →
        Orthogonal v u (fun (i : ι → Aˣ) j => i (e j)) (w ∘ e) := by
  let f (i : ι → Aˣ) (j : ι) := Real.log (v (i j))
  have df : DenseRange f := DenseRange.piMap (fun _ => hd)
  obtain ⟨u,hu,hgen⟩ := generic df w
  refine ⟨u, ?_⟩
  intro ν e he
  let r (x : ι → ℝ) := x ∘ e
  have cr : Continuous r := continuous_pi fun j => continuous_apply _
  let x (i : ι → Aˣ) (j : ν) : A := i (e j)
  have val (i j) : v (x i j) = Real.exp (r (f i) j) :=
    (Real.exp_log (v.pos (i _).ne_zero)).symm
  have hlim (d : ν →₀ ℕ) :
      Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d (r w)))) :=
    (((continuous_wt d).tendsto _).comp ((cr.tendsto w).comp hu)).rexp.congr
      (fun i => (mon_radius (val i) d).symm)
  refine ⟨fun j => ((tendsto_pi_nhds.mp ((cr.tendsto w).comp hu)) j).rexp.congr
    (fun i => (val i j).symm), hlim, ?_⟩
  intro D a d c hc
  let term i (t : D) := mon t.val (x i) * a t
  rcases lt_or_ge c 0 with hneg | hnon
  · exact Eventually.of_forall fun _ => hneg.trans_le (v.nonneg _)
  have low : ∀ᶠ i in u, c < v (term i d) := by
    simp only [term,map_mul]
    exact (((hlim d.val).mul_const (v (a d)))).eventually (lt_mem_nhds hc)
  have dist (t s : D) : ∀ᶠ i in u, t ≠ s → 0 < v (term i t) → v (term i t) ≠ v (term i s) := by
    by_cases h : t = s
    · simp [h]
    let g (t : D) (y : ι → ℝ) := wt t.val (r y) + Real.log (v (a t))
    have cg (t) : Continuous (g t) := ((continuous_wt t.val).comp cr).add continuous_const
    have log (t i) (hp : 0 < v (term i t)) : Real.log (v (term i t)) = g t (f i) := by
      simp only [term,map_mul,mon_radius (val i)] at hp ⊢
      rw [Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'), Real.log_exp]
    filter_upwards [hgen _ (isOpen_ne_fun (cg t) (cg s))
      (dense_neq (Subtype.val_injective.ne h) _ _ he)] with i hi _ hp eq
    apply hi
    rw [← log _ _ hp, eq, log _ _ (eq ▸ hp)]
  have : Nonempty ↥D := ⟨d⟩
  filter_upwards [low,eventually_all.mpr (fun t => eventually_all.mpr (dist t))]
    with i hi hdist
  obtain ⟨t,ht⟩ := Finite.exists_max (fun t => v (term i t))
  have hp : 0 < v (term i t) := (hnon.trans_lt hi).trans_le (ht d)
  change c < v (∑ t, term i t)
  rw [hv.apply_sum_eq_of_lt (term i) v.map_neg (Finset.mem_univ t)
    (fun s _ h => lt_of_le_of_ne (ht s) (hdist t s h.symm hp).symm)]
  exact hi.trans_le (ht d)

end OAI.NumberTheory.Beal.Gauss
