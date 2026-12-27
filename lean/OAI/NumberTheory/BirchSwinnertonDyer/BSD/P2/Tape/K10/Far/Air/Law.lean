module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Baton
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeType.TimeHaar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Chebotarev
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.LevelTopology

/-!
# The displacement law for matching distant frequencies

* Cell masses at an absolute level: eventually perfect grouping, including
  the Frobenius labels.
* Distribution of the matching points in a cell.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Air
open Filter Topology Set MeasureTheory

variable {F : Level} (C : TimeCell)

/-! ## Grouping -/

/-- All lifts of v. -/
private lemma lifts (p : Nat.Primes) (h : F ≤ level p) (v : FPlace F) (e : v.p = p) :
    ∃ S : Finset Chair, (∀ s, s ∈ S ↔ ∃ h₀ : F ≤ level s.p, lower h₀ s.v = v) ∧
      ∑ s ∈ S, s.σ = F.mass (.finite v) * tick v.p := by
  let : Algebra F (level p) := (Level.incl h).toAlgebra
  let D := {w : FPlace (level p) // w.below F = v}
  have over (u : D) : u.1.p = p := by rw [← u.1.p_below F,u.2,e]
  let : Fintype D := Fintype.ofFinite _
  let f : D ↪ Chair := ⟨fun u => ⟨p,u.1,over u⟩, by rintro ⟨_,_⟩ ⟨_,_⟩ eq; cases eq; rfl⟩
  refine ⟨Finset.univ.map f,fun s => ?_,?_⟩
  · rw [Finset.mem_map]
    constructor
    · rintro ⟨u,-,rfl⟩
      exact ⟨h,u.2⟩
    · rintro ⟨h',hs⟩
      have e' : s.p = p := by rw [← e,← hs,lower_p,s.over]
      rcases s with ⟨p',w,how⟩
      change p' = p at e'
      subst p'
      exact ⟨⟨w,hs⟩,Finset.mem_univ _,rfl⟩
  rw [Finset.sum_map]
  change (∑ u : D, (u.1.localDegree / (Module.finrank ℚ (level p) : ℝ)) * tick u.1.p) =
    v.localDegree / (Module.finrank ℚ F : ℝ) * tick v.p
  simp_rw [over]
  rw [e,← Finset.sum_mul,← Finset.sum_div,← Nat.cast_sum,v.sum_localDegree (level p),
    ← Module.finrank_mul_finrank ℚ F (level p),Nat.cast_mul,Nat.cast_mul,mul_div_mul_right]
  exact_mod_cast Module.finrank_pos.ne'

private def good (F : Level) := {p : Nat.Primes | F ≤ level p ∧ F.Unram p}

private def places (n : ℝ) := {v : FPlace C.F |
  v.p ∈ good C.F ∧ v.frobOver ℚ = C.g ∧ Real.log v.p - n ∈ Ico C.a C.b}

private lemma mem_places (n : ℝ) (v : FPlace C.F) :
    v ∈ places C n ↔ v.p ∈ good C.F ∧ C.F.θ n v ∈ C.localSet := by
  simp only [places,TimeCell.localSet,_root_.Set.mem_ofPred_eq,Level.θ_t,Level.θ_g]
  exact and_congr_right' and_comm

public lemma sectors_chebotarev :
    Tendsto (fun n => ∑ s ∈ C.sectors n, s.σ) atTop (𝓝 C.mass) := by
  classical
  have hg : good C.F ∈ cofinite :=
    (tendsto_level.eventually (eventually_ge_atTop C.F)).and C.F.eventually_unram
  apply (P1.chebotarev_log hg C.g C.lt.le).congr'
  filter_upwards [C.sectors_eventually (Chair.tendsto_p.eventually hg)] with n hn
  have hf : (places C n).Finite :=
    (P1.finite_place_log_le C.F (C.b+n)).subset fun v hv =>
      (sub_lt_iff_lt_add.mp hv.2.2.2).le
  let V := hf.toFinset
  have e : (places C n) = (V : Set _) := hf.coe_toFinset.symm
  have mem v : v ∈ V ↔ v.p ∈ good C.F ∧ C.F.θ n v ∈ C.localSet := by
    rw [← Finset.mem_coe,← e,mem_places]
  choose! S hS hm using fun v (hv : v ∈ V) => lifts _ ((mem v).mp hv).1.1 v rfl
  have cov : V.biUnion S = C.sectors n := by
    ext s
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨v,hv,hs⟩
      obtain ⟨hl,rfl⟩ := (hS v hv s).mp hs
      obtain ⟨hu,hθ⟩ := (mem _).mp hv
      rw [lower_p,s.over] at hu
      rwa [C.mem_sectors,← C.resTime_mem_iff,s.lower_θ hl hu.2]
    · intro hs
      have h : s.p ∈ good C.F := hn s hs
      have hv : lower h.1 s.v ∈ V := by
        rwa [mem,lower_p,s.over,and_iff_right h,← s.lower_θ _ h.2,
          C.resTime_mem_iff,← C.mem_sectors]
      exact ⟨_,hv,(hS _ hv s).mpr ⟨h.1,rfl⟩⟩
  have hd : (V : Set _).PairwiseDisjoint S := by
    intro v hv w hw hne
    refine Finset.disjoint_left.mpr fun s h₁ h₂ => ?_
    obtain ⟨_,rfl⟩ := (hS v hv s).mp h₁
    obtain ⟨_,rfl⟩ := (hS w hw s).mp h₂
    exact hne rfl
  unfold places at e
  rw [e,tsum_eq_sum (s := V),Finset.sum_indicator_subset _ subset_rfl,← cov,
    Finset.sum_biUnion hd]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [hm v hv,mul_div_assoc]
    rfl
  · exact fun _ h => indicator_of_notMem h _

/-! ## Weak convergence -/

private lemma mesh (f : TimeAxis → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset TimeCell, (⋃ d ∈ t, d.set) = C.set ∧
      (t : Set TimeCell).PairwiseDisjoint TimeCell.set ∧
      ∀ d ∈ t, ∀ x ∈ d.set, ∀ y ∈ d.set, f x - ε ≤ f y := by
  let S := {p : TimeAxis × TimeAxis | f (p.2 * p.1) - ε < f p.1}
  have ho : IsOpen S := isOpen_lt (by fun_prop) (by fun_prop)
  have hi : closure C.set ×ˢ {1} ⊆ S := by
    rintro ⟨x,_⟩ ⟨-,rfl⟩
    simpa only [S,_root_.Set.mem_ofPred_eq,one_mul] using sub_lt_self (f x) hε
  obtain ⟨U,V,_,hV,hC,h1,h⟩ := generalized_tube_lemma C.isCompact_closure_set
    isCompact_singleton ho hi
  let g (p : ℝ × GQ) : TimeAxis := ⟨p.1,p.2⟩
  have gv : g ⁻¹' V ∈ 𝓝 (0,1) :=
    (show Continuous g by unfold g; fun_prop).continuousAt (hV.mem_nhds (h1 rfl))
  rw [nhds_prod_eq] at gv
  obtain ⟨A,a,B,b,k⟩ := mem_prod_iff.mp gv
  obtain ⟨δ,hδ,hA⟩ := Metric.mem_nhds_iff.mp a
  obtain ⟨F,hB⟩ := Level.exists_ker_res_subset b
  obtain ⟨t,ht,hd,hu⟩ := C.exists_refine (show C.F ≤ C.F ⊔ F from le_sup_left) hδ
  refine ⟨t,hu,hd,fun d hdt x hx y hy => ?_⟩
  obtain ⟨e,hw,hr⟩ := ht d hdt
  have l : F ≤ d.F := by rw [e]; exact le_sup_right
  have hv : x / y ∈ V := by
    apply k (a := (x.t-y.t,x.g/y.g))
    refine ⟨hA ?_,hB ?_⟩
    · rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      unfold TimeCell.dur at hw
      constructor <;> linarith [hx.1.1,hx.1.2,hy.1.1,hy.1.2]
    · change F.res (x.g / y.g) = 1
      rw [← Level.restr_res l,map_div,hx.2,hy.2,div_self',map_one]
  have h₀ : f (x/y*y) - ε < f y :=
    h (mk_mem_prod (hC (subset_closure (hr.subset hy))) hv)
  simpa using h₀.le

private lemma distribute_lt (f : TimeAxis → ℝ) (hf : Continuous f)
    {z : ℝ} (hz : (∫ x in C.set, f x) < z) :
    ∀ᶠ n in atTop, ∑ s ∈ C.sectors n, s.σ * f (s.θ n) < z := by
  classical
  obtain ⟨ε,hε,m⟩ := exists_between (div_pos (sub_pos.mpr hz) C.mass_pos)
  obtain ⟨t,hu,hd,hw⟩ := mesh C f hf hε
  let upper (d : TimeCell) := (∫ x in d.set, f x) / d.mass + ε
  have i (d : TimeCell) : IntegrableOn f d.set :=
    (hf.continuousOn.integrableOn_compact d.isCompact_closure_set).mono_set subset_closure
  have u : ∑ d ∈ t, d.mass * upper d < z := by
    have e (d : TimeCell) : d.mass * upper d = (∫ x in d.set, f x) + d.mass * ε := by
      rw [mul_add,mul_div_cancel₀ _ d.mass_pos.ne']
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← integral_biUnion_finset _ (fun d _ => d.measurableSet_set) hd
        (fun d _ => i d),hu,← Finset.sum_mul,C.sum_mass hd hu]
    linarith [(lt_div_iff₀ C.mass_pos).mp m]
  have h := tendsto_finsetSum t fun d _ => (sectors_chebotarev d).mul_const (upper d)
  filter_upwards [h.eventually (gt_mem_nhds u)] with n hn
  have sd : (t : Set TimeCell).PairwiseDisjoint (fun d => d.sectors n) :=
    fun d hd' d' hd'' hne => Finset.disjoint_left.mpr fun s hs hs' =>
      Set.disjoint_left.mp (hd hd' hd'' hne) ((d.mem_sectors _ _).mp hs)
        ((d'.mem_sectors _ _).mp hs')
  have e : C.sectors n = t.biUnion (fun d => d.sectors n) := by
    ext s; simp_rw [Finset.mem_biUnion,TimeCell.mem_sectors,← hu,mem_iUnion₂,exists_prop]
  rw [e,Finset.sum_biUnion sd]
  apply lt_of_le_of_lt _ hn
  refine Finset.sum_le_sum fun d hd' => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ s.σ_pos.le
  unfold upper
  rw [← sub_le_iff_le_add,le_div_iff₀ d.mass_pos,← d.volumeReal_set]
  exact setIntegral_ge_of_const_le_real d.measurableSet_set d.measure_lt_top.ne
    (hw d hd' _ ((d.mem_sectors _ _).mp hs)) (i d)

public lemma distribute (f : TimeAxis → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∑ s ∈ C.sectors n, s.σ * f (s.θ n)) atTop (𝓝 (∫ x in C.set, f x)) := by
  apply tendsto_order.2
  refine ⟨fun z hz => ?_,fun z hz => distribute_lt C f hf hz⟩
  simpa only [mul_neg,Finset.sum_neg_distrib,neg_lt_neg_iff] using
    distribute_lt C (fun x => -f x) hf.neg (z := -z) (by rwa [integral_neg,neg_lt_neg_iff])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Air
