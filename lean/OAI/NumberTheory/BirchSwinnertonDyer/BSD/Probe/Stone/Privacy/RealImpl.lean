module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.RealBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeQuotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


open Filter
open scoped Topology

namespace BSD.Probe.Stone.Privacy
open P3.Vol RAb

variable {P : Probe.{0}} {B : P.Stone} {q S : B.Privacy} {U : P.C}

lemma tighten_sequence {r : ℝ} {t : ℕ → ℝ} {x : B.RL U}
    (ht : Antitone t) (lim : Tendsto t atTop (𝓝 r))
    (h : ∀ n, ∃ y : B.RL U, q.RRead (y-x) ∧ ∀ u, y u ∈ Set.Icc 0 (t n)) :
    ∃ y : B.RL U, q.RRead (y-x) ∧ ∀ u, y u ∈ Set.Icc 0 r := by
  choose y hy ky using h
  let move (n : ℕ) (f : B.RL U) : B.RL U :=
    ⟨fun u => min (t n - t (n+1)) (max 0 (f u - y (n+1) u)), by fun_prop⟩
  let z (n : ℕ) : B.RL U := Nat.rec (y 0) (fun n f => f - move n f) n
  have read (n : ℕ) : q.RRead (z n - x) := by
    induction n with
    | zero => exact hy 0
    | succ n ih =>
      change q.RRead (z n - move n (z n) - x)
      rw [sub_right_comm]
      apply ih.sub
      have a : q.RRead (z n - y (n+1)) := by simpa using ih.sub (hy (n+1))
      intro u v huv
      exact congrArg (fun l => min _ (max 0 l)) (a _ _ huv)
  have bd (n : ℕ) (u) : z n u ∈ Set.Icc 0 (t n) := by
    induction n with
    | zero => exact ky _ u
    | succ n ih =>
      change z n u - min (t n - t (n+1)) (max 0 (z n u - y (n+1) u)) ∈ _
      rw [Set.mem_Icc, sub_nonneg, sub_le_comm]
      exact ⟨min_le_of_right_le (max_le ih.1 (sub_le_self _ (ky _ _).1)),
        le_min (sub_le_sub ih.2 le_rfl) (le_max_of_le_right
          (sub_le_sub_left (ky _ _).2 _))⟩
  have step (n) : dist (z n) (z (n+1)) ≤ t n - t (n+1) := by
    have d := sub_nonneg.mpr (ht (Nat.le_succ n))
    refine (ContinuousMap.dist_le d).mpr fun u => ?_
    change dist (z n u) (z n u - _) ≤ _
    rw [Real.dist_eq,sub_sub_cancel,abs_of_nonneg]
    · exact min_le_left ..
    · exact le_min d (le_max_left ..)
  have : CauchySeq z := by
    apply cauchySeq_of_dist_le_of_summable _ step
    refine ⟨t 0 - r, (hasSum_iff_tendsto_nat_of_nonneg
      (fun i => sub_nonneg.mpr (ht (Nat.le_succ i))) _).mpr ?_⟩
    simp_rw [Finset.sum_range_sub']
    exact lim.const_sub _
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete this
  have limw u : Tendsto (fun n => z n u) atTop (𝓝 (w u)) :=
    ((continuous_eval_const u).tendsto _).comp hw
  refine ⟨w, fun u v huv => ?_, fun u => ⟨ge_of_tendsto' (limw u) (fun n => (bd n u).1),
    le_of_tendsto_of_tendsto' (limw u) lim (fun n => (bd n u).2)⟩⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((limw u).sub_const (x u)) ((limw v).sub_const (x v))
    (Eventually.of_forall fun n => read n _ _ huv)

lemma Rcls_tight {r : ℝ} {x : B.RL U}
    (h : q.Rball r (q.Rcls x)) :
    Loc (fun {V} (a : V ⟶ U) => ∃ y : B.RL V, q.RRead (y - B.Rpull a x) ∧
      ∀ u, y u ∈ Set.Icc 0 (max r 0)) := by
  rw [Rball_apply] at h
  apply h.bind
  rintro V a ⟨y,hy,e⟩
  rw [res_Rcls] at e
  refine (loc_sub_RRead e).mono fun b hb => ⟨B.Rpull b y, ?_, fun _ => hy _⟩
  change q.RRead (_ - B.Rlabels.res (b ≫ a) x)
  rwa [B.Rlabels.res_comp]

variable (q) [P.Saturated]

omit [P.Saturated] in
lemma Rball_mono : Monotone q.Rball := by
  intro r s hrs U x
  rw [Rball_apply,Rball_apply]
  exact fun h => h.mono (by
    rintro V a ⟨w,k,e⟩
    exact ⟨w,fun u => ⟨(k u).1,(k u).2.trans (max_le_max hrs le_rfl)⟩,e⟩)

lemma Rball_rightCont (r : ℝ) : (⨅ s, ⨅ _ : r < s, q.Rball s) = q.Rball r := by
  refine le_antisymm ?_ (le_iInf₂ fun _ h => q.Rball_mono h.le)
  obtain ⟨t,ht,htr,lim⟩ := exists_seq_strictAnti_tendsto r
  intro V w hw
  apply Part.of_loc
  apply (q.loc_Rcls w).mono
  rintro W a ⟨x,e⟩
  rw [← e,Rball_apply]
  have H n : q.Rball (t n) (q.Rcls x) := by
    rw [e]
    apply Part.res
    exact Part.mono_mem (iInf₂_le (t n) (htr n)) hw
  apply (Loc.all fun n => Rcls_tight (H n)).mono
  intro Z b hb
  obtain ⟨y,read,bd⟩ := tighten_sequence (ht.antitone.max antitone_const)
    (lim.max tendsto_const_nhds) hb
  exact ⟨y,bd,by rw [res_Rcls]; exact read.sub_Rcls⟩

omit [P.Saturated] in
lemma Rball_shift {a r : ℝ} {x : B.RL U} (hx : ∀ u, x u ∈ Set.Icc a (a+r)) :
    q.Rball r (q.Rcls x) := by
  have h : q.Rball r (q.Rcls (x - ContinuousMap.const _ a)) := Rball_Rcls _
    (fun u => ⟨sub_nonneg.mpr (hx u).1,sub_le_iff_le_add'.mpr (hx u).2⟩)
  simpa using h

omit [P.Saturated] in
lemma Rball_neg (r : ℝ) : -q.Rball r = q.Rball r := by
  rcases le_total r 0 with h | h
  · rw [Rball_nonpos _ h]; simp
  suffices q.Rball r ≤ -q.Rball r by
    exact le_antisymm (by simpa using Part.neg_mono this) this
  intro V w hw
  apply Part.of_loc
  rw [Rball_apply, max_eq_left h] at hw
  apply hw.mono
  rintro W a ⟨x,hx,e⟩
  rw [← e,Part.neg_apply, ← map_neg]
  exact q.Rball_shift (a := -r) fun u => ⟨neg_le_neg (hx u).2,by simpa using (hx u).1⟩

@[instance_reducible]
def RB : Balls q.WR where
  ball := q.Rball
  ball_nonpos := q.Rball_nonpos
  neg_ball := q.Rball_neg
  sep := by rw [Rball_rightCont,Rball_zero]
  add_ball {r s} hr hs := by
    rw [Part.add_le_iff]
    intro V x y hx hy
    rw [Rball_apply,max_eq_left hr] at hx
    rw [Rball_apply,max_eq_left hs] at hy
    apply Part.of_loc
    apply (hx.and hy).mono
    rintro W a ⟨⟨f,hf,e⟩,⟨g,hg,d⟩⟩
    rw [PreAb.res_add,← e,← d,← map_add]
    exact Rball_Rcls _ (fun u =>
      ⟨add_nonneg (hf u).1 (hg u).1,add_le_add (hf u).2 (hg u).2⟩)
  exhaust := by
    apply top_unique
    intro V x _
    apply Part.of_loc
    apply (q.loc_Rcls x).mono
    rintro W a ⟨f,e⟩
    rw [← e]
    obtain ⟨b,hb⟩ := (isCompact_range f.continuous).bddBelow
    obtain ⟨c,hc⟩ := (isCompact_range f.continuous).bddAbove
    apply Part.mono_mem (le_iSup _ (c-b))
    exact q.Rball_shift (a := b) (by
      rw [add_sub_cancel]
      exact fun u => ⟨hb (Set.mem_range_self u),hc (Set.mem_range_self u)⟩)

lemma RB_complete : q.RB.Complete := by
  apply Balls.complete_of_loc
  intro V x r hr sm hx
  have H n := (q.Rball_apply ..).mp (hx n)
  apply (Loc.all H).mono
  intro W a h
  choose f hf eq using h
  simp only [max_eq_left (hr _)] at hf
  simp only [PreAb.res_sub] at eq
  have smf : Summable f := sm.of_norm_bounded fun n =>
    (ContinuousMap.norm_le _ (hr n)).mpr fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf n u).1]
      exact (hf n u).2
  refine ⟨q.WR.res a (x 0) + q.Rcls (∑' n, f n),fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp smf.hasSum.tendsto_sum_nat (ε/2) (by positivity)]
    with n hn
  have e : q.Rcls (∑ i ∈ Finset.range n, f i) = q.WR.res a (x n) - q.WR.res a (x 0) := by
    simp_rw [map_sum,eq]; exact Finset.sum_range_sub (fun i => q.WR.res a (x i)) n
  rw [add_comm, ← add_sub, ← neg_sub (q.WR.res a (x n)), ← e,
    ← sub_eq_add_neg, ← map_sub]
  apply q.Rball_shift (a := -(ε/2))
  intro u
  rw [dist_comm,dist_eq_norm] at hn
  have hb := (ContinuousMap.norm_le _ (half_pos hε).le).mp hn.le u
  rw [Real.norm_eq_abs,abs_le] at hb
  rw [show -(ε/2)+ε=ε/2 by ring]; exact hb

@[instance_reducible] def WRBan : Ban ℝ P where
  obj := q.WR
  gauge :=
    { toBalls := q.RB
      complete := q.RB_complete
      rightCont := q.Rball_rightCont
      scalar := ⟨q.rsmul, by apply WR_ext; simp, q.rsmul_one, q.rsmul_add, q.rsmul_mul⟩
      scalar_ball := by
        intro a r
        change q.Rball r ≤ (q.Rball (‖a‖ * r)).preimage (q.rsmul a)
        rcases le_total r 0 with h | h
        · rw [Rball_nonpos _ h]; exact bot_le
        intro V x hx
        rw [Rball_apply,max_eq_left h] at hx
        apply Part.of_loc
        apply hx.mono
        rintro W b ⟨y,hy,e⟩
        rw [← e,Part.preimage_apply,rsmul_Rcls,Real.norm_eq_abs]
        rcases le_total 0 a with k | k
        · rw [abs_of_nonneg k]
          exact Rball_Rcls _ (fun u => ⟨mul_nonneg k (hy u).1,
            mul_le_mul_of_nonneg_left (hy u).2 k⟩)
        rw [abs_of_nonpos k]
        refine q.Rball_shift (a := a*r) (fun u =>
          ⟨mul_le_mul_of_nonpos_left (hy u).2 k,?_⟩)
        rw [neg_mul,add_neg_cancel]
        exact mul_nonpos_of_nonpos_of_nonneg k (hy u).1 }

variable {q}

def quotientR (h : q ≤ S) : q.WRBan ⟶ S.WRBan :=
  Ban.homOf (q.Rkernel.desc S.Rkernel.π
    (fun _ _ hx => (RRead.of_le hx h).Rcls_eq_zero))

lemma quotientR_cls (h : q ≤ S) (x : B.RL U) :
    (quotientR h).hom (q.Rcls x) = S.Rcls x := q.Rkernel.desc_π (hf := (fun _ _ hx => (RRead.of_le hx h).Rcls_eq_zero)) ..

lemma quotientR_kernel (h : q ≤ S) :
    S.RGroup q = kernelSubobject (quotientR h).hom := by
  suffices (S.RGroup q).part = (kernelSubobject (quotientR h).hom).part from
    le_antisymm (Subobject.part_le_iff.mp this.le) (Subobject.part_le_iff.mp this.ge)
  rw [Subobject.part_kernel,part_RGroup]
  apply le_antisymm
  · intro V w hw
    apply Part.of_loc
    refine ((RPart_apply ..).mp hw).mono ?_
    rintro W a ⟨x,hx,e⟩
    erw [← e,Part.preimage_apply,quotientR_cls,hx.Rcls_eq_zero,Part.bot_apply]
  intro V w hw
  apply Part.of_loc
  refine (q.loc_Rcls w).mono ?_
  rintro W a ⟨x,e⟩
  have hx := (Part.preimage ⊥ (quotientR h).hom).res a hw
  erw [← e,Part.preimage_apply,quotientR_cls,Part.bot_apply] at hx
  rw [← e,← part_RGroup,RGroup_iff h]
  exact S.of_Rcls_eq_zero hx

@[instance_reducible] def RSpace (h : q ≤ S) : q.WRBan.Space where
  sub := S.RGroup q
  stable := Ban.Stable.iff.mpr (fun _ a _ h => q.rsmul_stable a S h)
  closed := (quotientR_kernel h).symm ▸
    (Ban.continuous (quotientR h).hom).isClosed_kernel

@[instance_reducible]
def fieldBan (h : q ≤ S) : Ban ℝ P := (RSpace h).obj

lemma fieldBan_ball (h : q ≤ S) (r : ℝ) :
    (fieldBan h).ball r = (q.Rball r).preimage (S.RGroup q).arrow := rfl

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
