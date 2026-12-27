module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankAdd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
open _root_.CategoryTheory CategoryTheory Probe Probe.RAb P3.Vol Filter Real
open scoped ENNReal

section Ban

variable {P : Probe} {X Y : Lat P} {Z : Ban ℝ P}
variable [P.Saturated]

lemma accounting (f : X ⟶ Y) (D : Y.arch ⟶ Z) [Mono f.arch.hom] (hf : f.Integral)
    (n : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ocost D (-n) + X.dcost (exp n) ≤
      ocost f.arch k + Y.arch.rank * ENNReal.ofReal (n+k+2) +
        ((ocost D (-1) + ocost (f.arch ≫ D) (-1-n)) + Y.dcost 1) := by
  let S := (X.L ⊓ X.arch.ball (exp n)).image f.arch.hom
  let A := Y.arch.ball 1
  let B := Y.arch.ball (exp n)
  have lo : X.dcost (exp n) ≤ h S A + Y.dcost 1 := by
    have le : S ≤ Y.L :=
      Part.image_le_iff_le_preimage.mpr (inf_le_left.trans hf.maps)
    exact (h_image_zero _ _).symm.trans_le
      ((h_triangle_inf S A _).trans (add_le_add le_rfl (h_mono_left (inf_le_inf le le_rfl) _)))
  have feed : ocost D (-n) ≤ h B (A-S) + (ocost D (-1) + ocost (f.arch ≫ D) (-1-n)) := by
    rw [Ban.ocost_scaled_preimage _ _ (exp_pos n)]
    refine (h_triangle B (A-S) _).trans (add_le_add le_rfl ?_)
    rw [← h_image, Part.image_sub, Ban.ocost_scaled (f.arch ≫ D) _ (exp_pos n),
      Ban.ocost_eq, ← exp_add, neg_add_cancel, ← exp_add, sub_add_cancel]
    have le : Z.ball (exp (-1)) - Z.ball (exp (-1)) ≤ Z.ball (exp 0) := by
      rw [sub_eq_add_neg, Z.gauge.neg_ball]
      refine (Z.gauge.add_ball (exp_pos _).le (exp_pos _).le).trans (Z.gauge.ball_mono ?_)
      rw [show (0:ℝ) = -1+1 by norm_num, exp_add]
      linear_combination exp (-1) * (add_one_le_exp 1)
    refine (h_anti_right _ le).trans ((h_sub_sub_le ..).trans
      (add_le_add le_rfl (h_mono_left ?_ _)))
    rw [Ban.comp_hom, Part.image_comp]
    exact Part.image_mono _ (Part.image_mono _ inf_le_right)
  have upper : h (B+S) A ≤ ocost f.arch k + Y.arch.rank * ENNReal.ofReal (n+k+2) := by
    refine (h_triangle _ (Y.arch.ball (exp (n+k+1))) A).trans (add_le_add ?_ ?_)
    · have le : B + Y.arch.ball (exp (n+k)) ≤ Y.arch.ball (exp (n+k+1)) := by
        refine (Y.arch.gauge.add_ball (exp_pos _).le (exp_pos _).le).trans
          (Y.arch.gauge.ball_mono ?_)
        rw [exp_add _ 1]
        nlinarith only [exp_pos (n+k), exp_le_exp.mpr (show n ≤ n+k by linarith),add_one_le_exp 1]
      refine (h_anti_right _ le).trans ((h_add_add_le ..).trans ?_)
      rw [h_self, zero_add, Ban.ocost_scaled _ _ (exp_pos n), ← exp_add, add_comm k]
      exact h_mono_left (Part.image_mono _ inf_le_right) _
    · have g := Y.arch.ocost_id_shrink (n+k+1)
      rw [Ban.ocost_scaled _ _ (exp_pos (n+k+1)), ← exp_add, neg_add_cancel, exp_zero,
        Ban.id_hom, Part.image_id, show 1+(n+k+1)=n+k+2 by ring] at g
      exact g
  refine (add_le_add feed lo).trans ?_
  rw [add_add_add_comm]
  exact add_le_add ((h_shear ..).trans upper) le_rfl

lemma slope_aux {D : Y.arch ⟶ Z} {e : ℝ} (he : 0 < e)
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (g : ∀ᶠ n : ℕ in atTop, ∃ f : X ⟶ Y,
      Mono f.arch.hom ∧ f.Integral ∧
      ocost f.arch (e*n) ≤ a ∧ ocost (f.arch ≫ D) (-1-n) ≤ b) :
    (Ban.rk D).toReal + X.dim ≤ Y.dim * (1+e) := by
  let B := ocost D (-1) + b + Y.dcost 1
  let L := latticeOrigin (Subobject.mk X.incl) - X.arch.ballOrigin
  let c := a.toReal + B.toReal - L + Y.dim * 2
  have hB : B ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨Ban.ocost_ne_top Y.finite _ _,hb⟩, Y.dcost_ne_top _⟩
  have tr := ((ENNReal.tendsto_toReal (Ban.rk_ne_top Y.finite D)).comp
    (Ban.ocost_limit D)).comp tendsto_natCast_atTop_atTop
  have tc := (tendsto_const_nhds (x := Y.dim * (1+e))).add
    ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at tc
  refine le_of_tendsto_of_tendsto (tr.add_const X.dim) tc ?_
  filter_upwards [eventually_gt_atTop 0,g] with n hn hg
  obtain ⟨f,_,hf,low,near⟩ := hg
  have hp : X.dim * n + L ≤ (X.dcost (exp n)).toReal := by
    have cnt := X.lattice.lower_count X.arch (exp_pos (n:ℝ))
    rw [log_exp, Subobject.part_mk, le_sub_iff_add_le'] at cnt
    exact cnt
  let u := (n:ℝ)+e*n+2
  have hm := ENNReal.mul_ne_top Y.finite.rank_ne_top (ENNReal.ofReal_ne_top (r := u))
  have hor : ocost D (-n) + X.dcost (exp n) ≤ a + Y.arch.rank * ENNReal.ofReal u + B :=
    (accounting f D hf _ (show 0 ≤ e*n by positivity)).trans (add_le_add
      (add_le_add low le_rfl) (add_le_add (add_le_add le_rfl near) le_rfl))
  have hm' := ENNReal.add_ne_top.mpr ⟨ha,hm⟩
  have hi := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm',hB⟩) hor
  rw [ENNReal.toReal_add (Ban.ocost_ne_top Y.finite _ _) (X.dcost_ne_top _),
    ENNReal.toReal_add hm' hB, ENNReal.toReal_add ha hm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by unfold u; positivity), Ban.toReal_rank] at hi
  simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal (Nat.cast_nonneg n)]
  field_simp
  unfold u at hi
  unfold c
  linarith only [hp,hi]

open Topology

/-- Given many low-cost integral monomorphisms on which D is small,
the closed image has rank at most the dimension gap. -/
lemma slope {D : Y.arch ⟶ Z}
    (g : ∀ e : ℝ, 0 < e → ∃ a b : ℝ≥0∞, a ≠ ⊤ ∧ b ≠ ⊤ ∧
      ∀ᶠ n : ℕ in atTop, ∃ f : X ⟶ Y,
        Mono f.arch.hom ∧ f.Integral ∧
        ocost f.arch (e*n) ≤ a ∧ ocost (f.arch ≫ D) (-1-n) ≤ b) :
    (Ban.rk D).toReal + X.dim ≤ Y.dim := by
  have h : Tendsto (fun x => Y.dim * (1+x)) (𝓝[>] 0) (𝓝 Y.dim) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      ((tendsto_id.const_add 1).const_mul Y.dim) (a := 0))
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  obtain ⟨_,_,ha,hb,t⟩ := g e he
  exact slope_aux he ha hb t

end Ban

open P2 P3 SharedCat Log P5.Lie Y Bead
variable {R : Realization} {M T A J : Raw R.A}

section Rank

lemma latDim (M : Raw R.A) : R.rankA.raw (𝟙 M) = (R.evalLat.obj M).dim :=
  R.rankA_proj M

lemma fullRank (x : M ⟶ A) (hx : IsSplitMono ((red R 2).map x)) :
    Mono (R.evalLat.map x).arch.hom := by
  have hx' : Mono ((R.eval.obj (CoeffMod.cyc 2)).map x) := by
    rw [R.eval_cyc, Functor.comp_map]
    exact inferInstanceAs (Mono ((Raw.evaluate _).map ((red R 2).map x)))
  have he := R.erk_eval_cyc_le 2 x
  have hl : 0 < log (2 : ℕ) := log_pos (by norm_num)
  rw [erk_of_mono, R.elen_eval_cyc,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (R.rankA.raw_nonneg x) hl.le),
    mul_le_mul_iff_left₀ hl, latDim, R.rankA_raw, Lat.rank_eq] at he
  have hf := (R.evalLat.obj M).finite
  rw [Ban.mono_hom_iff, ← Ban.rk_eq_iff_mono hf]
  refine le_antisymm (Ban.rk_le_source _) ?_
  rw [← hf.ofReal_dim, ← ENNReal.ofReal_toReal (Ban.rk_ne_top hf _),
    Ban.rk_toReal_eq_dim_image hf]
  exact ENNReal.ofReal_le_ofReal he

end Rank

abbrev realize (R : Realization) :=
  Ban.evalRaw (RingHom.id (End R.W.arch))

-- Definitional identification (arch of integral realization = Ban evaluation).
def execute (d : A.real ⟶ J.real) :
    (R.evalLat.obj A).arch ⟶ (R.evalLat.obj J).arch :=
  (realize R).map d

lemma archCheap (x : M ⟶ A) (s : ℝ) :
    ocost (R.evalLat.map x).arch s ≤ (R.lie dyad).cost (am x) s :=
  Ban.ocost_eval_le_vecMat (RingHom.id _) x.real s

lemma archTiny (x : M ⟶ A) (d : A.real ⟶ J.real) (s : ℝ) :
    ocost ((R.evalLat.map x).arch ≫ execute d) s ≤
      (R.lie dyad).cost (x.real ≫ d).matrix s := by
  change ocost ((realize R).map x.real ≫ (realize R).map d) s ≤ _
  rw [← Functor.map_comp]
  exact Ban.ocost_eval_le_vecMat (RingHom.id _) (x.real ≫ d) s

lemma budgeted {s : ℕ → ℝ≥0∞} (h : Negligible id s) :
    ∀ᶠ n in comap id atTop, s n ≤ 1 := by
  simpa using h.pow_mul_le_one 0

lemma rawSlope (x : ℕ → (M ⟶ A)) (d : A.real ⟶ J.real)
    (split : ∀ᶠ n in atTop, IsSplitMono ((red R 2).map (x n)))
    (low : (R.lie dyad).Cheap id (fun n => am (x n)))
    (tiny : (R.lie dyad).Tiny id (fun n => ((x n).real ≫ d).matrix)) :
    (Ban.rk (execute d)).toReal + R.rankA.raw (𝟙 M) ≤ R.rankA.raw (𝟙 A) := by
  obtain ⟨k,low⟩ := low
  obtain ⟨c,hc,tiny⟩ := tiny
  rw [latDim,latDim]
  refine slope fun e he => ⟨1,1,by simp, by simp,?_⟩
  rw [show atTop = comap (id : ℕ → ℕ) atTop from comap_id.symm] at split ⊢
  filter_upwards [split,budgeted low,budgeted tiny,Ops.event_polylog_linear id k he,
    event_linear_sq id 2 hc,event_nat id 1] with n hn hl ht hk hs hm
  simp only [id_eq] at hs hm
  exact ⟨_, fullRank (x n) hn, R.integral_evalLat _,
    (archCheap ..).trans ((Ops.Laws.cost_mono _ hk).trans hl),
    (archTiny ..).trans
      ((Ops.Laws.cost_mono _ (by simp only [id_eq]; linarith only [hs,hm])).trans ht)⟩

lemma execute_comp (x : M.real ⟶ A.real) (d : A.real ⟶ J.real) :
    execute (x ≫ d) = execute x ≫ execute d :=
  (realize R).map_comp x d

lemma execute_faithful (d : A.real ⟶ J.real) (h : execute d = 0) : d = 0 := by
  have : (realize R).Faithful := Ban.faithful_evalRaw _ Function.injective_id
  exact (realize R).map_injective (Eq.trans h ((realize R).map_zero A.real J.real).symm)

section Combine

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def combine (x : ι → (T ⟶ A)) : Raw.sum (fun _ : ι => T) ⟶ A :=
  ∑ i, Raw.sumProj _ i ≫ x i

lemma combine_split {x : ι → (T ⟶ A)} (hx : TwoSplit x) :
    IsSplitMono ((red R 2).map (combine x)) := by
  obtain ⟨p,hp⟩ := hx
  let F := red R 2
  let X := fun _ : ι => T
  refine .mk' ⟨∑ i, p i ≫ F.map (Raw.sumIncl X i),?_⟩
  simp only [combine,Functor.map_sum,Functor.map_comp,Preadditive.sum_comp,
    Preadditive.comp_sum, Category.assoc]
  simp only [← Category.assoc ((red R 2).map (x _)), hp]
  convert congrArg F.map (Raw.sum_total X)
  · rw [Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i, ite_eq_left rfl, Category.id_comp, Functor.map_comp]
    · intro j _ h; rw [ite_eq_right h, Limits.zero_comp, Limits.comp_zero]
    · simp
  · exact (F.map_id _).symm

lemma combine_am (x : ι → (T ⟶ A)) :
    am (combine x) = ∑ i, am (x i) * am (Raw.sumProj (fun _ : ι => T) i) :=
  let m : (Raw.sum (fun _ : ι => T) ⟶ A) →+ _ := ⟨⟨am, am_zero⟩, am_add⟩
  (map_sum m _ _).trans (Finset.sum_congr rfl fun i _ =>
    am_comp (Raw.sumProj (fun _ : ι => T) i) (x i))

lemma combined (x : ℕ → ι → (T ⟶ A)) (d : A.real ⟶ J.real)
    (split : ∀ᶠ n in atTop, TwoSplit (x n))
    (h : ∀ i,
      (R.lie dyad).Cheap id (fun n => am (x n i)) ∧
      (R.lie dyad).Tiny id (fun n => ((x n i).real ≫ d).matrix)) :
    (Ban.rk (execute d)).toReal + Fintype.card ι * R.rankA.raw (𝟙 T) ≤
      R.rankA.raw (𝟙 A) := by
  let X := fun _ : ι => T
  have e : R.rankA.raw (𝟙 (Raw.sum X)) = Fintype.card ι * R.rankA.raw (𝟙 T) := by
    calc
      _ = ∑ _ : ι, R.rankA.raw (𝟙 T) := R.rankA_direct_sum (Raw.sumIncl X)
        (Raw.sumProj X) Raw.sumIncl_proj
        (fun {_ _} => Raw.sumIncl_proj_ne) (Raw.sum_total X)
      _ = _ := by simp
  have cp (i) := ((fit_am dyad (Raw.sumProj X i)).tame pc).cheap id (.refl _)
  rw [← e]
  refine rawSlope (fun n => combine (x n)) d (split.mono fun _ => combine_split) ?_ ?_
  · simp only [combine_am]
    exact Ops.Cheap.sum fun i _ => (h i).1.mul (cp i)
  · refine (Ops.Tiny.sum (s := Finset.univ) (fun i _ => (h i).2.mul_cheap (cp i))).eqn fun n => ?_
    change (∑ i, (d.matrix * am (x n i)) * _) = d.matrix * am (combine (x n))
    simp only [combine_am, Matrix.mul_sum, Matrix.mul_assoc]
    rfl

end Combine

public lemma shear {R : Realization} (ι : Type) [Fintype ι] [DecidableEq ι] {F J : Raw R.A}
    (r : F.real ⟶ J.real)
    (h : ∀ η : ℝ, 0 < η →
      ∃ (T A : Raw R.A) (z : A.real ⟶ F.real) (x : ℕ → ι → (T ⟶ A)),
        R.rankA.raw (𝟙 A) ≤ Fintype.card ι * R.rankA.raw (𝟙 T) + η ∧
        IsSplitEpi z ∧
        (∀ᶠ n in atTop, TwoSplit (x n)) ∧
        (∀ i, (R.lie dyad).Cheap id (fun n => am (x n i)) ∧
          (R.lie dyad).Tiny id (fun n => ((x n i).real ≫ z ≫ r).matrix))) :
    r = 0 := by
  apply execute_faithful
  rw [← Ban.rk_eq_zero]
  have hf := Ban.rk_ne_top (R.evalLat.obj F).finite (execute r)
  rw [← ENNReal.ofReal_toReal hf, ENNReal.ofReal_eq_zero]
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨T,A,z,x,gap,hz,split,cost⟩ := h η hη
  have rank : Ban.rk (execute r) ≤ Ban.rk (execute (z ≫ r)) := by
    simpa [← execute_comp, ← Category.assoc] using
      Ban.rk_comp_le_right (execute (section_ z)) (execute (z ≫ r))
  refine (ENNReal.toReal_mono (Ban.rk_ne_top (R.evalLat.obj A).finite _) rank).trans ?_
  linarith only [gap,combined x _ split cost]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
