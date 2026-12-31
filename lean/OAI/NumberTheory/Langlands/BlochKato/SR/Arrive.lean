module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Timing
import OAI.NumberTheory.Langlands.BlochKato.SR.Dock
import OAI.NumberTheory.Langlands.BlochKato.SR.Cold

/-!
# Running the docking trip

Compose moves from the leaves of the docking tree (following initial heat)
upwards. The normalized tree fixes the neighborhood of agreement and all
midpoint distance bounds. Costs can then be chosen fixed per tile before
choosing parameters, pitch slide or initial heat.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology
open Filter Ink

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Dock

open Analysis.Langlands

def frame (s r : ℝ) : Cov.Frame (FullIx ι) :=
  (window s r).prod (window s r)

lemma frame_aux (P : FullCov ι) (s r t) :
    Cov.cold (frame (ι := ι) s r • P) (auxCol ι) t =
      frame (ι := ι) s r • Cov.cold P (auxCol ι) t := by
  refine Cold.transport P _ _ (Cov.scaling (-s/2))⁻¹ ?_ t
  simp [frame,window,auxCol,Matrix.fromBlocks_mul_fromRows,Matrix.fromRows_mul,
    -Matrix.coe_units_inv, -Cov.coe_scaling]

lemma frame_graph (P : FullCov ι) (s r t) (m) :
    Cov.cold (frame (ι := ι) s r • P) (graphCol ι m) t =
      frame (ι := ι) s r • Cov.cold P (graphCol ι m) t := by
  refine Cold.transport P _ _ (window s r)⁻¹ ?_ t
  cases m <;> simp [frame,graphCol,Matrix.fromBlocks_mul_fromRows,Matrix.fromRows_mul,
    -Matrix.coe_units_inv]

lemma second_rank : (secondCol ι).rank = Fintype.card ι :=
  Cold.rank_extend_top (Cold.rank_extend_bot Matrix.rank_one _) _

lemma second_prod (s r t : ℝ) (D : MainCov ι) :
    Cov.cold ((rect s r : MainCov ι).prod D) (secondCol ι) t =
      (rect s (r-2*t) : MainCov ι).prod D := by
  rw [secondCol, Cold.left _ _ (Cold.rank_extend_bot Matrix.rank_one _),
    rect_split, Cold.right _ _ Matrix.rank_one, Cold.id, ← Cov.scale_add, rect_split,
    show t + -r/2 = -(r-2*t)/2 by ring]

lemma hot_prod (R : Spectrum ι) (P D : MainCov ι) (z : R.Time) (t : ℝ) :
    Cov.hot (P.prod D) (R.row z) t = (Cov.hot P (R.mainRow z) t).prod D := by
  have h : (R.mainRow z)ᴴ.rank = Fintype.card ι := by
    rw [Spectrum.mainRow, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.conjTranspose_one]
    exact Cold.rank_extend_bot Matrix.rank_one _
  apply inv_injective
  rw [Cov.inv_hot, Cov.inv_prod, Cov.inv_prod, Cov.inv_hot]
  rw [show R.row z = Matrix.fromCols (R.mainRow z) 0 from rfl,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.conjTranspose_zero, Cold.left _ _ h]

variable {E : Type} {R : Spectrum ι}
  {Q : E × Hue ι → MainCov ι}
  {K B : ℝ} {f : Age R.G}

structure Run (Q : E × Hue ι → MainCov ι) (R : Spectrum ι) (K B : ℝ) (f : Age R.G) where
  F : Flight R K B
  p : E
  u : ℝ
  tile : F.s.f = f.slide u
  s : ℝ
  r : ℝ
  leaf (D) : F.Leg
    (fun z => frame (ι := ι) s r • (Q (R.sample p u z)).prod D)
    (2 * (1 + B * dist 1 D) + 2*(K*B^2+1))

variable (Y : Run Q R K B f)

def inside (W : Set (E × Hue ι)) : Prop :=
  ∀ z, Y.F.s.f z ≠ 0 → R.sample Y.p Y.u z ∈ W

def holds (g : E × Hue ι → FullCov ι) (C : ℝ) : Prop :=
  Y.F.Leg (fun z => frame (ι := ι) Y.s Y.r • g (R.sample Y.p Y.u z)) C

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E × Hue ι} {g : E × Hue ι → FullCov ι}
  [Nonempty ι]

lemma cost (h : Dock x Q g) (hq : InkAt x Q) (ht : Timing R) :
    ∃ W ∈ 𝓝 x, ∀ K B, 0 ≤ K → 0 ≤ B → ∀ f, R.Tile f →
      ∃ C, 0 ≤ C ∧ ∀ Y : Run Q R K B f, inside Y W → holds Y g C := by
  induction h with
  | leaf D =>
    refine ⟨_,univ_mem,fun K B hk hb _ _ => ⟨_, ?_, fun Y _ => Y.leaf D⟩⟩
    have := Cov.Point.dist_nonneg 1 D
    positivity
  | congr h e ih =>
    obtain ⟨W,w,i⟩ := ih
    refine ⟨_, inter_mem w e, fun K B hk hb f hf => ?_⟩
    obtain ⟨C,hC,u⟩ := i K B hk hb f hf
    exact ⟨C,hC,fun Y hy => Flight.Leg.congr (u Y (fun z hz => (hy z hz).1))
      fun z hz => congrArg _ (hy z hz).2⟩
  | @graph g h m t hp ih =>
    obtain ⟨W,w,i⟩ := ih
    refine ⟨W,w,fun K B hk hb f hf => ?_⟩
    obtain ⟨C,hC,u⟩ := i K B hk hb f hf
    refine ⟨2*C+2*(2*t), by positivity, fun Y hy => ?_⟩
    have k : ((graphCol ι m).rank : ℝ) = 2 * Fintype.card ι := by
      rw [graph_rank, Fintype.card_sum, Nat.cast_add, two_mul]
    have d : Y.F.T.ℓ * t ≤ t * Y.F.T.r ^ 2 := by
      rw [mul_comm _ t]
      exact mul_le_mul_of_nonneg_left
        (Y.F.T.le.trans (le_self_pow₀ Y.F.big (by norm_num))) hp
    exact Flight.Leg.congr (Flight.Leg.cool_const (u Y hy) (Y.F.lit.graph m) k le_rfl hp hp d)
      fun _ _ => frame_graph ..
  | @aux g h t hts hp ih =>
    obtain ⟨W,w,i⟩ := ih
    obtain ⟨V,v,j⟩ := ht hts hp
    refine ⟨_, inter_mem w v, fun K B hk hb f hf => ?_⟩
    obtain ⟨C,hC,u⟩ := i K B hk hb f hf
    obtain ⟨U,hU,s⟩ := j f hf
    refine ⟨2*C + 2*Flight.Leg.ice B U, by unfold Flight.Leg.ice; positivity, fun Y hy => ?_⟩
    obtain ⟨r,a,c,pos,b,e,defn,n⟩ := s Y.p Y.u
    rw [← Y.tile] at defn
    refine Flight.Leg.congr (Flight.Leg.cool_unit (u Y (fun z hz => (hy z hz).1)) Y.F.lit.aux
      aux_rank hU c pos (fun z _ => b z) defn n) (fun z hz => ?_)
    dsimp only
    rw [e z (hy z hz).2, frame_aux]
  | @mid a b h k i j =>
    obtain ⟨V,v,i⟩ := i
    obtain ⟨W,w,j⟩ := j
    have ca : ContinuousAt a x := Cov.Point.isEmbedding_val.continuousAt_iff.mpr
      (smooth hq h).continuousAt
    have cb : ContinuousAt b x := Cov.Point.isEmbedding_val.continuousAt_iff.mpr
      (smooth hq k).continuousAt
    have d : Continuous (fun y : FullCov ι × FullCov ι => dist y.1 y.2) :=
      Cov.continuous_dist_comp continuous_fst continuous_snd
    have c : ContinuousAt (fun y => dist (a y) (b y)) x := by
      have u := (d.tendsto (a x,b x)).comp (ca.prodMk_nhds cb)
      exact u
    obtain ⟨r,hr⟩ := exists_gt (dist (a x) (b x))
    have nr := (Cov.Point.dist_nonneg ..).trans hr.le
    refine ⟨_, inter_mem (inter_mem v w) (c.eventually (gt_mem_nhds hr)),
      fun K B hk hb f hf => ?_⟩
    obtain ⟨A,hA,i⟩ := i K B hk hb f hf
    obtain ⟨D,hD,j⟩ := j K B hk hb f hf
    refine ⟨(A+D)/2 + 2*r, by positivity, fun Y hy => ?_⟩
    refine Flight.Leg.congr (Flight.Leg.mid (i Y (fun z hz => (hy z hz).1.1))
      (j Y (fun z hz => (hy z hz).1.2)) nr ?_) (fun _ _ => Cov.mid_smul ..)
    intro z hz
    rw [Cov.dist_smul]
    exact le_trans (le_of_lt (hy z hz).2) (le_mul_of_one_le_right nr Y.F.big)

end Dock

open Dock

public theorem arrive [Nonempty ι] {R : Spectrum ι} (τ : Timing R) : Atlas R := by
  intro E _ _ Q x hq strict
  obtain ⟨W,hW,price⟩ := cost (dock hq strict) hq τ
  refine ⟨W,hW,fun K B hk hb f hf => ?_⟩
  obtain ⟨C,hC,k⟩ := price K B hk hb f hf
  refine ⟨2*C + 2*(2*1), by positivity, ?_⟩
  intro p inW u P s r t ht heated h ℓ n hv ht' space
  refine ⟨rect s r, ?_⟩
  rintro F tile rfl rfl base
  let mk : Run Q R K B f := {
    F := F
    p := p
    u := u
    tile := tile
    s := s
    r := r
    leaf := by
      intro D
      have b := base (window (ι := ι) s r • D)
      rw [rect, Cov.dist_smul] at b
      refine Flight.Leg.congr (Flight.Leg.heat b ht ht') (fun z hz => ?_)
      have a := heated _ (slide_ne (show f.slide u z ≠ 0 from tile ▸ hz))
      rw [Spectrum.heated, mul_inv_cancel_left] at a
      rw [frame, Cov.prod_smul_prod, hot_prod, Spectrum.sample, ← a, smul_inv_smul] }
  have vi : inside mk W := fun z hz =>
    inW _ (slide_ne (show f.slide u z ≠ 0 from tile ▸ (show F.s.f z ≠ 0 from hz)))
  have before : F.Leg (fun _ => (rect s r : MainCov ι).prod (rect s r)) C :=
    Flight.Leg.congr (k mk vi) (fun _ _ => Cov.prod_smul_prod ..)
  refine Flight.Leg.congr (before.cool_const F.lit.cool
    (by rw [second_rank,one_mul]) (by norm_num) hv zero_le_one
    (by rwa [one_mul])) (fun _ _ => second_prod ..)

end OAI.NumberTheory.Langlands.BlochKato.SR
