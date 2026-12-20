module
public import OAI.NumberTheory.BSD.RADCOM.Region.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Block
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
public import OAI.NumberTheory.BSD.RADCOM.ST.QField
public import Mathlib.Analysis.Calculus.Deriv.Basic

public section

namespace OAI.NumberTheory.BSD.RADCOM.HMat
open Filter Topology
open scoped Quaternion

/-- Capacity calculus. -/
class RegionTheory : Prop where
  -- Frames exist, also over coefficient fields; with columns supported.

  exists_frame {ι : Type} {I : HMat ι} (hi : 0 ≤ I) {κ : Type} [Finite κ]
      (card : Nat.card κ = I.mat.rank) :
      ∃ X : QMat ι κ, I.IsFrame X ∧ X.ColLE I.mat

  exists_frame_in {ι : Type} {I : HMat ι} (hi : 0 ≤ I) {K : QField} (hiK : I.EntriesIn K)
      {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank) :
      ∃ X : QMat ι κ, I.IsFrame X ∧ X.ColLE I.mat ∧ X.EntriesIn K

  exists_tframe {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat ι κ, I.IsTFrame C Y ∧ Y.ColLE I.mat

  exists_tframe_in {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K)
      {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat ι κ, I.IsTFrame C Y ∧ Y.ColLE I.mat ∧ Y.EntriesIn K

  isTFrame_zero {ι : Type} {I : HMat ι} {κ : Type} {Y : QMat ι κ} :
      I.IsTFrame 0 Y ↔ I.IsFrame Y

  hcat_frame {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      {κ η : Type} [Finite κ] [Finite η]
      {X : QMat ι κ} {Y : QMat ι η}
      (hx : C.IsFrame X) (hy : I.IsTFrame C Y) :
      I.IsFrame (X.hcat Y)

  -- Separating test map between disjoint regions: transfer a frame
  -- to annihilate the other region, without changing coordinates here.

  exists_separator_in {ι : Type} {I J : HMat ι} (hi : 0 ≤ I) (hj : 0 ≤ J)
      (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      {K : QField} (hiK : I.EntriesIn K) (hjK : J.EntriesIn K) :
      ∃ M : QMat ι ι, I.mat * M = I.mat ∧ J.mat * M = 0 ∧
        M.ColLE (I + J).mat ∧ M.EntriesIn K

  exists_separated_tframe {ι : Type} {I J C : HMat ι} (h : I.IsCost C)
      (hj : 0 ≤ J) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat ι κ, I.IsTFrame C Y ∧ J.mat * Y = 0 ∧ Y.ColLE (I + J).mat

  exists_separated_tframe_in {ι : Type} {I J C : HMat ι} (h : I.IsCost C)
      (hj : 0 ≤ J) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K) (hjK : J.EntriesIn K)
      {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat ι κ, I.IsTFrame C Y ∧ J.mat * Y = 0 ∧ Y.ColLE (I + J).mat ∧
        Y.EntriesIn K

  sum_tframe {ι : Type} {I J C D : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      {κ η : Type} [Finite κ] [Finite η]
      {X : QMat ι κ} {Y : QMat ι η}
      (hx : I.IsTFrame C X) (hy : J.IsTFrame D Y)
      (hx' : J.mat * X = 0) (hy' : I.mat * Y = 0) :
      (I + J).IsTFrame (C + D) (X.hcat Y)

  -- Testing tangent inequalities and strictness.

  tframe_span {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      {κ η : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y)
      {X : QMat ι η} (hx : C.mat * X = 0) :
      ∃ U : QMat κ η, I.mat * X = I.mat * Y * U

  tle_iff {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
      {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
      C.TLe W Z ↔ W.pull Y ≤ Z.pull Y

  teq_iff {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
      {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
      C.TEq W Z ↔ W.pull Y = Z.pull Y

  strict_iff_quad {ι : Type} {I W : HMat ι} (hi : 0 ≤ I)
      (hw : W.mat.RowLE I.mat) :
      I.Strict W ↔ ∀ x, 0 < I.quad x → 0 < W.quad x

  strict_iff_posDef {ι : Type} {I W : HMat ι} (hi : 0 ≤ I)
      (hw : W.mat.RowLE I.mat)
      {κ : Type} [Finite κ] {X : QMat ι κ} (hx : I.IsFrame X) :
      I.Strict W ↔ (W.pull X).PosDef

  tstrict_iff_quad {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) :
      I.TStrict C W ↔
        ∀ x : QCol ι, C.mat * x = 0 → 0 < I.quad x → 0 < W.quad x

  tstrict_iff_posDef {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
      I.TStrict C W ↔ (W.pull Y).PosDef

  tstrict_mono {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (hz : Z.mat.RowLE I.mat) (hp : I.TStrict C W) (hle : C.TLe W Z) :
      I.TStrict C Z

  tstrict_mono_cost {ι : Type} {I C D W : HMat ι} (h : I.IsCost C)
      (k : I.IsCost D) (hle : C.mat.RowLE D.mat) (hp : I.TStrict C W) :
      I.TStrict D W

  eventually_le_padding {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
      (hle : C.TLe W Z) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ t : ℝ in atTop, W ≤ Z + ε • I + t • C

  -- Relative determinant.

  relDelta_nonneg {ι : Type} (I : HMat ι) (W : HMat ι) : 0 ≤ I.relDelta W

  relDelta_self {ι : Type} {I : HMat ι} (hi : 0 ≤ I) : I.relDelta I = 1

  relDelta_pos {ι : Type} {I W : HMat ι} (hi : 0 ≤ I) (hw : W.mat.RowLE I.mat) :
      0 < I.relDelta W ↔ I.Strict W

  relDelta_frame {ι : Type} {I W : HMat ι} (hi : 0 ≤ I) (hw : W.mat.RowLE I.mat)
      {κ : Type} [Finite κ] {X : QMat ι κ} (hx : I.IsFrame X) :
      I.relDelta W = (W.pull X).detP / (I.pull X).detP

  relDelta_frame_supported {ι : Type} {I : HMat ι} (hi : 0 ≤ I) (W : HMat ι)
      {κ : Type} [Finite κ] {X : QMat ι κ} (hx : I.IsFrame X) (hs : X.ColLE I.mat) :
      I.relDelta W = (W.pull X).detP / (I.pull X).detP

  -- Capacity and its evaluation.

  tendsto_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) :
      Tendsto (fun t : ℝ => I.relDelta (W + t • C) / t ^ C.mat.rank)
        atTop (𝓝 (I.capacity C W))

  capacity_zero_cost {ι : Type} (I : HMat ι) (W : HMat ι) :
      I.capacity 0 W = I.relDelta W

  capacity_frame {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {κ η : Type} [Finite κ] [Finite η] {X : QMat ι κ} {Y : QMat ι η}
      (hx : C.IsFrame X) (hy : I.IsTFrame C Y) :
      I.capacity C W =
        (C.pull X).detP * (W.pull Y).detP / (I.pull (X.hcat Y)).detP

  capacity_frame_supported {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι)
      {κ η : Type} [Finite κ] [Finite η] {X : QMat ι κ} {Y : QMat ι η}
      (hx : C.IsFrame X) (hy : I.IsTFrame C Y) (hs : Y.ColLE I.mat) :
      I.capacity C W =
        (C.pull X).detP * (W.pull Y).detP / (I.pull (X.hcat Y)).detP

  capacity_tframe {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
      I.capacity C W =
        I.capacity C I * (W.pull Y).detP / (I.pull Y).detP

  capacity_tframe_supported {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι)
      {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y)
      (hs : Y.ColLE I.mat) :
      I.capacity C W =
        I.capacity C I * (W.pull Y).detP / (I.pull Y).detP

  capacity_nonneg {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) : 0 ≤ I.capacity C W

  capacity_pos {ι : Type} {I C W : HMat ι} (h : I.IsCost C) (hw : W.mat.RowLE I.mat) :
      0 < I.capacity C W ↔ I.TStrict C W

  capacity_pos_of_tstrict {ι : Type} {I C W : HMat ι} (h : I.IsCost C) (hp : I.TStrict C W) :
      0 < I.capacity C W

  capacity_self_pos {ι : Type} {I C : HMat ι} (h : I.IsCost C) : 0 < I.capacity C I

  capacity_eq_zero {ι : Type} {I C W : HMat ι} (h : I.IsCost C) (hw : W.mat.RowLE I.mat) :
      I.capacity C W = 0 ↔ ¬I.TStrict C W

  capacity_eq_zero_of_quad {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {x : QCol ι} (hx : C.mat * x = 0) (hix : 0 < I.quad x)
      (hwx : W.quad x ≤ 0) :
      I.capacity C W = 0

  capacity_tcompress {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) :
      I.capacity C (I.tcompress C W) = I.capacity C W

  capacity_mono {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C) (hle : W ≤ Z) :
      I.capacity C W ≤ I.capacity C Z

  capacity_mono_tle {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C) (hle : C.TLe W Z) :
      I.capacity C W ≤ I.capacity C Z

  capacity_congr {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C) (he : C.TEq W Z) :
      I.capacity C W = I.capacity C Z

  capacity_smul {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) {s : ℝ} (hs : 0 ≤ s) :
      I.capacity C (s • W) =
        s ^ (I.mat.rank - C.mat.rank) * I.capacity C W

  capacity_smul_cost {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) {s : ℝ} (hs : 0 < s) :
      I.capacity (s • C) W = s ^ C.mat.rank * I.capacity C W

  capacity_change_ref {ι : Type} {I J C : HMat ι} (h : I.IsCost C)
      (hj : 0 ≤ J) (hs : I.mat.rowSpace = J.mat.rowSpace)
      (W : HMat ι) :
      I.capacity C W = I.relDelta J * J.capacity C W

  capacity_change_cost {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
      (hd : 0 ≤ D) (hs : C.mat.rowSpace = D.mat.rowSpace)
      (W : HMat ι) :
      I.capacity D W = C.relDelta D * I.capacity C W

  capacity_pull {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {κ : Type} {X : QMat ι κ} (hx : (I.pull X).mat.rank = I.mat.rank) :
      (I.pull X).capacity (C.pull X) (W.pull X) = I.capacity C W

  -- Tangent inverse. Algebraic support, compression-congruence and
  -- entries properties are also available without positivity: see Tangent.

  tinv_tframe {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y)
      (hs : Y.ColLE I.mat) :
      I.tinv C W = (W.pull Y)⁻¹.push Y

  pull_tinv_tframe {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
      {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y)
      {η : Type} {B : QMat ι η} (hb : B.ColLE I.mat) :
      (I.tinv C W).pull B = (W.pull Y)⁻¹.pull (Y.adj * B)

  tinv_nonneg {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) : 0 ≤ I.tinv C W

  tinv_mul {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) :
      (I.tinv C W).mat * W.mat * I.tproj C = I.tproj C

  tinv_mul_apply {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {κ : Type} {X : QMat ι κ} (hx : X.ColLE I.mat) (ht : C.mat * X = 0) :
      (I.tinv C W).mat * W.mat * X = X

  tinv_equation {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
      {κ η : Type} {B : QMat ι η} (hb : B.ColLE I.mat)
      {X : QMat ι κ} (ht : C.mat * X = 0) :
      X.adj * W.mat * (I.tinv C W).mat * B = X.adj * B

  tinv_quad_pos {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {v : QRow ι} (hv : v.RowLE I.mat) :
      0 < (I.tinv C W).quad v.adj ↔ ¬v.RowLE C.mat

  tinv_resolvent {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) (hq : 0 < I.capacity C Z) :
      (I.tinv C W).mat - (I.tinv C Z).mat =
        (I.tinv C W).mat * (Z.mat - W.mat) * (I.tinv C Z).mat

  tinv_antitone {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) (hle : C.TLe W Z) :
      I.tinv C Z ≤ I.tinv C W

  pull_tinv_pull {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
      {κ : Type} {X : QMat ι κ} (hx : (I.pull X).mat.rank = I.mat.rank)
      {η : Type} {B : QMat ι η} (hb : B.ColLE I.mat) :
      ((I.pull X).tinv (C.pull X) (W.pull X)).pull (X.adj * B) = (I.tinv C W).pull B

  -- Regularity in width.

  continuous_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C) : Continuous (I.capacity C)

  lipschitz_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      {s : Set (HMat ι)} (hs : Bornology.IsBounded s) :
      ∃ K, LipschitzOnWith K (I.capacity C) s

  capacity_growth {ι : Type} {I C : HMat ι} (h : I.IsCost C) :
      ∃ K : ℝ, 0 < K ∧ ∀ (W : HMat ι),
        I.capacity C W ≤ K * ‖W‖ ^ (I.mat.rank - C.mat.rank)

  continuousAt_tinv {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) :
      ContinuousAt (I.tinv C) W

  hasDerivAt_capacity {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      {f : ℝ → HMat ι} {t : ℝ}
      (hp : 0 < I.capacity C (f t)) (hd : HasDerivAt f W t) :
      HasDerivAt (fun x => I.capacity C (f x))
        (I.capacity C (f t) * ((I.tinv C (f t)).mat * W.mat).tr) t

  hasDerivAt_tinv {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      {f : ℝ → HMat ι} {t : ℝ}
      (hp : 0 < I.capacity C (f t)) (hd : HasDerivAt f W t) :
      HasDerivAt (fun x => I.tinv C (f x))
        (-(W.pull (I.tinv C (f t)).mat)) t

  capacity_pos_add_ref {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) :
      ∀ᶠ t : ℝ in atTop, 0 < I.capacity C (W + t • I)

  exists_rat_padding {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) {ε : ℝ} (he : 0 < ε) :
      ∃ s : ℚ, 0 < s ∧ 0 < I.capacity C (W + s • I) ∧
        I.capacity C (W + s • I) < I.capacity C W + ε

  -- Disjoint regions (and Schur complement).

  capacity_sum {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
      (I + J).capacity (C + D) (W + Z) = I.capacity C W * J.capacity D Z

  tstrict_sum {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
      (I + J).TStrict (C + D) (W + Z) ↔ I.TStrict C W ∧ J.TStrict D Z

  capacity_schur {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
      (I + J).capacity (C + D) (W + Z + (2 : ℝ) • B.herm) =
        I.capacity C W * J.capacity D (Z - (I.tinv C W).pull B)

  tstrict_schur {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
      (I + J).TStrict (C + D) (W + Z + (2 : ℝ) • B.herm) ↔
        I.TStrict C W ∧ J.TStrict D (Z - (I.tinv C W).pull B)

  pull_tinv_schur {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat)
      (hp : 0 < (I + J).capacity (C + D) (W + Z + (2 : ℝ) • B.herm))
      {κ : Type} {X Y : QMat ι κ} (hx : X.ColLE I.mat) (hy : Y.ColLE J.mat) :
      ((I + J).tinv (C + D) (W + Z + (2 : ℝ) • B.herm)).pull (X + Y) =
        (I.tinv C W).pull X +
          (J.tinv D (Z - (I.tinv C W).pull B)).pull (Y - B.adj * (I.tinv C W).mat * X)

  pull_tinv_sum {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      (hp : 0 < I.capacity C W) (hq : 0 < J.capacity D Z)
      {κ : Type} {X Y : QMat ι κ} (hx : X.ColLE I.mat) (hy : Y.ColLE J.mat) :
      ((I + J).tinv (C + D) (W + Z)).pull (X + Y) =
        (I.tinv C W).pull X + (J.tinv D Z).pull Y

  tinv_sum_orthogonal {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : I.mat * J.mat = 0)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      (hp : 0 < I.capacity C W) (hq : 0 < J.capacity D Z) :
      (I + J).tinv (C + D) (W + Z) = I.tinv C W + J.tinv D Z

  -- Points and curves.

  capacity_point {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank = I.mat.rank) (W : HMat ι) :
      I.capacity C W = I.relDelta C

  tinv_point {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank = I.mat.rank) (W : HMat ι) :
      I.tinv C W = 0

  teq_point {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank = I.mat.rank)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat) :
      C.TEq W Z

  exists_curve_col {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank) :
      ∃ x : QCol ι, C.mat * x = 0 ∧ 0 < I.quad x ∧ x.ColLE I.mat

  exists_curve_col_in {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K) :
      ∃ x : QCol ι, C.mat * x = 0 ∧ 0 < I.quad x ∧ x.ColLE I.mat ∧ x.EntriesIn K

  tframe_curve {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
      I.IsTFrame C x

  capacity_curve {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (hw : W.mat.RowLE I.mat)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
      I.capacity C W =
        I.capacity C I * max (W.quad x) 0 / I.quad x

  capacity_curve_supported {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank) (W : HMat ι)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) (hs : x.ColLE I.mat) :
      I.capacity C W =
        I.capacity C I * max (W.quad x) 0 / I.quad x

  tinv_curve {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (hp : 0 < I.capacity C W)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) (hs : x.ColLE I.mat) :
      I.tinv C W = (W.quad x)⁻¹ • x.cov

  pull_tinv_curve {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x)
      {κ : Type} {B : QMat ι κ} (hb : B.ColLE I.mat) :
      (I.tinv C W).pull B = (W.quad x)⁻¹ • (x.adj * B).sq

  tle_curve {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
      C.TLe W Z ↔ W.quad x ≤ Z.quad x

  quad_pos_curve {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (k : I.IsCost D)
      (hn : ¬D.mat.RowLE C.mat)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
      0 < D.quad x

  -- Adding a cost (freezing further tangent restrictions).

  tendsto_capacity_add_cost {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
      (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace) (W : HMat ι) :
      Tendsto (fun t : ℝ => I.capacity C (W + t • D) / t ^ D.mat.rank)
        atTop (𝓝 (I.capacity (C + D) W))

  capacity_add_smul_cost {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
      (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace)
      (W : HMat ι) {s : ℝ} (hs : 0 < s) :
      I.capacity (C + s • D) W = s ^ D.mat.rank * I.capacity (C + D) W

  capacity_pos_add_cost {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
      (k : I.IsCost D) (W : HMat ι) :
      0 < I.capacity (C + D) W ↔ ∃ t : ℝ, 0 < I.capacity C (W + t • D)

  capacity_pos_mono_cost {ι : Type} {I C D W : HMat ι} (h : I.IsCost C)
      (k : I.IsCost D) (hle : C.mat.RowLE D.mat) (hp : 0 < I.capacity C W) :
      0 < I.capacity D W

  capacity_critical {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
      (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace) :
      I.capacity C D = I.relDelta (C + D)

  capacity_completion {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
      (k : I.IsCost D) (r : C.mat.rank + D.mat.rank = I.mat.rank)
      (d : Disjoint C.mat.rowSpace D.mat.rowSpace)
      (W : HMat ι) :
      I.capacity (C + D) W = I.capacity C D

  isCost_tcompress {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) :
      I.IsCost (I.tcompress C W)

  rank_tcompress {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) :
      C.mat.rank + (I.tcompress C W).mat.rank = I.mat.rank

  -- Rank-one cost increment and width lines.

  capacity_ray_const {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι) {v : QRow ι} (hv : v.RowLE C.mat) (t : ℝ) :
      I.capacity C (W + t • v.sq) = I.capacity C W

  capacity_add_ray_cost {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
      I.capacity (C + s • v.sq) W = s * I.capacity (C + v.sq) W

  capacity_slope {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
      I.capacity (C + v.sq) W =
        I.capacity C W * (I.tinv C W).quad v.adj

  capacity_ray {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι) {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
      ∃ a : ℝ, ∀ t : ℝ, I.capacity C (W + t • v.sq) =
        I.capacity (C + v.sq) W * max (a + t) 0

  capacity_ray_of_pos {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) (t : ℝ) :
      I.capacity C (W + t • v.sq) =
        max (I.capacity C W + t * I.capacity (C + v.sq) W) 0

  capacity_ray_smul {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
      ∃ a : ℝ, ∀ t : ℝ, I.capacity C (W + t • (s • v.sq)) =
        I.capacity (C + s • v.sq) W * max (a + t) 0

  capacity_ray_cut {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
      I.capacity C (W - s • v.sq) =
        max (I.capacity C W - I.capacity (C + s • v.sq) W) 0

  capacity_curve_ray_cost {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (W : HMat ι)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
      I.capacity (C + s • v.sq) W = I.capacity C (s • v.sq)

  -- Coordinate reference.

  relDelta_diagId {ι : Type} (s : Finset ι) (W : HMat ι) :
      (diagId s).relDelta W = (W.restr s).detP

  strict_diagId {ι : Type} {W : HMat ι} {s : Finset ι} (hw : W.On s) :
      (diagId s).Strict W ↔ W.PosDefOn s

  relDelta_one {ι : Type} [Finite ι] (W : HMat ι) : relDelta 1 W = W.detP

  strict_one {ι : Type} {W : HMat ι} [Finite ι] : Strict 1 W ↔ W.PosDef

export RegionTheory (
  exists_frame exists_frame_in isTFrame_zero exists_separator_in strict_iff_quad strict_iff_posDef
  relDelta_nonneg relDelta_self relDelta_pos relDelta_frame relDelta_frame_supported
  capacity_zero_cost relDelta_diagId strict_diagId relDelta_one strict_one)

namespace IsCost
export RegionTheory (
  exists_tframe exists_tframe_in hcat_frame exists_separated_tframe exists_separated_tframe_in
  sum_tframe tframe_span tle_iff teq_iff tstrict_iff_quad tstrict_iff_posDef tstrict_mono
  tstrict_mono_cost eventually_le_padding tendsto_capacity capacity_frame capacity_frame_supported
  capacity_tframe capacity_tframe_supported capacity_nonneg capacity_pos capacity_pos_of_tstrict
  capacity_self_pos capacity_eq_zero capacity_eq_zero_of_quad capacity_tcompress capacity_mono
  capacity_mono_tle capacity_congr capacity_smul capacity_smul_cost capacity_change_ref
  capacity_change_cost capacity_pull tinv_tframe pull_tinv_tframe tinv_nonneg tinv_mul
  tinv_mul_apply tinv_equation tinv_quad_pos tinv_resolvent tinv_antitone pull_tinv_pull
  continuous_capacity lipschitz_capacity capacity_growth continuousAt_tinv hasDerivAt_capacity
  hasDerivAt_tinv capacity_pos_add_ref exists_rat_padding capacity_sum tstrict_sum capacity_schur
  tstrict_schur pull_tinv_schur pull_tinv_sum tinv_sum_orthogonal capacity_point tinv_point
  teq_point exists_curve_col exists_curve_col_in tframe_curve capacity_curve
  capacity_curve_supported tinv_curve pull_tinv_curve tle_curve quad_pos_curve
  tendsto_capacity_add_cost capacity_add_smul_cost capacity_pos_add_cost capacity_pos_mono_cost
  capacity_critical capacity_completion isCost_tcompress rank_tcompress capacity_ray_const
  capacity_add_ray_cost capacity_slope capacity_ray capacity_ray_of_pos capacity_ray_smul
  capacity_ray_cut capacity_curve_ray_cost)
end IsCost

end OAI.NumberTheory.BSD.RADCOM.HMat
