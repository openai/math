module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.HeatAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.SkyGeom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.D2
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ApiClip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.API

/-!
# Heat on pairs

On easy pairs the elliptic field belongs to the class for global
energy transport and heat. In particular comparator energy is
contracting (sum over both outputs).

Heating keeps a field elliptic. Homogeneity, roundness and phase
symmetry persist; a rotation-swap at the base point splits the heated
base value, so the entire heated field is the field of the roasted pair.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad

open _root_.Matrix Matrix Boost Twin RS RS.Modular
open scoped UpperHalfPlane MatrixGroups

variable {S : World} {I I' : Span} {P Q : Couple S I}

lemma sky_mon {x y : S.Pad I (Fin 2)} (hx : x.Node) (hy : y.Node) :
    Mon (fun g : Modular.group => lab (rep (incl g))) (sky x y) where
  integral := iso_incl
  equivariant g := sky_smul hx hy (incl g)

lemma Easy.valid (h : Easy P) :
    Valid arena (fun g => lab (rep (incl g))) (sky P.1 P.2) :=
  let ⟨_,l⟩ := h.lip
  (sky_mon h.fst h.snd).valid l

lemma Easy.cool (h : Easy P) : Modular.Cool (sky P.1 P.2) :=
  let ⟨_,l⟩ := h.lip
  h.valid.mon.cool l

lemma skyArea_nonneg : 0 ≤ skyArea := ENNReal.toReal_nonneg

open MeasureTheory
open scoped ENNReal

lemma skyArea_pos : 0 < skyArea := area_pos

lemma skyArea_eq : skyArea = volume.real arena.fund := area_eq_fund

lemma J_sky_eq (P : Couple S I) : J arena (sky P.1 P.2) = skyArea * H P := by
  rw [H_eq, mul_div_cancel₀ _ skyArea_pos.ne']

lemma d2sq_sky (P Q : Couple S I) :
    d2sq (sky P.1 P.2) (sky Q.1 Q.2) = skyArea * apart P Q := by
  rw [d2sq_eq_fund, apart_ten]
  · simp_rw [dist_sky]
    rw [setIntegral_const, smul_eq_mul, skyArea_eq]
  · simp_rw [dist_sky]
    exact continuous_const
  · simp_rw [dist_sky]
    exact fun _ _ _ => rfl

lemma Easy.H_le (h : Easy P) {L} (hl : LipschitzWith L (sky P.1 P.2)) :
    H P ≤ 2 * (L:ℝ)^2 := by
  rw [H_eq, div_le_iff₀ skyArea_pos]
  apply h.valid.J_le.trans
  rw [mul_assoc, skyArea_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have bound := dir_le_area hl arena.fund
  rw [Measure.smul_apply, smul_eq_mul] at bound
  rw [measureReal_def, measureReal_def]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) area_fund_lt_top.ne) bound

namespace Fire

variable {x y : S.Pad I (Fin 2)} {K : ℝ}

theorem easy (hx : x.Node) (hy : y.Node) (lx : x.Local) (ly : y.Local)
    (s : x.PairSPD y K) : Easy (x, y) :=
  ⟨hx, hy, _, sky_lip hx hy lx ly s⟩

theorem diagonal (hx : x.Node) (s : x.Speed K) :
    Easy (x, x) ∧ H (x, x) ≤ 2*K^2 := by
  have lip := sky_lip_diag hx s
  have h : Easy (x, x) := ⟨hx, hx, _, lip⟩
  exact ⟨h, h.H_le lip⟩

theorem nonneg (P : Couple S I) : 0 ≤ H P := by
  rw [H_eq]
  exact div_nonneg (J_nonneg ..) skyArea_nonneg

private lemma via (h : Easy P) (hx : x.Node) (hy : y.Node)
    (g : Matrix Twin.P Twin.P ℝ)
    (eq : ∀ z, sky x y z = (sky P.1 P.2 z).act g) :
    Easy (x,y) ∧ H (x,y) = H P := by
  have e : sky x y = act g ∘ sky P.1 P.2 := funext eq
  obtain ⟨_,l⟩ := h.lip
  refine ⟨⟨hx, hy, ?_⟩, ?_⟩
  · rw [e]
    exact ⟨_, (isometry_act g).lipschitzWith.comp l⟩
  · rw [H_eq, H_eq, e, J_act]

theorem reverse (h : Easy P) :
    Easy (P.2.bar, P.1.bar) ∧ H (P.2.bar, P.1.bar) = H P :=
  via h h.snd.bar h.fst.bar _ (sky_reverse _ _)

theorem dilate (h : Easy P) (t : ℝ) :
    Easy (P.1.dilate t, P.2.dilate t) ∧ H (P.1.dilate t, P.2.dilate t) = H P :=
  via h (h.fst.dilate t) (h.snd.dilate t) _ (sky_dilate _ _ _)

theorem clip (h : Easy P) (hj : I' ≤ I) :
    Easy (P.1.clip hj, P.2.clip hj) ∧ H (P.1.clip hj, P.2.clip hj) ≤ H P := by
  have e : sky (P.1.clip hj) (P.2.clip hj) = Pad.clip hj ∘ sky P.1 P.2 :=
    funext (sky_clip _ _ _)
  obtain ⟨_,l⟩ := h.lip
  refine ⟨⟨h.fst.clip hj, h.snd.clip hj, ?_⟩, ?_⟩
  · rw [e]
    exact ⟨_, (lipschitz_clip hj).comp l⟩
  · rw [H_eq, H_eq, e]
    exact div_le_div_of_nonneg_right (h.valid.J_clip hj) skyArea_nonneg

theorem compare (h : Easy P) (g : Easy Q) :
    Easy (P.1.low Q.1, P.2.low Q.2) ∧ Easy (P.1.high Q.1, P.2.high Q.2) ∧
    H (P.1.low Q.1, P.2.low Q.2) + H (P.1.high Q.1, P.2.high Q.2) ≤ H P + H Q := by
  obtain ⟨a,ha⟩ := h.lip
  obtain ⟨b,hb⟩ := g.lip
  let d (f : ℍ → S.Pad I Twin.P) z w := dist (f z) (f w)^2
  have le (z w : ℍ) :
      d (sky (P.1.low Q.1) (P.2.low Q.2)) z w +
      d (sky (P.1.high Q.1) (P.2.high Q.2)) z w ≤
      (((a+b : NNReal):ℝ) * dist z w)^2 := by
    simp only [d, sky_low, sky_high, NNReal.coe_add, add_mul]
    exact (dist_compare ..).trans ((add_le_add
      (pow_le_pow_left₀ dist_nonneg (ha.dist_le_mul z w) _)
      (pow_le_pow_left₀ dist_nonneg (hb.dist_le_mul z w) _)).trans
        (by rw [add_sq, add_right_comm]; simp only [le_add_iff_nonneg_right]; positivity))
  refine ⟨⟨h.fst.low g.fst, h.snd.low g.snd, a+b, ?_⟩,
    ⟨h.fst.high g.fst, h.snd.high g.snd, a+b, ?_⟩, ?_⟩
  · exact LipschitzWith.of_dist_le_mul fun z w =>
      le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (le z w)) (by positivity)
  · exact LipschitzWith.of_dist_le_mul fun z w =>
      le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (le z w)) (by positivity)
  · rw [H_eq, H_eq, H_eq, H_eq, funext (sky_low _ _ _ _), funext (sky_high _ _ _ _),
      ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (h.valid.J_compare g.valid) skyArea_nonneg

/-! ## Rotation and swap -/

section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "double₀" => (α ⊕ β) ⊕ (α ⊕ β)

private def swapTail : Equiv.Perm double₀ :=
  ((Equiv.sumSumSumComm ..).trans
    ((Equiv.refl _).sumCongr (Equiv.sumComm ..))).trans (Equiv.sumSumSumComm ..)

private lemma rot_swap (t : ℝ) :
    (1 : Matrix double₀ double₀ ℝ).submatrix id swapTail * rotPair (α ⊕ β) t t =
    rotPair (α ⊕ β) t t * blockSum 1 (blockSum 1 (-1)) := by
  rw [one_submatrix_mul, rotPair, blockSum, fromBlocks_multiply]
  simp only [mul_one, mul_zero, add_zero, zero_add, neg_mul, smul_mul_assoc, one_mul]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [swapTail, blockSum, one_apply]

/-- A round point invariant under sign flip of the second block splits:
conjugate the sign by 45 degrees, giving the swap test. -/
theorem split_round {p : S.Pad I (α ⊕ β)} (r : p.Round)
    (flip : p.act (blockSum 1 (-1)) = p) :
    p = p.head.ten p.tail := by
  let t := √(1/2:ℝ)
  have ht : t^2 + t^2 = 1 := by unfold t; rw [Real.sq_sqrt]; all_goals norm_num
  have hu := Rotor.nonsingular (α ⊕ β) ht
  have neg : (blockSum (1 : Matrix α α ℝ) (-1 : Matrix β β ℝ)).det ≠ 0 := by simp [det_neg]
  have det : ((1 : Matrix double₀ double₀ ℝ).submatrix id swapTail).det ≠ 0 := by
    rw [det_permute', det_one, mul_one]
    exact_mod_cast (Equiv.Perm.sign _).ne_zero
  apply split
  change (p.ten p).perm swapTail = _
  conv_lhs => rw [← act_perm, ← r _ _ ht, ← act_mul det hu, rot_swap]
  rw [act_mul hu (by rw [det_blockSum]; simp only [det_one, one_mul]; exact neg),
    act_blockSum (by simp) neg, flip, act_one, r _ _ ht]

end

private lemma prox_fixed {α : Type} [Fintype α] [DecidableEq α]
    {f : ℍ → S.Pad I α} (hf : Modular.Cool f) {g : Matrix α α ℝ}
    (h : ∀ z, (f z).act g = f z) (n : ℕ) (z : ℍ) :
    (prox n f z).act g = prox n f z := by
  have e : act g ∘ f = f := funext h
  change (act g ∘ prox n f) z = _
  rw [← hf.prox_comp (preserves_act _) (isometry_act _), e]

/-- Roundness along a field is preserved by heat. -/
lemma prox_round {α : Type} [Fintype α] [DecidableEq α]
    {f : ℍ → S.Pad I α} (hf : Modular.Cool f) (r : ∀ z, (f z).Round) (n : ℕ) (z : ℍ) :
    (prox n f z).Round := by
  obtain ⟨cool,eq⟩ := hf.prox_tensor hf preserves_ten (fun _ _ _ _ => dist_sq_ten ..)
  intro a b h
  have t := prox_fixed cool (fun w => r w a b h) n z
  rw [eq] at t
  exact t

private lemma detect {p : S.Pad I Twin.P} (r : p.Round)
    (flip : p.whirl (Matrix.diagonal ![1,-1]) = p)
    (phase : ∀ z : ℂ, ‖z‖ = 1 → p.whirl (Matrix.diagonal (fun _ => z)) = p) :
    p.head.Node ∧ p.tail.Node ∧ p = p.head.ten p.tail := by
  have sep : p = p.head.ten p.tail := by
    apply split_round r
    rw [whirl, lab_diag (by intro i; fin_cases i <;> simp)] at flip
    simpa [rMul_neg] using flip
  have h (z : ℂ) (hz : ‖z‖ = 1) :
      (p.head.phase z).ten (p.tail.phase z) = p.head.ten p.tail := by
    have t := phase z⁻¹ (by simp [hz])
    have nz : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
    rw [sep, whirl_diag _ _ (fun _ => inv_ne_zero nz), inv_inv] at t
    exact t
  exact ⟨⟨r.head, fun z hz => by simpa only [head_ten] using congrArg head (h z hz)⟩,
    ⟨r.tail, fun z hz => by simpa only [tail_ten] using congrArg tail (h z hz)⟩, sep⟩

private lemma heat_pair (h : Easy P) (n : ℕ) :
    Easy (roast n P) ∧
    prox n (sky P.1 P.2) = sky (roast n P).1 (roast n P).2 := by
  let f := prox n (sky P.1 P.2)
  let p := f UpperHalfPlane.I
  have homo (g : SL(2,ℝ)) (z : ℍ) : f (g • z) = (f z).whirl (rep g) :=
    h.cool.prox_equivariant _ (preserves_act _) (isometry_act _) (sky_smul h.fst h.snd g) _ _
  have scalar (z : ℂ) (hz : ‖z‖ = 1) : p.whirl (Matrix.diagonal (fun _ => z)) = p :=
    prox_fixed h.cool (sky_scalar h.fst h.snd hz) _ _
  have round : p.Round :=
    prox_round h.cool (fun _ => (h.fst.round.ten h.snd.round).act _) _ _
  obtain ⟨x, y, sep⟩ := detect round (base_flip homo scalar) scalar
  have eq : f = sky p.head p.tail := by
    funext z
    rw [sky_whirl, ← sep]
    exact field_base homo z
  rw [roast_eq]
  refine ⟨⟨x, y, ?_⟩, eq⟩
  change ∃ K, LipschitzWith K (sky p.head p.tail)
  rw [← eq]
  exact (h.cool.prox_cool n).lipschitz

theorem roast_easy (h : Easy P) (n : ℕ) : Easy (roast n P) :=
  (heat_pair h n).1

theorem prox_sky (h : Easy P) (n : ℕ) :
    prox n (sky P.1 P.2) = sky (roast n P).1 (roast n P).2 :=
  (heat_pair h n).2

theorem roast_apart_le (h : Easy P) (g : Easy Q) (n : ℕ) :
    apart (roast n P) (roast n Q) ≤ apart P Q := by
  have t := h.cool.prox_dist_le g.cool (fun _ => (dist_sky ..).le) n UpperHalfPlane.I
  rw [prox_sky h, prox_sky g, sky_I, sky_I] at t
  rw [apart_ten, apart_ten]
  exact pow_le_pow_left₀ dist_nonneg t _

/-! ## Column energy -/

namespace Table

open CAT Topology _root_.Filter Filter

/-!
Column-major order on a square of nodes. `field` varies both columns
at once. Row actions commute with column actions. The key
`Control` predicate on pads bounds column Lip and energy. This defines
a stable set filled by the range of the initial row field, so passes
through heat.
-/

local notation "M" => Twin.P ⊕ Twin.P

private noncomputable def column (g : Two) : Matrix (Twin.P ⊕ Twin.P) (Twin.P ⊕ Twin.P) ℝ :=
  blockSum (lab g) (lab g)

private noncomputable def field (x : S.Pad I (Twin.P ⊕ Twin.P)) (z : ℍ) :=
  x.act (column (frame z))

private noncomputable def rho (g : Modular.group) := column (rep (incl g))

private lemma int_rho (g : Modular.group) : GridIso (rho g) 0 0 :=
  GridIso.block (iso_incl g) (iso_incl g)

private structure Control (x : S.Pad I M) (L : NNReal) (E : ℝ) : Prop where
  mon : Mon rho (field x)
  lip : LipschitzWith L (field x)
  energy : J arena (field x) ≤ E

variable {L : NNReal} {E : ℝ}

private lemma Control.valid {x : S.Pad I M} (h : Control x L E) :
    Valid arena rho (field x) := h.mon.valid h.lip

private lemma closed : IsClosed {x : S.Pad I M | Control x L E} := by
  rw [isClosed_iff_forall_filter]
  intro x l ne mem lim
  have h : ∀ᶠ y in l, Control y L E := le_principal_iff.mp mem
  have u : TendstoUniformly field (field x) l := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    apply lim
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy z
    rw [field, field, dist_act, dist_comm]
    exact hy
  have m : Mon rho (field x) := by
    refine ⟨int_rho, fun g z => tendsto_nhds_unique_of_eventuallyEq (u.tendsto_at _)
      (((isometry_act (rho g)).continuous.tendsto _).comp (u.tendsto_at z))
      (h.mono fun _ c => c.mon.equivariant g z)⟩
  have li : LipschitzWith L (field x) :=
    LipschitzWith.of_dist_le_mul fun z w =>
      le_of_tendsto ((u.tendsto_at z).dist (u.tendsto_at w))
        (h.mono fun _ c => c.lip.dist_le_mul z w)
  refine ⟨m, li, ?_⟩
  by_contra! gt
  have step := (m.valid li).lsc (h.mono fun _ c => c.valid) u.tendstoLocallyUniformly gt
  obtain ⟨_,c,n⟩ := (h.and step).exists
  exact n.not_ge c.energy

private lemma convex : MixClosed {x : S.Pad I M | Control x L E} := by
  constructor
  intro t ht x y hx hy
  change Control x L E at hx
  change Control y L E at hy
  have av {a b d : ℝ} (ha : a ≤ d) (hb : b ≤ d) : (1-t)*a + t*b ≤ d :=
    (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb ht.1)).trans_eq (by ring)
  have eq (z) : field (mix t x y) z = mix t (field x z) (field y z) := act_mix ..
  refine ⟨⟨int_rho, ?_⟩, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro g z
    rw [eq, eq, hx.mon.equivariant, hy.mon.equivariant, act_mix]
  · intro z w
    rw [eq, eq]
    exact (dist_mix_mix_le ht ..).trans (av (hx.lip.dist_le_mul z w) (hy.lip.dist_le_mul z w))
  · rw [funext eq]
    exact (hx.valid.J_mix hy.valid ht).trans (av hx.energy hy.energy)

private lemma stable : W.Stable {x : S.Pad I M | Control x L E} := by
  apply W.Stable.of_solve closed convex
  intro T _ _ _ _ _ ι _ _ G x hx p
  change ∀ i, Control (x i) L E at hx
  have eq (z) : field (W.solve G x p) z = W.solve G (fun i => field (x i) z) p :=
    (preserves_act _).map_solve ..
  refine ⟨⟨int_rho, ?_⟩, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro g z
    rw [eq, eq, (preserves_act _).map_solve]
    exact congrArg (fun f => W.solve G f p) (funext fun i => (hx i).mon.equivariant g z)
  · intro z w
    rw [eq, eq]
    exact W.solve_close G (fun i => (hx i).lip.dist_le_mul z w) p
  · rw [funext eq]
    exact J_solve G (fun i => (hx i).valid) (fun i => (hx i).energy) p

private noncomputable def rows (g : Two) : Matrix (Twin.P ⊕ Twin.P) (Twin.P ⊕ Twin.P) ℝ :=
  reindex transpose4 transpose4 (column g)

private lemma column_det {g} (u : IsUnit g) : (column g).det ≠ 0 := by
  simp [column, lab_det u]

private lemma rows_det {g} (u : IsUnit g) : (rows g).det ≠ 0 := by
  simp [rows, column_det u]

private lemma row_comm {g h : Two} (ug : IsUnit g) (uh : IsUnit h) (x : S.Pad I M) :
    (x.act (rows g)).act (column h) = (x.act (column h)).act (rows g) := by
  have e : column h * rows g = rows g * column h := transpose4_comm ..
  rw [← act_mul (column_det uh) (rows_det ug), e, act_mul (rows_det ug) (column_det uh)]

private lemma Control.row {x : S.Pad I M} (hx : Control x L E) {g : Two} (ug : IsUnit g) :
    Control (x.act (rows g)) L E := by
  have eq (z) : field (x.act (rows g)) z = (field x z).act (rows g) :=
    row_comm ug (unit_frame _) _
  refine ⟨⟨int_rho, ?_⟩, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro h z
    rw [eq, eq, hx.mon.equivariant]
    exact (row_comm ug (unit_rep _) _).symm
  · intro z w
    rw [eq, eq, dist_act]
    exact hx.lip.dist_le_mul ..
  · rw [show field _ = act (rows g) ∘ field x from funext eq, J_act]
    exact hx.energy

private noncomputable def base (P Q : Couple S I) :=
  (P.1.ten Q.1).ten (P.2.ten Q.2)

private lemma field_base (P Q : Couple S I) (z) :
    field (base P Q) z = (sky P.1 Q.1 z).ten (sky P.2 Q.2 z) :=
  act_blockSum (lab_det (unit_frame _)) (lab_det (unit_frame _)) _ _

private lemma energy_base (a : Easy (P.1, Q.1)) (b : Easy (P.2, Q.2)) :
    J arena (field (base P Q)) / skyArea = H (P.1, Q.1) + H (P.2, Q.2) := by
  rw [H_eq, H_eq, ← add_div, funext (field_base _ _)]
  exact congrArg (· / skyArea) (a.valid.J_ten b.valid)

private lemma input (a : Easy (P.1, Q.1)) (b : Easy (P.2, Q.2)) :
    ∃ L, Control (base P Q) L (J arena (field (base P Q))) := by
  obtain ⟨K,ha⟩ := a.lip
  obtain ⟨L,hb⟩ := b.lip
  refine ⟨K+L, ⟨int_rho, ?_⟩, LipschitzWith.of_dist_le_mul ?_, le_rfl⟩
  · intro g z
    rw [field_base, field_base, a.valid.mon.equivariant, b.valid.mon.equivariant]
    exact (act_blockSum (lab_det (unit_rep _)) (lab_det (unit_rep _)) _ _).symm
  · intro z w
    rw [field_base, field_base, NNReal.coe_add, add_mul]
    apply (dist_triangle _ ((sky P.1 Q.1 w).ten (sky P.2 Q.2 z)) _).trans
    rw [dist_ten_right, dist_ten_left]
    exact add_le_add (ha.dist_le_mul z w) (hb.dist_le_mul z w)

private lemma Control.columns (h : Control (base P Q) L E) (p : Easy P) (q : Easy Q) :
    Easy (P.1, Q.1) ∧ Easy (P.2, Q.2) := by
  have e : sky P.1 Q.1 = head ∘ field (base P Q) := by
    funext z
    rw [Function.comp_apply, field_base, head_ten]
  have f : sky P.2 Q.2 = tail ∘ field (base P Q) := by
    funext z
    rw [Function.comp_apply, field_base, tail_ten]
  refine ⟨⟨p.fst, q.fst, ?_⟩, ⟨p.snd, q.snd, ?_⟩⟩
  · rw [e]
    exact ⟨_, lipschitz_head.comp h.lip⟩
  · rw [f]
    exact ⟨_, lipschitz_tail.comp h.lip⟩

private lemma row_sky (P Q : Couple S I) (z : ℍ) :
    ((sky P.1 P.2 z).ten (sky Q.1 Q.2 z)).perm transpose4 =
    (base P Q).act (rows (frame z)) := by
  rw [sky, sky, ← act_blockSum (lab_det (unit_frame _)) (lab_det (unit_frame _)),
    ← act_reindex, Deck.shuffle]
  rfl

private lemma Control.roasted (h : Control (base P Q) L E) (p : Easy P) (q : Easy Q) (n : ℕ) :
    Control (base (roast n P) (roast n Q)) L E := by
  obtain ⟨c,e⟩ := p.cool.prox_tensor q.cool preserves_ten (fun _ _ _ _ => dist_sq_ten ..)
  have k := (Modular.Cool.comp_iff (preserves_perm transpose4) (isometry_perm _)).mpr c
  have ini (z) : Control (((sky P.1 P.2 z).ten (sky Q.1 Q.2 z)).perm transpose4) L E := by
    rw [row_sky]
    exact h.row (unit_frame _)
  have out := k.prox_mem stable ini n UpperHalfPlane.I
  rw [c.prox_comp (preserves_perm _) (isometry_perm _), e, prox_sky p, prox_sky q,
    Function.comp_apply, sky_I, sky_I, Deck.shuffle] at out
  exact out

end Table

theorem roast_column (h : Easy P) (g : Easy Q) (a : Easy (P.1, Q.1)) (b : Easy (P.2, Q.2)) (n : ℕ) :
    Easy ((roast n P).1, (roast n Q).1) ∧ Easy ((roast n P).2, (roast n Q).2) ∧
    H ((roast n P).1, (roast n Q).1) + H ((roast n P).2, (roast n Q).2) ≤
      H (P.1, Q.1) + H (P.2, Q.2) := by
  obtain ⟨L, t⟩ := Table.input a b
  have r := t.roasted h g n
  obtain ⟨x,y⟩ := r.columns (roast_easy h n) (roast_easy g n)
  refine ⟨x, y, ?_⟩
  rw [← Table.energy_base x y, ← Table.energy_base a b]
  exact div_le_div_of_nonneg_right r.energy skyArea_nonneg

end Fire

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
