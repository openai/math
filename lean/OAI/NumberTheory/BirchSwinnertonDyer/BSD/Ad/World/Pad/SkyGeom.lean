module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.TwinPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.SkyAlg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Clip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Laws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ApiClip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Round

/-!
# Wire tuples

Frame actions on complex wires (real part dual label convention).
Two basic calculations:

* the block-unitary group preserving node assignments fixes the
  tensor of the nodes;
* elementary generators have controlled speed.

We use both the tuple notation (`turn`, `multi`) and tensor-pair
notation (`whirl`, `ten`). `slot` embeds an entire pair orbit
into a tuple orbit. Second half: sky geometry.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.World.Pad

open _root_.Matrix Matrix Twin
open scoped ComplexConjugate Matrix.Norms.Operator

variable {S : World} {I : Span}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {x y : S.Pad I (Fin 2)} {K : ℝ}

/-! ## Pair action -/

/-- Wire action on a pair in tensor coordinates. -/
@[expose] def whirl (p : S.Pad I P) (g : Two) := p.act (lab g)

variable (p q : S.Pad I P)

@[simp] lemma whirl_one : p.whirl 1 = p := by rw [whirl, lab_one, act_one]

lemma whirl_mul {g h : Two} (hg : IsUnit g) (hh : IsUnit h) :
    p.whirl (g*h) = (p.whirl h).whirl g := by
  unfold whirl
  rw [lab_mul, act_mul (lab_det hg) (lab_det hh)]

lemma dist_whirl (g : Two) : dist (p.whirl g) (q.whirl g) = dist p q :=
  dist_act ..

lemma whirl_cross : p.whirl cross = p.perm (Equiv.sumComm ..) := by
  rw [whirl, lab_cross, mat_cross]
  convert act_perm _ _ using 1
  congr 1
  ext i j
  cases i <;> cases j <;> simp [one_apply]

lemma whirl_cross_ten (x y : S.Pad I (Fin 2)) :
    (x.ten y).whirl cross = y.ten x := by
  rw [whirl_cross, ten_swap]

lemma whirl_cross_L (z : ℂ) :
    (p.whirl (L z)).whirl cross = (p.whirl cross).whirl (U z) := by
  rw [← whirl_mul _ cross_unit (L_unit _), ← whirl_mul _ (U_unit _) cross_unit,
    U_cross]

lemma whirl_diag (x y : S.Pad I (Fin 2)) {d : Fin 2 → ℂ}
    (h : ∀ i, d i ≠ 0) :
    (x.ten y).whirl (diagonal d) =
      (x.phase (d 0)⁻¹).ten (y.phase (d 1)⁻¹) := by
  rw [whirl, lab_diag h, act_blockSum
    (rMul_det (inv_ne_zero (h 0))) (rMul_det (inv_ne_zero (h 1)))]
  rfl

lemma Node.whirl_diag (hx : x.Node) (hy : y.Node) {d : Fin 2 → ℂ}
    (h : ∀ i, ‖d i‖ = 1) :
    (x.ten y).whirl (diagonal d) = x.ten y := by
  rw [Pad.whirl_diag, hx.phase _ (by simp [h]), hy.phase _ (by simp [h])]
  exact fun i => norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

/-! ## Shear bounds -/

lemma SPD.cost_U (h : x.SPD y K) (z : ℂ) :
    dist ((x.ten y).whirl (U z)) (x.ten y) ≤ K * ‖z‖ := by
  rw [whirl, lab_U, dist_comm]
  exact (h (-z)).trans_eq (by rw [norm_neg])

lemma SPD.cost_L (h : y.SPD x K) (z : ℂ) :
    dist ((x.ten y).whirl (L z)) (x.ten y) ≤ K * ‖z‖ := by
  rw [← dist_whirl _ _ cross, whirl_cross_L, whirl_cross_ten]
  exact h.cost_U z

lemma SPD.lip_U (h : x.SPD y K) :
    LipschitzWith ⟨K,h.nonneg⟩ (fun z => (x.ten y).whirl (U z)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  conv_lhs =>
    arg 1
    rw [show z = w+(z-w) by abel, U_add, whirl_mul _ (U_unit _) (U_unit _)]
  rw [dist_whirl, dist_eq_norm]
  exact h.cost_U _

lemma SPD.lip_L (h : y.SPD x K) :
    LipschitzWith ⟨K,h.nonneg⟩ (fun z => (x.ten y).whirl (L z)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [← dist_whirl _ _ cross, whirl_cross_L, whirl_cross_L, whirl_cross_ten]
  exact h.lip_U.dist_le_mul z w

lemma SPD.lip_L_shift (h : y.SPD x K) :
    LipschitzWith ⟨K,h.nonneg⟩ (fun z => (x.ten y).whirl (L (1-conj z))) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  simpa only [dist_sub_left, Complex.dist_conj_conj] using h.lip_L.dist_le_mul (1-conj z) (1-conj w)

/-! ## Splitting off pair slots -/

lemma turn_pair (p : S.Pad I P) (g : Two) :
    (p.perm (row _)).turn g = (p.whirl g).perm (row _) := by
  rw [turn, whirl, lab, ← act_reindex]
  simp [reindex_apply, submatrix_submatrix]

lemma multi_pair (X : Fin 2 → S.Pad I (Fin 2)) :
    multi X = ((X 0).ten (X 1)).perm (row _) := by
  apply tag_ext
  rw [tag_multi, Fin.prod_univ_two, tag_perm, tag_ten]
  rfl

variable (X : α → S.Pad I (Fin 2)) (e : Fin 2 ⊕ β ≃ α)

/-- Insert a pair, keeping the other tensor factors unchanged. -/
@[expose] def slot (q : S.Pad I P) :=
  (q.ten (multi fun i => X (e (.inr i)))).perm (lace e)

omit [DecidableEq α] [DecidableEq β] in
lemma dist_slot (p q : S.Pad I P) : dist (slot X e p) (slot X e q) = dist p q := by
  rw [slot, slot, dist_perm, dist_ten_right]

omit [DecidableEq α] [DecidableEq β] in
lemma multi_slot :
    multi X = slot X e ((X (e (.inl 0))).ten (X (e (.inl 1)))) := by
  rw [multi_weave _ e, multi_pair, slot, lace, perm_trans, perm_sumCongr, perm_refl]

lemma turn_place {g : Two} (h : IsUnit g) :
    (multi X).turn (place e g) =
      slot X e (((X (e (.inl 0))).ten (X (e (.inl 1)))).whirl g) := by
  rw [multi_slot X e, slot, slot, turn, labels_place e h, act_reindex,
    act_blockSum (lab_det h) (by simp), act_one]
  rfl

lemma turn_diag {d : α → ℂ} (h : ∀ i, d i ≠ 0) :
    (multi X).turn (diagonal d) =
      multi (fun i => (X i).phase (d i)⁻¹) := by
  rw [turn, labels_diagonal h]
  exact act_multi (fun i => rMul_det (inv_ne_zero (h i))) _

/-! ## Unitary stabilizer -/

private lemma turn_rotate (hn : ∀ i, (X i).Node) {i j : α}
    (hij : i ≠ j) (he : X i = X j) (c s : ℝ) (hu : c^2+s^2=1) :
    (multi X).turn (givens ℂ i j c s) = multi X := by
  classical
  obtain ⟨β, inst, e, rfl, rfl⟩ := pick hij
  rw [← place_givens, turn_place _ _ (SqMat.unit_left
    (givens_unitary zero_ne_one c s hu)), multi_slot X e]
  congr 1
  rw [he, whirl, lab_givens _ _ hu, neg_smul]
  exact (hn _).round c s hu

/-- A unitary preserving the assignments can be applied without cost. -/
lemma turn_unitary (hn : ∀ i, (X i).Node) {g : Matrix α α ℂ}
    (hu : gᴴ * g = 1)
    (hblock : ∀ i j, X i ≠ X j → g i j = 0) :
    (multi X).turn g = multi X := by
  suffices IsUnit g ∧ (multi X).turn g = multi X by exact this.2
  refine givens_induction X (fun f => IsUnit f ∧ (multi X).turn f = multi X)
    ?_ ?_ ?_ g hu hblock
  · intro d hd
    have h (i) : d i ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
    refine ⟨SqMat.diag_unit h, ?_⟩
    rw [turn_diag _ h]
    congr
    exact funext fun i => (hn i).phase _ (by simp [hd])
  · intro i j hij he c s hc
    exact ⟨SqMat.unit_left (givens_unitary hij c s hc),
      turn_rotate X hn hij he c s hc⟩
  · rintro f g ⟨uf,hf⟩ ⟨ug,hg⟩
    exact ⟨uf.mul ug, by rw [turn_mul _ uf ug, hg, hf]⟩

lemma Node.whirl_unitary (hx : x.Node) {g : Two} (hu : gᴴ * g = 1) :
    (x.ten x).whirl g = x.ten x := by
  have k := turn_unitary (fun _ : Fin 2 => x) (fun _ => hx) hu
    (fun _ _ h => (h rfl).elim)
  rwa [multi_pair, turn_pair, perm_inj] at k

lemma Node.mat_unitary (hx : x.Node) {g : Two} (hu : gᴴ * g = 1) :
    (x.ten x).act (mat g) = x.ten x := by
  have hu' := unitary_conj hu
  have k := hx.whirl_unitary hu'
  have hm : (g.map conj).map conj = g := by ext i j : 2; simp
  rw [whirl, lab, labels_unitary hu', hm] at k
  exact k

/-! ## Orbit speed -/

private lemma dlog {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    1 + z ≠ 0 ∧ |Real.log ‖1+z‖| ≤ 2 * ‖z‖ := by
  have k := abs_norm_sub_norm_le (1+z) 1
  rw [add_sub_cancel_left, norm_one, abs_le] at k
  have t : 0 < ‖1+z‖ := by linarith
  refine ⟨norm_pos_iff.mp t, abs_le.mpr ⟨?_,?_⟩⟩
  · rw [neg_le, ← Real.log_inv]
    apply (Real.log_le_sub_one_of_pos (inv_pos.mpr t)).trans
    rw [← one_div, sub_le_iff_le_add, div_le_iff₀ t]
    nlinarith [norm_nonneg z]
  · linarith [Real.log_le_sub_one_of_pos t, norm_nonneg z]

private lemma phase_near (h : x.Node) (l : x.Local)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    dist (x.phase (1+z)⁻¹) x ≤ 4 * ‖z‖ := by
  rw [h.phase_norm _ (inv_ne_zero (dlog hz).1), norm_inv, Real.log_inv]
  apply (h.speed l _).trans
  rw [abs_neg]
  linarith [(dlog hz).2]

private lemma step_diag (hn : ∀ i, (X i).Node) (hl : ∀ i, (X i).Local)
    (i : α) (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    dist ((multi X).turn (1 + single i i z)) (multi X) ≤ 4 * ‖z‖ := by
  rw [diag_single, turn_diag]
  · rw [← sq_le_sq₀ dist_nonneg (by positivity), dist_sq_multi,
      Finset.sum_eq_single i]
    · rw [_root_.ite_eq_left rfl]
      exact pow_le_pow_left₀ dist_nonneg (phase_near (hn i) (hl i) hz) _
    · intro j _ hij
      rw [_root_.ite_eq_right (Ne.symm hij), inv_one, (hn j).phase _ norm_one]
      simp
    · simp
  · intro j
    split
    · exact (dlog hz).1
    · exact one_ne_zero

private lemma step_shear {i j : α} (hij : i ≠ j)
    (h : (X i).SPD (X j) K) (z : ℂ) :
    dist ((multi X).turn (1 + single i j z)) (multi X) ≤ K * ‖z‖ := by
  classical
  obtain ⟨β, inst, e, rfl, rfl⟩ := pick hij
  rw [← place_U, turn_place _ _ (U_unit _), multi_slot X e, dist_slot]
  exact h.cost_U z

lemma turn_step (hn : ∀ i, (X i).Node) (hl : ∀ i, (X i).Local)
    (hK : 0 ≤ K)
    (h : ∀ i j, i ≠ j → (X i).SPD (X j) K)
    (i j : α) (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    dist ((multi X).turn (1 + single i j z)) (multi X) ≤ 32 * (K+1) * ‖z‖ := by
  rcases eq_or_ne i j with rfl|hij
  · exact (step_diag X hn hl i z hz).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact (step_shear X hij (h i j hij) z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

lemma whirlCost (hx : x.Node) (hy : y.Node)
    (lx : x.Local) (ly : y.Local) (h : x.PairSPD y K) :
    ElementaryCost
      (fun g => dist ((x.ten y).whirl g) (x.ten y))
      (32 * (K+1)) where
  nonneg := by linarith [h.nonneg]
  one := by simp
  mul g h hg hh := by
    apply (dist_triangle _ ((x.ten y).whirl g) _).trans_eq
    rw [whirl_mul _ hg hh, dist_whirl, add_comm]
  single := by
    intro i j z hz
    have n (a : Fin 2) : (![x,y] a).Node := by
      fin_cases a
      exacts [hx, hy]
    have l (a : Fin 2) : (![x,y] a).Local := by
      fin_cases a
      exacts [lx, ly]
    have s (a b : Fin 2) (ne : a ≠ b) : (![x,y] a).SPD (![x,y] b) K := by
      fin_cases a <;> fin_cases b
      exacts [(ne rfl).elim, h.1, h.2, (ne rfl).elim]
    have t := turn_step ![x,y] n l h.nonneg s i j z hz
    rw [multi_pair, turn_pair, dist_perm] at t
    exact t

end BSD.Ad.World.Pad

/-!
# Sky geometry

On pairs of complex nodes, `sky` is homogeneous under SL(2,ℝ).
It has phase symmetries that will persist through heat. The metric
estimates here are the main Lipschitz bounds:

* quantitative from localization and pair shear speeds,
* diagonal case from dilation speed (no localization).

Also compatibility with comparator, clipping, dilation and reversal.
-/

namespace BSD.Ad.World.Pad

open Twin Boost _root_.Matrix Matrix UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

variable {S : World} {J J' : Span} {x y : S.Pad J (Fin 2)}

section
variable (x y)

lemma sky_whirl (z : ℍ) : sky x y z = (x.ten y).whirl (frame z) := rfl

@[simp] lemma sky_I : sky x y I = x.ten y := by
  rw [sky_whirl, coe_I, frame_I, whirl_one]

lemma dist_sky (u v : S.Pad J (Fin 2)) (z : ℍ) :
    dist (sky x y z) (sky u v z) = dist (x.ten y) (u.ten v) :=
  dist_whirl ..

lemma sky_low (u v : S.Pad J (Fin 2)) (z : ℍ) :
    sky (x.low u) (y.low v) z = (sky x y z).low (sky u v z) := by
  unfold sky
  rw [← act_low, low_ten]

lemma sky_high (u v : S.Pad J (Fin 2)) (z : ℍ) :
    sky (x.high u) (y.high v) z = (sky x y z).high (sky u v z) := by
  unfold sky
  rw [← act_high, high_ten]

lemma sky_clip (h : J' ≤ J) (z : ℍ) :
    sky (x.clip h) (y.clip h) z = (sky x y z).clip h := by
  unfold sky
  rw [← act_clip, clip_ten]

lemma sky_dilate (t : ℝ) (z : ℍ) :
    sky (x.dilate t) (y.dilate t) z = (sky x y z).dilate t := by
  unfold sky
  rw [← dilate_ten, dilate_act]

lemma act_reverse : (x.ten y).act reverse = y.bar.ten x.bar := by
  rw [reverse, ← lab_cross, act_mul (lab_det cross_unit) (by simp [rConj_det]),
    act_blockSum rConj_det rConj_det]
  exact whirl_cross_ten ..

lemma sky_reverse (z : ℍ) :
    sky y.bar x.bar z = (sky x y z).act reverse := by
  unfold sky
  have d := lab_det (unit_frame z)
  rw [← act_reverse, ← act_mul d reverse_det, ← act_mul reverse_det d,
    reverse_frame]

end

section
variable (hx : x.Node) (hy : y.Node)
include hx hy

lemma whirl_rot {p : ℂ} (h : ‖p‖ = 1) :
    (x.ten y).whirl (rot p) = x.ten y :=
  hx.whirl_diag hy (by intro i; fin_cases i <;> simp [h])

lemma sky_base (g : SL(2,ℝ)) :
    sky x y (g • I) = (x.ten y).whirl (rep g) := by
  obtain ⟨p,h,e⟩ := rep_frame g
  rw [e, whirl_mul _ (unit_frame _) (unit_rot h), whirl_rot hx hy h]
  exact sky_whirl ..

/-- Homogeneity. -/
lemma sky_smul (g : SL(2,ℝ)) (z : ℍ) :
    sky x y (g • z) = (sky x y z).whirl (rep g) := by
  obtain ⟨h,rfl⟩ := MulAction.exists_smul_eq SL(2,ℝ) I z
  rw [← mul_smul, sky_base hx hy, sky_base hx hy, rep_mul,
    whirl_mul _ (unit_rep _) (unit_rep _)]

lemma sky_scalar {p : ℂ} (hp : ‖p‖ = 1) (z : ℍ) :
    (sky x y z).whirl (diagonal (fun _ => p)) = sky x y z := by
  have eq :
      diagonal (fun _ => p) * frame z = frame z * diagonal (fun _ => p) := by
    ext i j : 2
    rw [diagonal_mul, mul_diagonal, mul_comm]
  have du : IsUnit (diagonal (fun _ : Fin 2 => p)) :=
    SqMat.diag_unit (fun _ => norm_ne_zero_iff.mp (hp.symm ▸ one_ne_zero))
  rw [sky_whirl, ← whirl_mul _ du (unit_frame z), eq, whirl_mul _ (unit_frame z) du,
    hx.whirl_diag hy (fun _ => hp)]

private lemma sky_lip_of_base {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z : ℍ, dist ((x.ten y).whirl (frame z)) (x.ten y) ≤ c * dist z I) :
    LipschitzWith ⟨c,hc⟩ (sky x y) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq SL(2,ℝ) w I
  rw [← dist_whirl _ _ (rep g), ← sky_smul hx hy, ← sky_smul hx hy,
    ← dist_smul g z w, hg, sky_I]
  exact h _

lemma sky_lip (lx : x.Local) (ly : y.Local)
    {K : ℝ} (h : x.PairSPD y K) :
    LipschitzWith ⟨256*(K+1), by linarith [h.nonneg]⟩ (sky x y) := by
  apply sky_lip_of_base hx hy
  exact fun z => (cost_frame (whirlCost hx hy lx ly h) z).trans_eq (by ring)

end

section

variable {c : ℝ} (hx : x.Node) (s : x.Speed c)

include hx

private lemma whirl_expDiag (t : ℝ) :
    (x.ten x).whirl (diagonal ![(Real.exp t : ℂ), (Real.exp (-t) : ℂ)]) =
      (x.dilate (-t)).ten (x.dilate t) := by
  rw [whirl_diag]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h (t : ℝ) : x.phase (Real.exp t : ℂ)⁻¹ = x.dilate (-t) := by
      rw [hx.phase_norm _ (by simp)]
      simp
    rw [h, h, neg_neg]
  · intro i; fin_cases i <;> simp

include s

private lemma whirl_boost {p : ℂ} (hp : ‖p‖ = 1) (t : ℝ) :
    dist ((x.ten x).whirl (boost p t)) (x.ten x) ≤ c * (2 * |t|) := by
  obtain ⟨u,hu,h⟩ := boost_diagonal hp
  have un := SqMat.unit_left hu
  rw [← hx.whirl_unitary hu, ← whirl_mul _ (isUnit_boost hp _) un, h,
    whirl_mul _ un, dist_whirl, whirl_expDiag hx]
  · apply (dist_triangle _ (x.ten (x.dilate t)) _).trans
    rw [dist_ten_right, dist_ten_left]
    exact (add_le_add (s _) (s _)).trans_eq (by rw [abs_neg]; ring)
  · exact SqMat.diag_unit (by intro i; fin_cases i <;> simp)

lemma sky_lip_diag :
    LipschitzWith ⟨c,s.nonneg⟩ (sky x x) := by
  apply sky_lip_of_base hx hx
  intro z
  obtain ⟨p,hp,e⟩ := frame_boost z
  rw [e]
  exact (whirl_boost hx s hp _).trans_eq (by rw [abs_of_nonneg (by positivity)]; ring)

end

/-! ## Symmetries for reading off heated fields -/

section

variable {f : ℍ → S.Pad J P}
variable (hs : ∀ (g : SL(2,ℝ)) z, f (g • z) = (f z).whirl (rep g))

include hs

lemma base_rot {p : ℂ} (hp : ‖p‖ = 1) :
    (f I).whirl (rot p) = f I := by
  obtain ⟨g,e,h⟩ := exists_rot p hp
  rw [← h, ← hs, e]

lemma field_base (z : ℍ) : f z = (f I).whirl (frame z) := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq SL(2,ℝ) I z
  obtain ⟨p,h,e⟩ := rep_frame g
  rw [hs, e, whirl_mul _ (unit_frame _) (unit_rot h), base_rot hs h]

lemma base_flip (h : ∀ p : ℂ, ‖p‖ = 1 → (f I).whirl (diagonal (fun _ => p)) = f I) :
    (f I).whirl (diagonal ![1,-1]) = f I := by
  have d : diagonal ![1,-1] = diagonal (fun _ => -Complex.I) * rot Complex.I := by
    rw [rot, diagonal_mul_diagonal]
    congr 1
    funext i; fin_cases i <;> simp
  rw [d, whirl_mul _ (SqMat.diag_unit (by simp)) (unit_rot Complex.norm_I),
    base_rot hs Complex.norm_I, h _ (by simp)]

end

/-! ## F change of frame -/

lemma Node.act_transport (hx : x.Node) :
    (x.ten x).act transport = x.bar.ten x := by
  obtain ⟨g,hg,e⟩ := transport_desc
  rw [e, act_mul (by simp [rConj_det]) (mat_det (SqMat.unit_left hg)),
    hx.mat_unitary hg, act_blockSum rConj_det (by simp), act_one]
  rfl

lemma sky_transport (hx : x.Node) (g : SL(2,ℝ)) :
    let y := x.act (labelSL g).val
    sky x.bar x (g • I) = (y.ten y).act transport := by
  have d : (labelSL g).val.det ≠ 0 := by rw [(labelSL g).property]; exact one_ne_zero
  dsimp only
  rw [sky_base hx.bar hx, whirl, ← act_blockSum d d, ← act_mul transport_det (by simp),
    transport_mul, act_mul (lab_det (unit_rep _)) transport_det,
    hx.act_transport]

end BSD.Ad.World.Pad

end OAI.NumberTheory.BirchSwinnertonDyer
