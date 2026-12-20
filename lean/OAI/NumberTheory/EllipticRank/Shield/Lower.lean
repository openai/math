module

public import OAI.NumberTheory.EllipticRank.Shield.Probe

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

variable [Pages z] (a : Stencil)

lemma row_rank (i) (f) {g : (t.spot a i).End}
    (h : (t.trim (a.atTime i)).comp f = g.comp (t.trim (a.atTime i))) :
    (t.row a f i).rank = ((t.P a _ .canon i).comp g).rank := by
  rw [row, ← Hom.comp_assoc, t.trim_lane, Hom.comp_assoc, h, ← Hom.comp_assoc,
    Hom.rank, Hom.range, Hom.image_comp, Hom.image_top, (t.trim_surj _).range]
  rfl

lemma scan_diag [z.G.Small a.I] (f : t.Can.End)
    (h : ∀ i, f.comp (t.P a t.s .canon i) = (t.P a t.s .canon i).comp f) :
    t.scan a f = Scale.sum (fun i => (t.row a f i).rank) := by
  rw [t.scan_rank]
  refine le_antisymm (rank_pi_le (by legal) (by legal)) ?_
  refine le_trans ?_ (le_rank_pi (m := t.P a t.s .canon)
    (by legal) (by legal) (by legal) (fun i j hij => ?_))
  · apply le_of_eq
    congr 1; funext i
    rw [row, Hom.comp_assoc, Hom.comp_assoc, h i,
      ← Hom.comp_assoc (t.P ..), t.P_idem a t.live z.valid_canon]
  · rw [row, Hom.comp_assoc, Hom.comp_assoc, h j,
      ← Hom.comp_assoc (t.P ..), t.P_zero a t.live z.valid_canon hij.ne]
    ext; simp

abbrev weight (i) := z.G.res (density (t.tile a i))

omit [Pages z] in
lemma density_bounds (i) : 0 ≤ density (t.tile a i) ∧ density (t.tile a i) ≤ 1 := by
  have ne := z.nonempty
  generalize t.tile a i = c
  standardize with ne
  constructor
  · exact div_nonneg (Finset.sum_nonneg (by intros; split <;> norm_num)) (by positivity)
  · apply (div_le_one (by positivity)).mpr
    simpa using (Finset.sum_le_sum (g := fun _ => 1) (s := Finset.univ)
      (f := fun j => if c j then (1:ℝ) else 0) (by intros; split <;> norm_num))

omit [Pages z] in
@[legal] lemma legal_weight : Legal (t.weight a) := z.G.legal_res_of_mod (by legal) (fun i => by trop [t.density_bounds a i])

omit [Pages z] in
lemma legal_out_mu : Legal (fun i => z.G.res (t.out a i).mu) :=
  z.G.legal_res_of_mod (by legal) (fun i => by
    have h : z.Live (t.out a i) := t.cut_live _
    trop)

variable [z.G.Small a.I]

lemma vol_formula (hz : Thin z) :
    t.vol a = Scale.sum (fun i =>
      (z.B * z.unit) * z.G.res (t.out a i).mu * t.weight a i) := by
  rw [vol,t.scan_diag]
  · congr 1; funext i
    rw [t.row_rank a i 1 (g := Hom.id _) (by ext; simp), Hom.comp_id,
      t.proj_rank (t.cut_live _) z.valid_canon hz, (t.free_can (t.cut_le _)).dim,
      ← mul_assoc]
  · intro; ext; simp

lemma cost_sum : t.cost a = Scale.sum (fun i =>
    ((t.P a (t.out a i) .canon i).comp (t.walk _)).rank) := by
  rw [cost, t.scan_diag a _ (fun _ => t.walk_lane le_rfl _)]
  congr 1; funext i
  exact t.row_rank a i _ (z.resY_powY t.live t.has z.valid_canon (t.cut_le _) _)

lemma cost_formula (hz : Thin z) :
    t.cost a = z.unit * Scale.sum (fun i =>
      (z.B * z.G.res (t.out a i).mu - z.G.res (z.fare t.p t.steps * (t.out a i).nu))
       * t.weight a i) := by
  rw [t.cost_sum, ← Scale.sum_mul]
  · congr 1; funext i
    have h : t.out a i ≤ t.s := t.cut_le _
    rw [t.proj_rank_comp (t.live.mono h) z.valid_canon hz _
      (fun _ => (t.walk_lane h _).symm), Hom.rank,
      z.dim_powY (t.live.mono h) t.has z.valid_canon t.load_steps, mul_assoc]
  · have nu : Legal (fun i => z.G.res (z.fare t.p t.steps * (t.out a i).nu)) :=
      z.G.legal_res_of_mod (by legal) (fun i => by
        have h : z.Live (t.out a i) := t.cut_live _
        trop [t.has,t.load_steps])
    exact (show ∀ μ ν : a.I → z.G.R, Legal μ → Legal ν →
      Legal (fun i => (z.B * μ i - ν i) * t.weight a i) by intros; legal)
      _ _ (t.legal_out_mu a) nu

omit [z.G.Small a.I] in
lemma row_gated (i) :
    t.row a (t.gated t.s) i =
      (t.P a (t.out a i) .canon i).comp
        ((t.lane _ .canon t.B).comp ((t.tilt (t.out a i)).comp (t.trim (a.atTime i)))) := by
  rw [row, gated, ← Hom.comp_assoc, t.trim_lane, Hom.comp_assoc,
    ← Hom.comp_assoc (t.trim _), t.trim_lane, Hom.comp_assoc, t.trim_tilt]

lemma gated_zero {i j : a.I} (h : hval i ≤ hval j) (x : t.Can.El ⊤) :
    (t.row a (t.gated t.s) i).comp (t.P a t.s .canon j) x = 0 ↔
      ((t.P a (t.out a i) .canon i).comp (t.P a _ .canon j))
        (t.tilt (t.out a i) (t.trim (a.atTime i) x)) = 0 := by
  have lt : t.out a i ≤ t.s := t.cut_le _
  rw [t.row_gated, Hom.comp_assoc, Hom.comp_assoc, Hom.comp_assoc, t.trim_lane,
    ← Hom.comp_assoc (t.tilt _), t.tilt_proj lt]
  simp only [Hom.comp_apply]
  apply t.B_diag (t.live.mono lt) z.valid_canon a
  intro k hk
  rw [← Hom.comp_apply, t.P_zero a (t.live.mono lt) z.valid_canon (hk.trans_le h).ne]
  simp

lemma fee_lower : t.cost a ≤ t.fee a := by
  rw [cost_sum, fee, t.scan_rank]
  refine le_trans ?_ (le_rank_pi (m := t.P a t.s .canon)
    (by legal) (by legal) (by legal) (fun i j h => ?_))
  swap
  · ext x
    simp only [Hom.zero_apply, t.gated_zero a h.le,
      t.P_zero a (t.cut_live _) z.valid_canon h.ne]
  refine Scale.sum_mono (by legal) (by legal) (fun i => (t.tilt_proj_rank (t.cut_le _) _).trans ?_)
  rw [← t.row_rank a _ _ (t.trim_tilt _)]
  apply le_of_eq
  suffices (t.row a (t.tilt t.s) i).ker =
      ((t.row a (t.gated t.s) i).comp (t.P a t.s .canon i)).ker by
    apply add_left_cancel (a := (t.row a (t.tilt t.s) i).ker.dim)
    rw [ker_rank, this, ker_rank]
  ext
  rw [Hom.mem_ker, Hom.mem_ker, t.gated_zero a le_rfl,
    t.P_idem a (t.cut_live _) z.valid_canon, row, ← Hom.comp_assoc,
    t.trim_lane, Hom.comp_assoc, t.trim_tilt]
  simp only [Hom.comp_apply]
