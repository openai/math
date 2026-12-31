module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.YFog
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub.Wave

/-!
# Local Hilbert projection and penalty (V.D10–12)

The splitter chooses, per spot, a two-field preimage with essentially
minimal sum-of-two-level Sobolev costs. Kernel projection on the underlying
square-summable arrays. The same costs then glue by mismatch; trace
upgrade adds the Y-bounds we didn't explicitly minimize.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

open Cyl Micro
open Gauge
open scoped ContDiff

namespace Min

/-! ## Underlying Hilbert spaces -/

theorem minimizes {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (h : IsClosed (L.ker : Set E)) :
    ∃ R : F →ₗ[ℝ] E, ∀ x, L (R (L x)) = L x ∧ ‖R (L x)‖ ≤ ‖x‖ := by
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩))
  obtain ⟨r, hr⟩ := s.exists_extend
  have sec (x : E) : L (r (L x)) = L x := by
    rw [← hr] at hs
    exact congrArg Subtype.val (LinearMap.congr_fun hs (L.rangeRestrict x))
  let : CompleteSpace L.ker := h.completeSpace_coe
  let P := L.kerᗮ.starProjection
  refine ⟨P.toLinearMap ∘ₗ r, fun x => ?_⟩
  have hz : P (r (L x) - x) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (LinearMap.mem_ker.mpr (by rw [map_sub, sec, sub_self]))
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    sub_eq_zero.mp ((map_sub P ..).symm.trans hz)]
  refine ⟨?_, Submodule.norm_starProjection_apply_le ..⟩
  have hz' : L (L.ker.starProjection x) = 0 := L.ker.orthogonalProjectionOnto x |>.property
  dsimp [P]
  rw [Submodule.starProjection_orthogonal_val, map_sub, hz', sub_zero]

abbrev Z (I : Type) : Type := lp (fun _ : I => ℂ) 2

section
variable {I : Type}

def unZ : Z I →ₗ[ℂ] Arr I where
  toFun z := z.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ball_unZ (z : Z I) (r : ℝ) : Ball 1 (unZ z) r ↔ ‖z‖ ≤ r := by
  have e : HasSum (fun i => ((1 : Wt I) i * ‖unZ z i‖)^2) (‖z‖^2) := by
    simpa using! lp.hasSum_norm (by norm_num) z
  rw [ball_iff_energy e]
  exact ⟨fun h => (sq_le_sq₀ (norm_nonneg _) h.1).mp h.2,
    fun h => ⟨(norm_nonneg _).trans h, pow_le_pow_left₀ (norm_nonneg _) h 2⟩⟩

def fromZ (w : Wt I) : Z I →ₗ[ℂ] Arr I := weightOp w⁻¹ ∘ₗ unZ

theorem fromZ_ball (w : Wt I) (z : Z I) : Ball w (fromZ w z) ‖z‖ := by
  rw [fromZ, LinearMap.comp_apply, ball_weightOp_iff, mul_inv_cancel, ball_unZ]

theorem exists_fromZ {w : Wt I} {x : Arr I} {r : ℝ} (h : Ball w x r) :
    ∃ z : Z I, fromZ w z = x ∧ ‖z‖ ≤ r := by
  have m : Memℓp (weightOp w x) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using h.weight.fits.summable_sq
  exact ⟨⟨_, m⟩, weightOp_inv_cancel_left w x, (ball_unZ ..).mp h.weight⟩

end

/-! ## Encoding two tor Sobolev costs -/

abbrev Idx := Λ 4 × Fin 10
abbrev H := Z Idx

def Cost (w s k : ℝ) (f : Tensor) (a : ℝ) : Prop :=
  TorBall (sob s) f a ∧ TorBall (sob k) f (w*a)

variable {w s k a b : ℝ} {f : Tensor}

theorem Cost.raise (hw : 0 < w) (h : Cost w s k f a) (hab : a ≤ b) :
    Cost w s k f b :=
  ⟨h.1.mono hab, h.2.mono (by gcongr)⟩

def high (hw : 0 < w) (k : ℝ) : Wt Idx :=
  ⟨fun i => w⁻¹ * vsob k i, fun i => mul_pos (inv_pos.mpr hw) ((vsob k).pos i)⟩

def weight (hw : 0 < w) (s k : ℝ) : Wt Idx :=
  vsob s ⊔ high hw k

def unzip (hw : 0 < w) (s k : ℝ) : H →ₗ[ℝ] Tensor :=
  (rv.toLinearMap.compLeft _) ∘ₗ (vsynth ∘ₗ fromZ (weight hw s k)).restrictScalars ℝ

theorem cv_le : ‖cv (n:=10)‖ ≤ 1 := by
  refine cv.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.norm_real _).trans_le (norm_le_pi_norm x i)

theorem rv_le : ‖rv (n:=10)‖ ≤ 1 := by
  refine rv.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.abs_re_le_norm _).trans (norm_le_pi_norm x i)

theorem unzip_cost (hw : 0 < w) (s : ℝ) (hk : 2 < k) (x : H) :
    Cost w s k (unzip hw s k x) ‖x‖ := by
  let c := fromZ (weight hw s k) x
  have hb := fromZ_ball (weight hw s k) x
  have hi : Ball (vsob k) c (w * ‖x‖) :=
    (hb.wmono le_sup_right).wmono_mul hw.le fun i =>
      (mul_inv_cancel_left₀ hw.ne' _).ge
  have hk' : (↑(4:ℕ):ℝ)/2 < k := by norm_num; exact hk
  have ht := hi.tor_vsynth hk'
  have lo : Ball (vsob s) (vanalyze (vsynth c)) ‖x‖ :=
    (vanalyze_vsynth' (hi.fits.summable_vsob hk')).symm ▸ hb.wmono le_sup_left
  exact ⟨(lo.torBall_vsob ht.per ht.continuous).contract rv_le, ht.contract rv_le⟩

theorem Cost.zip (hw : 0 < w) (hk : 2 < k) (h : Cost w s k f a) :
    ∃ x : H, unzip hw s k x = f ∧ ‖x‖ ≤ 40*a := by
  have lo := h.1.contract cv_le
  have hi := (h.2.contract cv_le).vanalyze_sob
  have hb : Ball (weight hw s k) (vanalyze (fun x => cv (f x))) (40*a) := by
    refine (lo.vanalyze_sob.sup (hi.wmono_mul (inv_nonneg.mpr hw.le) (fun _ => le_rfl))).mono ?_
    norm_num
    field_simp
    linarith
  obtain ⟨x, hx, hn⟩ := exists_fromZ hb
  refine ⟨x, ?_, hn⟩
  change rv ∘ vsynth (fromZ _ _) = _
  rw [hx, vsynth_vanalyze lo.per lo.continuous (hi.fits.summable_vsob (by norm_num; exact hk))]
  rfl

/-! ## Forcing map is continuous linear into pointwise topology -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Maps (w k : ℝ) (L : E →ₗ[ℝ] Tensor) : Prop :=
  ∀ x, TorBall (sob k) (L x) (w * ‖x‖)

namespace Maps

variable {L : E →ₗ[ℝ] Tensor} (h : Maps w k L)
include h

def evL (h : Maps w k L) (hk : 2 < k) (z : V 4) : E →L[ℝ] V 10 :=
  ((LinearMap.proj z) ∘ₗ L).mkContinuous (embedC 4 k * w) fun x =>
    mul_assoc (embedC 4 k) w ‖x‖ ▸ (h x).norm_le_sob (by norm_num; exact hk) z

theorem cd (hk : 3 < k) (x : E) : ContDiff ℝ 1 (L x) :=
  (h x).contDiff (k:=1) (by push_cast; linarith)

theorem diff (hk : 3 < k) (x : E) : Differentiable ℝ (L x) :=
  (h.cd hk x).differentiable one_ne_zero

def der (h : Maps w k L) (hk : 3 < k) (i : Fin 4) : E →ₗ[ℝ] Tensor where
  toFun x := pd i (L x)
  map_add' x y := funext fun z => by
    rw [map_add, pd_add (h.diff hk x z) (h.diff hk y z)]; rfl
  map_smul' c x := funext fun _ => by rw [map_smul, pd_const_smul]; rfl

theorem maps_der (hk : 3 < k) (i : Fin 4) : Maps w (k-1) (h.der hk i) :=
  fun x => (h x).pd_lower (h.cd hk x) i

open Matrix ContinuousLinearMap in
theorem modelL (hk : 4 < k) (p : Scene) :
    ∃ M : E →L[ℝ] Tensor, ∀ x, M x = model p (L x) := by
  have hj := h.maps_der (by linarith)
  have hk' : 3 < k-1 := by linarith
  refine ⟨pi fun z => ∑ i, ∑ j, (topL p i j z).mulVecLin.toContinuousLinearMap.comp
    (ρ z • (pd i ρ z • (hj j).evL (by linarith) z +
           ρ z • ((hj j).maps_der hk' i).evL (by linarith) z)), fun x => ?_⟩
  funext z
  simp only [model, Finset.sum_apply, pi_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have diff_j : DifferentiableAt ℝ (pd j (L x)) z := (hj j).diff hk' x z
  change _ = topL p i j z *ᵥ (ρ z • pd i (ρ • pd j (L x)) z)
  rw [pd_smul (ρ_cd.differentiable (by decide) z) diff_j]
  rfl

end Maps
end

/-! ## Local solver -/

abbrev Hub := WithLp 2 (H × H)

open WithLp

def highL (hw : 0 < w) (s k : ℝ) : Hub →ₗ[ℝ] Tensor :=
  unzip hw (s+1) (k+1) ∘ₗ fstₗ ..

def lowL (hw : 0 < w) (s k : ℝ) : Hub →ₗ[ℝ] Tensor :=
  unzip hw s k ∘ₗ sndₗ ..

def Paired (w s k : ℝ) (p : Scene) (f v : Tensor) (a : ℝ) : Prop :=
  Cost w (s+1) (k+1) v a ∧ Cost w s k (f - model p v) a

def Solves (w s k : ℝ) (p : Scene) (T : Tensor →ₗ[ℝ] Tensor) : Prop :=
  ∀ f v a, Paired w s k p f v a → Paired w s k p f (T f) (80*a)

theorem high_cost (hw : 0 < w) (s : ℝ) (hk : 4 < k) (x : Hub) :
    Cost w (s+1) (k+1) (highL hw s k x) ‖x‖ :=
  (unzip_cost hw _ (show 2 < k+1 by linarith) x.fst).raise hw (norm_fst_le ..)

theorem low_cost (hw : 0 < w) (s : ℝ) (hk : 4 < k) (x : Hub) :
    Cost w s k (lowL hw s k x) ‖x‖ :=
  (unzip_cost hw _ (show 2 < k by linarith) x.snd).raise hw (norm_snd_le ..)

theorem to_pair (hw : 0 < w) (hk : 4 < k) {p : Scene} {v : Tensor}
    (h : Paired w s k p f v a) :
    ∃ x : Hub, model p (highL hw s k x) + lowL hw s k x = f ∧ ‖x‖ ≤ 80*a := by
  obtain ⟨y, hy, by'⟩ := h.1.zip hw (by linarith)
  obtain ⟨z, hz, bz⟩ := h.2.zip hw (by linarith)
  refine ⟨toLp _ (y,z), ?_, ?_⟩
  · change model p (unzip _ _ _ y) + unzip _ _ _ z = _
    rw [hy, hz, add_sub_cancel]
  · rw [show (y, z) = (y,0) + (0,z) by simp, toLp_add]
    refine (norm_add_le ..).trans ?_
    rw [norm_toLp_fst, norm_toLp_snd, show 80*a = 40*a+40*a by ring]
    exact add_le_add by' bz

theorem forcing (hw : 0 < w) (s : ℝ) (hk : 4 < k) (p : Scene) :
    ∃ L : Hub →L[ℝ] Tensor, ∀ x,
      L x = model p (highL hw s k x) + lowL hw s k x := by
  have hh : Maps w (k+1) (highL hw s k) := fun x => (high_cost hw s hk x).2
  have hl : Maps w k (lowL hw s k) := fun x => (low_cost hw s hk x).2
  obtain ⟨M, hM⟩ := hh.modelL (by linarith) p
  refine ⟨M + ContinuousLinearMap.pi (hl.evL (by linarith)), fun x => ?_⟩
  rw [← hM]
  rfl

theorem solvable (hw : 0 < w) (s : ℝ) (hk : 4 < k) (p : Scene) :
    ∃ T, Solves w s k p T := by
  obtain ⟨L,hL⟩ := forcing hw s hk p
  obtain ⟨R,hR⟩ := minimizes L.toLinearMap L.isClosed_ker
  refine ⟨highL hw s k ∘ₗ R, fun f v a h => ?_⟩
  obtain ⟨x,hx,hb⟩ := to_pair hw hk h
  rw [← hL] at hx
  subst f
  obtain ⟨hl,hr⟩ := hR x
  have hr' : ‖R (L x)‖ ≤ 80*a := hr.trans hb
  have e : L x - model p (highL hw s k (R (L x))) = lowL hw s k (R (L x)) :=
    sub_eq_of_eq_add' ((hl.symm.trans (hL _)))
  rw [LinearMap.comp_apply, Paired, e]
  exact ⟨(high_cost hw s hk _).raise hw hr', (low_cost hw s hk _).raise hw hr'⟩

def solve (w s k : ℝ) (p : Scene) : Tensor →ₗ[ℝ] Tensor :=
  Classical.epsilon (Solves w s k p)

theorem solves_solve (hw : 0 < w) (s : ℝ) (hk : 4 < k) (p : Scene) :
    Solves w s k p (solve w s k p) :=
  Classical.epsilon_spec (solvable hw s hk p)

end Min

/-! ## Global projector -/

namespace Min

def localSolve (n : ℝ) (k : ℕ) (d : Core) (j : ℤ) : Tensor →ₗ[ℝ] Tensor :=
  solve (n^(k - sExp)) sExp k (frame d j)

def projector (n : ℝ) (k : ℕ) (d : Core) : Tensor →ₗ[ℝ] Tensor :=
  putSpots ∘ₗ LinearMap.pi fun j => localSolve n k d j ∘ₗ spot j

theorem projector_scroll (n : ℝ) (k : ℕ) (d : Core) (f : Tensor) (i : ℤ) :
    projector n k (scroll i d) (scroll i f) = scroll i (projector n k d f) := by
  change putSpots (fun j => localSolve n k (scroll i d) j (spot j (recenter i f))) =
    recenter i (putSpots (fun j => localSolve n k d j (spot j f)))
  simp only [spot_recenter, localSolve, recenter_putSpots, frame_scroll, add_comm i]

def torPair (s : ℝ) : Gauge (Tensor × Tensor) :=
  (hTor (s+1)).prod (hTor s)

def torBoth (w s k : ℝ) : Gauge (Tensor × Tensor) :=
  (torPair s).both (allow w (torPair k))

theorem paired {w s k a : ℝ} {p : Scene} {f v : Tensor} (hw : 0 < w) :
    torBoth w s k (v, f - model p v) a ↔ Paired w s k p f v a :=
  (and_congr_right' (allow_ball ((torGauge_valid _).prod (torGauge_valid _)) hw)).trans
    and_and_and_comm

variable [Freq]
local notation "N" => Freq.N

def Feasible (s : ℝ) (p : Hy Scene) (f v : Hy Tensor) (A : Hy ℝ) :=
  v ≲g[subpow, hTor (s+1)] A ∧ f - model p v ≲g[subpow, hTor s] A

variable {p : Hy Scene} {f v : Hy Tensor} {A : Hy ℝ}

theorem feasible_iff {w : Hy ℝ} {s k : ℝ} (hw : Ev (0 < w)) :
    (v, f - model p v) ≲g[subpow, torBoth w s k] A ↔
      Feasible s p f v A ∧ Feasible k p f v (w*A) :=
  ((prod_evValid vt vt).both_iff (allow_evValid (prod_evValid vt vt))).trans
    (and_congr (vt.prod_iff vt) ((gbound_allow (prod_evValid vt vt) hw).trans (vt.prod_iff vt)))

theorem feasible_solve {w : Hy ℝ} {s k : ℝ} (hw : Ev (0 < w)) (hk : 4 < k)
    (hs : Feasible s p f v A) (hh : Feasible k p f v (w*A)) :
    Feasible s p f (solve w s k p f) A ∧ Feasible k p f (solve w s k p f) (w*A) := by
  obtain ⟨b,hb,h⟩ := (feasible_iff hw).mpr ⟨hs, hh⟩
  refine (feasible_iff hw).mp ⟨80*b, ?_, by fgrow [h]⟩
  filter_upwards [hw, hb] with _ hw hb using
    (paired hw).mpr (solves_solve hw s hk p f v b ((paired hw).mp hb))

variable {d : Hy Core}

def Global (s : ℝ) (d : Hy Core) (f v : Hy Tensor) (A : Hy ℝ) :=
  v ≲g[subpow, hLoc (s+1)] A ∧ f - lhs d v ≲g[subpow, hLoc s] A

variable [Later] [TorBoxAPI] [DilationAPI] {s : ℝ}

theorem Global.feasible (h : Global s d f v A) (hd : Background d)
    (hc : Ev (IsCd 2 v)) (j : Hy ℤ) :
    Feasible s (frame d j) (spot j f) (spot j v) A :=
  ⟨h.1.loc_spot j, (vt.add (h.2.loc_spot j) (mismatch hd h.1 hc j)).congr
    (.of_forall (by intro; rw [map_sub, sub_add_sub_cancel]))⟩

theorem put {u : Hy (ℤ → Tensor)} (hd : Background d) (hf : Ev (f 0 = 0))
    (h : ∀ j : Hy ℤ, Feasible s (frame d j) (spot j f) (u j) A)
    (hc : Ev (∀ j, ContDiff ℝ 2 (u j))) :
    Global s d f (putSpots u) A := by
  let e : Hy (ℤ → Tensor) := (fun j => spot j f) - fun j => model (frame d j) (u j)
  have he := loc_put (g := e) fun j => (h j).2
  refine ⟨loc_put (fun j => (h j).1), (hLoc_evValid.sub he
    (mismatch_put hd (fun j => (h j).1) hc)).congr (hf.mono fun hf => ?_)⟩
  simp only [e, map_sub, putSpots_spot hf, sub_sub_sub_cancel_right]

end Min

open Dub.Min

section

variable [Freq]
local notation "N" => Freq.N

def Suits (k : ℕ) (d : Hy Core) (f v : Hy Tensor) (A : Hy ℝ) :=
  v ≲g[subpow, metricG N k] A ∧ f - lhs d v ≲g[subpow, plusG N k] A

variable {k : ℕ} {d : Hy Core} {f v : Hy Tensor} {A : Hy ℝ}

theorem suits_iff :
    Suits k d f v A ↔ Global sExp d f v A ∧ Global k d f v (N^(k-sExp)*A) :=
  (and_congr (gbound_metricG Freq.huge.pos) (gbound_twoG Freq.huge.pos)).trans and_and_and_comm

theorem suits_projector [Later] [TorBoxAPI] [DilationAPI]
    (hd : Background d) (hk : 4 < k) (h : Suits k d f v A) :
    Suits k d f (projector N k d f) A := by
  obtain ⟨hs,hh⟩ := suits_iff.mp h
  have hk' : (4 : ℝ) < k := by exact_mod_cast hk
  have hc : Ev (IsCd 2 v) :=
    (cd_jet.mp (hh.1.loc_cd (k := 2) (by push_cast; linarith))).1
  have hf : Ev (f 0 = 0) :=
    hs.2.mem.mono fun ⟨_,h⟩ => by simpa [lhs_origin] using h.1
  let u : Hy (ℤ → Tensor) := fun j => localSolve N k d j (spot j f)
  have hu (j : Hy ℤ) :
      Feasible sExp (frame d j) (spot j f) (u j) A ∧
      Feasible k (frame d j) (spot j f) (u j) (N^(k-sExp)*A) :=
    feasible_solve (Freq.huge.pos.mono fun h => by positivity) hk'
      (hs.feasible hd hc j) (hh.feasible hd hc j)
  have ct : Ev (∀ j, ContDiff ℝ 2 (u j)) :=
    ev_forall.mpr fun j => (hu j).2.1.tor_cd (k:=2) (by push_cast; linarith)
  exact suits_iff.mpr ⟨put hd hf (fun j => (hu j).1) ct, put hd hf (fun j => (hu j).2) ct⟩

/-! ## Penalty

We test the projected split in the final gauges. This gives a single
internal gauge; in particular subpower-many summands can be paid
uniformly. We certify primitive bounds via witness splits, using
trace upgrade to compare witness with projection.
-/

def select (n : ℝ) (t : Tune) (d : Core) : Tensor →ₗ[ℝ] Tensor :=
  projector n (4+t.k) d

def toll (n : ℝ) (t : Tune) (d : Core) : Gauge Tensor :=
  allow (n ^ (t.δ/4))
    (((vG n t.beta d t.k).prod (plusG n t.k)).pull
      fun f => (select n t d f, f - lhs d (select n t d f)))

variable {t : Tune}

theorem toll_valid : EvValid (toll N t d) :=
  .of_forall (allow_valid ((vG_valid.prod twoG_valid).pull
    (fun _ _ => by rw [map_add, lhs_add, add_sub_add_comm]; rfl)
    (fun _ _ => by rw [map_smul, lhs_smul, ← smul_sub]; rfl)))

local notation "loss" => N ^ (t.δ/4)

theorem toll_iff :
    f ≲g[subpow, toll N t d] A ↔
      select N t d f ≲g[subpow, vG N t.beta d t.k] loss*A ∧
      f - lhs d (select N t d f) ≲g[subpow, plusG N t.k] loss*A := by
  refine (gbound_allow (.of_forall ((vG_valid.prod twoG_valid).pull
    (fun _ _ => by rw [map_add, lhs_add, add_sub_add_comm]; rfl)
    (fun _ _ => by rw [map_smul, lhs_smul, ← smul_sub]; rfl)))
    (Freq.huge.pos.mono fun h => by positivity)).trans ?_
  exact vG_evValid.prod_iff twoG_evValid

theorem clean_sub {u : Hy Tensor} (hu : Suits k d f u A) (hv : Suits k d f v A) :
    Clean d k (u-v) A :=
  ⟨twoG_evValid.sub hu.1 hv.1, (twoG_evValid.sub hv.2 hu.2).congr (.of_forall (by
    intro
    rw [sub_sub_sub_cancel_left, sub_eq_iff_eq_add, ← lhs_add, sub_add_cancel]))⟩

variable {C : Hy Calendar}

section
variable [Later] [TraceAPI] (hc : Calendar.Good C) (ht : t.Good) (hd : Ev (d ∈ C.K))
include hc ht hd

theorem clean_v (h : Clean d (4+t.k) v A) :
    v ≲g[subpow, vG N t.beta d t.k] A := by
  have hk := ht.top_run.big
  obtain ⟨ha, hb⟩ := TraceAPI.upgrade hc hd (by omega) h
  exact (gbound_vG Freq.huge.pos).mpr
    ⟨ha.map (.of_forall fun _ => scC_mono (by unfold midLevel; omega)), hb _,
      h.metric.trans (by dgrow [ht.powers])⟩

variable [TorBoxAPI] [DilationAPI]

theorem certify (hs : Suits (4+t.k) d f v (loss*A))
    (hv : v ≲g[subpow, vG N t.beta d t.k] loss*A) :
    f ≲g[subpow, toll N t d] A := by
  have hp := suits_projector (hc.bg hd) (by have := ht.kpos; omega) hs
  refine toll_iff.mpr ⟨?_, hp.2.map (Freq.huge.pos.mono fun h _ =>
    twoG_mono h (sExp_le ht.kpos) (Nat.cast_le.mpr (by omega)))⟩
  simpa only [sub_add_cancel, select] using vG_evValid.add (clean_v hc ht hd (clean_sub hp hs)) hv

theorem certify_zero (h : f ≲g[subpow, plusG N (4+t.k)] loss*A) :
    f ≲g[subpow, toll N t d] A :=
  certify hc ht hd ⟨twoG_evValid.zero, by simpa only [lhs_zero, sub_zero]⟩ vG_evValid.zero

end

local notation "k₊" => (4 + t.k : ℕ)

variable {p q : Hy ℝ}

theorem rpow_fee (ht : t.Good) (hb : q ≲ₛ cropFreq N t.beta)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ k₊) :
    q^a ≲ₛ N^a * loss := by
  have h : (1 + 10*t.beta) * a ≤ a + t.δ/4 := by
    push_cast at hu
    linarith only [mul_le_mul_of_nonneg_left hu ht.beta_pos.le, ht.beta_le,
      ht.beta_k, ht.δ_pos]
  refine (hb.rpow (Budget.subpow_powers ..) (.const _) (.of_forall ha)
    (ht.crop_cut.pos.mono le_of_lt)).trans ?_
  exact .of_le (ht.crop_cut.pos.mono fun h => by positivity)
    (Freq.huge.one_lt.mono fun hx => by
      rw [cropFreq, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hx.le h)

variable [PacketAPI] {α : Prop}

omit [PacketAPI] in
theorem slip_slice (h : CSlip α q f A) :
    f ≲g[subpow, sliceG] A :=
  of_cslice h.slice (reg_cd0 h.bundle.low.reg)

theorem slip_spec (h : CSlip α q f A) {s : ℝ} (hs : 0 ≤ s) :
    f ≲g[subpow, hLoc s] q^s*A :=
  loc_spectral h.scale h.tame (slip_slice h) h.bundle.low (.inl hs)

theorem slip_two (ht : t.Good) {s u : ℝ}
    (hb : q ≲ₛ cropFreq N t.beta) (h : CSlip α q f (A*q^(-s)))
    (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u-s ≤ k₊) :
    f ≲g[subpow, twoG N s u] loss*A := by
  have hq := h.scale.pos
  refine (gbound_twoG Freq.huge.pos).mpr
    ⟨(slip_spec h hs).trans (by dgrow [ht.powers, hq]),
     (slip_spec h (hs.trans hsu)).trans ?_⟩
  dgrow [freq_hints, hq, rpow_fee ht hb (by linarith) hu]

theorem slip_direct (ht : t.Good) (hb : q ≲ₛ cropFreq N t.beta)
    (h : CSlip α q f (A*q^(-sExp))) :
    f ≲g[subpow, plusG N k₊] loss*A :=
  slip_two ht hb h (by norm_num [sExp]) (sExp_le (by omega))
    (sub_le_self _ (by norm_num [sExp]))

theorem slip_metric (ht : t.Good) (hb : q ≲ₛ cropFreq N t.beta)
    (h : CSlip α q f (A*q^(-1-sExp))) :
    f ≲g[subpow, metricG N k₊] loss*A := by
  rw [show -1-sExp = -(sExp+1) by ring] at h
  refine slip_two ht hb h (by norm_num [sExp]) (by gcongr; exact sExp_le (by omega)) ?_
  unfold sExp
  linarith

theorem slip_grade [DilationAPI] (ht : t.Good) (h : CSlip α N f A)
    (hr : ∀ i, CSlip α N (rpd i f) A) :
    f ≲g[subpow, plusG N k₊] loss*A := by
  have hc : Ev (IsCd 1 f) :=
    reg_cd ((slip_spec h (show 0 ≤ (4:ℝ) by norm_num)).loc_cd (k:=1) (by norm_num))
  have gain (s : ℝ) (hs : 0 ≤ s) :=
    (slip_spec h hs).loc_of_rpd hc (fun i => slip_spec (hr i) hs)
  refine (gbound_twoG Freq.huge.pos).mpr
    ⟨((gain 0 le_rfl).loc_of_le (by norm_num [sExp])).trans (by dgrow [ht.powers]), ?_⟩
  refine ((gain (k₊-1) (by push_cast; linarith)).loc_of_le (by linarith)).trans ?_
  dgrow [ht.powers]

theorem slip_jet (ht : t.Good) (hq : High q) (hb : q ≲ₛ cropFreq N t.beta)
    (h : CSlip α q f (A*q^(-1-sExp))) :
    f ≲g[subpow, scC N (midLevel t.k)] loss*A := by
  have lb : Ev (1 ≤ q) :=
    ((huge_abs hq.large).one_lt.and hq.pos).mono fun ⟨h,g⟩ => (abs_of_pos g ▸ h.le)
  have nice : CNice subpow q A f := h.stamp.nice.mono (by dgrow [hq.lower,hq.pos])
  refine (gbound_scC Freq.huge.pos).mpr fun j hj =>
    ((gbound_scC hq.pos).mp (nice.scC lb j) j le_rfl).trans ?_
  unfold midLevel at hj
  have hk := ht.top_run.big
  have hj' : (j : ℝ) ≤ k₊ := Nat.cast_le.mpr (by omega)
  have hp := rpow_fee ht hb (by positivity) hj'
  simp only [Real.rpow_natCast] at hp
  simpa only [mul_assoc] using hp.mul (.refl A)

variable [LPAPI] [BridgeAPI] [Later]

theorem slip_lp (hp : Scale p) (h : CSlip α q f A)
    {B : Hy ℝ} (hB : Tame B) (hcost : p ≲ₛ q → (α → q ≲ₛ p) → A ≲ₛ B) :
    cLP p f ≲g[subpow, sliceG] B := by
  have hl := h.cLP hp
  by_cases hit : p ≲ₛ q ∧ (α → q ≲ₛ p)
  · exact (slip_slice hl).trans (hcost hit.1 hit.2)
  · exact slip_slice ((CSlip.zero (α:=True) hp hB).fuzz hl.bundle.low.reg
      (h.bundle.cLP_fuzz h.scale hp hit).symm)

variable [TraceAPI]

theorem slip_slot (hc : Calendar.Good C) (hd : Ev (d ∈ C.K)) (hA : Tame A)
    (hf : CSlip True q f (A*q^dExp))
    (hv : CSlip False q v (A*q^(-1-sExp)))
    (he : CSlip False q (f - lhs d v) (A*q^(-sExp))) (B : Hy ℝ) :
    (fun j => clip B j v) ≲g[subpow, slotsG N d] A := by
  have hq := hf.scale
  refine gbound_slotsG.mpr fun j hj => ?_
  by_cases hj' : Ev (dyFreq j ≤ B)
  swap
  · exact slotG_evValid.zero.congr ((ev_not.mpr hj').mono fun h => by simp [clip,h])
  have hp := dy_scale hj
  suffices cLP (dyFreq j) v ≲g[subpow, slotG d (dyFreq j)] A from
    this.congr (hj'.mono fun h => by simp [clip,h])
  refine (gbound_slotG hp.pos).mpr ⟨slip_lp hp hv
    ((hp.tame.rpow_posBase hp.pos _).mul hA)
    (fun h _ => by dgrow [hq.pos, hp.pos, h]), ?_⟩
  have norm : v ≲g[subpow, hLoc (sExp+1)] A :=
    (slip_spec hv (by norm_num [sExp])).trans (by dgrow [hq.pos])
  have reg := ((slip_spec hv (show 0 ≤ (15:ℝ) by norm_num)).loc_cd (k:=12) (by norm_num)).mem
  have co := TraceAPI.commutator (i:=j) hc hd reg norm
  have tame := (hp.tame.rpow_posBase hp.pos dExp).mul hA
  have c1 := slip_lp hp hf tame (fun _ h => by dgrow [h trivial, hq.pos, hp.pos])
  have c2 := slip_lp hp he tame (fun _ _ => by dgrow [hq.pos, hp.pos, hq.lower, hp.lower])
  refine (vs.add (co.trans ?_) (vs.sub c1 c2)).congr (.of_forall ?_)
  · dgrow [hp.lower, hp.pos]
  · intro
    rw [map_sub, sub_sub_cancel, sub_add_cancel]

variable [TorBoxAPI] [DilationAPI]

theorem slip_certify (hc : Calendar.Good C) (ht : t.Good) (hd : Ev (d ∈ C.K))
    (hq : High q) (hb : q ≲ₛ cropFreq N t.beta) (hA : Tame A)
    (hf : CSlip True q f (A*q^dExp))
    (hv : CSlip False q v (A*q^(-1-sExp)))
    (he : CSlip False q (f - lhs d v) (A*q^(-sExp))) :
    f ≲g[subpow, toll N t d] A := by
  have hm := slip_metric ht hb hv
  exact certify hc ht hd ⟨hm, slip_direct ht hb he⟩ ((gbound_vG Freq.huge.pos).mpr
    ⟨slip_jet ht hq hb hv, (slip_slot hc hd hA hf hv he _).trans (by dgrow [ht.powers]),
      hm.trans (by dgrow [ht.powers])⟩)

def ticket (hc : Calendar.Good C) (ht : t.Good) (hd : Ev (d ∈ C.K)) :
    Penalty d (cropFreq N t.beta) where
  Cost f A := f ≲g[subpow, toll N t d] A
  zero := toll_valid.zero
  congr := GBound.congr
  add := toll_valid.add
  trans := GBound.trans
  smul := toll_valid.smul
  sum {I} _ {s} _ _ hs h := by
    rcases Testable.cases' (ι:=I) with hI | hI
    · exact sum_few toll_valid hs h
    · exact toll_valid.zero.congr (hI.mono fun _ => (Finset.sum_eq_zero
        (fun i _ => isEmptyElim i)).symm)
  direct hq hb hA hf h :=
    certify_zero hc ht hd (slip_direct ht hb
      ⟨hq, hA.mul (hq.tame.rpow_posBase hq.pos _), hf.bundle, h⟩)
  gradient hA hf h g :=
    certify_zero hc ht hd (slip_grade ht ⟨Freq.scale, hA, hf.bundle, h⟩ fun i =>
      ⟨Freq.scale, hA, hf.bundle.rpd Freq.scale i, g i⟩)
  packet hq hb hA hf cf hv cv he ce :=
    slip_certify hc ht hd hq hb hA
      ⟨hq.scale, hA.mul (hq.tame.rpow_posBase hq.pos _), hf.bundle, cf⟩
      ⟨hq.scale, hA.mul (hq.tame.rpow_posBase hq.pos _), hv.bundle, cv⟩
      ⟨hq.scale, hA.mul (hq.tame.rpow_posBase hq.pos _), he.bundle, ce⟩

end

/-! ## Low macro variation -/

open Render.Gas

local notation "N" => Freq.N

theorem fuel [Freq] [PacketAPI] {ag δ : ℝ} {B : Hy ℝ} {d : Hy Core} {p : Hy Parts}
    (ha : GoodAg ag) (hδ : GoodDelta ag δ) (hp : Allowed d δ B p) (j : ℕ) :
    (Parts.lo N ag p, p.2) ≲g[subpow, srcG 1 j] N^j := by
  have ha1 : Ev (1 ≤ N ^ ag) :=
    Freq.huge.one_lt.mono fun h => Real.one_le_rpow h.le ha.1.le
  have hc : CNice subpow N (radius N δ) (Parts.lo N ag p) :=
    (nice_through ha1 hp).mono_freq (ha.high.pos.mono ne_of_gt)
      (by dgrow [ha.powers,freq_hints])
  have h := hc.scC (Freq.huge.one_lt.mono le_of_lt) j
  refine (cd_evValid.prod_iff phaseGauge_valid.evValid).mpr
    ⟨((gbound_scC Freq.huge.pos).mp h j le_rfl).trans (by dgrow [freq_hints,hδ.powers]),
     (hp.launch j).trans ?_⟩
  have : 1 ≲ₛ N ^ j :=
    .of_le (.of_forall zero_le_one)
      (Freq.huge.one_lt.mono fun h => one_le_pow₀ h.le)
  dgrow [freq_hints,hδ.powers,this]

theorem fogAPI [PacketAPI] : FogAPI where
  low _ _ {ag δ B d p} ha hδ hp hs hd := by
    have nice : CNice subpow N (N^3) (fog N ag d p) := by
      refine cnice_of_scC (Freq.huge.one_lt.mono le_of_lt)
        fun _ => (gbound_scC Freq.huge.pos).mpr fun j _ => ?_
      simp only [← pow_add]
      exact cd_evValid.add ((hs j).trans (.of_le (.of_forall zero_le_one)
        (Freq.huge.one_lt.mono fun h => one_le_pow₀ h.le)))
        (hd j _ _ (fuel ha hδ hp 8).mem (fuel ha hδ hp _))
    exact nice.low Freq.scale (Freq.tame.pow 3).1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Dub.fogAPI

/-! ## Defining the splitter -/

def splitter (n : ℝ) (t : Tune) : Splitter :=
  fun d X y => select n t d
    (formalRes n t.ag d (crop (cropFreq n t.beta) y) (X y))

variable [Freq] [Later]
variable {C : Hy Calendar} {t : Tune} {d d' : Hy Core} {y : Hy Y}
local notation "cropT" => crop (cropFreq N t.beta)

section
variable [TorBoxAPI] [DilationAPI]

theorem select_cd (hd : Background d) (ht : t.Good) {f : Hy Tensor} {A : Hy ℝ}
    (h : f ≲g[subpow, cdGauge (t.k+4)] A) :
    select N t d f ≲g[poly, cdGauge 0] A := by
  simp only [add_comm t.k] at h
  have hs : Suits (4+t.k) d f 0 A := by
    refine ⟨twoG_evValid.zero, ?_⟩
    simp only [lhs_zero, sub_zero]
    exact h.cd_loc.map (Freq.huge.one_lt.mono fun h _ =>
      twoG_of_top h.le (sExp_le (by omega)))
  have hm := (suits_projector hd (by have := ht.kpos; omega) hs).1
  have hi := ((gbound_metricG Freq.huge.pos).mp hm).2
  exact ((hi.loc_cd (by push_cast; linarith)).mono subpow_le_poly).trans
    (by fgrow [(Freq.tame.rpow_posBase Freq.huge.pos ((4+t.k : ℕ)-sExp)).1])

end

variable [PacketAPI] [BridgeAPI]

section
variable (hc : Calendar.Good C) (ht : t.Good) (hd : Ev (d ∈ C.K))

include hc ht

theorem licensed (hy : BudgetY C t d bottomLevel y) :
    Ev ((srcG 1 8).mem (Parts.lo N t.ag (cropT y), (cropT y).2)) :=
  (fuel ht.ag ht.delta (allowed_crop ht hc hy) 8).mem

include hd
variable [Gas.BoundsAPI]

theorem split_eq (X : Hy (Y → Tensor)) (hy : BudgetY C t d bottomLevel y) :
    Ev (splitter N t d X y =
      select N t d (residue N t.ag d (cropT y) (X y))) := by
  filter_upwards [hc.law hd, licensed hc ht hy] with _ hl hp using
    congrArg _ (formalRes_eq hl hp)

variable [TorBoxAPI] [DilationAPI]

theorem localize :
    ∃ P : Hy (Tensor →ₗ[ℝ] Tensor),
      Ev ((∃ Q : ℤ → Tensor →ₗ[ℝ] Tensor, ∀ f, P f = putSpots fun j => Q j (spot j f)) ∧
          (∃ A : ℝ, ∀ f r, cdGauge (t.k+4) f r → cdGauge 0 (P f) (A*r))) ∧
      ∀ (X : Hy (Y → Tensor)) (y : Hy Y), BudgetY C t d bottomLevel y →
        Ev (splitter N t d X y = P (residue N t.ag d (cropT y) (X y))) := by
  refine ⟨select N t d, ?_, fun _ _ => split_eq hc ht hd _⟩
  obtain ⟨A, -, -, hb⟩ := cd_evValid.uniform
    (fun p : Tensor × ℝ => cdGauge (t.k+4) p.1 p.2)
    (fun p => select N t d p.1) Prod.snd
    (fun _ h => select_cd (hc.bg hd) ht (.of_ball h))
  exact hb.mono fun h =>
    ⟨⟨localSolve N (4+t.k) d, fun _ => rfl⟩, A, fun f r hr => by
      rw [← abs_of_nonneg ((cdGauge_valid _).nonneg hr)]
      exact h (f,r) hr⟩

omit hd

theorem goodSplitter [LPAPI] [TraceAPI] :
    GoodSplitter C t (splitter N t) where
  localize d hd := localize hc ht hd
  polynomial n d X _ hx := hx.mono fun h => (formalRes_poly h).map _
  split {d X y _ _} hd hy hh := by
    have fog := fogAPI.low ht.ag ht.delta (allowed_crop ht hc hy)
      (fun j => (hc.gas_stress hd j).mono sharp_le)
      (fun j _ _ => hc.d_stress hd sharp_le j)
    have bill := toll_iff.mp (hh.pass fog (ticket hc ht hd))
    have rate : N ^ (t.δ/4) * (radius N t.δ * N^(-t.δ/2)) ≲ₛ splitRate t :=
      by dgrow [freq_hints] unfolding [splitRate]
    have e := split_eq hc ht hd X hy
    exact ⟨(bill.1.trans rate).congr (e.mono Eq.symm),
      (bill.2.trans rate).congr (e.mono fun h => by rw [h])⟩
  loops {d X y P} hd hy hp hpy hpx := by
    filter_upwards [hp, hc.loops hd, hpy, hpx, split_eq hc ht hd X hy,
      hc.law hd, licensed hc ht hy] with _ hp hdp hpy hpx e hl hs
    rw [e, Loops, select, ← projector_scroll, ← residue_scroll hl hs,
      ← crop_scroll, hdp.of_dvd hp, hpy, hpx]
end

/-! ## Moving splits between nearby nodes -/

variable {x x' v : Hy Tensor}

omit [Later] [PacketAPI] [BridgeAPI] in
theorem reg_x (hx : CNice subpow N N⁻¹ x) : CReg x :=
  hx.reg subpow_le_poly Freq.tame Freq.tame.inv.1

omit [PacketAPI] [BridgeAPI] in
theorem reg_lhs (hd : Background d) (hx : CReg x) : CReg (lhs d x) := by
  simpa using hd.lhs (sharp_le.trans subpow_le_poly) .rfl hx

omit [Later] [PacketAPI] [BridgeAPI] in
theorem nice_fuzz {A : Hy ℝ} (hA : Tame A)
    (hx : CNice subpow N A x) (hx' : CReg x') (h : x ≋ x') :
    CNice subpow N A x' := by
  have hr := hx.reg subpow_le_poly Freq.tame hA.1
  have hg : CNice subpow 1 A (x'-x) :=
    CReg.cnice_of_tiny (hx'.sub hr) (Fuzz.sub_zero_iff.mpr h.symm) hA
  simpa only [sub_add_cancel] using
    (hg.mono_freq (.of_forall one_ne_zero) Freq.scale.lower).add hx

omit [PacketAPI] [BridgeAPI] in
theorem move_wave (hd : Background d) (hd' : Background d') (hn : Nudge d d')
    (hx : MainWave d x) (hx' : CReg x') (h : x ≋ x') : MainWave d' x' := by
  obtain ⟨a, ha, hb, hc, hr⟩ := hx
  have ra := reg_x hb
  exact ⟨_, ha, hb,
    nice_fuzz .one hc (reg_lhs hd' ra) (hn.lhs hd hd' (.refl _) ra ra),
    nice_fuzz (Freq.tame.rpow_posBase Freq.huge.pos _) hr (hx'.sub ra) (h.sub (.refl _))⟩

omit [PacketAPI] [BridgeAPI] in
theorem move_quads (hd : Background d) (hd' : Background d') (hn : Nudge d d')
    (ha : CReg x) (hb : CReg x') (h : x ≋ x') (j : ℕ) :
    quadOp d x x - quadOp d' x' x' ≺₀g[poly, cdGauge j] 1 ∧
    cubicOp d x x x - cubicOp d' x' x' x' ≺₀g[poly, cdGauge j] 1 := by
  have le := sharp_le.trans subpow_le_poly
  constructor
  · apply cd_fuzz
    · simpa only [one_mul, one_pow] using hd.quadOp le .rfl ha ha
    · simpa only [one_mul, one_pow] using hd'.quadOp le .rfl hb hb
    · exact hn.quadOp hd hd' h h ha ha hb hb
  · apply cd_fuzz
    · simpa only [one_mul, one_pow] using hd.cubicOp le .rfl ha ha ha
    · simpa only [one_mul, one_pow] using hd'.cubicOp le .rfl hb hb hb
    · exact hn.cubicOp hd hd' h h h ha ha ha hb hb hb

variable [Gas.BoundsAPI]

theorem move_fog (hc : Calendar.Good C) (ht : t.Good)
    (hd : Ev (d ∈ C.K)) (hd' : Ev (d' ∈ C.K)) (hn : Nearby C d d')
    (hy : BudgetY C t d bottomLevel y) (j : ℕ) :
    fog N t.ag d (cropT y) - fog N t.ag d' (cropT y) ≺₀g[poly, cdGauge j] 1 := by
  have le := sharp_le.trans subpow_le_poly
  have he := (fuel ht.ag ht.delta (allowed_crop ht hc hy) (j+3)).mono subpow_le_poly
  have ha := hc.gas_stress_lip hd hd' le j hn
  have hb := hc.d_stress_lip hd hd' le j hn (licensed hc ht hy)
    (he.trans (Freq.tame.pow _).1)
  exact (cd_evValid.add ha (by simpa only [one_mul] using hb)).congr
    (.of_forall (add_sub_add_comm ..).symm)

theorem move_residue (hc : Calendar.Good C) (ht : t.Good)
    (hd : Ev (d ∈ C.K)) (hd' : Ev (d' ∈ C.K)) (hn : Nearby C d d')
    (hy : BudgetY C t d bottomLevel y) (hx : CReg x) (hx' : CReg x') (h : x ≋ x') (j : ℕ) :
    residue N t.ag d (cropT y) x - residue N t.ag d' (cropT y) x'
      ≺₀g[poly, cdGauge j] 1 := by
  have hq : Tame (cropFreq N t.beta) := Freq.tame.rpow_posBase Freq.huge.pos _
  have rv := (nice_crop ht hc hy).reg subpow_le_poly hq (radius_tame t.δ).1
  have ha := rv.add hx
  have hb := rv.add hx'
  have hf : Parts.v N (cropT y) + x ≋ Parts.v N (cropT y) + x' :=
    Fuzz.add (Fuzz.refl (Parts.v N (cropT y))) h
  have bg := hc.bg hd
  have bg' := hc.bg hd'
  have hg := hc.nudge hn
  have h1 := cd_fuzz (reg_lhs bg hx) (reg_lhs bg' hx') (hg.lhs bg bg' h hx hx') j
  obtain ⟨h2, h3⟩ := move_quads bg bg' hg ha hb hf j
  simp only [residue, add_sub_add_comm]
  exact cd_evValid.add (cd_evValid.add (cd_evValid.add
    (move_fog hc ht hd hd' hn hy j) h1) h2) h3

variable [DilationAPI]

theorem move_paid (hc : Calendar.Good C) (ht : t.Good)
    (hd : Ev (d ∈ C.K)) (hd' : Ev (d' ∈ C.K)) (hn : Nearby C d d')
    (hy : BudgetY C t d bottomLevel y) (hx : CReg x) (hx' : CReg x') (h : x ≋ x')
    (hp : PaidSplit t d y x v) :
    PaidSplit t d' y x' v where
  cost := by
    obtain ⟨b,hb,hr⟩ := hp.cost
    refine ⟨2*b, ?_, by fgrow [hr]⟩
    exact ((move (hc.bg hd) (hc.bg hd') (hc.nudge hn.symm) t.beta t.k).and hb).mono
      fun p => p.1 v b p.2
  err := by
    have tame := Freq.tame.rpow_posBase Freq.huge.pos
    have hs : Tame (splitRate t) := (radius_tame t.δ).mul (tame _)
    have hm := ((gbound_vG Freq.huge.pos).mp hp.cost).2.2
    have hi := ((gbound_metricG Freq.huge.pos).mp hm).2
    have hv : v ≲g[poly, cdGauge (t.k+2)] 1 :=
      ((hi.loc_cd (by push_cast; linarith)).mono subpow_le_poly).trans
        ((tame _).mul ((tame _).mul hs)).1
    have he := cd_evValid.sub
      (move_residue hc ht hd hd' hn hy hx hx' h t.k)
      (vary_lhs (hc.bg hd) (hc.bg hd') (hc.nudge hn) hv)
    have he' := (((he.trans hs.2).little_mono subpow_le_poly).bound.cd_loc).map
      (Freq.huge.one_lt.mono fun h _ => twoG_of_top h.le (sExp_le ht.kpos))
    exact (twoG_evValid.sub hp.err he').congr (.of_forall (by
      intro
      rw [sub_sub_sub_comm, sub_sub_cancel, sub_sub_cancel]))

omit [Freq] [Later] in
theorem projectionAPI [LPAPI] [TraceAPI] [TorBoxAPI] : ProjectionAPI where
  plan hc ht := ⟨_, goodSplitter hc ht⟩
  move hc ht hd hd' hn hy hx hp hx' h :=
    ⟨move_wave (hc.bg hd) (hc.bg hd') (hc.nudge hn) hx (reg_x hx') h,
      move_paid hc ht hd hd' hn hy (reg_x hx.nice) (reg_x hx') h hp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Dub.projectionAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub
