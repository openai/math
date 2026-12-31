module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch.Open
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Calendar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra

/-!
# Returning to the cylinder

V.D11. Passage between the global differential expressions and their
local patch counterparts. Splicing through `γ` and the wider mask
`coat`; clean metric estimates, and using `TraceAPI` to upgrade tile
regularity by splicing one tile at a time. Mismatch on the cylinder
is given by splicing the torus error `fret`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Corr Micro Ultra Render Stat.High Render.High
open Cyl hiding shift
open _root_.Filter _root_.Set _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut

open Stat.Chart Render.High.Chart Render.Gravity

/-! ## Global operators -/

def action (D : DiffOp) (f : Tensor) : Tensor :=
  fun x => Page.comb (fun i j => D.a i j x) (fun i => D.b i x) (rj2 f x)

theorem action_apply (D : DiffOp) (f : Tensor) (x : V 4) :
    action D f x = (∑ i, ∑ j, -(D.a i j x *ᵥ (rj2 f x).2 i j)) +
      ∑ i, -(D.b i x *ᵥ (rj1 f x).2 i) := rfl

theorem action_origin (D : DiffOp) (f : Tensor) : action D f 0 = 0 := by
  simp [action_apply,rj2,rj1,EAlg.scaleJet2,EAlg.scaleJet1]

def native (d : Core) : DiffOp where
  a i j x := (d.row x).A i j
  b i x := (d.row x).B i

def bass (d : Core) := puncture fun x => (d.row x).C

theorem lhs_action (d : Core) {f : Tensor} (hf : IsCd 2 f) :
    lhs d f = action (native d) f - (fun x => bass d x *ᵥ f x) := by
  funext x
  rw [Pi.sub_apply, bass]
  rcases eq_or_ne x 0 with rfl|hx
  · rw [lhs_origin,action_origin,puncture_at_zero,zero_mulVec,sub_zero]
  have e : jPhys f x = Jets.ofWJ (rj2 f x) := by rw [← phys_wj hf, Jets.ofWJ_toWJ]
  rw [lhs_apply, act_lin, e, action_apply, puncture_eq _ hx]
  simp only [Finset.sum_neg_distrib, native]
  rw [show ∀ a b c : Pol → ℝ, -(a+b+c) = -c + -b - a from by intros; abel]
  rfl

def discord (d : Core) (h x : Tensor) : DiffOp where
  a i j y := EAlg.einA ((d.g+h) y) i j - EAlg.einA (d.g y) i j
  b i y := einB (rj1 (d.g+x) y) i - einB (rj1 d.g y) i

theorem discord_eq (d : Core) (h x f : Tensor) :
    deltaOp d h x f = action (discord d h x) f := by
  funext y
  rw [deltaOp, gravPrin, gravPrin, Pi.sub_apply, Pi.sub_apply]
  rcases eq_or_ne y 0 with rfl|hy
  · simp only [puncture_at_zero,action_origin,sub_zero]
  simp only [puncture_eq _ hy, action_apply, discord, prin, sub_mulVec,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  abel

/-! ## Splicing identity -/

def toll (w : ℕ) (x : V 4) := coat w x * rad x ^ 2
def lipMask (w : ℕ) (x : V 4) := γ w (wrap x)

theorem mask_toll (w : ℕ) : Mask (toll w) :=
  (mask_coat w).mul_off fun _ hx => (contDiffAt_rad hx).pow 2

structure Stitch (w : ℕ) (D : DiffOp) (d : ℤ → DiffOp) : Prop where
  a (m : ℤ) (i j) {x} (hx : x ∈ tsupport (γ w)) : (d m).a i j x = D.a i j (dy m x)
  b (m : ℤ) (i) {x} (hx : x ∈ tsupport (γ w)) :
    (d m).b i x = (rad x)⁻¹ • D.b i (dy m x)

section
variable {w : ℕ} {D : DiffOp} {d : ℤ → DiffOp} {x : V 4} {f g : Tensor}

theorem action_congr (h : f =ᶠ[𝓝 x] g) : action D f x = action D g x := by
  rw [action,action,rj2_congr h]

theorem action_sum (D : DiffOp) (z : ℤ → Tensor) (hz : ∀ i, IsCd 2 (z i)) (t : Finset ℤ) :
    action D (∑ i ∈ t, z i) = ∑ i ∈ t, action D (z i) := by
  induction t using Finset.induction_on with
  | empty => funext x; simp [action,rj2_linear.zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    funext x
    simp only [action, rj2_linear.add (hz i) (.sum (fun i _ => hz i)), Pi.add_apply, map_add]

theorem γ_coat (hx : x ∈ tsupport (γ w)) : coat w x = 1 :=
  (coat_on_γ hx).eq_of_nhds

theorem small_coat (hx : coat w x ≠ 0) : ‖x‖ < 1/2 :=
  ((mask_coat w).short hx).trans_lt (by norm_num)

theorem lip_near (w) (hx : ‖x‖ < 1/2) : lipMask w =ᶠ[𝓝 x] γ w :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy => by
    rw [lipMask,wrap_eq hy]

theorem strike_congr (h : f =ᶠ[𝓝 x] g) : strike D f x = strike D g x := by
  simp only [strike, h.pd_eq, show ∀ i j, pd i (pd j f) x = pd i (pd j g) x from fun i j => (h.pd j).pd_eq]

theorem strike_zero (D : DiffOp) (x : V 4) : strike D 0 x = 0 := by
  have p (i) : pd i (0 : Tensor) = 0 := funext fun x => pd_const _
  simp [strike,p]

theorem rj2_patch (i : ℤ) (f : Tensor) (y : V 4) :
    rj2 (patch i (γ w) f) y = rj2 (γ w • f) (dy (-i) y) := by
  have e : patch i (γ w) f = dilate ((2:ℝ)^(-i)) (γ w • f) := by
    funext x; rw [patch_apply,dilate_apply]; rfl
  rw [e]
  exact congrFun (rj2_dilate (a := (2:ℝ)^(-i)) (by positivity) (γ w • f)) y

theorem Stitch.piece (h : Stitch w D d) (i : ℤ) (f : Tensor) :
    action D (patch i (γ w) f) =
      patch i (toll w) (strike (d i) (lipMask w • f)) := by
  funext y
  rw [action,rj2_patch,patch_apply]
  let x := dy (-i) y
  have e : dy i x = y := dy_dy_neg ..
  have ew (hx : coat w x ≠ 0) : strike (d i) (lipMask w • f) x = strike (d i) (γ w • f) x := by
    apply strike_congr
    filter_upwards [lip_near w (small_coat hx)] with z hz
    exact congrArg (· • f z) hz
  by_cases hx : x ∈ tsupport (γ w)
  · change _ = toll w x • _
    rw [ew (by rw [γ_coat hx]; exact one_ne_zero),toll, γ_coat hx, one_mul]
    have hr := rad_eq_zero.not.mpr (supp_γ hx).1
    change (∑ k, ∑ j, -(D.a k j y *ᵥ (rad x ^ 2 • pd k (pd j (γ w • f)) x))) +
      ∑ k, -(D.b k y *ᵥ (rad x • pd k (γ w • f) x)) = _
    simp only [strike, h.a i _ _ hx,h.b i _ hx,e, mulVec_smul,smul_mulVec,
      smul_add,Finset.smul_sum,smul_neg,smul_smul,
      show rad x ^ 2 * (rad x)⁻¹ = rad x by field_simp]
  · have he : γ w • f =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
      change γ w z • f z = _
      rw [hz,Pi.zero_apply,zero_smul]; rfl
    change Page.comb _ _ (rj2 _ x) = toll w x • _
    rw [rj2_congr he,rj2_linear.zero,Pi.zero_apply,map_zero]
    by_cases hc : coat w x = 0
    · rw [toll,hc,zero_mul,zero_smul]
    · rw [ew hc,strike_congr he,strike_zero,smul_zero]

theorem Stitch.sum (h : Stitch w D d) (z : ℤ → Tensor)
    (hz : ∀ i, ContDiff ℝ 2 (z i)) :
    action D (patchSum (γ w) z) =
      patchSum (toll w) (fun i => strike (d i) (lipMask w • z i)) := by
  funext y
  have hr := (mask_toll w).annular
  by_cases hy : y = 0
  · rw [hy,action_origin,patchSum_at_zero hr]
  obtain ⟨K,hn,hc,h₀⟩ := tile_nhds hy
  obtain ⟨t,ht⟩ := (mask_coat w).annular.overlaps hc h₀
  have he : patchSum (γ w) z =ᶠ[𝓝 y] ∑ i ∈ t, patch i (γ w) (z i) := by
    filter_upwards [hn] with x hx
    rw [Finset.sum_apply]
    exact patchSum_eq (mask_γ w).annular _ fun i h => ht i x hx
      ((γ_coat (subset_tsupport _ h)).trans_ne one_ne_zero)
  rw [action_congr he,action_sum,Finset.sum_apply,patchSum_eq hr _ (t := t)]
  · simp_rw [h.piece]
  · exact fun i hi => ht i y (mem_of_mem_nhds hn) (left_ne_zero_of_mul (by exact hi))
  · exact fun i => isCd_patch ((mask_γ w).isCd.of_le (by decide)) i (hz i)

theorem lay_ret (w : ℕ) (z : Tiles) :
    lay (ret w) z = patchSum (toll w) (fun i => lipMask w • realize (z i)) := by
  have hm (x : V 4) : toll w x * lipMask w x = ret w x := by
    by_cases hx : γ w x = 0
    · rw [ret,hx,zero_mul]
      by_cases h : coat w x = 0
      · rw [toll,h,zero_mul,zero_mul]
      · rw [lipMask,wrap_eq (small_coat h),hx,mul_zero]
    · have hc := γ_coat (subset_tsupport (γ w) hx)
      rw [toll,hc,one_mul,lipMask,wrap_eq (small_coat (hc.trans_ne one_ne_zero)),mul_comm,ret]
  funext x
  rw [lay_apply,patchSum_finsum (mask_ret w).annular,patchSum_finsum (mask_toll w).annular]
  refine finsum_congr fun i => ?_
  rw [patch_apply,patch_apply,← hm,mul_smul]; rfl

end

def localNom (c : Config) (d : Core) (i : ℤ) : DiffOp :=
  (page d 0 i).diff c

theorem coeff_a (d : Core) (i : ℤ) (x) :
    (page d 0 i).coeffA x = (d.row (dy i x)).A := by
  simp only [page, Page.coeffA, Page.met, map_zero, add_zero, Core.row, RowArg.A]
  rfl

theorem coeff_b (d : Core) (i : ℤ) (x) :
    (page d 0 i).coeffB x = (d.row (dy i x)).B := by
  have hr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V 4 → E) :
      rj1 (scroll i f) x = rj1 f (dy i x) :=
    congrFun (rj1_dilate (a := (2:ℝ)^i) (by positivity) f) x
  simp only [page, Page.coeffB, hr, Core.row, RowArg.B]
  rfl

theorem stitch_nom (c : Config) (d : Core) :
    Stitch c.w (native d) (localNom c d) := by
  constructor
  · intro m i j x hx
    simp [localNom, Page.diff, wrap_eq (small_coat ((γ_coat hx).trans_ne one_ne_zero)),
      γ_coat hx, coeff_a,native]
  · intro m i x hx
    have hz (j) : pd j (coat c.w) x = 0 := (coat_on_γ hx).pd_eq.trans (pd_const _)
    simp [localNom, Page.diff, wrap_eq (small_coat ((γ_coat hx).trans_ne one_ne_zero)),
      γ_coat hx,hz,coeff_b,native]

/-! ## Masks chosen before frequency -/

structure Veil (m : Hy (V 4 → ℝ)) : Prop where
  old : Std 2 m
  mask : Ev (Mask m)

variable [Freq]
local notation "N" => Freq.N

namespace Veil
open scoped FilterAll Ultra.Grow

variable [Later]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : Hy (V 4 → ℝ)} {f : Hy (V 4 → E)} {p A : Hy ℝ} {s : ℝ}

theorem cost (h : Veil m) (P : (V 4 → ℝ) → ℝ → Prop)
    (hex : ∀ m, Mask m → ∃ c, P m c) :
    ∃ c : Hy ℝ, c ≲ₛ 1 ∧ Ev (P m c) := by
  obtain ⟨c,hc,h⟩ := (h.old.map P).ev_exists.mp (h.mask.mono fun hm => hex _ hm)
  exact ⟨c,hc.level_bound.mono sharp_le,h⟩

theorem jet (h : Veil m) {k : ℕ} (hf : f ≲g[subpow, cdGauge k] A)
    (j : Hy ℤ) (x : Hy (V 4)) :
    JetAt subpow k A (look j m f) x := by
  obtain ⟨c,hc,hc'⟩ := h.cost _ fun m hm => look_cd_bound (E := E) hm k
  obtain ⟨r,hr,hr'⟩ := hf
  refine JetAt.of_bound (B := c*r) (by ugrow [hc,hr']) ?_
  filter_upwards [h.mask,hc',hr] with _ hm hc hf
  exact ⟨(contDiff_look hm (WithTop.coe_le_coe.mpr le_top) _ hf.1).contDiffAt, hc.2 _ _ _ hf _⟩

theorem see (h : Veil m) (hp : Ev (1 ≤ p)) {k : ℕ}
    (hf : f ≲g[subpow, scC p k] A) (j : Hy ℤ) :
    TorC subpow p k A (look j m f) :=
  ⟨.of_forall (tPer_look _ _ _), fun x => (JetAt.zoom_iff hp).mpr fun i hi =>
    by
      simp only [Real.rpow_natCast]
      exact h.jet (scC_at (hp.mono fun h => zero_lt_one.trans_le h) hf (.of_forall hi)) j x⟩

theorem lit (h : Veil m) (hf : CNice subpow 1 A f)
    (j : Hy ℤ) :
    Hue A (look j m f) :=
  fun k => h.see (.of_forall le_rfl) (hf.scC (.of_forall le_rfl) k) j

theorem shade (h : Veil m) : Hue 1 (wrapFun m) := by
  intro k
  refine ⟨.of_forall (tPer_wrapFun _), fun x => (JetAt.zoom_iff (.of_forall le_rfl)).mpr
    fun i _ => ?_⟩
  obtain ⟨c,hc,hc'⟩ := h.cost (fun m c => ∀ x, jnorm i (wrapFun m) x ≤ c) (by
    intro m hm
    obtain ⟨c,hc⟩ := ((isCompact_closedBall (0 : V 4) (1/2)).image_of_continuousOn
      ((hm.smooth.of_le (m := i) (WithTop.coe_le_coe.mpr le_top)).continuous_jnorm.continuousOn)).bddAbove
    refine ⟨c,fun x => ?_⟩
    rw [hm.short.jnorm_wrap]
    exact hc (mem_image_of_mem _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact norm_wrap _)))
  simp only [Real.one_rpow,mul_one]
  refine JetAt.of_bound hc ?_
  filter_upwards [h.mask,hc'] with _ hm hc
  exact ⟨((hm.short.contDiff_wrap hm.smooth).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,hc x⟩

variable [DilationAPI]

local notation "H[" s "]" => torGauge (sob s)

theorem see_loc (h : Veil m) (hf : f ≲g[subpow, hLoc s] A) (j : Hy ℤ) :
    look j m f ≲g[subpow, H[s]] A := by
  obtain ⟨c,hc,hc'⟩ := h.cost _ fun m hm => look_loc_bound (E := E) hm s
  obtain ⟨r,hr,hr'⟩ := hf
  exact ⟨_,filter_all _i => (¡hc').2 ¡hr j,by ugrow [hc,hr']⟩

variable {z : Hy (ℤ → V 4 → E)}

theorem patch (h : Veil m) (hz : ∀ j : Hy ℤ, z j ≲g[subpow, H[s]] A) :
    patchSum m z ≲g[subpow, hLoc s] A := by
  obtain ⟨c,hc,hc'⟩ := h.cost _ fun m hm => patchSum_loc_bound (E := E) hm s
  obtain ⟨r,hr,hr'⟩ := (gbound_pi_iff (.of_forall fun _ => torGauge_valid _)).mpr hz
  exact ⟨_,filter_all _i => (¡hc').2 (¡hr).2,by ugrow [hc,hr']⟩

theorem patch_sc {k : ℕ} (h : Veil m)
    (hz : ∀ j : Hy ℤ, TorH subpow N k A (z j)) :
    patchSum m z ≲g[subpow, scH N k] A :=
  (gbound_twoG Freq.huge.pos).mpr ⟨h.patch fun j => (hz j).low,
    by simpa only [sub_zero] using h.patch fun j => (hz j).high⟩

end Veil

/-! ## Pasting through `Clean` -/

variable {A B : Hy ℝ}

theorem loc_nice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} (hf : CNice subpow 1 A f) (s : ℝ) :
    f ≲g[subpow, hLoc s] A := by
  obtain ⟨k,hk⟩ := exists_nat_gt s
  have h := scC_at (.of_forall zero_lt_one) (hf.scC (.of_forall le_rfl) k) (.of_forall le_rfl)
  simpa using h.cd_loc.loc_of_le hk.le

theorem nice_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} (hf : CNice subpow 1 A f) {s t : ℝ} (hst : s ≤ t) :
    f ≲g[subpow, twoG N s t] A :=
  (gbound_twoG Freq.huge.pos).mpr ⟨loc_nice hf _,(loc_nice hf _).trans
    (by dgrow [freq_le hst,n1])⟩

variable {C : Hy Calendar} {d : Hy Core} {c : Hy Config} {k : ℕ} {z : Hy Tiles} {s : ℝ}

/-- Setup for pasting. -/
structure Studio (C : Hy Calendar) (d : Hy Core) (k : ℕ) (c : Hy Config) : Prop where
  good : Calendar.Good C
  data_ok : Ev (d ∈ C.K)
  old : Std 2 c
  clear (i : Hy ℤ) : Limpid 1 (localNom c d i)
  big : 1000 ≤ k

def Musician (c : Hy Config) (d : Hy Core) (k : ℕ) (A : Hy ℝ) (z : Hy Tiles) :=
  ∀ i : Hy ℤ, Clear k A (localNom c d i) (z i)

namespace Studio

variable (h : Studio C d k c)
include h

theorem level : 10 ≤ k := le_trans (by norm_num) h.big

theorem cloth : Veil (γ c.w) :=
  ⟨h.old.map (fun c => γ c.w), .of_forall (mask_γ _)⟩

theorem cloth' : Veil (toll c.w) :=
  ⟨h.old.map (fun c => toll c.w), .of_forall (mask_toll _)⟩

theorem mask [Later] : Hue 1 (lipMask c.w) := h.cloth.shade

variable [Later] [DilationAPI]

theorem place (hz : Musician c d k A z) (hs : ScalePt k s) :
    lay (γ c.w) z ≲g[subpow, hLoc (s+1)] N^(s-sExp)*A :=
  h.cloth.patch fun j => (hz j).field.phys h.level hs

variable [TorBoxAPI]

theorem eqn (hz : Musician c d k A z) (hs : PitchPt k s) :
    lhs d (lay (γ c.w) z) ≲g[subpow, hLoc s] N^(s-sExp)*A := by
  have hb : CNice subpow 1 1 (bass d) :=
    ((h.good.bg h.data_ok).row_cd fun _ hr => hr.regular.C_cd).mono_budget sharp_le
  have hs0 := hs.nonneg h.level
  have hlo := (loc_nice hb (s+3)).loc_bilin (h.place hz (.inl hs)) mulVecB
    (show SobProd 4 (s+3) (s+1) s from .inl (by push_cast; refine ⟨?_,?_,?_,?_⟩ <;> linarith))
  simp only [one_mul] at hlo
  have hm := h.cloth'.patch (z := fun i =>
    strike (localNom c d i) (lipMask c.w • realize (z i)))
    (fun j => (hz j).struck (h.clear j) h.level h.mask hs)
  refine ((loc_evValid _).sub hm hlo).congr ?_
  have cd : Ev (∀ j, ContDiff ℝ 2 (realize (z j))) :=
    ev_forall.mpr fun j => ((hz j).field.fits h.level).mono fun f => cd_realize f
  filter_upwards [cd] with _ cd
  have m := mask_γ c.w
  rw [lay_apply,lhs_action d (isCd_patchSum m.annular (m.isCd.of_le (by decide)) cd),
    (stitch_nom c d).sum _ cd]
  rfl

theorem clean (hz : Musician c d k A z) :
    Clean d (k-1) (lay (γ c.w) z) A := by
  have hp : PitchPt k (k-1 : ℕ) := .inr (by
    rw [Nat.cast_sub (by have := h.level;omega), Nat.cast_one])
  refine ⟨(gbound_twoG Freq.huge.pos).mpr ⟨?_,?_⟩,
    (gbound_twoG Freq.huge.pos).mpr ⟨?_,h.eqn hz hp⟩⟩
  · simpa using h.place hz (.inl (.inl rfl))
  · simpa using h.place hz (.inl hp)
  · simpa using h.eqn hz (.inl rfl)

end Studio

section Single

variable {u : Hy Wave} {j : Hy ℤ}

theorem solo (hu : Clear k A (localNom c d j) u) :
    Musician c d k A (Pi.single j u) := by
  intro i
  by_cases he : Ev (i = j)
  · exact ⟨fun s hs => (hu.field s hs).congr (he.mono fun h => by simp [h]),
      fun s hs => (hu.rhs s hs).congr (he.mono fun h => by simp [h])⟩
  · exact ⟨fun _ _ => RBall.zero.congr ((ev_not.mpr he).mono fun h => by simp [h]),
      fun _ _ => RBall.zero.congr ((ev_not.mpr he).mono fun h => by simp [h])⟩

omit [Freq] in
theorem see_solo {w : ℕ} {u : Wave} (hu : Cropped w u) (j : ℤ) :
    look j (γ w) (lay (γ w) (Pi.single j u)) = realize u := by
  rw [lay_apply, show (fun i => realize ((Pi.single j u : Tiles) i)) = Pi.single j (realize u) by
    funext i; rcases eq_or_ne i j with rfl|h <;> simp_all,
    patchSum_single (mask_γ w).annular]
  funext x
  rw [look_apply, patch_apply, dy_neg_dy, tPer_wrap per_realize x]
  by_cases hx : η w (wrap x) = 0
  · rw [hu _ hx,smul_zero,smul_zero]
  · rw [(γ_on_η (subset_tsupport _ hx)).eq_of_nhds, Pi.one_apply,one_smul,one_smul]

theorem Studio.play [Later] [DilationAPI] [TorBoxAPI] [TraceAPI]
    (h : Studio C d k c)
    (hu : Clear k A (localNom c d j) u)
    (hc : Ev (Cropped c.w u)) :
    Play k A (realize u) := by
  have hk := h.big
  have ht := (TraceAPI.upgrade h.good h.data_ok (by omega) (h.clean (solo hu))).1
  exact ⟨((h.cloth.see n1 ht j).tcongr (hc.mono fun h => see_solo h j)).of_le
    (by unfold shoulder; omega),hu.field.phys h.level peak_pt⟩

end Single

/-! ## Splitting and proposal estimates -/

structure Chorus (c : Hy Config) (d : Hy Core) (k : ℕ) (A : Hy ℝ) (z : Hy Tiles) : Prop where
  music : Musician c d k A z
  cropped (j : Hy ℤ) : Ev (Cropped c.w (z j))

def softTiles (r : ℝ) : Tiles →ₗ[ℝ] Tiles :=
  ((lpLow r : Endo).restrictScalars ℝ).compLeft ℤ

def hardTiles (r : ℝ) : Tiles →ₗ[ℝ] Tiles :=
  LinearMap.id - softTiles r

def softLay (w : ℕ) (r : ℝ) := lay (γ w) ∘ₗ softTiles r
def hardLay (w : ℕ) (r : ℝ) := lay (γ w) ∘ₗ hardTiles r

omit [Freq] in
theorem splitLay (w : ℕ) (r : ℝ) (z : Tiles) :
    softLay w r z + hardLay w r z = lay (γ w) z := by
  simp [softLay,hardLay,hardTiles]

variable {β : ℝ}
local notation "U" => shiftFreq N β

theorem shift_ge (hb : 0 < β) : Ev (N ≤ U) := n1.mono fun h =>
  (Real.rpow_one _).ge.trans
    (Real.rpow_le_rpow_of_exponent_le h (le_add_of_nonneg_right hb.le))

theorem shift_one (hb : 0 < β) : Ev (1 ≤ U) :=
  (n1.and (shift_ge hb)).mono fun h => h.1.trans h.2

namespace Studio

variable [Later] [TraceAPI] {f : Hy Tensor}
variable (h : Studio C d k c)
include h

theorem peaks (hf : Clean d (k-1) f A) :
    f ≲g[subpow, scC N (midLevel k)] A :=
  have hk := h.big
  (TraceAPI.upgrade h.good h.data_ok (by omega) hf).1.map
    (.of_forall fun _ => scC_mono (by unfold midLevel; omega))

theorem mk_v (hf : Clean d (k-1) f A)
    (hg : f ≲g[subpow, metricG N (4+k)] (N^(5*β)*A)) :
    f ≲g[subpow, vG N β d k] A :=
  (gbound_vG Freq.huge.pos).mpr
    ⟨h.peaks hf,(TraceAPI.upgrade h.good h.data_ok (by have := h.big;omega) hf).2 _,hg⟩

theorem nice_v (hb : 0 < β) (hf : CNice subpow 1 A f) :
    f ≲g[subpow, vG N β d k] A := by
  have hk := h.big
  have hg : CNice subpow 1 A (lhs d f) := by
    simpa using (h.good.bg h.data_ok).lhs sharp_le .rfl hf
  refine h.mk_v ⟨nice_two hf (add_le_add_left (sExp_le (by omega)) _),
    nice_two hg (sExp_le (by omega))⟩
    ((nice_two hf (add_le_add_left (sExp_le (by omega)) _)).trans ?_)
  dgrow [n1,freq_large hb]

variable [QTAPI] (hb : 0 < β) (hz : Chorus c d k A z)
include hb hz

omit [Later] [TraceAPI] in
theorem music_soft : Musician c d k A (softTiles U z) :=
  fun j => (hz.music j).lp (h.clear j) (.of_le (.of_forall zero_le_one) (shift_one hb))

omit [Later] [TraceAPI] in
theorem music_hard : Musician c d k A (hardTiles U z) :=
  fun j => (hz.music j).sub (h.music_soft hb hz j)

variable [DilationAPI] [TorBoxAPI]

theorem soft :
    softLay c.w U z ≲g[subpow, vG N β d k] A := by
  refine h.mk_v (h.clean (h.music_soft hb hz))
    ((gbound_twoG Freq.huge.pos).mpr ⟨?_,h.cloth.patch fun j => ?_⟩)
  · exact (h.place (h.music_soft hb hz) (.inl (.inl rfl))).trans
      (by dgrow [n1,freq_large hb])
  · refine ((((hz.music j).field.phys h.level peak_pt).pass_lift
      (shift_one hb) (by push_cast;linarith)).congr ?_).trans ?_
    · exact ((hz.music j).field.fits₃ h.level).mono fun h => (realize_low h _).symm
    · push_cast
      rw [show 4+(k:ℝ)+1-(k+1) = 4 by ring]
      dgrow [n1,freq_large hb] unfolding [shiftFreq]

theorem hard :
    hardLay c.w U z ≲g[subpow, wG N β k] A := by
  have he (j : Hy ℤ) : Ev (realize (z j) - pass U (realize (z j)) =
      realize (hardTiles U z j)) := by
    filter_upwards [(hz.music j).field.fits₃ h.level] with _ hj
    rw [← realize_low hj,← map_sub]; rfl
  have pl (j : Hy ℤ) := h.play (hz.music j) (hz.cropped j)
  refine (gbound_wG Freq.huge.pos).mpr ⟨h.peaks (h.clean (h.music_hard hb hz)),?_,?_⟩
  · exact h.cloth.patch_sc fun j =>
      (((pl j).away (shift_ge hb)).sob.congr (he j)).trans (by dgrow [n1] unfolding [shiftFreq])
  · simpa only [Nat.cast_add,Nat.cast_one] using!
      h.cloth.patch_sc (z := fun j => realize (hardTiles U z j))
        (fun j => ((pl j).away_high (shift_ge hb)).congr (he j))

end Studio

/-! ## Final mismatch -/

def flaw (w : ℕ) (n r : ℝ) (K : ℤ → Ink) (z : Tiles) :=
  patchSum (toll w) (fun i => fret n r (lipMask w) (K i) (z i))

section
omit [Freq]

theorem flaw_eq (n r : ℝ) {d : Core} {h x : Tensor} {K : ℤ → Ink}
    {z : Tiles} {w : ℕ} (hs : Stitch w (discord d h x) (fun i => localOp (K i)))
    (hz : ∀ i, Fits (vsob 5) (z i)) :
    flaw w n r K z =
      deltaOp d h x (hardLay w r z) -
        lay (ret w) (fun i => shift n r (K i) (z i)) := by
  rw [discord_eq,hardLay,LinearMap.comp_apply,lay_apply,hs.sum,lay_ret,← map_sub]
  · rfl
  · exact fun i => cd_realize (away_fits (hz i) r)

theorem flaw_jump (w : ℕ) (n : ℝ) {r : ℝ} (hr : 1 ≤ r)
    (K K' : ℤ → Ink) {z z' : Tiles}
    (hz : ∀ i, Fits (vsob 5) (z i)) (hz' : ∀ i, Fits (vsob 5) (z' i)) :
    flaw w n r K z - flaw w n r K' z' =
      flaw w n r K (z-z') + flaw w n r (K-K') z' := by
  have m := mask_γ w
  have hc : ContDiff ℝ 2 (lipMask w) := (m.short.contDiff_wrap m.smooth).of_le (by decide)
  simp only [flaw,← map_sub,← map_add]
  exact congrArg _ (funext fun i => fret_jump hc (hz i) (hz' i) hr _ _)

end

structure Melody (k : ℕ) (B : Hy ℝ) (K : Hy (ℤ → Ink)) : Prop where
  motifs (j : Hy ℤ) : Motif k B (K j)
  shifts (j : Hy ℤ) : Ev (Maps (vsob 5) (vsob 3) (shift N U (K j)))

namespace Studio

variable (h : Studio C d k c)
include h

theorem fits (hz : Chorus c d k A z) :
    Ev (∀ i, Fits (vsob 5) (z i)) :=
  ev_forall.mpr fun i => (hz.music i).field.fits h.level

variable [Later] [TorBoxAPI] [DilationAPI] [TraceAPI]
  (hb : 0 < β) (hb' : β ≤ 1) {K K' : Hy (ℤ → Ink)}
include hb hb'

theorem discordant (hK : Melody (β := β) k B K) (hz : Chorus c d k A z) :
    flaw c.w N U K z ≲g[subpow, plusG N k] N^(-β)*(A*B) := by
  have hu : U ≲ₛ N^2 := by dgrow [n1,freq_le hb'] unfolding [shiftFreq]
  have hs : flaw c.w N U K z ≲g[subpow, scH N k] N^(-sExp)*(N/U*A*B) :=
    h.cloth'.patch_sc fun j =>
      fret_bound h.level (shift_ge hb) hu h.mask (hK.motifs j) (hK.shifts j)
        ((hz.music j).field.fits h.level) (h.play (hz.music j) (hz.cropped j))
  exact (gbound_twoG_raise Freq.huge.pos hs (.of_forall (by norm_num [sExp]))
    (.of_forall (sExp_le (by have := h.level;omega)))).trans
      (by dgrow [n1] unfolding [shiftFreq])

end Studio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch
