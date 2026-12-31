module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Album
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.CartoonClose

/-!
# Actual geometry

For an exposure we set up an actual negative, with a clean partner
using the _same_ interior grid. The critical point API thus gives
the fine center on a fixed aperture patch.

Why this localizes? Walks supplied by the short-chain criteria
hand us candidates in the residual test for the negative.
They pass it first at a low accuracy, then at a much higher accuracy
when we know the whole frequency profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar
open Ultra Param Ch Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

local notation "yc" => Budget.level YY
open Bichar Cal Stab Geo Code

theorem momentum_smul [Master] [MasterSym] {c : Ch.Coeff} {s t K : ℝ} {x k : V 3}
    (p : 0 < K) :
    (front c).p s t x (K • k) = K • (front c).p s t x k := by
  ext j
  simp only [Band.p,pd]
  rw [show (fun z => front c s t z (K • k)) = K • (fun z => front c s t z k)
    from funext fun _ => phase_smul p, fderiv_const_smul_field]
  rfl

lemma sightGap_smul {K : ℝ} (p : 0 < K) (f : Face) (x k : V 3) :
    sightGap f (x, K • k) = sightGap f (x, k) := by
  rw [sightGap,sightGap, show (x,K • k) = rescale K (x,k) from rfl,normed_rescale p]

lemma sightGap_le (f : Face) (x y k : V 3) :
    sightGap f (x,k) ≤ ‖x-y‖ + sightGap f (y,k) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (normed (y,k)) _).trans ?_
  exact add_le_add (by simp [normed,Prod.norm_def]) le_rfl

lemma Y.k_gap {n : ℕ} (y d : Y n) (i : ℕ) :
    ‖y.k i - d.k i‖ ≤ ‖y-d‖ := by
  unfold Y.k
  split
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => norm_le_pi_norm (y-d) _)
  · simp

lemma Negative.x_gap {n : ℕ} (N : Negative n) (z : W) (y d : Y n) (i : ℕ) :
    ‖(N).x z y (i+1) - (N).x z d (i+1)‖ ≤ ‖y-d‖ := by
  simp only [Negative.x,Nat.succ_ne_zero,ite_false]
  split
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => norm_le_pi_norm (y-d) _)
  · simp

namespace WalkIn

section

variable {n : ℕ} {S : Scan} {z : W} {g : Met} {u : ℝ} {w : Walk}

local notation "G" => S.slots z
local notation "N" => S.negative n
local notation "arr" i:arg => w.arrival g G (S.G.lo + i)
local notation "v" i:arg => w (S.G.lo + i)

lemma last_eq (h : S.G.hi = S.G.lo + n + 1) :
    w.last g G = arr n := by
  unfold Walk.last
  rw [show (S.slots z).hi = _ from h, Nat.add_sub_cancel]

lemma mem (h : S.G.hi = S.G.lo + n + 1) {i : ℕ} (hi : i ≤ n) :
    S.G.lo + i ∈ (G).steps := by
  rw [Grid.mem_steps]
  change S.G.lo ≤ _ ∧ _ < S.G.hi
  omega

variable (S z g u w) in
structure Traced (y : Y n) : Prop where
  label : y .u = u
  k (i : ℕ) : i ≤ n → y.k i = S.K⁻¹ • (v i).2
  x (i : ℕ) : i ≤ n → (N).x z y (i+1) = (arr i).1
  pred (i : ℕ) : i ≤ n → (N).pred z y i = (v i).1
  p (i : ℕ) : i ≤ n → (N).p z y i = S.K⁻¹ • (arr i).2
  gap (i : ℕ) : i < n → phaseErr ‖(v i).2‖ (arr i) (v (i+1)) ≤ ‖(v i).2‖ ^ (-0.45 : ℝ)
  first : ‖(v 0).1 - (N).x z y 0‖ ≤ ‖(v 0).2‖ ^ (-0.45 : ℝ)
  χ (i : ℕ) : i ≤ n+1 → S.F.χ ((N).x z y i) ≠ 0

theorem traced [Master] [MasterSym] {M : Masks} {c : Ch.Coeff}
    (h : S.G.hi = S.G.lo + n + 1)
    (p : 0 < S.K) (hs : S.F.S = front c)
    (hw : PointPass g S.F M S.imp G ((N).right z) ((N).left z u) w) :
    ∃ y : Y n, Traced S z g u w y := by
  let y : Y n := Y.tab u (fun i => S.K⁻¹ • (v i).2) (fun i => (arr (i-1)).1)
  have hk (i : ℕ) (hi : i ≤ n) : y.k i = S.K⁻¹ • (v i).2 := Y.k_tab hi ..
  have hx (i : ℕ) (hi : i ≤ n) : (N).x z y (i+1) = (arr i).1 := by
    rcases hi.lt_or_eq with lt|rfl
    · rw [Negative.x_tab _ _ (by omega) lt]
      simp
    · rw [Negative.x_last, ← last_eq h, hw.last]
  have left : (N).x z y 0 = (N).left z u := Negative.x_zero ..
  have hn : (N).S = front c := hs
  refine ⟨y,rfl,hk,hx,?_,?_,?_,left.symm ▸ hw.first,?_⟩
  · intro i hi
    rw [Negative.pred,Negative.read,hx i hi,hk i hi,hn,y_smul (inv_pos.mpr p),
      hw.walk.pos _ (mem h hi),hs,add_assoc,S.slots_time h,S.slots_time h]
  · intro i hi
    rw [Negative.p,Negative.read,hx i hi,hk i hi,hn,momentum_smul (inv_pos.mpr p),
      hw.walk.mom _ (mem h hi),hs,add_assoc,S.slots_time h,S.slots_time h]
  · intro i hi
    rw [← add_assoc]
    exact hw.walk.gap _ (mem h hi.le) (show _ < S.G.hi by omega)
  · rintro (_|i) hi
    · rw [left]
      exact hw.χ
    · rw [hx i (by omega)]
      exact (hw.walk.gate _ (mem h (by omega))).aperture

variable {y : Y n} (T : Traced S z g u w y)
include T

lemma Traced.enter (p : 0 < S.K) :
    (N).enter z y ≤ ‖(v 0).2‖ ^ (-0.45 : ℝ) + sightGap S.src (v 0) := by
  rw [Negative.enter,T.k 0 (by omega),sightGap_smul (inv_pos.mpr p)]
  refine (sightGap_le _ _ (v 0).1 _).trans (add_le_add ?_ le_rfl)
  rw [norm_sub_rev]
  exact T.first

lemma Traced.leave (h : S.G.hi = S.G.lo + n + 1) (p : 0 < S.K) :
    (N).leave z y = sightGap S.dst (w.last g G) := by
  rw [Negative.leave,T.p _ le_rfl,T.x _ le_rfl,sightGap_smul (inv_pos.mpr p),last_eq h]
  rfl

lemma Traced.norm (p : 0 < S.K) {i : ℕ} (hi : i ≤ n) :
    ‖y.k i‖ = S.K⁻¹ * ‖(v i).2‖ := by
  rw [T.k i hi,norm_smul,Real.norm_of_nonneg (by positivity)]

lemma Traced.left (p : 0 < S.K) (hw : 0 < ‖(v 0).2‖) :
    (N).leftErr z y =
      ‖y.k 0‖ * ((S.K * z .q - deriv ((N).left z) u ⬝ᵥ (v 0).2) / ‖(v 0).2‖) := by
  rw [T.norm p (by omega),Negative.leftErr,T.k _ (by omega),T.label,dotProduct_smul, smul_eq_mul]
  field_simp

lemma Traced.pred_le {i : ℕ} (hi : i ≤ n) :
    ‖(N).pred z y i - (N).x z y i‖ ≤ ‖(v (i-1)).2‖ ^ (-0.45 : ℝ) := by
  rw [T.pred _ hi]
  rcases i with _|i
  · exact T.first
  · rw [T.x i (by omega),norm_sub_rev]
    simp only [Nat.succ_sub_one]
    exact (le_add_of_nonneg_right (by positivity)).trans (T.gap _ hi)

lemma Traced.link {i : ℕ} (hi : i < n) (p : 0 < S.K) (hw : 0 < ‖(v i).2‖) :
    ‖(N).p z y i - y.k (i+1)‖ ≤ ‖(v i).2‖ ^ (-0.45 : ℝ) * ‖y.k i‖ := by
  rw [T.p _ hi.le,T.k _ hi,← smul_sub,norm_smul,T.norm p hi.le,
    Real.norm_of_nonneg (by positivity),mul_left_comm _ S.K⁻¹]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_iff₀ hw).mp ((le_add_of_nonneg_left (by positivity)).trans (T.gap _ hi))

end

variable [Scale]
variable {P : Hy PassPlan} {S : Hy Scan} {n : Hy ℕ} {a : Hy ℝ} {z : Hy W}
  {g : Hy Met} {u : Hy ℝ} {w : Hy Walk} {y : Family (Y n)} {η : Hy ℝ} {i : Hy ℕ}
local notation "v" i:arg => w (S.G.lo + i)
local notation "N" => S.negative n
variable [Clock] [Drum] [Master]
structure Wall (P : Hy PassPlan) (S : Hy Scan) (n : Hy ℕ) (η a : Hy ℝ) : Prop where
  window : Window S
  len : Ev (S.G.hi = S.G.lo + n + 1)
  range : Studio.Range S.C S.K P.e
  χ : Ev (∀ x, S.F.χ x ≠ 0 → rad x ≤ 0.13264)
  std : Std YY η
  pos : Ev (0 < η)
  le : Ev (a ≤ η/2)

variable (H : Wall P S n η a) (h : ImageWalk P S n a z g u w)
include H h

lemma band (hi : Ev (i ≤ n)) : ∃ e : Hy ℝ, Studio.Range S.C ‖(v i).2‖ e := by
  obtain ⟨M,t⟩ := h.pass
  let j : Hy ℕ := S.G.lo + i
  exact H.window.engine.band (imp := (S.slots z).pulse S.imp j) (s := (S.slots z).time j)
    (t := (S.slots z).time (j+1)) (x := (w.arrival g (S.slots z) j).1)
    (filter_all _ => ((¡t).walk.gate _ (mem ¡(H.len) ¡hi)).amp)

lemma band_pos (hi : Ev (i ≤ n)) : Ev (0 < ‖(v i).2‖) :=
  (band H h hi).choose_spec.pos

variable (T : Ev (Traced S z g u w y))
include T

lemma residual {r : Hy ℝ} (rs : Std YY r) (rp : Ev (0 < r)) (re : Ev (r ≤ P.e))
    (rates : ∀ {i : Hy ℕ}, Ev (i ≤ n) → ∃ e : Hy ℝ, Studio.Range S.C ‖(v i).2‖ e ∧ Ev (r ≤ e)) :
    Negative.Residual N η z y (hh ^ (0.45*r)) := by
  let : Fact Scale.Ok := ⟨H.window.engine.ok⟩
  have p := H.range.pos
  have rate {i : Hy ℕ} (hi : Ev (i ≤ n)) :
      ‖(v i).2‖ ^ (-0.45 : ℝ) ≲[sub] hh ^ (0.45*r) := by
    obtain ⟨e,g,le⟩ := rates hi
    have k : ExactCost (-e) ‖(v i).2‖ := ⟨g.pos,(g.scale scaleOk).1,(g.scale scaleOk).2⟩
    exact ((k.rpow (.const (-0.45))).cost.mono (filter_all _ => by linarith [¡le])).real
  have o : Ev (0 ≤ n) := .of_forall (by omega)
  have nrm : Ev (‖y.k 0‖ = S.K⁻¹ * ‖(w.first (S.slots z)).2‖) :=
    filter_all _ => (¡T).norm ¡p ¡o
  have fst : ‖y.k 0‖ ≐[yc] 1 := by ugrow [h.freq,nrm,p]
  have tiny : hh ^ (0.45*r) ≺[sub] 1 :=
    scaleOk.strict_rpow (rs.map _) (rp.mono (by intros; positivity))
  have le : Ev (a ≤ η) := filter_all _ => by linarith [¡(H.le),¡(H.pos)]
  constructor
  · exact tiny
  · exact filter_all _ => by rw [(¡T).label]; exact (¡(h.small)).trans ¡le
  · have : Ev (‖(v 0).2‖ ^ (-0.45 : ℝ) ≤ η/2) := by
      ugrow [rate o,tiny,(H.std.map Inv.inv).level_bound,H.pos,level_le_sub]
    filter_upwards [this,h.first,T,p,H.le] with _ f g t p le
    exact (t.enter p).trans ((add_le_add f (g.trans le)).trans (by linarith))
  · exact filter_all _ => by rw [(¡T).leave ¡(H.len) ¡p]; exact (¡(h.last)).trans ¡le
  · exact filter_all _ => fun i hi => (¡(H.χ)) _ ((¡T).χ i hi)
  · refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    filter_upwards [band_pos H h hi,T,p,hi] with _ h t p hi
    apply norm_pos_iff.mp
    rw [t.norm p hi]
    positivity
  · exact fst
  · refine Budget.Bound.trans (.of_ev_eq (filter_all _ => (¡T).left ¡p ¡(band_pos H h o))) ?_
    exact ((fst.1.mono level_le_sub).mul_left h.derivative).trans
      (scaleOk.rpow_le (re.mono (by intros; gcongr)))
  · intro i hi
    exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (filter_all _ => (¡T).pred_le ¡hi)) (rate (hi.mono (by intros; omega)))
  · intro i hi
    have ih := hi.mono (·.le)
    exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (filter_all _ => (¡T).link ¡hi ¡p ¡(band_pos H h ih))) ((rate ih).mul .rfl)

variable [Gait] {C : Family (W → Y n)}

lemma range (q : Negative.Fine N P.o S.δ η z C) (hi : Ev (i ≤ n)) :
    Studio.Range S.C ‖(v i).2‖ P.e := by
  have lo := residual H h T (r:=b/10) (by upar) (by upar) H.range.lo (fun hi =>
    (band H h hi).imp fun _ k => ⟨k,k.lo⟩)
  have c : ‖y.k i - (C z).k i‖ ≺[sub] 1 :=
    Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) (.of_forall (Y.k_gap ..)))
      ((q.stable lo).trans_strict lo.tiny)
  apply H.range.of_same H.window.engine.ok (band_pos H h hi)
  have f := q.contact.freq hi
  have k : ‖y.k i‖ ≐[sub] ‖(C z).k i‖ := .norm_of_close (c.trans_bound f.2)
  ugrow [k,f,H.range.pos,
    show Ev (‖y.k i‖ = S.K⁻¹ * ‖(v i).2‖) from filter_all _ => (¡T).norm ¡(H.range.pos) ¡hi]

omit T in
theorem hit [MasterSym] (q : Negative.Fine N P.o S.δ η z C) :
    WalkHit P S z (C z) g u w := by
  obtain ⟨M,hw⟩ := h.pass
  obtain ⟨y,T⟩ := ev_exists'.mp (show Ev (∃ y : Y n, Traced S z g u w y) from filter_all _ =>
    traced ¡(H.len) ¡(H.range.pos) ¡(H.window.front) ¡hw)
  have d := q.stable (residual H h T H.range.std H.range.epos (.of_forall le_rfl)
    (fun hi => ⟨_,range H h T q hi,.of_forall le_rfl⟩))
  constructor
  · refine Budget.Bound.trans (.of_abs_le ?_) d
    filter_upwards [T] with _ t
    rw [← t.label]
    exact (norm_le_pi_norm (y-C z) .u).trans (le_abs_self _)
  · intro i hi
    refine Budget.Bound.norm_of_le ?_ d
    exact filter_all _ => by rw [← (¡T).k i ¡hi]; apply Y.k_gap
  · intro i hi
    refine Budget.Bound.norm_of_le ?_ d
    exact filter_all _ => by rw [← (¡T).x i ¡hi]; apply Negative.x_gap

end WalkIn

section
variable [Scale] {C D : Hy Studio}

lemma range_congr {k e : Hy ℝ} (g : Studio.Range C k e) (h : Ev (C = D)) :
    Studio.Range D k e :=
  {g with hi := filter_all _ => ¡h ▸ ¡g.hi}

lemma engine_congr {t : Hy Met} {F : Hy Sym} (g : Engine C t F) (h : Ev (C = D)) :
    Engine D t F := by
  have m := g.medium
  have q := g.valid
  have lo : NearTime C.lo D.lo := by
    unfold NearTime
    ugrow [show Ev (C.lo = D.lo) from h.mono fun e => congrArg _ e]
  have hi : NearTime C.hi D.hi := by
    unfold NearTime
    ugrow [show Ev (C.hi = D.hi) from h.mono fun e => congrArg _ e]
  refine {g with
    band := fun a => (g.band a).imp (fun _ r => range_congr r h)
    test := fun a => g.test {a with
      rng := range_congr a.rng (h.mono Eq.symm)
      slot := filter_all _ => (¡h).symm ▸ ¡a.slot}
    valid := ⟨q.ok,lo.symm.trans (q.near.trans hi),
      .trans (.of_ev_eq (h.mono fun e => congrArg _ e.symm)) q.small,
      q.std_top.congr (h.mono fun e => congrArg _ e),
      filter_all _ => ¡h ▸ ¡q.one_le⟩
    medium := { m with
      regular := fun a => m.regular (lo.trans a)
      lives := fun a b => m.lives (lo.trans a) (lo.trans b)
      vel := fun a => m.vel (lo.trans a)
      norm_cov := fun a => m.norm_cov (lo.trans a)
      lip_cov := fun a b => m.lip_cov (lo.trans a) (lo.trans b)
      sep_cov := fun a => m.sep_cov (lo.trans a)
      freq := fun a => m.freq (lo.trans a)
      disp := fun a => m.disp (lo.trans a)
      lip_ray := fun a => m.lip_ray (lo.trans a)
    }
  }

end

lemma Negative.Cuts.of_grid [Scale] [Gait] {n : Hy ℕ} {N : Family (Negative n)} {o : Hy ℝ}
    {z : Hy W} {G : Hy Ch.Grid} {C : Hy Studio}
    (v : Studio.Valid C) (step_eq : Ev (C.step = step)) (near : NearTime o C.lo)
    (g : Grid.Good G C) (s : Ev (StrictCuts G))
    (d : Ev (G.hi = G.lo + n + 1))
    (m : Ev (∀ i ≤ n+1, G.time (G.lo+i) = N.time z i)) :
    Negative.Cuts N o z := by
  constructor
  · filter_upwards [step_eq,d,m,s,g.fits] with _ r d m s f i hi
    have h : G.lo+i ∈ G.steps := G.mem_steps.mpr (by omega)
    rw [← m (i+1) (by omega), ← m i (by omega), ← add_assoc,← r]
    exact ⟨sub_pos.mpr (s _ h),(f.2 _ h).2.2.2⟩
  · intro i j e
    change Ev (0 ≤ i ∧ i ≤ j ∧ j ≤ n+1) at e
    change ↑(j-i) ≲[yc] N.time z j - N.time z i + 1
    have t := g.sparse (G.lo+i) (G.lo+j) (by filter_upwards [e,d]; intros; omega)
    simp only [Nat.add_sub_add_left] at t
    refine t.trans (.of_ev_eq ?_)
    filter_upwards [e,m] with _ e m
    rw [m j e.2.2, m i (by omega)]
  · intro i hi
    apply near.trans
    apply v.near_of
    filter_upwards [hi,m,g.fits,d] with _ hi m f d
    rw [← m i hi]
    exact f.time_mem (by omega) (by omega)

lemma Negative.Contact.radius [Scale] {n : Hy ℕ} {N : Family (Negative n)} {δ : Hy ℝ}
    {y : Family (Y n)} (f : Negative.Contact N δ mark y) :
    Ev (rad (sp N.src.center) ≤ 0.129) ∧ Ev (rad (sp N.dst.center) ≤ 0.129) := by
  have e : ‖pose mark‖ ≺[yc] 1 := by simp [mark]; ugrow []
  have m {g : Hy Face} {x k : Hy (V 3)} (a : sightGap g (x,k) ≺[yc] 1) :
      Mic 0 x (sp g.center) :=
    Mic.of_zero (.norm_gap_symm (Budget.Bound.trans_strict
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_left ..))) a))
  exact ⟨Roll.rad_growth (m (f.enter e)) (f.inner.mono fun h => h 0 (by omega)) (by norm_num),
    Roll.rad_growth (m (f.leave e)) (f.inner.mono fun h => h _ le_rfl) (by norm_num)⟩

section
variable [Device] [Built] [Bench] [Scope] [Stock] [Clock] [Annual] [Gait] [Graphite]
variable [Scale] {P : Hy PassPlan} {S : Hy Scan} {n : Hy ℕ} {z : Hy W} {i : Hy ℕ}
local notation "D" => P.day S n
local notation "N" => S.negative n
local notation "N₀" => Day.film D n

namespace Exposed
variable (h : Exposed P S)
include h

lemma airs : Airing P.τ P.o := ⟨h.alive,h.ticket⟩

lemma ok : Scale.Ok := h.alive.ok

lemma band' : Studio.Range (Ch.stage P.l P.r) S.K P.e := range_congr h.band h.stage

lemma exact_K : ExactCost (-P.e) S.K :=
  ⟨h.band.pos,(h.band.scale h.ok).1,(h.band.scale h.ok).2⟩

lemma low : NearTime P.o S.C.lo :=
  Budget.Bound.trans (.of_ev_eq (show Ev (S.C.lo - P.o = P.l - P.o) from
    filter_all _ => by rw [¡h.stage]; rfl)) h.near

lemma width : Ev (S.C.step = step) := filter_all _ => by rw [¡h.stage]; rfl

lemma len : Ev (S.G.hi = S.G.lo + (S.G.hi - S.G.lo - 1) + 1) := by
  have e : 0 ≺[yc] 1 := by ugrow []
  have a : Ev (S.G.lo < S.G.hi) := (h.cuts e e).1.lt
  exact a.mono fun _ => by omega

lemma patch : Aperture (fun z => Ev ((S.slots z).Fits S.C)) := by
  apply Aperture.of_patch (p := fun w => Ev ((S.grid (w.1 0) (w.2 0)).Fits S.C))
  refine OnPatch.of_ev (p:= fun w : Aim => (S.grid (w.1 0) (w.2 0)).Fits S.C) ?_
  intro w hz
  have p : ‖pose (repack 1 w)‖ ≺[yc] 1 := by simpa using hz
  exact (h.cuts (Album.pose_little p).1 (Album.pose_little p).2).1.fits

private lemma near_tick {f g : Hy Face} (a : NearFace f g (3*A)) :
    g.center 0 - f.center 0 ≺[yc] 1 := by
  obtain ⟨_,_,_,e⟩ := a
  have k : hh ^ (3*(A:ℝ)) ≺[sub] 1 := h.ok.strict_rpow (by upar) (by upar)
  have t : Ev (|g.center 0 - f.center 0| ≤ ‖f.center - g.center‖) :=
    .of_forall (by intro; rw [abs_sub_comm]; exact norm_le_pi_norm (f.center-g.center) _)
  ugrow [e.center,k,level_le_sub,t]

variable [Drum] [Master] [SketchAPI]

lemma engine : Engine S.C g₀ S.F :=
  let ⟨_,_,k⟩ := h.kernel
  engine_congr k.engine (h.stage.mono Eq.symm)

lemma front : Ev (S.F.S = Ch.front (lc 0)) :=
  let ⟨_,_,k⟩ := h.kernel; k.S

variable (d : Ev (S.G.hi = S.G.lo + n + 1))
include d

lemma active_cuts (e : ‖pose z‖ ≺[yc] 1) : Negative.Cuts N P.o z :=
  let ⟨g,f⟩ := h.cuts (Album.pose_little e).1 (Album.pose_little e).2
  Negative.Cuts.of_grid h.engine.valid h.width h.low g f d
    (filter_all _ => fun _ _ => S.slots_time ¡d _ _)

lemma clean_cuts (e : ‖pose z‖ ≺[yc] 1) : Negative.Cuts N₀ P.o z := by
  obtain ⟨g,f⟩ := h.cuts ((h.near_tick h.near_src).add (Album.pose_little e).1)
    ((h.near_tick h.near_dst).add (Album.pose_little e).2)
  apply Negative.Cuts.of_grid h.engine.valid h.width h.low g f d
  filter_upwards [d] with _ d i hi
  simp only [Scan.grid,Grid.ends_time,Grid.ends_lo,d,add_assoc,Nat.add_left_cancel_iff,Nat.add_eq_left,
    Negative.time,PassPlan.day,Day.film,ticks]
  split
  · abel
  split
  · abel
  rw [ite_eq_left (by omega)]

omit d in
lemma two [Tempo] : Ev (S.G.lo + 2 ≤ S.G.hi) := by
  have ts : Std YY t := by upar
  have dur : Ev (step < P.bow.r 0 - P.bow.l 0) := by
    ugrow [h.bright.duration,h.ok.L_pos,h.ok.one_strict_L,(ts.map Inv.inv).level_bound,
      show Ev (0 < t) from by upar, step_std.level_bound]
  by_contra ng
  have e : Ev (S.G.hi = S.G.lo + 0 + 1) := by
    filter_upwards [ev_not.mpr ng,h.len] with _ a b; omega
  apply ng
  filter_upwards [(h.clean_cuts (n:=0) e (z:=mark) (by simp [mark]; ugrow [])).short,dur] with _ c u
  have x := (c 0 le_rfl).2
  rw [Negative.time_zero,Negative.time_last] at x
  exact False.elim (u.not_ge x)

lemma raised [ClockOK] [Soundstage] : Negative.Raised N P.o (lc 0) where
  art := art_lc h.alive
  front := h.front
  src := h.src.sharp
  dst := h.dst.sharp
  cuts _ := h.active_cuts d
  soft_src := h.src
  soft_dst := h.dst
  typed n := phase_typed (n.alive h.alive)

variable [Cal.Program] [CartoonCloseAPI]

omit d [SketchAPI] in
lemma gap : Negative.Gap N N₀ P.o (lc 0) (clean P.τ) (3*A) where
  art := h.airs.art_near
  src := h.near_src
  dst := h.near_dst
  tick e := (Cost.diff_of_eq (e.mono fun e => (ite_eq_left e).symm)).real

lemma day [CartoonAPI] : Day.Success P.o D n where
  story := h.airs.story
  bright := h.bright
  pos := h.pos
  h := h.h
  K := ⟨_,h.band.std,h.exact_K,h.band.lo,h.hi⟩
  cuts _ := h.clean_cuts d

end Exposed

lemma Exposed.value [BuiltOK] (h : Exposed P S) : S.D ≐[powb] 1 := by
  have a : Ev (P.h ≤ 1) := by ugrow [h.h,h.ok.strict,level_le_sub]
  have q : hh ≐[powb] 1 := by simpa using h.ok.powb_rpow (.const 1)
  have v : P.h ≐[powb] 1 := by ugrow [q,h.h,level_le_sub,sub_le_powb]
  have p := gain_bounds.all P.node
  have l : Ev (-(charge P.node) ≤ 0) := by unfold charge; upar [p]
  have r : Ev (-2 ≤ -(charge P.node)) := by unfold charge; upar [p]
  have l' := show Ev (1 ≤ P.h ^ (-(charge P.node))) from filter_all _ => by
    simpa using Real.rpow_le_rpow_of_exponent_ge ¡h.pos ¡a ¡l
  have r' := show Ev (P.h ^ (-(charge P.node)) ≤ (P.h^2)⁻¹) from filter_all _ => by
    simpa [Real.rpow_neg (¡h.pos).le] using Real.rpow_le_rpow_of_exponent_ge ¡h.pos ¡a ¡r
  have price : Ev (S.D = (S.K * P.h) * P.h ^ (-(charge P.node)) * (if S.imp then S.K⁻¹ else 1)) :=
    h.price
  have k := h.band.moderate h.ok
  have m : (if S.imp then S.K⁻¹ else 1) ≐[powb] 1 := by
    by_cases e : Ev (S.imp = true)
    · ugrow [k,show Ev ((if S.imp then S.K⁻¹ else 1) = S.K⁻¹) from e.mono fun w => ite_eq_left w]
    · ugrow [show Ev ((if S.imp then S.K⁻¹ else 1) = 1) from
        (ev_not.mpr e).mono fun w => ite_eq_right w]
  ugrow [l',r',v,price,m,k]

variable [Cal.Program] [Master] [Drum]
variable {C : Family (W → Y n)} {a η R : Hy ℝ}

variable (P S C η) in
/-- A point of our aperture. -/
structure Take (z : Hy W) : Prop extends Exposed P S where
  order : Ev (S.G.hi = S.G.lo + n + 1)
  fine : Negative.Fine N P.o S.δ η z C
  close : Negative.Close N N₀ (3*A) z (C z) ((D).center n z)
  scene : Day.Scene P.o D n z
  fits : Ev ((S.slots z).Fits S.C)
  faces : PairFaces (FaceGear.Ticket True S.src) (FaceGear.Ticket True S.dst) (pose z)
  aligned : PairFaces (FaceGear.Gap (3*A) S.src P.bow.src) (FaceGear.Gap (3*A) S.dst P.bow.dst)
    (pose z)

variable (P S C a η R) in
/-- An aperture, with the walks and frequency room needed for a stroke. -/
structure Screen : Prop where
  std : Std YY a
  pos : Ev (0 < a)
  wall : WalkIn.Wall P S n η a
  view {z : Hy W} : Negative.Here a z → ∀ w : Hy W, Mic 0 z w → Take P S C η w
  std_R : Std YY R
  pos_R : Ev (0 < R)
  room {z : Hy W} : ‖z - mark‖ ≺[yc] 1 →
    Ev (‖(C z).k 0‖ ∈ Set.Icc (R/2)⁻¹ (R/2))

omit [Drum] in
private lemma choose_room (w : Aperture (Take P S C η)) :
    ∃ R : Hy ℝ, Std YY R ∧ Ev (0 < R) ∧
      ∀ z : Hy W, ‖z - mark‖ ≺[yc] 1 → Ev (‖(C z).k 0‖ ∈ Set.Icc (R/2)⁻¹ (R/2)) := by
  obtain ⟨r,k,s,t,p,e⟩ := OnPatch.uniform (k:=YY) (d:= fun z => ‖z-mark‖)
    (p:= fun z => 0 < ‖(C z).k 0‖)
    (a:= fun z => ‖(C z).k 0‖ + ‖(C z).k 0‖⁻¹) (by
      intro z hz
      have m := (w.mark hz).fine.contact.first
      constructor <;> ugrow [m])
  refine ⟨(|k|+1)*2,t.map (fun x => (|x|+1)*2),.of_forall (by intro; positivity),?_⟩
  intro z hz
  filter_upwards [OnPatch.small_lt hz s p,e] with _ l e
  rw [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  obtain ⟨a,b⟩ := e z (by simpa using l.le)
  have q := (le_abs_self _).trans (b.trans (le_abs_self _))
  refine ⟨(inv_le_comm₀ (by positivity) a).mpr ?_,?_⟩ <;> linarith [inv_pos.mpr a]

namespace Exposed
variable [SketchAPI] [CartoonCloseAPI] [CartoonAPI] [ClockOK] [Soundstage] [NegAPI] [Tempo] [BuiltOK]
variable (h : Exposed P S) (d : Ev (S.G.hi = S.G.lo + n + 1))
include h d

theorem screen : ∃ (C : Family (W → Y n)) (a η R : Hy ℝ), Screen P S C a η R := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  have r := h.raised d
  have b := h.day d
  have g := h.gap (n:=n)
  obtain ⟨η,s,p,C,T⟩ := NegAPI.actual b.base r g
  have i : Aperture (Negative.Here η) := ⟨η,s,p,fun _ t => t⟩
  have w : Aperture (Take P S C η) :=
    ((((i.and b.scene).and h.patch).and (.of_patch (pair_faces
      (FaceGear.ticket h.src.sharp (fun _ : True => h.src))
      (FaceGear.ticket h.dst.sharp (fun _ => h.dst))))).and
      (g.faces r.toPre b.base.toPre)).mono (fun z ⟨⟨⟨⟨a,f⟩,m⟩,u⟩,v⟩ =>
        ⟨h,d,(T z a).1,(T z a).2,f,m,u,v⟩)
  have rad := (w.mark (z:=mark) (by simp; ugrow [])).fine.contact.radius
  obtain ⟨R,sR,pR,eR⟩ := choose_room w
  obtain ⟨a,u,v,q⟩ := w.loupe
  refine ⟨C,min a (η/2),η,R,u.map₂ s (fun x y => min x (y/2)),
    filter_all _ => lt_min ¡v (half_pos ¡p),
    ⟨⟨h.engine,h.front,h.two,h.value,rad.1,rad.2⟩,d,h.band,?_,s,p,
      .of_forall (min_le_right _ _)⟩,
    fun x => q _ {x with pose := x.pose.mono fun t => le_of_le_min_left t},
    sR,pR,fun x => eR _ x⟩
  obtain ⟨_,_,k⟩ := h.kernel
  filter_upwards [k.border.range,k.χ] with _ e f x ne
  rw [f] at ne
  refine (lt_of_not_ge (fun l => ne (PDE.cutRad_zero
    ((by norm_num : (0:ℝ) ≤ 0.12).trans e.1.le) e.2.1 l))).le.trans
    (e.2.2.le.trans (by norm_num [Rcpu]))

omit d in
theorem frame_window : Window S :=
  let ⟨_,_,_,_,k⟩ := h.screen h.len; k.wall.window
end Exposed

namespace Screen
variable (s : Screen P S C a η R)
include s

lemma marked (e : ‖z-mark‖ ≺[yc] 1) : Negative.Here a z :=
  Aperture.marked s.std s.pos e

lemma take (i : Negative.Here a z) : Take P S C η z := s.view i z (Mic.of_zero (by simp; ugrow []))

lemma mark : Take P S C η mark := s.take (s.marked (by simp; ugrow []))

theorem resolves [MasterSym] (i : Negative.Here a z) : Resolved P S a z (C z) := by
  have h := s.take i
  refine ⟨?_,fun _ => h.fine.contact.freq,fun e => WalkIn.hit s.wall e h.fine⟩
  have m := h.fine.contact.label.trans_strict
    (h.toExposed.ok.strict_rpow (by upar) (by upar))
  have g : C z .u - (z .v + S.δ) ≺[yc] 1 := by ugrow [m,level_le_sub]
  have b := g.add h.bright.delta
  simpa [← sub_sub] using b

end Screen
end

/-! ## Slot regularity -/

section
variable [Scale] [Fact Scale.Ok]

lemma mask_silk {C : Hy Studio} {K e : Hy ℝ} {y : Hy Args} {m : Hy Band}
    (h : Band.MaskAt 0 C m)
    (r : Studio.Range C K e) (s : Ev (C.Slot y.1 y.2.1))
    (p : Ev (rad y.2.2.1 ≤ 0.12892)) (u : ‖y.2.2.2‖ ≐[sub] 1) :
    Silk True (onScale K m) y ∧ Ev (|onScale K m y| ≤ 1) := by
  let v : Hy ℝ := ‖y.2.2.2‖
  have a : Ev (0 < v) := by unfold v; ugrow [u]
  let f : Hy (Args → Args) := fun x => (x.1,x.2.1,x.2.2.1,v⁻¹ • x.2.2.2)
  have t : Studio.Test C (K*v) e y.1 y.2.1 y.2.2.1 (v⁻¹ • y.2.2.2) := by
    refine ⟨r.of_same scaleOk (filter_all _ => mul_pos ¡r.pos ¡a) (by unfold v; ugrow [u]),
      s,p.mono (fun p => (norm_le_rad _).trans (p.trans (by norm_num))), ?_⟩
    have m : Ev (‖v⁻¹ • y.2.2.2‖ = 1) := filter_all _ => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (¡a).le)]
      exact inv_mul_cancel₀ (¡a).ne'
    ugrow [m]
  have b : Silk True (onScale (K*v) m) (f y) :=
    Silk.typed (by simpa only [zero_mul] using (h.typed t))
  have i := Silk.id_sub (x:=y) (d:=True)
  have c : Cost 0 v⁻¹ := .of_real_one (by unfold v; ugrow [u])
  have j : Silk True (fun x => f x - f y) y :=
    i.fst.prod (i.snd.fst.prod (i.snd.snd.fst.prod
      (((Silk.const c).smul i.snd.snd.snd).congr (.of_forall (.of_forall fun _ => (smul_sub ..).symm)))))
  have m' : Ev (∀ x, onScale K m x = onScale (K*v) m (f x)) := by
    filter_upwards [a] with _ a x
    simp only [onScale,f,smul_smul,mul_inv_cancel_right₀ a.ne']
  exact ⟨(b.comp_centered j).congr (m'.mono fun h => .of_forall h),
    filter_all _ => by rw [¡m']; exact ¡(h.bounded t)⟩

lemma Silk.render {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Hy (X → Y)} {x : Hy X}
    (low : Jet penOrd 0 0 f x) (high : Typed penFee 0 f x) :
    Silk True f x := by
  intro _ _ r k s
  cases r with
  | sharp => exact Thread.pen low k s
  | high _ l => exact (high k s).mono_p (.of_forall
      (le_trans (by norm_num [penFee,b0]) l.le))
end
variable [Device] [Built] [Bench] [Scope] [Stock] [Clock] [Annual] [Gait] [Graphite]
variable [Scale] {P : Hy PassPlan} {S : Hy Scan} {n : Hy ℕ} {z : Hy W} {i : Hy ℕ}
local notation "D" => P.day S n
local notation "N" => S.negative n
local notation "N₀" => Day.film D n
variable [Cal.Program] [Master]
variable {C : Family (W → Y n)} {a η R : Hy ℝ} {m : Hy Masks} {x : Hy Patch}
local notation "F" => P.roll S m C

namespace Take
variable (h : Take P S C η z)
include h

lemma mem (e : Ev (i ≤ n)) : Ev (S.G.lo+i ∈ S.G.steps) :=
  filter_all _ => WalkIn.mem (z:=z) ¡h.order ¡e

lemma slot (e : Ev (i ≤ n)) : Ev (S.C.Slot ((N).time z i) ((N).time z (i+1))) := by
  filter_upwards [h.fits,h.mem e,h.order] with _ t q d
  rw [← S.slots_time d,← S.slots_time d,← add_assoc]
  exact t.2 _ q

lemma stage_slot (e : Ev (i ≤ n)) :
    Ev ((Ch.stage P.l P.r).Slot ((N).time z i) ((N).time z (i+1))) :=
  filter_all _ => ¡h.stage ▸ ¡(h.slot e)

variable [Drum] [SketchAPI]

lemma S_eq : Ev ((F).N.S = front (lc 0)) := h.toExposed.front

lemma render {X k : Hy (V 3)} (e : Ev (i ≤ n))
    (b : Asking ((N).time z i) ((N).time z (i+1)) X k) (imp : Hy Bool) :
    Render S.F S.K P.e ((N).time z i) ((N).time z (i+1)) X k imp :=
  let ⟨_,_,g⟩ := h.kernel
  g.render h.toExposed.band' (h.stage_slot e) b imp

variable [Fact Scale.Ok] [Tempo] [BuiltOK] [ClockOK] [Soundstage]

lemma rig : Roll.Rig True P.o F z where
  pace := step_le_one
  ask := tariff_lim h.pos h.h P.node
  freq := h.scene.K
  delta := h.bright.delta
  here := h.scene.foundation.cost
  cuts := h.fine.cuts
  faces := h.faces
  contact := h.fine.contact
  sharp := h.fine.jet
  raised _ _ s := h.fine.hi s
  S b := (Silk.render ((art_lc h.alive).phase_jet b.near b.asking)
      (phase_typed (b.near.alive h.alive) b.asking)).congr
      ((h.S_eq (m:=m)).mono fun e => by rw [e])
  side {x} b := by
    have e : Ev (sideJ (F).N.S x = sideJ (front (lc 0)) x) :=
      filter_all _ => by rw [¡(h.S_eq (m:=m))]
    ugrow [e,b.side (art_lc h.alive)]

lemma stock (g : AllowsAt 0 S.C m S.G) : Roll.Stocked True P.o F z where
  toRig := h.rig
  cut {x} _ :=
    let t := h.toExposed.engine
    ⟨.typed (t.χ_typed x),t.χ_bound.all x⟩
  mask {i} {x} b :=
    let e := h.mem b.le
    let t := mask_silk (y := (F).track i (z,x)) (h.allows _ e)
      h.band (h.slot b.le) b.ahead b.ready.asking.sub
    let v := mask_silk (y := (F).track i (z,x)) (g _ e)
      h.band (h.slot b.le) b.ahead b.ready.asking.sub
    ⟨t.1.mul v.1,filter_all _ => le_trans (abs_mul _ _).le
      ((mul_le_mul_of_nonneg_right ¡t.2 (abs_nonneg _)).trans ((one_mul _).le.trans ¡v.2))⟩
  cast {i} _ b :=
    let r := h.render b.le b.ready.asking ((F).pulse i)
    Silk.render r.jet r.typed
  flash _ := Silk.zero

variable [CartoonCloseAPI]

lemma sync (g : AllowsAt 0 S.C m S.G) {u : Hy Fld} (q : ReadCost 0 u) :
    Roll.Sync True False P.o (3*A) F ((D).roll n u) z where
  l := h.stock g
  r := h.scene.stocked q
  rate := ⟨by upar, by upar⟩
  close := h.close
  K := .of_forall rfl
  ask := .of_forall rfl
  delta := .of_forall rfl
  imp := .of_forall rfl
  gap := h.aligned
  S b := (Thread.pen (h.toExposed.airs.art_near.phase b.near b.asking)).congr
    ((h.S_eq (m:=m)).mono fun e => by rw [e]; exact .rfl)

end Take

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
