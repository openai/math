module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Rig.Torque
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Song
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSMark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinCov

/-!
# The stationary inner solver

Proves SongTheory. See ADS. First develop compatibility
at the corner and prepare the decaying solve; then give that solve.

## Corner data and flux compatibility

Passage to the leading operator in the neck; the indicial stage of
the stationary solver. See ADS.

Our corner problem is allowed to have a small error of compatibility.
The space of Killing charges has two directions (time and axis)
that give actual constraints: for exact solution they must vanish.
In solving connectors we track the errors in these two charges
and in divergence, all the way out to the corner.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Rig

set_option autoImplicit false

noncomputable section

section

open ZoomCalc AxK
open scoped Matrix

open Ext Ext.G.Tide Filter

-- Fixed prerequisites in long blocks to highlight common setup.

set_option linter.unusedSectionVars false

section

/-! ### Passing tensor structure through the neck -/

variable [Zoom] {P : Pilot} {w p s q e : ℝ} {T : K} {k : ℤ}
  {f g c : SS.Ten} {x : X4} [EarTheory]

lemma identify
    {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {u v : X4 → E}
    (t : Tuned w p T) (h : Ear w p T k u) (n : Note p k v)
    (d : Ear w p T (k-1) (u-v)) :
    Set.EqOn (Ear.top T k u) v punctured :=
  let ⟨_,b⟩ := d.bounded
  h.top_unique t n b (by push_cast; linarith)

lemma top_motion (t : Tuned w p T) (h : Ear w p T k f)
    {Q : KMat 3 3} (a : Qᵀ * Q = 1) (L : T4 →ₗ[K] T4) :
    Set.EqOn (Ear.top T k (fun y => L (f (action Q y))))
      (fun y => L (Ear.top T k f (action Q y))) punctured := by
  have r := h.comp_action t a
  refine (r.top_linear t L).trans (fun y hy => congrArg L ?_)
  exact identify t r ((h.note_top t).comp_action t.nonneg a)
    ((h.remainder t).comp_action t a) hy

variable [AxK.Theory] [AFTheory] [ArcTheory] [Cal.ZoomTheory]
    [SS.ToolsTheory] [SS.EarOpsTheory] [EE.Theory] [ElemTheory]
    [KmanTheory] [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.FamilyTheory]
    [SS.LinearTheory]

lemma chord (h : Pipe w p T k f) (t : Tuned w p T) : Chord p k (Ear.top T k f) := by
  refine ⟨h.note_top t, ?_, ?_⟩
  · let L : T4 →ₗ[K] T4 :=
      ⟨⟨Matrix.transpose,Matrix.transpose_add⟩,fun _ _ => Matrix.transpose_smul ..⟩
    intro y hy
    exact (h.top_linear t L hy).symm.trans
      ((h.top_congr t (fun x hx => (h.symm x hx).eq.symm) hy).symm)
  intro y hy
  have e : parity = action (-1) := by funext; simp [parity,action,Matrix.neg_mulVec]
  have d := top_motion t h.toEar (Q := -1) (by simp) (Indicial.conjugate parityM)
  rw [← e] at d
  rw [even_iff]
  exact (d hy).symm.trans ((h.top_congr t
    (fun x hx => (even_iff.mp (h.even x hx)).symm) hy).symm)

lemma top_turn (h : Pipe w p T k f) (t : Tuned w p T) (z : K) :
    Set.EqOn (Ear.top T k (SS.turnTen z f))
      (SS.turnTen z (Ear.top T k f)) punctured := by
  obtain ⟨_,a,-,r⟩ := rot_block z
  unfold SS.turnTen
  rw [r]
  exact top_motion t h.toEar a (Indicial.conjugate _)

lemma pipe_turn (h : Pipe w p T k f) (t : Tuned w p T) (z : K) :
    Pipe w p T k (SS.turnTen z f) := by
  have g := SS.turnTen_ok t.nonneg' h.tenOK z
  refine ⟨?_, g.symm,g.even⟩
  obtain ⟨_,a,-,r⟩ := rot_block z
  unfold SS.turnTen
  rw [r]
  exact (h.comp_action t a).linear (Indicial.conjugate _)

lemma chop_pipe (h : Pipe w p T k f) (t : Tuned w p T) (hp : SS.Okay P w) :
    Pipe w p T (k-2) (chop P.g f) :=
  let a := hp.facts.A_ok h.tenOK
  ((warp_bal hp).pipe t ⟨((ops hp t).A_ear h.toEar).1,a.symm,a.even⟩).congr t
    (fun _ hx => (chop_eq hp hx f).symm)

local notation "η" => keta 4

lemma deltaμ (hp : SS.Okay P w) (t : Tuned w p T) :
    Ear w p T (-1) (μ P - fun _ => 1) :=
  ((retune (base_μ hp) t).sub (Ear.const 1)).improve t (b := -1)
    (by simpa [μ] using! hp.facts.vol_flat.order (Nat.zero_le 2)) (by norm_num)

lemma chop_flat (f : SS.Ten) (x : X4) :
    chop level f x = (2:K) • (η * SS.AFlat f x * η) := by
  rw [Indicial.chop_flat,aFlat_eq,hessianA_eq]
  rfl

variable [FixTheory]

lemma chop_top (h : Pipe w p T k f) (t : Tuned w p T) (hp : SS.Okay P w) :
    Set.EqOn (Ear.top T (k-2) (chop P.g f)) (chop level (Ear.top T k f)) punctured := by
  apply identify t (chop_pipe h t hp).toEar ((chord h t).chopped t.nonneg).toNote
  let c := Ear.top T k f
  have l := ops hp t
  have n : Ear w p T k c := (chord h t).ear t
  have a := (l.A_ear h.toEar).1
  have d : Ear w p T (k-3) (SS.A P f - SS.AFlat c) := by
    have u := (l.A_ear (h.remainder t)).1
    rw [show k-1-2=k-3 by omega] at u
    refine (u.add (l.A_ear n).2).congr t (fun _ hx => ?_)
    dsimp only
    rw [hp.linear.A.sub h.reg n.reg hx]
    exact sub_add_sub_cancel _ _ _
  have v := l.inv_metric
  have g := G_ear hp t
  have i : Ear w p T 0 level := Ear.const η
  have b₀ := (deltaμ hp t).smul (mul_ear (mul_ear g a) g)
  have b₁ := mul_ear (mul_ear v a) g
  have b₂ := mul_ear (mul_ear i a) v
  have b₃ := mul_ear (mul_ear i d) i
  simp only [zero_add,add_zero,show -1+(k-2)=k-2-1 by omega,
    show k-3=k-2-1 by omega, ← sub_eq_add_neg] at b₀ b₁ b₂ b₃
  refine ((((b₀.add b₁).add b₂).add b₃).const_smul 2).congr t ?_
  intro x hx
  simp only [Pi.sub_apply,level,G,c,chop_eq hp hx,chop_flat,rise_eq,
    sub_smul,one_smul,sub_mul,mul_sub,EE.raise,mul_smul]
  module

abbrev div (P : Pilot) := EE.Spot.divDen P.g
abbrev div₀ := EE.Spot.divDen level

lemma div₀_ear (h : Ear w p T k f) (t : Tuned w p T) :
    Ear w p T (k-1) (div₀ f) :=
  (Ear.sum (s := Finset.univ) fun i _ => (h.D t i).linear (Indicial.row i)).congr t
    (fun _ hx => (Indicial.div_eq (h.reg.holAt hx)).symm)

lemma christ_ear (hp : SS.Okay P w) (t : Tuned w p T) (i j l : I4) :
    Ear w p T (-2) (fun x => EE.Spot.christ P.g x i j l) := by
  have d (i a b) : Ear w p T (-2) (fun x => EE.Spot.dm P.g x i a b) := by
    have m := (ops hp t).metric
    refine ((m.D t i).entry a b).congr t (fun _ hx => ?_)
    dsimp only
    rw [← Indicial.dm_eq (m.reg.holAt hx),
      show P.g - (fun _ => η) = (fun y => P.g y - η) from rfl, EE.Spot.dm_sub
      (Cal.niceM_zoom.mpr (hp.facts.reg.holAt hx)) (.const η),EE.Spot.dm_const,sub_zero]
  have g := G_ear hp t
  exact (Ear.const _).mul (Ear.sum (s := Finset.univ) fun a _ =>
    (g.entry i a).mul (((d j l a).add (d l j a)).sub (d a j l)))

lemma div_flat (h : Ear w p T k f) (t : Tuned w p T) (hp : SS.Okay P w) :
    Ear w p T (k-1-1) (div P f - div₀ f) := by
  rw [show k-1-1 = -2+k by omega]
  apply Ear.pi
  intro i
  refine (Ear.sum (s := Finset.univ) fun a _ => Ear.sum (s := Finset.univ) fun b _ =>
    (christ_ear hp t i a b).mul (h.entry a b)).congr t ?_
  intro x _
  have e : EE.Spot.christ level x = 0 := by
    unfold EE.Spot.christ level
    rw [EE.Spot.dm_const]
    ext
    simp [EE.christ]
  simp [div,div₀,EE.Spot.divDen,EE.divDen,e]

lemma div_ear (h : Ear w p T k f) (t : Tuned w p T) (hp : SS.Okay P w) :
    Ear w p T (k-1) (div P f) :=
  (((div_flat h t hp).up t (by omega)).add (div₀_ear h t)).congr t
    (fun _ _ => sub_add_cancel _ _)

lemma nice (h : RegAF w f) (hx : x ∈ extAF w) : Cal.niceM f x :=
  Cal.niceM_zoom.mpr (h.holAt hx)

lemma div_top (h : Ear w p T k f) (t : Tuned w p T) (hp : SS.Okay P w) :
    Set.EqOn (Ear.top T (k-1) (div P f)) (div₀ (Ear.top T k f)) punctured := by
  have n := h.note_top t
  apply identify t (div_ear h t hp) (div_note n t.nonneg)
  refine ((div_flat h t hp).add (div₀_ear (h.remainder t) t)).congr t (fun x hx => ?_)
  have e : div₀ (f - Ear.top T k f) x = _ :=
    (EE.Spot.divDen_linear level).sub (nice h.reg hx) (nice (n.ear t).reg hx)
  dsimp only
  rw [e]
  exact sub_add_sub_cancel _ _ _

/-! ### Bounds -/

variable {d : ℝ}

lemma div_congr (h : RegAF w f) (hw : 0 ≤ w) (e : Set.EqOn f g (extAF w)) (P : Pilot) :
    Set.EqOn (div P f) (div P g) (extAF w) := by
  intro x hx
  apply (EE.Spot.divDen_linear P.g).congr (nice h hx)
  rw [Cal.hood_zoom]
  exact mem_of_superset (extAF_mem hw hx) e

lemma div_rise (hp : SS.Okay P w) (h : RegAF w f) (hx : x ∈ extAF w) :
    div P (rise P f) x = (2 * μ P x) • ((P.g x)⁻¹ *ᵥ SS.D P f x) := by
  have k : Cal.niceM (fun y => (2:K) • f y) x := nice (h.const_smul 2) hx
  have r := hp.facts.metric hx
  have eq : rise P f = fun y => μ P y • EE.raise (P.g y)⁻¹ ((2:K) • f y) := by
    funext y; rw [rise_eq,EE.raise_smul,smul_smul,mul_comm]
  rw [eq,div,r.divDen_raise r.isVolumeAt k,(EE.Spot.divCov_linear P.g).smul 2 (nice h hx),
    Matrix.mulVec_smul,smul_smul,mul_comm]
  rfl

lemma div_bound_iff (h : Pipe w p T k f) (t : Tuned w p T) (hp : SS.Okay P w) :
    BoundAF w 0 d q (div P f) ↔ BoundAF w 0 d q (SS.D P (fall P f)) := by
  have n := (weft_bal hp).pipe t h
  have e := div_congr h.reg t.nonneg' (fun _ hx => (rise_fall hp hx f).symm) P
  constructor
  · intro b
    refine .of_val (fun x hx s a => ?_)
    have v := b.val hx a
    rw [e hx,div_rise hp n.reg hx] at v
    obtain ⟨m,g⟩ := (weft_bal hp).cost x hx
    have u := m.smul (g.mulVec v)
    dsimp only [weft] at u
    rwa [zero_add,zero_add,Matrix.mulVec_smul,smul_smul,mul_mul_mul_comm,
      inv_mul_cancel₀ (μ_exact hp hx).ne_zero, inv_mul_cancel₀ (by norm_num), mul_one,
      one_smul, Matrix.mulVec_mulVec, (hp.facts.metric hx).isMetric.mul_inv,
      Matrix.one_mulVec] at u
  · intro b
    refine .of_val (fun x hx s a => ?_)
    rw [e hx,div_rise hp n.reg hx]
    obtain ⟨m,g⟩ := (warp_bal hp).cost x hx
    simpa [warp,G] using m.smul (g.mulVec (b.val hx a))

lemma div_bound (h : Pipe w p T k f) (t : Tuned w p T) (hp : SS.Okay P w)
    (b : BoundAF w 0 d q f) :
    BoundAF w 0 (d+1) (q-w) (div P f) := by
  have n := (weft_bal hp).pipe t h
  rw [div_bound_iff h t hp]
  apply hp.facts.D_bound n.reg _ (Nat.zero_le _)
  simpa using ((weft_bal hp).bound b).more n.reg t.nonneg' 1

lemma chop_bound (hp : SS.Okay P w) (h : RegAF w f) (b : BoundAF w 0 d q f) :
    BoundAF w 0 (d+2) (q-2*w) (chop P.g f) := by
  have u : BoundAF w 2 d (q-2*w) f := by simpa using b.more h hp.facts.width 2
  refine .of_val (fun _ hx _ a => ?_)
  rw [chop_eq hp hx]
  exact (warp_bal hp).price hx ((hp.facts.A_bound h u).val hx a)

/-! ### The two exact symmetries -/

def time : SS.Vec := fun _ => dt
def axial : X4 := inc pole

lemma kill_time : SS.kill dt = time := by
  have h : dt = ktx 1 0 := by ext i; fin_cases i <;> rfl
  funext x; simp [SS.kill,h,time,zero_kcross3]

lemma kill_axis : SS.kill axial = axis := by
  funext x
  have e : axis (ktx 0 (ksp x)) = axis x := by rfl
  rw [← e,axis_inc,SS.kill,cross_eq,axial]
  simp [inc]

lemma sta_kill (v : X4) (x : X4) : StationaryAt (SS.kill v) x :=
  fun z => by simp [SS.kill,ksp_shiftT]

lemma L_time (hp : SS.Okay P w) (hx : x ∈ extAF w) : SS.L P time x = 0 := by
  have j : Cal.Jac time x = 0 := by ext; simp [Cal.Jac,time,Cal.D_const]
  have d : difZ P.g x dt = 0 := by
    refine Eq.trans (difZ_congr_line ?_) (difZ_const (P.g x) x dt)
    exact Eventually.of_forall fun z => by
      rw [← shiftT_eq_add_smul]; exact (hp.good.toric _ (extAF_mono hp.width hx)).time z
  rw [lie_eq,j,← dp _ (hp.facts.reg.holAt hx)]
  simp [time,d]

lemma axis_matrix (x : X4) : difZ rotM 0 1 *ᵥ x = axis x := by
  have e := (((hol_rotM 0).at_disc mem_disc_self).hasDifZ 1).linear
    (Matrix.toLin'.toLinearMap.flip x)
  have t : difZ (fun z => rotM z *ᵥ x) 0 1 = difZ rotM 0 1 *ᵥ x := e.difZ
  simp_rw [rotM_mulVec] at t
  rw [← t,difZ_rot,rot_zero]

lemma L_axis (hp : SS.Okay P w) (hx : x ∈ extAF w) : SS.L P axis x = 0 := by
  have h := hp.facts.reg.holAt hx
  have j := ((hol_rotM 0).at_disc mem_disc_self).hasDifZ 1
  have r : HasDifZ (fun z => rot z x) 0 1 (axis x) := by
    simp_rw [← rotM_mulVec,← axis_matrix]
    exact j.linear (Matrix.toLin'.toLinearMap.flip x)
  have g := r.comp (g := P.g) (by rwa [rot_zero])
  have v : HasDifZ (fun z => (rotM z)ᵀ * P.g (rot z x) * rotM z) 0 1 (SS.L P axis x) := by
    refine (((j.linear tr).bilinear g (LinearMap.mul K _)).bilinear j
      (LinearMap.mul K _)).congr_value ?_
    have d : Cal.Jac axis x = difZ rotM 0 1 := by
      rw [← funext axis_matrix, jac_matrix]
    have t : tr 1 = 1 := Matrix.transpose_one
    simp only [LinearMap.mul_apply',rotM_zero,rot_zero,dp P.g h,t,one_mul,mul_one,lie_eq,d]
    rfl
  have e (z) : (rotM z)ᵀ * P.g (rot z x) * rotM z = P.g x :=
    g_turn hp.good (extAF_mono hp.width hx) z
  simpa [e,difZ_const] using v.difZ.symm

/-! ### Logarithmic radial integral estimate -/

variable [IntegrationTheory] [GenericAPI.BoundTheory]

lemma radius_rate {a : K} (ha : 3 ≤ a) : ∃ s ≥ 0, ExactPrice (-s) a := by
  obtain ⟨u,t⟩ := exists_exact (pos3 ha).ne'
  have l : Low 0 a := ExactPrice.one.low.of_abs_le (by
    rw [abs_one,abs_of_pos (pos3 ha)]; exact le_trans (by norm_num) ha)
  exact ⟨-u,by simpa using t.low_iff.mp l,by simpa using t⟩

lemma farther {a b : K} {u : ℝ} (ha : ExactPrice (-s) a) (hb : ExactPrice (-u) b)
    (pos : 0 ≤ a) (ab : a ≤ b) : s ≤ u :=
  neg_le_neg_iff.mp (hb.low_iff.mp (ha.low.of_abs_le
    (by simpa [abs_of_nonneg pos,abs_of_nonneg (pos.trans ab)])))

lemma log_cost {F : K → K} (l : LiftsOn F (Set.Ici 3))
    (b : ∀ r, 3 ≤ r → ∀ s, ExactPrice (-s) r → Price (e+s) (F r))
    (R : K) (hR : 3 ≤ R) : Price e (integralZ (boxZ 3 R) F) := by
  suffices ∀ d : ℝ, 0 < d → Price (e-d) (integralZ (boxZ 3 R) F) by
    by_cases z : integralZ (boxZ 3 R) F = 0
    · rw [z]; exact Price.zero
    obtain ⟨v,q⟩ := exists_exact z
    rw [q.price_iff]
    by_contra! h
    linarith [q.price_iff.mp (this ((e-v)/2) (by linarith))]
  intro d hd
  have three : ExactPrice (-0) (3:K) := by
    obtain ⟨u,hu,q⟩ := radius_rate le_rfl
    have v := q.price_iff.mp (Price.ofNat 3)
    rwa [show 0 = u by linarith]
  have chunk {r a : K} {s u : ℝ} (hr : 3 ≤ r) (ra : r ≤ a)
      (tr : ExactPrice (-s) r) (ta : ExactPrice (-u) a) (near : u ≤ s+d) :
      Price (e-d) (integralZ (boxZ r a) F) := by
    have m : Price (-u) (boxZ r a).mass := by
      rw [boxZ_mass_k]
      exact ta.price.sub (tr.price.mono (neg_le_neg (farther tr ta (pos3 hr).le ra)))
    refine (price_integralZ_finite (q := e+s) m ?_ ?_).mono (by linarith)
    · rw [boxZ_set_k,Set.uIcc_of_le ra]
      exact l.mono (fun _ h => hr.trans h.1)
    · rw [boxZ_set_k,Set.uIcc_of_le ra]
      intro y hy
      obtain ⟨_, -, t⟩ := radius_rate (hr.trans hy.1)
      exact (b y (hr.trans hy.1) _ t).mono (by linarith [farther tr t (pos3 hr).le hy.1])
  obtain ⟨s, -, t⟩ := radius_rate hR
  obtain ⟨n,hn⟩ := exists_nat_gt (s/d)
  rw [div_lt_iff₀ hd] at hn
  induction n generalizing s R with
  | zero => exact chunk le_rfl hR three t (by push_cast at hn; linarith)
  | succ n ih =>
    by_cases g : s ≤ 0+d
    · exact chunk le_rfl hR three t g
    let r := mon (-(s-d))
    have v : ExactPrice (-(s-d)) r := .mon _
    have hr : 3 ≤ r := le_of_not_gt (fun e => by linarith [farther v three (mon_pos _).le e.le])
    have j : r ≤ R := le_of_not_gt (fun e => by linarith [farther t v (pos3 hR).le e.le])
    rw [← boxZ_add_k (b := r)]
    · exact (ih r hr _ v (by push_cast at hn; linarith)).add (chunk hr j v t (by linarith))
    rw [Set.uIcc_of_le hr,Set.uIcc_of_le j]
    exact l.mono (fun _ h => h.elim (fun y => y.1) (fun y => hr.trans y.1))

variable [GenericAPI.FubiniTheory] [KAreaRender]

lemma shell_price {F : X4 → K} (l : LiftsOn F (extAF w))
    (b : ∀ x ∈ extAF w, ∀ s ≥ 0, ExactPrice (-s) (srad x) → Price (e+3*s) (F x))
    (R : K) (hR : 3 ≤ R) : Price e (shell F R) := by
  apply log_cost _ _ R hR
  · exact (LiftsOn.id.pow 2).mul (LiftsOn.integralZ_finite
      (l.comp (Reed.lifts_emit LiftsOn.id.snd LiftsOn.id.fst)
        (fun _ h => ring_mem h.1 _)))
  · intro r hr s t
    obtain ⟨u,hu,v⟩ := radius_rate hr
    have hs : 0 ≤ s := by linarith [t.uniq v]
    have a : Price (e+3*s) (∫ᶻ n, F (SS.ring r n) ∂kArea2) :=
      Indicial.sphere_price (l.comp (Reed.lifts_emit .id (.const _)) (fun n _ => ring_mem hr n))
        (fun n => b _ (ring_mem hr n) s hs (by rwa [ring_rad (pos3 hr)]))
    exact ((t.price.pow 2).mul a).mono (by push_cast; linarith)

/-! ### Compatibility along exact symmetries -/

variable [KAnnulus] {R : K} {X : SS.Vec}

lemma debt_price (hp : SS.Okay P w) (l : RegAF w (div P f))
    (d : BoundAF w 0 3 e (div P f)) (h : RegAF w X) (b : ∀ x ∈ extAF w, Price 0 (X x))
    (hR : 3 ≤ R) : Price e (shell (debt P f X) R) := by
  have y := reg_vec hp.facts.reg h
  refine shell_price (w := w) (F := debt P f X) (LiftsOn.sum (s := Finset.univ) fun i _ =>
    (l.lifts.apply i).mul (y.lifts.apply i)) ?_ R hR
  intro x hx s _ t
  simpa [debt,div] using (d.val hx t).kdot
    ((g_price hp.good (extAF_mono hp.width hx)).mulVec (b x hx))

lemma flux_time (hp : SS.Okay P w) (t : Tuned w p T)
    (h : Pipe w p T k f) (c : Compat P w e f) (hR : 3 ≤ R) :
    Price e (flux P.g f time R) := by
  have r : RegAF w time := ⟨.const _,fun _ _ => .const _⟩
  have a := balance hp h.tenOK r (fun _ _ _ => rfl) hR
  have j : shell (pay P f time) R = 0 := by
    refine (shell_congr (w := w) hR (fun _ hx => ?_)).trans (shell_zero _)
    rw [pay,L_time hp hx]
    simp [EE.pair]
  rw [j,zero_add] at a
  rw [← sub_add_cancel (flux P.g f time R) (flux P.g f time 3), ← a]
  exact (debt_price hp (div_ear h.toEar t hp).reg c.div r (fun _ _ => dt_price) hR).add c.time

variable {v : X4}

def short (v : X4) := SS.Y v - SS.kill v

lemma short_far (g : 8 ≤ srad x) (v : X4) : short v x = 0 := by
  rw [short,Pi.sub_apply,SS.Y,cut_one g,one_smul,sub_self]

lemma short_price (hw : 0 ≤ w) (hv : Price 0 v) (hx : x ∈ extAF w) :
    Price 0 (short v x) := by
  obtain ⟨s,a,t⟩ := exists_cost hw hx
  rcases a.eq_or_lt with e|e
  · subst s
    have u : Price 0 (SS.kill v x) := by simpa using kill_price hv t le_rfl
    exact (show Price 0 (SS.Y v x) by simpa [SS.Y] using (cut_price x).smul u).sub u
  rw [short_far (huge t e).le]
  exact Price.zero

lemma short_flux (g f : SS.Ten) (hR : 8 ≤ R) (v : X4) :
    flux g f (short v) R - flux g f (short v) 3 = flux g f (SS.kill v) 3 := by
  have a (n) : short v (SS.ring R n) = 0 :=
    short_far (by rwa [ring_rad (lt_of_lt_of_le (by norm_num) hR)]) _
  have b (n) : short v (SS.ring 3 n) = -SS.kill v (SS.ring 3 n) := by
    have r := ring_rad (by norm_num : (0:K) < 3) n
    have m := muted (x := SS.ring 3 n) (by rw [r]; norm_num) (by rw [r]; norm_num)
    rw [short,Pi.sub_apply,m.y,zero_sub]
  simp [flux,a,b,Matrix.mulVec_neg,integralZ_neg]

variable [SS.MarkTheory]

lemma mark_killing (hp : SS.Okay P w) (t : Tuned w p T) (h : Pipe w p T (-3) f)
    (c : Compat P w e f) (hv : Price 0 v)
    (kill : Set.EqOn (SS.L P (SS.kill v)) 0 (extAF w))
    (i : Price e (flux P.g f (SS.kill v) 3)) :
    Price e (SS.mark P (fall P f) v) := by
  have n := (weft_bal hp).pipe t h
  obtain ⟨_,b⟩ := n.bounded
  apply ((SS.MarkTheory.works hp).converges n.reg
    (b.decay t.nonneg' (by norm_num)) v).price
  filter_upwards [eventually_ge_atTop 8] with R hr
  have hR : 3 ≤ R := le_trans (by norm_num) hr
  have y := Y_ok t.nonneg' v
  have k := kill_ear t v
  have r : RegAF w (short v) := y.toRegAF.sub k.reg
  have a := balance hp h.tenOK r (fun x hx z =>
    congrArg₂ (· - ·) (y.sta x hx z) (sta_kill v x z)) hR
  rw [short_flux _ _ hr] at a
  have d := debt_price hp (div_ear h.toEar t hp).reg c.div r
    (fun _ hx => short_price t.nonneg' hv hx) hR
  have z : SS.toll P (fall P f) v R = shell (pay P f (short v)) R := by
    change shell (SS.charge P (fall P f) (SS.L P (SS.Y v))) R = _
    refine shell_congr (w := w) hR (fun _ hx => ?_)
    rw [charge_eq,pay,pay,rise_fall hp hx,short,hp.linear.L.sub y.toRegAF k.reg hx,
      Pi.sub_apply,kill hx,Pi.zero_apply,sub_zero]
  rw [z,eq_sub_of_add_eq a]
  exact i.sub d

lemma axial_price : Price 0 axial := price_ktx.mpr ⟨Price.zero,pole_price⟩

lemma mark_sym (hp : SS.Okay P w) (t : Tuned w p T) (h : Pipe w p T (-3) f)
    (c : Compat P w e f) :
    Price e (SS.mark P (fall P f) dt) ∧ Price e (SS.mark P (fall P f) axial) :=
  ⟨mark_killing hp t h c dt_price (by rw [kill_time]; exact fun _ => L_time hp)
      (by rw [kill_time]; exact c.time),
    mark_killing hp t h c axial_price (by rw [kill_axis]; exact fun _ => L_axis hp)
      (by rw [kill_axis]; exact c.axis)⟩

/-! ### Inserting a corner -/

def insert (c : SS.Ten) (x : X4) := SS.yCut x • c x

lemma punct (hw : 0 ≤ w) : extAF w ⊆ punctured := fun _ => srad_pos hw

lemma insert_pipe (h : Chord p k c) (t : Tuned w p T) :
    Pipe w p T k (insert c) := by
  have a := (cut_ear t).smul (h.ear t)
  rw [zero_add] at a
  refine ⟨a,fun _ hx => (h.symm _ (punct t.nonneg' hx)).smul _,?_⟩
  intro x hx
  rw [EvenAt,insert,insert,SS.yCut,SS.yCut,srad_parity,
    h.even x (punct t.nonneg' hx),Matrix.mul_smul,Matrix.smul_mul]

lemma cut_delta (t : Tuned w p T) :
    Ear w p T (-1) (fun x => SS.yCut x - 1) := by
  refine ((cut_ear t).sub (Ear.const 1)).improve t (b := -1) (q := 0)
    (.of_val fun x _ s v => ?_) (by norm_num)
  by_cases g : 0 < s
  · rw [cut_one (huge v g).le,sub_self]
    exact Price.zero
  exact ((cut_price x).sub Price.one).mono (by linarith)

lemma insert_top (h : Chord p k c) (t : Tuned w p T) :
    Set.EqOn (Ear.top T k (insert c)) c punctured := by
  apply identify t (insert_pipe h t).toEar h.toNote
  rw [show k-1 = -1+k by omega]
  exact ((cut_delta t).smul (h.ear t)).congr t (fun x _ => by simp [insert,sub_smul])

lemma insert_bound (hw : 0 ≤ w) (b : InTune k q c) :
    BoundAF w 0 (-↑k) q (insert c) :=
  .of_val (fun x hx _ t => by simpa [insert] using (cut_price x).smul ((b.bound hw).val hx t))

lemma top_sub (t : Tuned w p T) (h : Pipe w p T k f) (u : Pipe w p T k g) :
    Set.EqOn (Ear.top T k (f-g)) (Ear.top T k f - Ear.top T k g) punctured := by
  have a : (fun x => (f-g) x + g x) = f := funext fun _ => sub_add_cancel _ _
  have b := (h.sub u).top_add u.toEar t
  rw [a] at b
  exact fun _ hx => eq_sub_of_add_eq (b hx).symm

def remnant (P : Pilot) (f c : SS.Ten) : SS.Ten := f - chop P.g (insert c)

lemma remnant_pipe (hp : SS.Okay P w) (t : Tuned w p T)
    (h : Pipe w p T (-2) f) (i : Chord p 0 c) :
    Pipe w p T (-2) (remnant P f c) :=
  h.sub (chop_pipe (insert_pipe i t) t hp)

lemma chop_local (g : SS.Ten) : EE.Spot.LocalLinear (chop g) :=
  EE.Spot.linDensity_linear _ _ _

lemma remnant_top (hp : SS.Okay P w) (t : Tuned w p T)
    (h : Pipe w p T (-2) f) (i : Chord p 0 c) :
    Set.EqOn (Ear.top T (-2) (remnant P f c)) (Ear.top T (-2) f - chop level c) punctured := by
  have a := insert_pipe i t
  intro x hx
  refine (top_sub t h (chop_pipe a t hp) hx).trans (congrArg (Ear.top T (-2) f x - ·)
    ((chop_top a t hp hx).trans ?_))
  apply Eq.symm
  apply (chop_local level).congr (Cal.niceM_zoom.mpr (i.holAt x hx))
  rw [Cal.hood_zoom]
  exact mem_of_superset (Harmonics.punct_open hx) (insert_top i t).symm

lemma insert_zero (c : SS.Ten) (hx : srad x = 3) :
    insert c =ᶠ[nhdsZ x] 0 :=
  mem_of_superset (discAF_mem x 0) fun y hy => by
    change insert c y = 0
    rw [insert,muted (by rw [hx]; norm_num) (by rw [hx]; norm_num) y hy,zero_smul]

lemma chop_insert (P : Pilot) (c : SS.Ten) (hx : srad x = 3) :
    chop P.g (insert c) x = 0 := by
  have z := chop_local P.g
  refine Eq.trans (z.congr (.const _) ?_).symm (z.zero x)
  rw [Cal.hood_zoom]
  exact (insert_zero c hx).symm

lemma base_congr (P : Pilot) (X : SS.Vec) (a : ∀ x, srad x = 3 → f x = g x) :
    flux P.g f X 3 = flux P.g g X 3 := by
  rw [flux_trace,flux_trace]
  apply integralZ_congr'
  intro n _
  simp only [traceAt,a _ (ring_rad (by norm_num) n)]

lemma remnant_compat (hp : SS.Okay P w) (t : Tuned w p T)
    (h : Pipe w p T (-2) f) (i : Chord p 0 c) (u : Compat P w e f) :
    Compat P w e (remnant P f c) := by
  have a := insert_pipe i t
  have z (x) (hx : srad x = 3) : remnant P f c x = f x := by
    rw [remnant,Pi.sub_apply,chop_insert P c hx,sub_zero]
  refine ⟨.of_val (fun x hx _ v => ?_),
    by rw [base_congr P _ z]; exact u.time,
    by rw [base_congr P _ z]; exact u.axis⟩
  have d : EE.Spot.divDen P.g (remnant P f c) x = _ :=
    (EE.Spot.divDen_linear P.g).sub (nice h.reg hx) (nice (chop_pipe a t hp).reg hx)
  rw [d, div_chop hp hx (symmAt hp hx a.reg a.symm),sub_zero]
  exact u.div.val hx v

/-! ### Detecting the time charge at infinity -/

lemma ear_vec (h : Ear w p T k f) (v : X4) :
    Ear w p T k (fun x => f x *ᵥ v) :=
  h.linear (Matrix.toLin'.toLinearMap.flip v)

/-- Current over the actual geometry vs the flat current of the corner. -/
def drift (P : Pilot) (f g : SS.Ten) (x : X4) :=
  f x *ᵥ (P.g x *ᵥ dt) - g x *ᵥ (η *ᵥ dt)

lemma drift_ear (hp : SS.Okay P w) (t : Tuned w p T) (h : Pipe w p T (-2) f) :
    Ear w p T (-3) (drift P f (Ear.top T (-2) f)) := by
  have a := ear_vec (mul_ear h.toEar (ops hp t).metric) dt
  have b := ear_vec (h.remainder t) (η *ᵥ dt)
  refine (a.add b).congr t (fun _ _ => ?_)
  simp only [Pi.sub_apply,drift, ← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.mulVec_sub]
  abel

lemma edge_price {J : SS.Vec} (h : Ear w p T (-3) J) (e : ℝ) :
    ∃ R : K, 3 ≤ R ∧ Price e (edge J R) := by
  obtain ⟨u,b⟩ := h.bounded
  obtain ⟨R,a,s,j,v⟩ := (lofty_filter (e-u)).exists
  refine ⟨R,a,?_⟩
  have l : Lifts (SS.ring R) := Reed.lifts_emit .id (.const _)
  have d := model_dr.lifts.comp l (fun n _ => Reed.emit_pos n (pos3 a))
  have z := h.reg.lifts.comp l (fun n _ => ring_mem a n)
  rw [edge,← integralZ_const_mul]
  apply Indicial.sphere_price
  · exact (LiftsOn.const _).mul (LiftsOn.sum (s := Finset.univ) (fun i _ => (d.apply i).mul (z.apply i)))
  intro n
  have r : ExactPrice (-s) (srad (SS.ring R n)) := by rwa [ring_rad (pos3 a)]
  exact ((v.price.pow 2).mul ((price_dr _).kdot (b.val (ring_mem a n) r))).mono
    (by push_cast; linarith)

lemma flux_corner (hp : SS.Okay P w) (t : Tuned w p T) (h : Pipe w p T (-2) f)
    (u : Compat P w e f) :
    ∃ R : K, 0 < R ∧ Price e (flux level (Ear.top T (-2) f) time R) := by
  obtain ⟨R,a,b⟩ := edge_price (drift_ear hp t h) e
  have z : edge (drift P f (Ear.top T (-2) f)) R =
      flux P.g f time R - flux level (Ear.top T (-2) f) time R := by
    simp [edge,drift,flux,level,time,dotProduct_sub,integralZ_sub,mul_sub]
  rw [z] at b
  exact ⟨R,pos3 a,by simpa using (flux_time hp t h u a).sub b⟩

lemma corner_test (hp : SS.Okay P w) (t : Tuned w p T)
    (h : Pipe w p T (-2) f) (i : Chord p 0 c) (u : Compat P w e f) :
    ∃ R : K, 0 < R ∧ Price e (flux level (chop level c - Ear.top T (-2) f) time R) := by
  obtain ⟨R,r,b⟩ := flux_corner hp t (remnant_pipe hp t h i) (remnant_compat hp t h i u)
  have a (n) := remnant_top hp t h i (show SS.ring R n ∈ punctured from Reed.emit_pos n r)
  have d (n) : Ear.top T (-2) (remnant P f c) (SS.ring R n) =
      -((chop level c - Ear.top T (-2) f) (SS.ring R n)) := by simp [a n]
  refine ⟨R,r,?_⟩
  simpa only [flux,d,Matrix.neg_mulVec,dotProduct_neg,integralZ_neg,mul_neg,neg_neg] using b.neg

lemma stage_one (hp : SS.Okay P w) (t : Tuned w p T)
    (h : Pipe w p T (-2) f) (u : Compat P w e f) : Tuneful T e f (song T f) := by
  have r := fixed t.nonneg (le_rfl : (0:ℤ) ≤ 0)
  have z := chord h t
  refine r.error z ?_ (fun _ => corner_test hp t h (r.good z) u)
  have a := div_ear h.toEar t hp
  exact (a.price_top t (q := e) (by norm_num; exact u.div)).congr (div_top h.toEar t hp)

lemma Y_bound (hv : Price 0 v) : BoundAF 0 1 (-1) 0 (SS.Y v) := by
  have b : BoundAF 0 0 (-1) 0 (SS.Y v) := by
    refine .of_val (fun x hx s a => ?_)
    obtain ⟨_,h,k⟩ := exists_cost le_rfl hx
    simpa [SS.Y] using (cut_price x).smul (kill_price hv a (by linarith [a.uniq k]))
  simpa using b.more (Y_ok le_rfl v).toRegAF le_rfl 1

lemma pairing_price {A B : T4} (h : Price q A) (u : Price 0 B) :
    Price q (EE.pair A B / 2) := by
  have a : Price (q+0) (EE.pair A B) :=
    Price.sum (fun i _ => Price.sum (fun j _ => (h.entry i j).mul (u.entry _ _)))
  simpa [div_eq_mul_inv] using a.mul half_price

lemma mark_price (hp : SS.Okay P w) (h : RegAF w f) (b : BoundAF w 0 3 q f)
    (hv : Price 0 v) : Price q (SS.mark P f v) := by
  have hw := hp.facts.width
  apply (SS.MarkTheory.works hp).price h (b.decay hw (by norm_num))
  intro r hr n
  have g : 3 ≤ r := le_trans (by norm_num) hr
  obtain ⟨s,-,a⟩ := radius_rate g
  have t : ExactPrice (-s) (srad (SS.ring r n)) := by rwa [ring_rad (pos3 g)]
  have l := hp.facts.L_bound (Y_ok hw v).toRegAF ((Y_bound hv).width hw) (Nat.zero_le _)
  have i : Price 0 (SS.L P (SS.Y v) (SS.ring r n)) := by simpa using l.val (ring_mem g n) t
  rw [charge_eq,pay]
  exact ((a.price.pow 3).mul
    (pairing_price (((warp_bal hp).bound b).val (ring_mem g n) t) i)).mono (by push_cast; linarith)

/-- Spend buffer price to upgrade an estimate to full decayer order. -/
lemma recover (m : Venue P w p T s) (h : Ear w p T (-3) f)
    (b : BoundAF w 0 d q f) (hd : 1 ≤ d) :
    BoundAF w 0 3 (q-2*s) f := by
  have hb := b.decay m.nonneg' hd
  suffices BoundAF w 0 (-((-3:ℤ):ℝ)) (q-2*s) f by simpa
  apply h.sentinel m.toTuned
  intro u hu
  refine ⟨(q-2*s-u)/2,by linarith,?_⟩
  intro x hx g
  obtain ⟨v,-,a⟩ := exists_cost m.nonneg' hx
  have i := g.mul m.buffer
  rw [div_mul_cancel₀ _ (zero_lt_one.trans_le m.one_le).ne',a.price_iff] at i
  rw [show -(-3:ℤ) = (3:ℕ) by decide, zpow_natCast]
  exact ((a.price.pow 3).smul (hb.val hx a)).mono (by push_cast; linarith)

lemma venue_ok (m : Venue P w p T s) : SS.Okay P w := ⟨m.good,m.width⟩

lemma funds (m : Venue P w p T s) : 0 ≤ s := m.nonneg'.trans m.fee

/-! ### Preparing the decaying load

The corner isn't fixed canonically in stage two. Subtract the
prescribed corner, trim any remaining order -2 error, then use
the torque matrix to set both transverse marks to zero.
-/

def crust (P : Pilot) (T : K) (f c : SS.Ten) :=
  Ear.top T (-2) (remnant P f c)
def crumb (P : Pilot) (T : K) (f c : SS.Ten) :=
  remnant P f c - insert (crust P T f c)

/-- Convert a charge functional to a tilt velocity; sign is for
adding the covariant drive to the load. -/
def tipMap (P : Pilot) : (X4 → K) →ₗ[K] KV 2 where
  toFun M := (16 * K.pi * P.spin)⁻¹ •
    ![-M (Pi.single 2 1), M (Pi.single 1 1)]
  map_add' M N := by ext i; fin_cases i <;> simp <;> ring
  map_smul' z M := by ext i; fin_cases i <;> simp; all_goals ring

def rate (P : Pilot) (g : SS.Ten) := tipMap P (SS.mark P (fall P g))

def parcel (P : Pilot) (g : SS.Ten) := fall P g + drive P (rate P g)

lemma crust_ok (hp : SS.Okay P w) (t : Tuned w p T) (h : Pipe w p T (-2) f) (i : Chord p 0 c) :
    Chord p (-2) (crust P T f c) := chord (remnant_pipe hp t h i) t

lemma crumb_pipe (hp : SS.Okay P w) (t : Tuned w p T) (h : Pipe w p T (-2) f) (i : Chord p 0 c) :
    Pipe w p T (-3) (crumb P T f c) := by
  have z := remnant_pipe hp t h i
  have g := crust_ok hp t h i
  have l := z.sub (insert_pipe g t)
  refine ⟨((z.remainder t).sub ((cut_delta t).smul (g.ear t))).congr t ?_, l.symm,l.even⟩
  intro x _
  simp [sub_smul,crumb,crust,insert]

variable {j : Knob}

lemma bsub (a : BoundAF w 0 d q f) (b : BoundAF w 0 d q g) : BoundAF w 0 d q (f-g) :=
  .of_val (fun _ h _ t => (a.val h t).sub (b.val h t))

lemma remnant_bound (m : Venue P w p T s) (h : Playable w p T f j c)
    (b : PlayPrice w q f j c) :
    BoundAF w 0 2 (q-2*s) (remnant P f c) := by
  refine bsub (b.bulk.mono (by linarith [funds m])) ?_
  have g := chop_bound (venue_ok m) (insert_pipe h.corner m.toTuned).reg
    (insert_bound m.nonneg' b.corner)
  norm_num at g
  exact g.mono (by linarith [m.fee])

lemma crumb_bound (m : Venue P w p T s) (h : Playable w p T f j c)
    (b : PlayPrice w q f j c) :
    BoundAF w 0 3 (q-4*s) (crumb P T f c) := by
  rw [show q-4*s=q-2*s-2*s by ring]
  have z := remnant_bound m h b
  have d := remnant_pipe (venue_ok m) m.toTuned h.bulk h.corner
  apply recover m (crumb_pipe (venue_ok m) m.toTuned h.bulk h.corner).toEar (d := 2) _ (by norm_num)
  exact bsub z (by
    simpa [crust] using insert_bound m.nonneg'
      (d.price_top m.toTuned (q := q-2*s) (by simpa using z)))

lemma crust_error (m : Venue P w p T s) (h : Playable w p T f j c)
    (a : Tuneful T e f c) :
    InTune (-2) e (crust P T f c) := by
  unfold Tuneful at a
  rw [← neg_sub] at a
  have b := a.neg
  simp only [Pi.neg_apply,neg_neg] at b
  exact b.congr
    (remnant_top (venue_ok m) m.toTuned h.bulk h.corner).symm

lemma crumb_compat (m : Venue P w p T s) (h : Playable w p T f j c)
    (a : Tuneful T e f c) (b : Compat P w e f) :
    Compat P w (e-s) (crumb P T f c) := by
  have d := remnant_pipe (venue_ok m) m.toTuned h.bulk h.corner
  have r := remnant_compat (venue_ok m) m.toTuned h.bulk h.corner b
  have z (x) (hx : srad x = 3) : crumb P T f c x = remnant P f c x := by
    have v := insert_zero (crust P T f c) hx
    rw [crumb,Pi.sub_apply,eq_of_eventuallyEq_nhdsZ v,Pi.zero_apply,sub_zero]
  have v : e-s ≤ e := sub_le_self _ (funds m)
  have i := insert_pipe (crust_ok (venue_ok m) m.toTuned h.bulk h.corner) m.toTuned
  have l := div_bound i m.toTuned (venue_ok m) (insert_bound m.nonneg' (crust_error m h a))
  norm_num at l
  refine ⟨.of_val (fun x hx _ u => ?_), by rw [base_congr P _ z]; exact r.time.mono v,
    by rw [base_congr P _ z]; exact r.axis.mono v⟩
  have w' : EE.Spot.divDen P.g (crumb P T f c) x = _ :=
    (EE.Spot.divDen_linear P.g).sub (nice d.reg hx) (nice i.reg hx)
  rw [w']
  exact ((r.div.mono v).val hx u).sub ((l.mono (by linarith [m.fee])).val hx u)

lemma drive_pipe (hp : SS.Okay P w) (t : Tuned w p T) (a : KV 2) :
    Pipe w p T (-3) (drive P a) :=
  restrict_pipe ((drive_lever hp.good).pipe a) t

lemma parcel_pipe (hp : SS.Okay P w) (t : Tuned w p T) (h : Pipe w p T (-3) g) :
    Pipe w p T (-3) (parcel P g) :=
  ((weft_bal hp).pipe t h).add (drive_pipe hp t _)

lemma inverse_price (m : Venue P w p T s) : Price (-s) (16 * K.pi * P.spin)⁻¹ := by
  have i : Price 0 (16⁻¹:K) := Price.one.of_le (by norm_num) (by norm_num)
  rw [mul_inv,mul_inv]
  simpa using (i.mul ExactPrice.pi_const.inv.price).mul m.inverse

lemma rate_price (m : Venue P w p T s) (h : Pipe w p T (-3) g) (b : BoundAF w 0 3 q g) :
    Price (q-s) (rate P g) := by
  have u := weft_bal (venue_ok m)
  have z (i) := mark_price (venue_ok m) (u.pipe m.toTuned h).reg (u.bound b) (Reed.price_basis i)
  rw [sub_eq_add_neg,add_comm]
  refine (inverse_price m).smul (price_pi_iff.mpr (fun i => ?_))
  fin_cases i
  · exact (z 2).neg
  · exact z 1

lemma parcel_bound (m : Venue P w p T s) (h : Pipe w p T (-3) g) (b : BoundAF w 0 3 q g) :
    BoundAF w 0 3 (q-s) (parcel P g) := by
  have r := ((weft_bal (venue_ok m)).bound b).mono (sub_le_self _ (funds m))
  have d := (Rate.bound (drive_rate m.good (rate_price m h b))).width m.nonneg'
  norm_num at d
  exact .of_val (fun _ hx _ a => (r.val hx a).add (d.val hx a))

lemma loose (h : Pipe w p T (-3) f) : ∃ q, BoundAF w 0 3 q f := by simpa using h.bounded

lemma loose2 (hw : 0 ≤ w) (h : Pipe w p T (-3) f) : ∃ q, BoundAF w 0 2 q f :=
  (loose h).imp fun _ b => b.decay hw (by norm_num)

lemma mark_add (hp : SS.Okay P w) (h : Pipe w p T (-3) f) (i : Pipe w p T (-3) g) :
    SS.mark P (f+g) = SS.mark P f + SS.mark P g := by
  obtain ⟨_,b⟩ := loose2 hp.facts.width h
  obtain ⟨_,d⟩ := loose2 hp.facts.width i
  exact (SS.MarkTheory.works hp).add h.reg (b.mono (min_le_left _ _))
    i.reg (d.mono (min_le_right _ _))

lemma mark_lin (hp : SS.Okay P w) (h : Pipe w p T (-3) f) :
    IsLinearMap K (SS.mark P f) :=
  let ⟨_,b⟩ := loose2 hp.facts.width h
  let t := (SS.MarkTheory.works hp).linear h.reg b
  ⟨t.2.1,t.2.2⟩

lemma coord_four {M : X4 → K} (h : IsLinearMap K M) (v : X4) :
    M v = v 0 * M dt + v 1 * M (Pi.single 1 1) + v 2 * M (Pi.single 2 1) + v 3 * M axial := by
  have e : v = ∑ i, v i • (Pi.single i 1 : X4) := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  have z : axial = Pi.single 3 1 := by ext i; fin_cases i <;> rfl
  let L := h.mk'
  refine (congrArg L e).trans ?_
  rw [z,dt_eq,map_sum,Fin.sum_univ_four]
  simp only [map_smul]
  rfl

lemma cancel_tip (m : Venue P w p T s) (M : X4 → K) (v : X4) :
    16 * K.pi * P.spin * (tipMap P M 0 * v 2 - tipMap P M 1 * v 1) =
      -(v 1 * M (Pi.single 1 1) + v 2 * M (Pi.single 2 1)) := by
  have e : (16 * K.pi * P.spin) * (16 * K.pi * P.spin)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) ExactPrice.pi_const.ne_zero) m.spin)
  change 16 * K.pi * P.spin *
    ((16 * K.pi * P.spin)⁻¹ * -M (Pi.single 2 1) * _ -
      (16 * K.pi * P.spin)⁻¹ * M (Pi.single 1 1) * _) = _
  rw [mul_sub,← mul_assoc,← mul_assoc,e,← mul_assoc _ _ (v 1),← mul_assoc _ _ (M _),e]
  ring

variable [KAreaSym]

lemma parcel_mark (m : Venue P w p T s) (h : Pipe w p T (-3) g) (u : Compat P w e g)
    (hv : Price 0 v) :
    Price e (SS.mark P (parcel P g) v) := by
  have hp := venue_ok m
  have i := (weft_bal hp).pipe m.toTuned h
  obtain ⟨a,b⟩ := mark_sym hp m.toTuned h u
  have d : Price e (v 0 * SS.mark P (fall P g) dt + v 3 * SS.mark P (fall P g) axial) := by
    simpa using ((hv.apply 0).mul a).add ((hv.apply 3).mul b)
  rw [parcel,mark_add hp i (drive_pipe hp m.toTuned _),Pi.add_apply,torque m.good,
    rate,cancel_tip m,coord_four (mark_lin hp i) v]
  convert! d using 1
  abel

lemma D_drive (hp : SS.Okay P w) (t : Tuned w p T) (a : KV 2) (hx : x ∈ extAF w) :
    SS.D P (drive P a) x = 0 := by
  have d := drive_pipe hp t a
  have z := div_congr ((warp_bal hp).pipe t d).reg t.nonneg'
    (fun _ hy => (chop_eq hp hy (transom P a)).symm) P hx
  have u := restrict_pipe ((transom_lever hp.good).pipe a) t
  have v : div P (rise P (drive P a)) x = 0 :=
    z.trans (div_chop hp hx (symmAt hp hx u.reg u.symm))
  rw [div_rise hp d.reg hx] at v
  have k := (smul_eq_zero.mp v).resolve_left (mul_ne_zero (by norm_num) (μ_exact hp hx).ne_zero)
  have l := congrArg (P.g x *ᵥ ·) k
  simpa [Matrix.mulVec_mulVec,(hp.facts.metric hx).isMetric.mul_inv] using l

lemma parcel_div (hp : SS.Okay P w) (t : Tuned w p T)
    (h : Pipe w p T (-3) g) (u : Compat P w e g) :
    BoundAF w 0 3 e (SS.D P (parcel P g)) := by
  have a := (div_bound_iff h t hp).mp u.div
  refine .of_val (fun _ hx _ v => ?_)
  rw [parcel,hp.linear.D.add ((weft_bal hp).pipe t h).reg (drive_pipe hp t _).reg hx,
    Pi.add_apply,D_drive hp t _ hx,add_zero]
  exact a.val hx v

end

/-!
## Solving a stationary slice

Put the decaying square solve together with our preparation
of the load. The prescribed corner is inserted locally away
from the screen, so all the screen work reply is handled
unchanged by the square solve. See ADS.

Concludes SongTheory.
-/

variable [Zoom] {P : Pilot} {w p s q e : ℝ} {T : K} {k : ℤ}
  {f f' g g' c c' : SS.Ten} {x : X4} {j j' : Knob}
  [EarTheory] [AxK.Theory] [AFTheory] [ArcTheory] [Cal.ZoomTheory]
  [SS.ToolsTheory] [SS.EarOpsTheory] [EE.Theory] [ElemTheory]
  [KmanTheory] [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.FamilyTheory]
  [SS.LinearTheory] [FixTheory]
  [IntegrationTheory] [GenericAPI.BoundTheory]
  [GenericAPI.FubiniTheory] [KAreaRender] [KAnnulus]
  [Kin.CovTheory] [SS.KinToolsTheory]
  [SS.MarkTheory] [KAreaSym] [SS.SquareTheory] [SS.ExpansionTheory]

/-! ### Rotating inputs -/

def swivel (z : K) : KV 3 →ₗ[K] KV 3 where
  toFun v := ksp (rot z (ktx 0 v))
  map_add' v u := by
    rw [← rotM_mulVec, ← rotM_mulVec, ← rotM_mulVec, ← ksp_add, ← Matrix.mulVec_add,
      ← ktx_add, zero_add]
  map_smul' c v := by
    rw [← rotM_mulVec, ← rotM_mulVec, ← ksp_smul, ← Matrix.mulVec_smul,
      RingHom.id_apply, ← ktx_smul, mul_zero]

lemma turn_knob (h : SS.KnobOK w j) (z : K) :
    SS.KnobOK w (SS.turnKnob z j) := by
  have r : RegularZ w (turn z) Set.univ :=
    regularZ_ksph_iff.mpr (RegularZ.id'.ksph_val.linear (swivel z))
  constructor
  · refine h.reg.comp r (Set.mapsTo_univ ..) (fun n _ m hm => ?_)
    apply KSph.mem_kBall_iff.mpr
    change High _ (swivel z m.1 - swivel z n.1)
    rw [← map_sub]
    obtain ⟨a,b,d⟩ := KSph.mem_kBall_iff.mp hm
    exact ⟨a, b, (price_rot z (Price.zero.ktx d)).ksp⟩
  intro n
  change j.1 (turn z (-n)) = _
  have a : turn z (-n) = -turn z n := Subtype.ext (map_neg (swivel z) n.1)
  rw [a]
  exact h.even _

lemma play_turn (h : Playable w p T f j c) (t : Tuned w p T) (z : K) :
    Playable w p T (SS.turnTen z f) (SS.turnKnob z j) (SS.turnTen z c) :=
  ⟨pipe_turn h.bulk t z, turn_knob h.screen z, h.corner.turn_chord t.nonneg z⟩

lemma play_sub (h : Playable w p T f j c) (h' : Playable w p T f' j' c') :
    Playable w p T (f-f') (j-j') (c-c') :=
  ⟨h.bulk.sub h'.bulk, ⟨h.screen.reg.sub h'.screen.reg,
    fun n => congrArg₂ (· - ·) (h.screen.even n) (h'.screen.even n)⟩, h.corner.sub h'.corner⟩

lemma turn_cost (h : PlayPrice w q f j c) (z : K) :
    PlayPrice w q (SS.turnTen z f) (SS.turnKnob z j) (SS.turnTen z c) := by
  have a {M : KMat 4 4} {r} (hm : Price r M) : Price r ((rotM z)ᵀ * M * rotM z) := by
    simpa using ((price_tr (price_rotM z)).matMul hm).matMul (price_rotM z)
  refine ⟨BoundAF.of_val (fun x hx _ hr =>
    a (h.bulk.val (rot_mem hx z) (by simpa [srad_rot]))), fun n => h.screen (turn z n), ?_⟩
  intro x hx
  rw [neg_zero, zpow_zero, one_smul]
  exact a (by simpa using h.corner (rot z x) (by simpa [punctured, srad_rot] using hx))

/-! ### Load the stationary square solve -/

def freight (P : Pilot) (T : K) (f c : SS.Ten) :=
  parcel P (crumb P T f c)

def beat (P : Pilot) (T : K) (f c : SS.Ten) :=
  rate P (crumb P T f c)

def run (P : Pilot) (w : ℝ) (T : K) (f : SS.Ten) (j : Knob) (c : SS.Ten) :=
  SS.step P w (freight P T f c) j

lemma freight_pipe (m : Venue P w p T s) (h : Playable w p T f j c) :
    Pipe w p T (-3) (freight P T f c) :=
  parcel_pipe (venue_ok m) m.toTuned
    (crumb_pipe (venue_ok m) m.toTuned h.bulk h.corner)

lemma ready (m : Venue P w p T s) (h : Playable w p T f j c) :
    (SS.source (freight P T f c) j).OK w := by
  have r := freight_pipe m h
  obtain ⟨a,b⟩ := loose r
  refine ⟨⟨r.reg, r.sta, r.symm, r.even⟩, ⟨a, b.decay m.nonneg' (by norm_num)⟩,
    h.screen, RegularZ.const 0, fun _ => Matrix.isSymm_zero, ?_, ?_, RegularZ.const 0, ?_⟩
  · simp [SS.source, Kin.cut]
  · simp [SS.source]
  · simp [SS.source, parity]

lemma loading (m : Venue P w p T s) (h : Playable w p T f j c)
    (b : PlayPrice w q f j c) :
    (SS.source (freight P T f c) j).Bound w (q-4*s-s) := by
  have a := parcel_bound m (crumb_pipe (venue_ok m) m.toTuned h.bulk h.corner)
    (crumb_bound m h b)
  refine ⟨a.decay m.nonneg' (by norm_num), ?_, ⟨?_, ?_⟩, ?_, Price.zero⟩
  · have h0 : SS.BoundS 0 (q-4*s-s+2*w) (fun _ => (0 : T4)) :=
      SS.BoundS.of_val (fun _ => Price.zero)
    simpa using! h0.more (RegularZ.const _) m.nonneg' 2
  · have h0 : SS.BoundS 0 (q-4*s-s+w) j.1 :=
      SS.BoundS.of_val (fun n => (b.screen n).fst.mono (by linarith [funds m,m.fee]))
    simpa using! h0.more h.screen.reg m.nonneg' 1
  · exact (b.screen (KSph.toSph 0)).snd.mono (by linarith [funds m])
  · have h0 : SS.BoundS 0 (q-4*s-s+w) (fun _ => (0 : X4)) :=
      SS.BoundS.of_val (fun _ => Price.zero)
    simpa using! h0.more (RegularZ.const _) m.nonneg' 1

lemma square (m : Venue P w p T s) : SS.Square P w :=
  SS.SquareTheory.square (venue_ok m)

lemma wins (m : Venue P w p T s) (h : Playable w p T f j c) :
    SS.Solves P w (SS.source (freight P T f c) j) (run P w T f j c) :=
  (square m).solves (ready m h)

lemma run_pipe (m : Venue P w p T s) (h : Playable w p T f j c) :
    Pipe w p T (-1) (run P w T f j c).h := by
  have a := wins m h
  obtain ⟨_,b⟩ := a.decay
  have r := SS.ExpansionTheory.expansion (venue_ok m) m.nonneg m.le m.one_le
  exact ⟨r.ten a.h b a.eq_bulk (freight_pipe m h).toEar, a.h.symm, a.h.even⟩

lemma gauge_error (m : Venue P w p T s) (h : Playable w p T f j c)
    (i : Compat P w e f) (u : Tuneful T e f c) :
    BoundAF w 0 2 (e-s-2*s)
      (rise P (SS.A P (run P w T f j c).h - freight P T f c)) := by
  have hp := venue_ok m
  have t := m.toTuned
  have d := crumb_pipe hp t h.bulk h.corner
  have l := crumb_compat m h u i
  have a := ((square m).gauge (ready m h) (wins m h) rfl
    ((parcel_div hp t d l).decay m.nonneg' (by norm_num))
    (fun _ hv => parcel_mark m d l hv)).2.2
  have b := ((ops hp t).A_ear (run_pipe m h).toEar).1.sub (freight_pipe m h).toEar
  exact (warp_bal hp).bound
    ((recover m b a (by norm_num)).decay m.nonneg' (by norm_num))

/-! ### Reassemble -/

def merge (w : ℝ) (g c : SS.Ten) : SS.Ten :=
  (extAF w).indicator (insert c + g)

lemma merged (hx : x ∈ extAF w) : merge w g c x = insert c x + g x :=
  Set.indicator_of_mem hx _

lemma merge_pipe (t : Tuned w p T) (h : Pipe w p T (-1) g) (n : Chord p 0 c) :
    Pipe w p T 0 (merge w g c) ∧ Set.EqOn (Ear.top T 0 (merge w g c)) c punctured := by
  have a : Pipe w p T 0 g := ⟨h.up t (by decide), h.symm, h.even⟩
  have b := insert_pipe n t
  have e := (b.add a).congr t (g := merge w g c) (fun _ hx => (merged hx).symm)
  refine ⟨e, (e.top_congr t (g := insert c + g) (fun _ hx => merged hx)).trans ?_⟩
  apply (b.top_add a.toEar t).trans
  have z := a.top_eq t (g := 0) Note.zero (by simpa using h.toEar)
  intro x hx
  rw [Pi.add_apply, insert_top n t hx, z hx]
  exact add_zero _

lemma merge_screen (hw : 0 ≤ w) (g c : SS.Ten) (τ : K) (n : KS2) :
    merge w g c =ᶠ[nhdsZ (Kin.face τ n)] g := by
  have a : srad (Kin.face τ n) = 3 := by
    simpa [Kin.face, SS.ring, srad] using ring_rad (show (0:K) < 3 by norm_num) n
  filter_upwards [insert_zero c a, extAF_mem hw (Or.inl a.ge)] with y e hy
  rw [merged hy, e, Pi.zero_apply, zero_add]

lemma chop_congr (hw : 0 ≤ w) (h : RegAF w f) (e : Set.EqOn f g (extAF w)) (P : Pilot) :
    Set.EqOn (chop P.g f) (chop P.g g) (extAF w) :=
  fun _ hx => (chop_local _).congr (nice h hx) (mem_of_superset (extAF_mem hw hx) e)

lemma merge_chop (hw : 0 ≤ w) (h : RegAF w g) (n : RegAF w (insert c)) (hx : x ∈ extAF w) :
    chop P.g (merge w g c) x = chop P.g (insert c) x + chop P.g g x :=
  (chop_congr hw (n.add h) (fun _ hy => (merged hy).symm) P hx).symm.trans
    ((chop_local _).add (nice n hx) (nice h hx))

def ballad (P : Pilot) (w : ℝ) (T : K) (f : SS.Ten) (j : Knob) (c : SS.Ten) : Answer :=
  (merge w (run P w T f j c).h c, (run P w T f j c).b, beat P T f c)

lemma price_ballad (m : Venue P w p T s) (h : Playable w p T f j c)
    (b : PlayPrice w q f j c) :
    AnswerPrice w (q - loss s) (ballad P w T f j c) := by
  have a := (square m).estimate (wins m h) (loading m h b)
  have e : q-loss s ≤ q-4*s-s := by unfold loss; linarith [funds m]
  have i : BoundAF w 0 0 (q-loss s) (insert c) :=
    (by simpa using insert_bound m.nonneg' b.corner :
      BoundAF w 0 0 q (insert c)).mono (by linarith [funds m])
  have u := (a.h.decay m.nonneg' (d' := 0) (by norm_num)).mono e
  refine ⟨BoundAF.of_val ?_, fun n => ((a.b.1.val n).pair a.b.2).mono e,
    (rate_price m (crumb_pipe (venue_ok m) m.toTuned h.bulk h.corner)
      (crumb_bound m h b)).mono e⟩
  intro x hx s hs
  unfold ballad
  dsimp
  rw [merged hx]
  exact (i.val hx hs).add (u.val hx hs)

lemma mismatch (m : Venue P w p T s) (h : Playable w p T f j c) (hx : x ∈ extAF w) :
    (chop P.g (ballad P w T f j c).1 + tilt P (beat P T f c) - f) x =
      rise P (SS.A P (run P w T f j c).h - freight P T f c) x
      - insert (crust P T f c) x := by
  have hp := venue_ok m
  unfold ballad
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [merge_chop m.nonneg' (run_pipe m h).reg (insert_pipe h.corner m.toTuned).reg hx,
    chop_eq hp hx (run ..).h,
    tilt_eq m.good _ (extAF_mono m.width hx)]
  unfold beat freight parcel
  rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, rise_fall hp hx]
  unfold crumb remnant
  rw [Pi.sub_apply, Pi.sub_apply]
  abel

lemma result (m : Venue P w p T s) (h : Playable w p T f j c) :
    Result P w p T s f j c (ballad P w T f j c) := by
  obtain ⟨a,b⟩ := merge_pipe m.toTuned (run_pipe m h) h.corner
  have r := wins m h
  have d := merge_screen m.nonneg' (run P w T f j c).h c
  refine ⟨a, b, r.b, ?_, fun t => (Kin.dmsg_germ P (fun _ => .rfl) (d t) ..).trans (r.eq_work t),
    price_ballad m h, ?_⟩
  · intro t
    apply Eq.trans _ (r.eq_kin t)
    funext n
    simp only [Kin.clin, ballad]
    have z := mem_of_mem_nhdsZ (d t n)
    dsimp at z
    rw [z]
  · intro e i u
    have z : BoundAF w 0 2 e (insert (crust P T f c)) := by
      simpa using insert_bound m.nonneg' (crust_error m h u)
    refine BoundAF.of_val (fun x hx l hl => ?_)
    change Price _ ((chop P.g _ + tilt P (beat P T f c) - f) x)
    rw [mismatch m h hx]
    exact ((gauge_error m h i u).val hx hl |>.mono (by unfold loss; linarith [funds m])).sub
      ((z.val hx hl).mono (by unfold loss; linarith [funds m]))

/-! ### Linearity and covariance

Most of our operations are only canonical modulo values off
the exterior. Need exact equalities for the final map. In
particular it's important that the last merge returns zero
there, which respects rotations.
-/

section

local notation:50 f " ≈[" w "] " g:50 => Set.EqOn f g (extAF w)

def scrape (T : K) (f : SS.Ten) := f - insert (Ear.top T (-2) f)

lemma insert_congr (hw : 0 ≤ w) (e : Set.EqOn c c' punctured) : insert c ≈[w] insert c' :=
  fun _ hx => congrArg (_ • ·) (e (punct hw hx))

lemma scrape_congr (t : Tuned w p T) (h : Pipe w p T (-2) f) (e : f ≈[w] f') :
    scrape T f ≈[w] scrape T f' :=
  fun _ hx => congrArg₂ (· - ·) (e hx)
    (insert_congr t.nonneg' (h.top_congr t e) hx)

lemma rem (m : Venue P w p T s) (h : Playable w p T f j c) :
    Pipe w p T (-2) (remnant P f c) :=
  remnant_pipe (venue_ok m) m.toTuned h.bulk h.corner

lemma nub (m : Venue P w p T s) (h : Playable w p T f j c) :
    Pipe w p T (-3) (crumb P T f c) :=
  crumb_pipe (venue_ok m) m.toTuned h.bulk h.corner

lemma inserted (m : Venue P w p T s) (h : Playable w p T f j c) :
    Pipe w p T 0 (insert c) := insert_pipe h.corner m.toTuned

lemma Weave.congr (a : Weave) (e : g ≈[w] g') : a.lm g ≈[w] a.lm g' :=
  fun x hx => congrArg (a.atX x) (e hx)

lemma rate_congr (hp : SS.Okay P w) (e : g ≈[w] g') : rate P g = rate P g' :=
  congrArg (tipMap P) ((SS.MarkTheory.works hp).congr ((weft P).congr e))

lemma parcel_congr (hp : SS.Okay P w) (e : g ≈[w] g') :
    parcel P g ≈[w] parcel P g' := by
  unfold parcel
  rw [rate_congr hp e]
  intro x hx
  rw [Pi.add_apply, Pi.add_apply]
  exact congrArg (· + _) ((weft P).congr e hx)

lemma step_congr (e : f ≈[w] f') (P : Pilot) (j : Knob) :
    SS.step P w f j = SS.step P w f' j := by
  unfold SS.step SS.seek
  apply congrArg
  funext u
  exact propext ⟨fun h => { h with eq_bulk := h.eq_bulk.trans e },
    fun h => { h with eq_bulk := h.eq_bulk.trans e.symm }⟩

lemma congr (m : Venue P w p T s) (h : Playable w p T f j c)
    (e : f ≈[w] f') (a : Set.EqOn c c' punctured) :
    ballad P w T f j c = ballad P w T f' j c' := by
  have i := insert_congr m.nonneg' a
  have g : crumb P T f c ≈[w] crumb P T f' c' :=
    scrape_congr m.toTuned (rem m h)
      (fun _ hx => congrArg₂ (· - ·) (e hx)
        (chop_congr m.nonneg' (inserted m h).reg i P hx))
  unfold ballad beat run freight
  rw [rate_congr (venue_ok m) g, step_congr (parcel_congr (venue_ok m) g)]
  refine Prod.ext (Set.indicator_congr ?_) rfl
  exact fun _ hx => congrArg (· + _) (i hx)

lemma insert_add (c c' : SS.Ten) : insert (c+c') = insert c + insert c' :=
  funext (fun _ => smul_add ..)

lemma scrape_add (t : Tuned w p T) (h : Pipe w p T (-2) f) (h' : Pipe w p T (-2) f') :
    scrape T (f+f') ≈[w] scrape T f + scrape T f' := by
  intro x hx
  have e := insert_congr t.nonneg' (h.top_add h'.toEar t) hx
  rw [insert_add] at e
  unfold scrape
  simp only [Pi.add_apply, Pi.sub_apply] at *
  rw [show insert (Ear.top T (-2) (f+f')) x = _ from e]
  abel

lemma crumb_add (m : Venue P w p T s) (h : Playable w p T f j c) (h' : Playable w p T f' j' c') :
    crumb P T (f+f') (c+c') ≈[w] crumb P T f c + crumb P T f' c' := by
  have a : remnant P (f+f') (c+c') ≈[w] remnant P f c + remnant P f' c' := by
    intro x hx
    have e : chop P.g (insert c + insert c') x = _ := (chop_local P.g).add
      (nice (inserted m h).reg hx) (nice (inserted m h').reg hx)
    simp only [remnant, insert_add, Pi.add_apply, Pi.sub_apply, e]
    abel
  exact (scrape_congr m.toTuned ((rem m h).add (rem m h')) a.symm).symm.trans
    (scrape_add m.toTuned (rem m h) (rem m h'))

lemma rolled (m : Venue P w p T s) (h : Pipe w p T k g) :
    Pipe w p T k (fall P g) :=
  (weft_bal (venue_ok m)).pipe m.toTuned h

lemma rate_add (m : Venue P w p T s) (h : Pipe w p T (-3) g) (h' : Pipe w p T (-3) g') :
    rate P (g+g') = rate P g + rate P g' := by
  unfold rate
  rw [map_add, mark_add (venue_ok m) (rolled m h) (rolled m h'), map_add]

lemma drive_linear (m : Venue P w p T s) (hx : x ∈ extAF w) :
    IsLinearMap K (fun a => drive P a x) :=
  (drive_lever m.good).linear x (extAF_mono m.width hx)

lemma parcel_add (m : Venue P w p T s) (h : Pipe w p T (-3) g) (h' : Pipe w p T (-3) g') :
    parcel P (g+g') ≈[w] parcel P g + parcel P g' := by
  intro x hx
  simp only [parcel, rate_add m h h', map_add, Pi.add_apply]
  rw [(drive_linear m hx).map_add]
  abel

lemma source_add (f f' : SS.Ten) (j j' : Knob) :
    SS.source f j + SS.source f' j' = SS.source (f+f') (j+j') := by
  change SS.Load.mk _ (0+0) _ (0+0) (0+0) = _
  simp [SS.source]

lemma merge_add {v} (a : v ≈[w] g + g') (c c' : SS.Ten) :
    merge w v (c+c') = merge w g c + merge w g' c' := by
  funext x
  by_cases hx : x ∈ extAF w
  · simp only [Pi.add_apply, merged hx, insert_add, show v x = _ from a hx]
    abel
  · simp [merge, hx]

lemma add (m : Venue P w p T s) (h : Playable w p T f j c) (h' : Playable w p T f' j' c') :
    ballad P w T (f+f') (j+j') (c+c') = ballad P w T f j c + ballad P w T f' j' c' := by
  have a := crumb_add m h h'
  have b := ((square m).add (ready m h) (ready m h')).2
  rw [source_add] at b
  have e : freight P T (f+f') (c+c') ≈[w] freight P T f c + freight P T f' c' :=
    (parcel_congr (venue_ok m) a).trans (parcel_add m (nub m h) (nub m h'))
  unfold ballad run
  rw [step_congr e]
  exact Prod.ext (merge_add b.h c c') (Prod.ext b.b
    ((rate_congr (venue_ok m) a).trans (rate_add m (nub m h) (nub m h'))))

lemma insert_smul (c : SS.Ten) (a : K) : insert (a • c) = a • insert c :=
  funext (fun x => smul_comm (SS.yCut x) a (c x))

lemma scrape_smul (t : Tuned w p T) (h : Pipe w p T (-2) f) (a : K) :
    scrape T (a • f) ≈[w] a • scrape T f := by
  have e : Set.EqOn (Ear.top T (-2) (a • f)) (a • Ear.top T (-2) f) punctured := by
    have b := h.top_linear t (a • LinearMap.id : T4 →ₗ[K] T4)
    exact b
  unfold scrape
  rw [smul_sub, ← insert_smul]
  exact fun _ hx => congrArg (_ - ·) (insert_congr t.nonneg' e hx)

lemma crumb_smul (m : Venue P w p T s) (h : Playable w p T f j c) (a : K) :
    crumb P T (a • f) (a • c) ≈[w] a • crumb P T f c := by
  have b : remnant P (a • f) (a • c) ≈[w] a • remnant P f c := by
    unfold remnant
    rw [insert_smul, smul_sub]
    exact fun _ hx => congrArg (_ - ·) ((chop_local _).smul a (nice (inserted m h).reg hx))
  exact (scrape_congr m.toTuned ((rem m h).smul a) b.symm).symm.trans
    (scrape_smul m.toTuned (rem m h) a)

lemma rate_smul (m : Venue P w p T s) (h : Pipe w p T (-3) g) (a : K) :
    rate P (a • g) = a • rate P g := by
  have r := rolled m h
  obtain ⟨_,b⟩ := loose2 m.nonneg' r
  unfold rate
  rw [map_smul, ((SS.MarkTheory.works (venue_ok m)).linear r.reg b).1, map_smul]

lemma parcel_smul (m : Venue P w p T s) (h : Pipe w p T (-3) g) (a : K) :
    parcel P (a • g) ≈[w] a • parcel P g := by
  unfold parcel
  rw [map_smul, rate_smul m h, smul_add]
  exact fun _ hx => congrArg (_ + ·) ((drive_linear m hx).map_smul _ _)

lemma source_smul (f : SS.Ten) (j : Knob) (a : K) :
    a • SS.source f j = SS.source (a • f) (a • j) := by
  change SS.Load.mk _ (a • 0) _ (a • 0) (a • 0) = _
  simp [SS.source]

lemma merge_smul (a : K) (b : g' ≈[w] a • g) (c : SS.Ten) :
    merge w g' (a • c) = a • merge w g c := by
  funext x
  by_cases hx : x ∈ extAF w
  · simp only [Pi.smul_apply, merged hx, insert_smul, show g' x = _ from b hx, smul_add]
  · simp [merge, hx]

lemma smul (m : Venue P w p T s) (h : Playable w p T f j c) (a : K) :
    ballad P w T (a • f) (a • j) (a • c) = a • ballad P w T f j c := by
  have d := crumb_smul m h a
  have b := ((square m).smul a (ready m h)).2
  rw [source_smul] at b
  have e : freight P T (a • f) (a • c) ≈[w] a • freight P T f c :=
    (parcel_congr (venue_ok m) d).trans (parcel_smul m (nub m h) a)
  unfold ballad run
  rw [step_congr e]
  exact Prod.ext (merge_smul a b.h c) (Prod.ext b.b ((rate_congr (venue_ok m) d).trans
    (rate_smul m (nub m h) a)))

lemma turn_add (z : K) (f g : SS.Ten) :
    SS.turnTen z (f+g) = SS.turnTen z f + SS.turnTen z g := by
  funext
  simp [SS.turnTen, add_mul, mul_add]

lemma turn_sub (z : K) (f g : SS.Ten) :
    SS.turnTen z (f-g) = SS.turnTen z f - SS.turnTen z g := by
  rw [eq_sub_iff_add_eq, ← turn_add, sub_add_cancel]

lemma insert_turn (z : K) (c : SS.Ten) :
    insert (SS.turnTen z c) = SS.turnTen z (insert c) := by
  funext
  simp [SS.turnTen, insert, SS.yCut, srad_rot]

lemma chop_turn (hp : SS.Okay P w) (h : Pipe w p T k g) (z : K) :
    chop P.g (SS.turnTen z g) ≈[w] SS.turnTen z (chop P.g g) := by
  intro x hx
  rw [chop_eq hp hx]
  refine ((warp P).congr ((SS.LinearTheory.linear hp).turn_A h.reg h.symm z) hx).trans ?_
  refine ((warp_bal hp).turn hx _ z).symm.trans ?_
  unfold SS.turnTen
  rw [chop_eq hp (rot_mem hx z)]

lemma scrape_turn (t : Tuned w p T) (h : Pipe w p T (-2) f) (z : K) :
    scrape T (SS.turnTen z f) ≈[w] SS.turnTen z (scrape T f) := by
  unfold scrape
  rw [turn_sub, ← insert_turn]
  exact fun _ hx => congrArg (_ - ·) (insert_congr t.nonneg' (top_turn h t z) hx)

lemma crumb_turn (m : Venue P w p T s) (h : Playable w p T f j c) (z : K) :
    crumb P T (SS.turnTen z f) (SS.turnTen z c) ≈[w] SS.turnTen z (crumb P T f c) := by
  have t := m.toTuned
  have b : remnant P (SS.turnTen z f) (SS.turnTen z c) ≈[w] SS.turnTen z (remnant P f c) := by
    unfold remnant
    rw [insert_turn, turn_sub]
    exact fun _ hx => congrArg (_ - ·) (chop_turn (venue_ok m) (inserted m h) z hx)
  exact (scrape_congr t (rem m (play_turn h t z)) b).trans (scrape_turn t (rem m h) z)

lemma tip_turn {M : X4 → K} (h : IsLinearMap K M) (P : Pilot) (z : K) :
    tipMap P (fun v => M (rot z v)) = rot2 (-z) (tipMap P M) := by
  have a := coord_four h (rot z (Pi.single 1 1))
  have b := coord_four h (rot z (Pi.single 2 1))
  ext i
  fin_cases i <;> simp [tipMap, rot2, K.cos_neg, K.sin_neg, a, b] <;>
    simp [rot] <;> ring

lemma fall_turn (hp : SS.Okay P w) (z : K) (g : SS.Ten) :
    fall P (SS.turnTen z g) ≈[w] SS.turnTen z (fall P g) :=
  fun _ hx => ((weft_bal hp).turn hx g z).symm

lemma rate_turn (m : Venue P w p T s) (h : Pipe w p T (-3) g) (z : K) :
    rate P (SS.turnTen z g) = rot2 (-z) (rate P g) := by
  have hp := venue_ok m
  have d := SS.MarkTheory.works hp
  have r := rolled m h
  obtain ⟨_,b⟩ := loose2 m.nonneg' r
  unfold rate
  rw [d.congr (fall_turn hp z g), funext (d.turn r.reg b z)]
  exact tip_turn (mark_lin hp r) P z

lemma parcel_turn (m : Venue P w p T s) (h : Pipe w p T (-3) g) (z : K) :
    parcel P (SS.turnTen z g) ≈[w] SS.turnTen z (parcel P g) := by
  unfold parcel
  rw [rate_turn m h, turn_add]
  exact fun _ hx => congrArg₂ (· + ·) (fall_turn (venue_ok m) z g hx)
    ((drive_lever m.good).turn z _ (extAF_mono m.width hx)).symm

lemma source_turn (f : SS.Ten) (j : Knob) (z : K) :
    (SS.source f j).turn z = SS.source (SS.turnTen z f) (SS.turnKnob z j) := by
  simp [SS.source, SS.Load.turn]
  rfl

lemma merge_turn (z : K) (a : g' ≈[w] SS.turnTen z g) (c : SS.Ten) :
    merge w g' (SS.turnTen z c) = SS.turnTen z (merge w g c) := by
  funext x
  by_cases hx : x ∈ extAF w
  · rw [merged hx, insert_turn, a hx]
    simp [SS.turnTen, merged (rot_mem hx z), mul_add, add_mul]
  · have b : rot z x ∉ extAF w := by simpa [extAF, srad_rot] using hx
    simp [SS.turnTen, merge, hx, b]

lemma covariance (m : Venue P w p T s) (h : Playable w p T f j c) (z : K) :
    ballad P w T (SS.turnTen z f) (SS.turnKnob z j) (SS.turnTen z c) =
      (ballad P w T f j c).turn z := by
  have d := crumb_turn m h z
  have b := ((square m).turn z (ready m h)).2
  rw [source_turn] at b
  have e : freight P T (SS.turnTen z f) (SS.turnTen z c) ≈[w] SS.turnTen z (freight P T f c) :=
    (parcel_congr (venue_ok m) d).trans (parcel_turn m (nub m h) z)
  unfold ballad run
  rw [step_congr e]
  exact Prod.ext (merge_turn z b.h c) (Prod.ext b.b ((rate_congr (venue_ok m) d).trans
    (rate_turn m (nub m h) z)))

end

/-! ### Joint lift -/

section

variable {I R : Type} [Reps I R] {U : Set I}
  {F G C : I → SS.Ten} {B : I → Knob}

def Joint (U : Set I) (w : ℝ) (F : I → SS.Ten) :=
  LiftsOn (Function.uncurry F) (U ×ˢ extAF w)

lemma lifts_insert (hw : 0 ≤ w)
    (lc : LiftsOn (Function.uncurry C) (U ×ˢ punctured)) :
    Joint U w (fun i => insert (C i)) :=
  (cut_lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)).smul
    (lc.mono (fun _ h => ⟨h.1,punct hw h.2⟩))

lemma Balanced.lifts {a : Weave} (b : Balanced a P w) (l : Joint U w F) :
    Joint U w (fun i => a.lm (F i)) := by
  have e : Set.MapsTo Prod.snd (U ×ˢ extAF w) (extAF w) := fun _ h => h.2
  have r := b.form.reg.lifts.comp LiftsOn.id.snd e
  exact (b.weight.reg.lifts.comp LiftsOn.id.snd e).smul ((r.matMul l).matMul r)

lemma lifts_chop (hp : SS.Okay P w) (h : ∀ i ∈ U, RegAF w (F i)) (l : Joint U w F) :
    Joint U w (fun i => chop P.g (F i)) :=
  LiftsOn.congr
    ((warp_bal hp).lifts (F := fun i => SS.A P (F i))
      ((SS.LinearTheory.linear hp).A.lifts h l))
    (fun _ v => (chop_eq hp v.2 _).symm)

lemma lifts_tipMap (P : Pilot) {M : I → X4 → K}
    (a : LiftsOn (Function.uncurry M) (U ×ˢ Set.univ)) :
    LiftsOn (fun i => tipMap P (M i)) U := by
  have v (x : X4) : LiftsOn (fun i => M i x) U :=
    a.comp (LiftsOn.id.pair (LiftsOn.const _)) (fun _ hi => ⟨hi,trivial⟩)
  simp only [tipMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine (LiftsOn.const _).smul (LiftsOn.pi (fun i => ?_))
  fin_cases i
  · exact (v _).neg
  · exact v _

lemma lifts_rate (m : Venue P w p T s)
    (h : ∀ i ∈ U, Pipe w p T (-3) (G i)) (b : ∀ i ∈ U, BoundAF w 0 3 q (G i))
    (l : Joint U w G) :
    LiftsOn (fun i => rate P (G i)) U := by
  have d := weft_bal (venue_ok m)
  have a := (SS.MarkTheory.works (venue_ok m)).lifts
    (f := fun i => fall P (G i))
    (fun i hi => ⟨(rolled m (h i hi)).reg,
      (d.bound (b i hi)).decay m.nonneg' (by norm_num)⟩) (d.lifts l)
  exact lifts_tipMap P a

lemma Joint.comp {V : KV 2 → SS.Ten}
    (v : Joint Set.univ 0 V) {a : I → KV 2} (r : LiftsOn a U) (hw : 0 ≤ w) :
    Joint U w (fun i => V (a i)) :=
  LiftsOn.comp (p := Function.uncurry V) v ((r.comp LiftsOn.id.fst (fun _ hi => hi.1)).pair LiftsOn.id.snd)
    (fun _ hi => ⟨trivial, extAF_mono hw hi.2⟩)

lemma Joint.add (f : Joint U w F) (g : Joint U w G) : Joint U w (fun i => F i + G i) :=
  LiftsOn.add f g

lemma lifts_parcel (m : Venue P w p T s) (l : Joint U w G)
    (r : LiftsOn (fun i => rate P (G i)) U) :
    Joint U w (fun i => parcel P (G i)) :=
  ((weft_bal (venue_ok m)).lifts l).add
    (Joint.comp (drive_lever m.good).thrust.lifts r m.nonneg')

lemma lifts (m : Venue P w p T s)
    (h : ∀ i ∈ U, Playable w p T (F i) (B i) (C i))
    (b : ∀ i ∈ U, PlayPrice w q (F i) (B i) (C i))
    (l : Joint U w F)
    (lb : LiftsOn (fun v => (B v.1).point v.2) (U ×ˢ Set.univ))
    (lc : LiftsOn (Function.uncurry C) (U ×ˢ punctured)) :
    AnswerLifts w U (fun i => ballad P w T (F i) (B i) (C i)) := by
  have hw := m.nonneg'
  have hp := venue_ok m
  have d := lifts_insert hw lc
  have e : Joint U w (fun i => remnant P (F i) (C i)) :=
    LiftsOn.sub l (lifts_chop hp (F := fun i => insert (C i))
      (fun i hi => (inserted m (h i hi)).reg) d)
  have g : Joint U w (fun i => crumb P T (F i) (C i)) :=
    LiftsOn.sub e (lifts_insert hw (C := fun i => crust P T (F i) (C i))
      (Ear.lifts_top m.toTuned (f := fun i => remnant P (F i) (C i))
        (fun i hi => (rem m (h i hi)).toEar) e))
  have r := lifts_rate m (G := fun i => crumb P T (F i) (C i))
    (fun i hi => nub m (h i hi))
    (fun i hi => crumb_bound m (h i hi) (b i hi)) g
  have k : Joint U w (fun i => freight P T (F i) (C i)) :=
    lifts_parcel m g r
  have u := (square m).lifts (f := fun i => SS.source (freight P T (F i) (C i)) (B i))
    (fun i hi => ⟨ready m (h i hi), loading m (h i hi) (b i hi)⟩)
    ⟨k, LiftsOn.const 0, lb, LiftsOn.const 0, LiftsOn.const 0⟩
  exact ⟨(LiftsOn.add d u.h).congr (fun _ hi => (merged hi.2).symm), u.b, r⟩

end

/-! ### Arc transport

For the mark-dependent rate, use linearity and coarse continuity
in weighted sup, via the arc-transfer argument already used for
the indicial solver.
-/

section

variable {F G C : K → SS.Ten} {B : K → Knob}

def Motion (w : ℝ) (F : K → SS.Ten) :=
  ∀ x ∈ extAF w, Arc (fun t => F t x)

abbrev Place (w : ℝ) :=
  {u : X4 × ℝ // u.1 ∈ extAF w ∧ ExactPrice (-u.2) (srad u.1)}

def sample (w : ℝ) (f : SS.Ten) (i : Place w) :=
  mon (-(3*i.1.2)) • f i.1.1

lemma sample_price :
    (∀ i, Price q (sample w g i)) ↔ BoundAF w 0 3 q g := by
  refine ⟨fun h => BoundAF.of_val ?_, ?_⟩
  · intro x hx s hs
    have a := h ⟨(x,s),hx,hs⟩
    change Price _ (mon (-(3*s)) • g x) at a
    simpa [smul_smul, ← mon_add, add_comm] using (Price.mon (3*s)).smul a
  · rintro h ⟨⟨x,s⟩,hx,hs⟩
    have a := (Price.mon (-(3*s))).smul (h.val hx hs)
    rw [show -(3*s)+(q+3*s) = q by ring] at a
    exact a

lemma arc_rate (m : Venue P w p T s) (h : ∀ t ∈ delta, Pipe w p T (-3) (G t))
    (a : Motion w G) : Arc (fun t => rate P (G t)) := by
  refine Harmonics.arc_transfer (f := fun t => sample w (G t))
    (fun x y => ∃ g, Pipe w p T (-3) g ∧ sample w g = x ∧ rate P g = y)
    ?_ ?_ ?_ (fun t ht => ⟨_, h t ht, rfl, rfl⟩) ?_ ?_
  · rintro _ _ _ _ ⟨f,hf,rfl,rfl⟩ ⟨g,hg,rfl,rfl⟩
    exact ⟨_, hf.add hg, funext (fun _ => smul_add ..), rate_add m hf hg⟩
  · rintro _ _ ⟨f,hf,rfl,rfl⟩ c
    exact ⟨_, hf.smul c, funext (fun i => smul_comm (mon _) c (f i.1.1)), rate_smul m hf c⟩
  · intro q
    refine ⟨q+s, ?_⟩
    rintro _ _ ⟨g,hg,rfl,rfl⟩ b
    simpa using rate_price m hg (sample_price.mp b)
  · exact fun i => (Arc.const _).smul (a _ i.2.1)
  · intro t ht
    obtain ⟨_,b⟩ := loose (h t ht)
    exact ⟨_, sample_price.mpr b⟩

lemma Motion.add (h : Motion w F) (g : Motion w G) : Motion w (fun t => F t + G t) :=
  fun x hx => (h x hx).add (g x hx)

lemma Motion.sub (h : Motion w F) (g : Motion w G) : Motion w (fun t => F t - G t) :=
  fun x hx => (h x hx).sub (g x hx)

lemma Motion.weave (h : Motion w F) (a : Weave) : Motion w (fun t => a.lm (F t)) :=
  fun x hx => (h x hx).linear (a.atX x)

lemma arc_insert (hw : 0 ≤ w) (a : ∀ x ∈ punctured, Arc (fun t => C t x)) :
    Motion w (fun t => insert (C t)) :=
  fun x hx => (Arc.const _).smul (a x (punct hw hx))

lemma arc_chop (hp : SS.Okay P w) (h : ∀ t ∈ delta, RegAF w (F t)) (a : Motion w F) :
    Motion w (fun t => chop P.g (F t)) :=
  have v : Motion w (fun t => SS.A P (F t)) :=
    (SS.LinearTheory.linear hp).A.arc h a
  fun x hx => (v.weave (warp P) x hx).congr (fun _ _ => (chop_eq hp hx _).symm)

lemma arc_drive (m : Venue P w p T s) {a : K → KV 2} (r : Arc a) :
    Motion w (fun t => drive P (a t)) :=
  fun _ hx => r.linear ((drive_linear m hx).mk' _)

lemma arc_parcel (m : Venue P w p T s) (a : Motion w G) (r : Arc (fun t => rate P (G t))) :
    Motion w (fun t => parcel P (G t)) :=
  (a.weave (weft P)).add (arc_drive m r)

lemma arc (m : Venue P w p T s)
    (h : ∀ t ∈ delta, Playable w p T (F t) (B t) (C t))
    (b : ∀ t ∈ delta, PlayPrice w q (F t) (B t) (C t))
    (a : Motion w F)
    (ab : ∀ n, Arc (fun t => (B t).point n))
    (ac : ∀ x ∈ punctured, Arc (fun t => C t x)) :
    AnswerArc w (fun t => ballad P w T (F t) (B t) (C t)) := by
  have hw := m.nonneg'
  have d := arc_insert hw ac
  have e : Motion w (fun t => remnant P (F t) (C t)) :=
    a.sub (arc_chop (venue_ok m) (fun t ht => (inserted m (h t ht)).reg) d)
  have g : Motion w (fun t => crumb P T (F t) (C t)) :=
    e.sub (arc_insert hw (Ear.arc_top m.toTuned (fun t ht => (rem m (h t ht)).toEar) e))
  have r := arc_rate m (fun t ht => nub m (h t ht)) g
  have u := (square m).moves
    (fun t ht => ⟨ready m (h t ht), loading m (h t ht) (b t ht)⟩)
    ⟨arc_parcel m g r, fun _ => Arc.const 0, ab, fun _ => Arc.const 0, Arc.const 0⟩
  exact ⟨fun x hx => ((d x hx).add (u.h x hx)).congr (fun _ _ => (merged hx).symm), u.b, r⟩

end

/-! ### Assembly -/

lemma ballad_plays (m : Venue P w p T s) : Plays P w p T s (ballad P w T) where
  result := result m
  congr := congr m
  add := add m
  smul := smul m
  turn := covariance m
  lifts := by
    intro _ _ _ _ _ _ _ _ h b
    exact lifts m h b
  arc := arc m

lemma plays (m : Venue P w p T s) : Plays P w p T s (play P w T) :=
  Classical.epsilon_spec (p := fun S => ∀ {p s}, Venue P w p T s → Plays P w p T s S)
    ⟨ballad P w T, fun h => ballad_plays h⟩ m

omit [Zoom] [GenericAPI.BoundTheory] [GenericAPI.FubiniTheory] [KAnnulus]
    [KAreaRender] [KAreaSym] in
theorem songTheory [GenericTheory] [KBridgeTheory] : SongTheory where
  tuneful_song m := stage_one (venue_ok m) m.toTuned
  plays m := plays m
  chord_top h := chord h
  turn h := pipe_turn h
  top_turn h := top_turn h
  chopped h := chop_pipe h
  top_chop h := chop_top h
  div_ear h := div_ear h.toEar
  top_div h := div_top h.toEar
  playable_turn h := play_turn h
  playPrice_turn h _ := turn_cost h
  playable_sub h := play_sub h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Tip.Rig.songTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Rig
