module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy.ShortBore

/-! Probe fields: polynomial plane solutions, comparison, and high preservation. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc Filter
open Function (update)
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] {f h : MF} {X : K4} {w z : ℝ}

theorem track_sub {G} (r : TrackRules G) (l x) (rf : Reg f) (rh : Reg h) :
    track l G x (f-h) = track l G x f - track l G x h := by
  rw [eq_sub_iff_add_eq,← r.add _ _ (rf.sub rh) rh,sub_add_cancel]

theorem shell_uniform {A R : Type} [Arcs A] [Reps A R] {g : K4 → A}
    (hw : 0 ≤ w) (hg : UniformZ w g) : Shell w w g :=
  shell_iff.mpr fun _ =>
    (tube_one_of_disc (fun Y _ => hg.hol Y) le_rfl le_rfl le_rfl).cone (.one hw)

theorem eventually_high (hx : High z (X 2)) : ∀ᶠ Y in nhdsZ X, High z (Y 2) :=
  ((Grid.one (le_refl 0)).eventually_pitch X z).mono fun Y hy => by
    rw [slope_one,slope_one] at hy
    simpa using High.add hy hx

theorem radialD_congr (e : f =ᶠ[nhdsZ X] h) (n) :
    radialD n f =ᶠ[nhdsZ X] radialD n h := by
  induction n with
  | zero => rwa [radialD_zero,radialD_zero]
  | succ n ih => rw [radialD_succ,radialD_succ]; exact dx_congr ih

theorem radialTaylor_congr (e : ∀ X, High z (X 2) → f X = h X) (n) :
    radialTaylor n f = radialTaylor n h := by
  funext X
  have e' : f =ᶠ[nhdsZ (update X 2 0)] h :=
    (eventually_high (z := z) (by rw [Function.update_self]; exact .zero)).mono fun _ hy => e _ hy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_of_eventuallyEq_nhdsZ (radialD_congr e' i)]

theorem poly_taylor (f : MF) : Poly (radialTaylor 9 f) := by
  intro u
  refine ⟨fun i => (i.factorial : K)⁻¹ • radialD i f (section4 0 u),fun x => ?_⟩
  have e : update (section4 x u) 2 0 = section4 0 u := by
    funext i
    fin_cases i <;> rfl
  simp only [radialTaylor,e]
  rfl

theorem lifts_taylor [ArcTheory] [TransferTheory] [FilterTheory]
    (rf : Reg f) (n) : Lifts (radialTaylor n f) := by
  have r (j) : Reg (radialD j f) := by
    induction j with
    | zero => rwa [radialD_zero]
    | succ j ih => rw [radialD_succ]; exact ih.D 2
  exact LiftsOn.sum fun j _ => ((LiftsOn.id.apply 2).pow j).smul
    ((LiftsOn.const _).smul ((liftsOn_update .id 2 (.const 0)).post (r j).lifts))

/-! ### The polynomial plane field -/

variable [Request] [Design] [Forecast]
variable {s : Stage} {i : Beat} {v : Ribbon} {p k : ℝ}

namespace PlaneProbe

abbrev d (s : Stage) := crumb s / 100

theorem width (s : Stage) : freqLow s < d s := by xpay s.weight_pos []

theorem d_pos (s : Stage) : 0 < d s := (freqLow_pos s).trans (width s)

theorem reach (s : Stage) (x : K) : ∃ k ≥ d s, High (d s-k) x :=
  let ⟨a,ha⟩ := exists_price x
  ⟨max (d s) (d s-a+1),le_max_left ..,
    ha.high (by linarith only [le_max_right (d s) (d s-a+1)])⟩

structure Sky (s : Stage) (i : Beat) (v : Ribbon) (k : ℝ) (h : MF) : Prop where
  uniform : UniformZ (freqLow s) h
  flo : Flo (tint s i) h
  normal : NormalF h
  jacobi (X : K4) : High (d s-k) (X 2) → s.rest.L h X = 0
  trace : sight s i (pat s i h) = v

theorem Sky.mono (a : Sky s i v k h) {k'} (le : k' ≤ k) : Sky s i v k' h :=
  { a with jacobi := fun X hx => a.jacobi X (hx.mono (sub_le_sub_left le _)) }

theorem of_spec (a : ShadeSpec s i v h) (k) : Sky s i v k h :=
  ⟨a.uniform,a.flo,a.normal,fun _ _ => congrFun a.jacobi _, a.trace⟩

theorem Sky.reg (a : Sky s i v k h) : Reg h := .of_uniform a.uniform

variable [PlaneTheory] [ProfileTheory] (hs : s.Valid)
include hs

theorem good : Good s.rest := (plane_air hs 0 (le_refl 0)).good

theorem tracks [Edge] : TrackRules s.rest := Edge.generic (good hs).valid (good hs).gaussian

theorem diff [Edge] (a : Sky s i v k h) (b : Sky s i v k f) :
    Sky s i 0 k (h-f) where
  uniform := a.uniform.sub' b.uniform
  flo := a.flo.sub b.flo
  normal := a.normal.sub b.normal
  jacobi X hx := by
    rw [(good hs).valid.field.L_sub a.reg b.reg,Pi.sub_apply,a.jacobi X hx,b.jacobi X hx,sub_self]
  trace := by
    rw [pat,track_sub (tracks hs) _ _ a.reg b.reg,sight_sub,← pat,a.trace,b.trace,sub_self]

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]
variable (kp : KickPlane s i)
include kp

theorem estimate (hk : 0 ≤ k) (a : Sky s i v k h) (pv : Price p v) :
    ∀ X, High (d s-k) (X 2) → Price (p - crumb s/2 - 6*k) (h X) := by
  have t : tuneRow s.rest 0 h = 0 :=
    funext fun _ => mixed_vanish (a.jacobi _ High.zero)
  have jp := kp.estimate (p := p) a.normal a.uniform a.flo (by rw [t]; exact Price.zero)
    (by rw [a.trace]; exact pv)
  apply (plane_air hs i hk).estimate (slab_innerBall (d s-k))
    (fun _ hx => High.price hx) (sub_lt_sub_right (width s) _) a.reg a.flo a.normal
    (shell_uniform (freqLow_pos s).le a.uniform) jp
  intro X hx
  apply price_flat
  rw [a.jacobi _ hx]
  exact Price.zero

theorem agree [Edge] (hk : 0 ≤ k) (a : Sky s i v k h) (b : Sky s i v k f) (X)
    (hx : High (d s-k) (X 2)) : h X = f X :=
  eq_of_price fun p =>
    (estimate hs kp hk (diff hs a b) (p := p + 6*k + crumb s/2) Price.zero _ hx).mono
      (by linarith only)

/-- Local sky with one wide tube at the center. -/
theorem form (hk : d s ≤ k) (hv : Pad (freqLow s) v) (kv : keep s i v = v) :
    ∃ h, Sky s i v k h ∧ Tube 1 (freqLow s) (freqLow s) 0 (d s-k) h := by
  obtain ⟨g,n,r,u,l,t,e⟩ := kp.solves hv kv
  have c : Casing s.rest (tint s i) k (freqLow s) (d s) 0 g :=
    ⟨plane_air hs i ((d_pos s).le.trans hk),width s,.zero,n,r,u,l⟩
  refine ⟨_,⟨c.uniform_h le_rfl ((sub_nonpos.mpr hk).trans (freqLow_pos s).le),
    c.profile.flo,c.load.normal,?_,?_⟩,c.tube 0⟩
  · exact jacobi (good hs) c.load.reg c.profile.flo c.load.sym
      (slab_innerBall _) (fun X _ => (plane_freq hs).geometry.vacuum X)
      (fun _ hx => (c.solves hx).trans (congrFun (keepOff_zero _) _)) (c.tune.trans t)
  · rw [pat,c.track_eq]; exact e

variable [Edge]

/-- On any fixed plateau the solution is polynomial: compare with a
solution on a much larger one, where the loss in the value estimate
is a fixed power of the radius, smaller than the Taylor order. -/
theorem is_polynomial (hv : Pad (freqLow s) v) (kv : keep s i v = v)
    (hk : d s ≤ k) (a : Sky s i v k h) (X)
    (hx : High (d s-k) (X 2)) : h X = radialTaylor 9 h X := by
  apply eq_of_price
  intro p
  obtain ⟨q,pv⟩ := Pad.exists_price hv
  obtain ⟨k',h'⟩ := exists_gt (max k ((p-q+crumb s/2+9*k)/3))
  obtain ⟨kk,bound⟩ := max_lt_iff.mp h'
  obtain ⟨f,b,u⟩ := form hs kp (hk.trans kk.le) hv kv
  have k0 := (d_pos s).le.trans hk
  have e := agree hs kp k0 a (b.mono kk.le)
  rw [e X hx,radialTaylor_congr e 9]
  apply (price_radialTaylor (freqLow_pos s).le u
    (estimate hs kp (k0.trans kk.le) b pv)
    (sub_lt_sub_left kk _) 9 hx.price).mono
  norm_num
  linarith only [bound]

theorem spec (hv : Pad (freqLow s) v) (kv : keep s i v = v) :
    ShadeSpec s i v (shade s i v) := by
  obtain ⟨h,a,_⟩ := form hs kp le_rfl hv kv
  let g := radialTaylor 9 h
  have eq {k f} (hk : d s ≤ k) (b : Sky s i v k f) (X)
      (hx : High (d s-k) (X 2)) : g X = f X := by
    unfold g
    rw [radialTaylor_congr (agree hs kp (d_pos s).le a (b.mono hk))]
    exact (is_polynomial hs kp hv kv hk b X hx).symm
  have cover (X : K4) : ∃ k ≥ d s, High (d s-k) (X 2) ∧ ∃ f, Sky s i v k f :=
    let ⟨k,hk,hx⟩ := reach s (X 2)
    let ⟨f,b,_⟩ := form hs kp hk hv kv
    ⟨k,hk,hx,f,b⟩
  have ug : UniformZ (freqLow s) g := by
    refine ⟨lifts_taylor a.reg _,fun X => ?_⟩
    obtain ⟨k,hk,hx,f,b⟩ := cover X
    apply (b.uniform.hol X).congr
    intro Y hy
    refine (eq hk b Y ?_).symm
    have v := ((show High _ (Y-X) from hy).apply 2).mono
      ((sub_nonpos.mpr hk).trans (freqLow_pos s).le)
    simpa using v.add hx
  apply Classical.epsilon_spec
  refine ⟨g,ug,?_,⟨?_,?_⟩,poly_taylor h,?_,?_⟩
  · intro X y u m hm
    obtain ⟨k,hk,hx,f,b⟩ := cover X
    rw [eq hk b X hx,eq hk b _ (by rw [Pi.add_apply]; change High _ (_ + 0); rwa [add_zero])]
    exact b.flo _ _ _ _ hm
  · intro X
    obtain ⟨k,hk,hx,f,b⟩ := cover X
    rw [eq hk b X hx]; exact b.normal.sym X
  · intro X j
    obtain ⟨k,hk,hx,f,b⟩ := cover X
    rw [eq hk b X hx]; exact b.normal.row _ _
  · funext X
    obtain ⟨k,hk,hx,f,b⟩ := cover X
    exact (L_congr _ ((eventually_high hx).mono fun _ hy => eq hk b _ hy)).trans
      (b.jacobi X hx)
  · have e : pat s i g = pat s i h :=
      (tracks hs).local_eq (p := d s-d s) _ (.of_uniform ug) a.reg
        (fun _ hx => eq le_rfl a _ (by rwa [sub_zero] at hx))
    rw [e,a.trace]

theorem unique (a : ShadeSpec s i v h) (b : ∀ k, Sky s i v k f) : h = f := by
  funext X
  obtain ⟨k,hk,hx⟩ := reach s (X 2)
  exact agree hs kp ((d_pos s).le.trans hk) (of_spec a k) (b k) X hx

omit kp in
theorem rules [Kick] (hi : Tick s i) (i0 : i.2 = 0) : ShadeRules s i := by
  have kp := Kick.plane hs hi i0
  have kn := Kick.plane hs (tick_neg.mpr hi) (by change -i.2 = 0; rw [i0,neg_zero])
  have tint_neg : tint s (-i) = -tint s i := by
    rw [tint,tint,lab_neg]
    exact Prod.ext (neg_zero (G := K×K)).symm rfl
  have tube {h : MF} (u : UniformZ (freqLow s) h) (x) :
      Tube 1 (freqLow s) (freqLow s) x (freqLow s) h :=
    tube_one_of_disc (fun X _ => u.hol X) le_rfl le_rfl le_rfl
  refine ⟨fun hv => spec hs kp hv,?_,?_,?_⟩
  · intro v p hv kv pv X hx
    have hd := d_pos s
    apply (estimate hs kp (add_nonneg hd.le hd.le) (of_spec (spec hs kp hv kv) _)
      pv X (hx.high (by linarith only [hd]))).mono
    unfold d at *
    linarith only [hd]
  · intro v hv kv
    apply unique hs kn (spec hs kn hv.revR (by rw [keep_neg_beat,keep_revR,kv]))
    have a := spec hs kp hv kv
    have r := Reg.of_uniform a.uniform
    have rv := (plane_freq hs).geometry.reversible
    exact fun _ => {
      uniform := ⟨r.revF.lifts, fun X =>
        ((tube a.uniform (X 2)).revF (.one (freqLow_pos s).le)).hol_disc_one
          le_rfl le_rfl le_rfl mem_disc_self⟩
      flo := by rw [tint_neg]; exact a.flo.revF
      normal := a.normal.revF
      jacobi X _ := by
        rw [(good hs).valid.field.L_rev rv r a.normal.sym,a.jacobi,revF_zero]; rfl
      trace := by
        rw [pat,tint_neg,(tracks hs).rev rv r a.flo,sight_neg_beat,sight_revR,← pat,a.trace] }
  · intro v hv kv
    apply unique hs kn (spec hs kn hv.conjR (by rw [keep_neg_beat,keep_conjR,kv]))
    have a := spec hs kp hv kv
    have r := Reg.of_uniform a.uniform
    exact fun _ => {
      uniform := ⟨r.bar.lifts, fun X =>
        (tube a.uniform (X 2)).bar.hol_disc_one le_rfl le_rfl le_rfl mem_disc_self⟩
      flo := by rw [tint_neg]; exact a.flo.bar
      normal := a.normal.bar
      jacobi X _ := by
        rw [(good hs).valid.field.L_bar r,a.jacobi,bar_zero]; rfl
      trace := by
        rw [pat,tint_neg,(tracks hs).conjugate _ _ r,sight_neg_beat,sight_conjR,← pat,a.trace] }

end PlaneProbe
end

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {i : Beat} {w d p : ℝ}
variable {f h : MF} {a : Song} {v : Ribbon}

/-! ### Stability of the broad test -/

abbrev apron (s : Stage) : Set K4 := bank (-collar s)

theorem zero_apron {X} (hx : X 2 = 0) : X ∈ apron s := show Price _ (X 2) by rw [hx]; exact .zero

theorem disc_apron {X Y} (hx : X ∈ apron s) (hw : 0 ≤ w) (hy : Y ∈ disc w X) :
    Y ∈ apron s :=
  price_disc hx ((neg_nonpos.mpr (collar_pos s).le).trans hw)
    ((show High _ _ from hy).apply 2)

theorem along_apron {X : K4} (hw : 0 ≤ w) (hx : X 2 ∈ disc w 0) :
    X ∈ apron s :=
  price_disc Price.zero ((neg_nonpos.mpr (collar_pos s).le).trans hw) hx

theorem narrow_core {X} (hx : X ∈ core s) : High (-collar s) (X 2) :=
  (show Price (-s.bandR) (X 2) from hx).high (by xpay s.weight_pos [])

structure Trial (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) (h : MF) : Prop
    extends Broad s G i v h where
  stage : s.Valid
  calm : Calm s G
  tick : Tick s i

namespace Trial

variable (t : Trial s G i v h)
include t

theorem eqn (X) (hx : X ∈ apron s) : (pen s G).L h X = 0 :=
  t.jacobi X ((show Price (-collar s) (X 2) from hx).mono (by xpay s.weight_pos []))

theorem square : Shell s.bandN s.bandN h := t.shell.mono le_rfl (by xpay s.weight_pos [])

variable [ProfileTheory] [ArcTheory] [ElemTheory]

theorem uniform : UniformZ s.bandN h :=
  let a := full_band t.stage t.calm t.tick
  ⟨t.profile.reg.lifts,fun X =>
    ((shell_iff.mp t.square (X 2)).tube (.one a.width) t.profile.flo a.b' a.q').hol_disc_one
      le_rfl le_rfl le_rfl mem_disc_self⟩

variable [Kick] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [Surface]

theorem price (pv : Price p v) : ∀ X ∈ apron s, Price (p - fee s/4) (h X) :=
  recoup_one t.stage t.calm t.tick (slab_ball _) .rfl
    t.profile.reg t.profile.flo t.normal t.square (by rw [visible,t.trace]; exact pv)
    (fun _ hx => by rw [t.eqn _ (zero_apron hx)]; exact .zero)
    (fun _ hx => price_flat (by rw [t.eqn _ hx]; exact .zero))

variable [Edge]

theorem against
    (uf : UniformZ s.bandN f) (ff : Flo (lab s i) f) (nf : NormalF f)
    (pv : Price p (v - visible s G i f))
    (pf : ∀ X ∈ apron s, Price p ((pen s G).L f X)) :
    ∀ X ∈ apron s, Price (p - fee s/4) ((h-f) X) := by
  have rf := Reg.of_uniform uf
  have b (X) (hx : X ∈ apron s) : Price p ((pen s G).L (h-f) X) := by
    rw [(good_pen t.calm).valid.field.L_sub t.profile.reg rf,Pi.sub_apply,t.eqn X hx,zero_sub]
    exact (pf X hx).neg
  apply recoup_one t.stage t.calm t.tick (slab_ball _) .rfl
    (t.profile.reg.sub rf) (t.profile.flo.sub ff) (t.normal.sub nf)
    (t.square.sub (shell_uniform (bandN_pos s).le uf)) ?_
    (fun _ hx => b _ (zero_apron hx)) (fun _ hx => price_flat (b _ hx))
  rw [visible,mid,track_sub (track_pilot t.calm) _ _ t.profile.reg rf,sight_sub,
    ← mid, t.trace]
  exact pv

theorem agree (t' : Trial s G i v f) : Set.EqOn h f (apron s) :=
  fun _ hx => eq_of_price fun p =>
    (t.against (p := p + fee s/4) t'.uniform t'.profile.flo t'.normal
      (by rw [visible,t'.trace,sub_self]; exact .zero)
      (fun _ hy => by rw [t'.eqn _ hy]; exact .zero) _ hx).mono (by linarith only)

/-- Stability under change of background; `f` is another trial solution,
possibly with a small defect. -/
theorem stability {R : Rest} (r : Good R) (hw : s.bandN ≤ w)
    {δ} (near : ∀ X ∈ apron s, NearPair (pen s G) R w δ X)
    (uf : UniformZ s.bandN f) (ff : Flo (lab s i) f) (nf : NormalF f)
    (tr : sight s i (track (lab s i) R 0 f) = v)
    (pf : ∀ X ∈ apron s, Price p (f X))
    (defect : ∀ X ∈ apron s, Price (p+δ-110*w) (R.L f X)) :
    ∀ X ∈ apron s, Price (p+δ-110*w - fee s/4) ((h-f) X) := by
  have w0 := (bandN_pos s).le.trans hw
  have ml : Marked (pen s G) w 0 :=
    ⟨fun _ hx => (near _ (along_apron w0 hx)).left.value _ mem_disc_self,
      fun _ hx => (near _ (zero_apron hx)).left.hol⟩
  have mr : Marked R w 0 :=
    ⟨fun _ hx => (near _ (along_apron w0 hx)).right.value _ mem_disc_self,
      fun _ hx => (near _ (zero_apron hx)).right.hol⟩
  have g := good_pen t.calm
  have u := uf.mono' hw
  apply t.against uf ff nf
  · rw [← tr,visible,mid,← neg_sub (sight _ _ _),← sight_sub]
    apply Price.neg
    exact price_sight _ _
      (((Surface.momentum g.face).lip (.of_uniform uf) w0 ml
        (fun _ _ => u.hol _) (fun _ hx => pf _ (along_apron w0 hx))
        r.face mr (δ := δ)
        (fun _ hx => (near _ (along_apron w0 hx)).close _ mem_disc_self)).2 _
      |>.mono (by linarith only [w0]))
  · intro X hx
    rw [← sub_add_cancel ((pen s G).L f X) (R.L f X)]
    exact (lip_L g.valid.live r.valid (near X hx) (u.hol _)
      (fun _ hy => pf _ (disc_apron hx w0 hy))).add (defect _ hx)

theorem lip {H δ} (t' : Trial s H i v f)
    (c : ClosePilot G H δ) (pv : Price p v) (X) (hx : X ∈ apron s) :
    Price (p+δ-localToll s) ((h-f) X) := by
  have e : fee s/4 + 2*shrink s + 110*bulk s + fee s/4 ≤ localToll s := by
    xpay s.weight_pos []
  exact (t.stability (good_pen t'.calm) (w := bulk s) (by xpay s.weight_pos [])
    (fun _ _ => bulk_near t.stage t.calm t'.calm c _)
    t'.uniform t'.profile.flo t'.normal t'.trace (t'.price pv)
    (fun _ hy => by rw [t'.eqn _ hy]; exact .zero) X hx).mono (by linarith only [e])

end Trial

/-! ### Radial clip and construction of the test -/

def clip (s : Stage) : MF →ₗ[KC] MF where
  toFun f := fun X => bow (-collar s) (X 2) • f X
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' c _ := funext fun _ => smul_comm _ c _

namespace Clip

variable {X : K4}

theorem apply : clip s f X = bow (-collar s) (X 2) • f X := rfl

theorem bar_eq : clip s (bar f) = bar (clip s f) :=
  funext fun _ => (map_smul barMat _ _).symm

theorem rev_eq : clip s (revF f) = revF (clip s f) := by
  funext Y
  rw [apply,revF_eq,revF_eq,apply,map_smul,rev_apply,
    show revWeight 2 = 1 from rfl,one_mul]

theorem off (hx : X ∉ apron s) : clip s f X = 0 := by
  rw [apply,show bow _ _ = 0 from not_ne_iff.mp (fun h => hx (bow_support h)), zero_smul]

theorem eq (hx : High (-collar s) (X 2)) : clip s f X = f X := by
  rw [apply,bow_one hx,one_smul]

theorem congr (e : Set.EqOn f h (apron s)) : clip s f = clip s h := by
  funext Y
  by_cases hy : Y ∈ apron s
  · rw [apply,apply,e hy]
  · rw [off hy,off hy]

theorem price (pf : ∀ Y ∈ apron s, Price p (f Y)) : Price p (clip s f) := by
  intro Y
  by_cases hy : Y ∈ apron s
  · rw [apply]
    simpa only [zero_add] using ((price_bow (-collar s)).apply (Y 2)).smul (pf Y hy)
  · rw [off hy]; exact .zero

theorem radial : -collar s ≤ s.bandN :=
  (neg_nonpos.mpr (collar_pos s).le).trans (bandN_pos s).le

variable [ElemTheory]

theorem uniform_mask : UniformZ (-collar s) (fun X : K4 => bow (-collar s) (X 2)) :=
  ⟨(LiftsOn.id.apply _).post (uniform_bow _).lifts,
    fun Y => ((uniform_bow _).hol (Y 2)).comp (Hol.id.apply _)
      (fun _ hz => (show High _ _ from hz).apply 2)⟩

theorem rows {A R : Type} [Reps A R] {U : Set A} {f : A → MF} (rf : Rows f U) :
    Rows (fun a => clip s (f a)) U :=
  (Rows.rconst (uniform_mask (s := s)).lifts).smul rf

theorem profile {l} (hf : Profile l f) : Profile l (clip s f) :=
  hf.still_smul (fun Y _ _ _ _ => congrArg (bow _) (add_zero (Y 2))) (.of_uniform uniform_mask)

theorem uniform (uf : UniformZ w f) (le : -collar s ≤ w) : UniformZ w (clip s f) :=
  (uniform_mask.mono' le).smul uf

theorem shell (hf : Shell s.bandN (-collar s) f) : Shell s.bandN (-collar s) (clip s f) :=
  fun x u => (((uniform_bow _).hol x).comp Hol.id.fst (fun _ hu => hu.1)).smul (hf x u)

variable [ArcTheory] [IntegrationTheory] [PlaneTheory]

theorem fine (hs : s.Valid) (hf : Shell s.bandN (-collar s) f) (t) :
    Fine s (clip s f) t (-collar s) := by
  by_cases ht : Price (-collar s) t
  · exact (shell hf).fine hs (ht.mono (sub_le_self _ (bandN_pos s).le))
  · apply Fine.zero.congr hs
    intro Y hy
    exact (off (fun hx => ht (price_disc ((grid hs).price_slope_iff.mpr hx)
      le_rfl (High.sub_symm hy)))).symm

end Clip

abbrev brink (s : Stage) := s.fy 0.1

abbrev probe (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) :=
  seat s G s.bandN (brink s) i 0 v

structure Listener (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) : Prop
    extends TestIn s i v where
  stage : s.Valid
  calm : Calm s G

theorem test_zero (s G i) : test s G i 0 = 0 := ite_eq_left rfl

theorem broad_cost (s : Stage) : brink s - shrink s ≤ -s.fy 0.3 := by
  xpay s.weight_pos []

namespace Listener

variable (r : Listener s G i v)
include r

local notation "h₀" => probe s G i v
local notation "h₁" => test s G i v

theorem ticket_w (w₀ : s.fy (24*s.b') ≤ w) (wn : w ≤ s.bandN) (pad : Pad w v) :
    Ticket s G w (brink s) i 0 v :=
  ⟨.of_tick r.stage r.calm r.tick w₀ wn (wn.trans_lt (by xpay s.weight_pos [])),
    .zero,fun _ => revF_zero, pad, r.free ▸ sight_keep s i v,r.static⟩

theorem ticket : Ticket s G s.bandN (brink s) i 0 v :=
  r.ticket_w (by xpay s.weight_pos []) le_rfl r.pad

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]
variable [Kick] [ProfileTheory]

theorem broad : Trial s G i v h₀ where
  stage := r.stage
  calm := r.calm
  tick := r.tick
  profile := r.ticket.roundIn.profile
  normal := r.ticket.roundIn.normal
  shell := r.ticket.roundIn.shell.mono le_rfl (broad_cost s)
  trace := r.ticket.trace
  jacobi := by
    apply r.ticket.jacobi (slab_ball _)
    · intro Y hy
      apply (r.calm.timber.valid.field.pen_vacuum (alpha_pos s).ne' Y).mpr
      apply r.calm.vacuum
      exact ((exactPrice_alpha s).price.mul (show Price (-s.fy 0.2) (Y 2) from hy)).high
        (by xpay s.weight_pos [])
    · exact fun _ hx => (show Price (-s.fy 0.2) _ from hx).high (by xpay s.weight_pos [])

theorem thinner (pad : Pad (freqLow s) v) :
    Shell (freqLow s) (-s.fy 0.3) h₀ ∧ UniformZ (freqLow s) h₀ := by
  have c := r.ticket_w (by xpay s.weight_pos []) (by xpay s.weight_pos []) pad
  rw [probe,seat_width _ (freqLow s)]
  exact ⟨c.roundIn.shell.mono le_rfl (broad_cost s),
    c.roundIn.caseThrough.uniform_h le_rfl (by xpay s.weight_pos [])⟩

variable [Edge]

theorem eq : h₁ = clip s h₀ := by
  by_cases hv : v = 0
  · subst v
    rw [test_zero,probe,r.ticket.zero,map_zero]
  have b := Classical.epsilon_spec (p := Broad s G i v) ⟨_,r.broad.toBroad⟩
  rw [test,ite_eq_right hv,← Clip.congr ((Trial.mk b r.stage r.calm r.tick).agree r.broad)]
  funext Y
  rw [Clip.apply,bow,hoop,neg_neg]

theorem plateau {X} (hx : High (-collar s) (X 2)) : h₁ X = h₀ X := by
  rw [r.eq, Clip.eq hx]

theorem core_eq : Set.EqOn h₁ h₀ (core s) := fun _ hx => r.plateau (narrow_core hx)

theorem price (pv : Price p v) : Price (p-fee s/4) h₁ := by
  rw [r.eq]; exact Clip.price (r.broad.price pv)

theorem support {X} (hx : h₁ X ≠ 0) : X ∈ apron s :=
  of_not_not fun n => hx (by rw [r.eq,Clip.off n])

theorem uniform (pad : Pad (freqLow s) v) : UniformZ (freqLow s) h₁ := by
  rw [r.eq]
  exact Clip.uniform (r.thinner pad).2 (by xpay s.weight_pos [])

theorem jacobi (X) (hx : X ∈ core s) : (pen s G).L h₁ X = 0 :=
  (L_congr _ ((eventually_high (narrow_core hx)).mono fun _ hy => r.plateau hy)).trans
    (r.broad.eqn X (narrow_core hx).price)

theorem profile : Profile (lab s i) h₁ := by
  rw [r.eq]; exact Clip.profile r.broad.profile

theorem trace : visible s G i h₁ = v := by
  have e : mid s G i h₁ = mid s G i h₀ :=
    (track_pilot r.calm).local_eq (p := -collar s) _ r.profile.reg r.broad.profile.reg
      (fun _ hx => r.plateau (by rwa [sub_zero] at hx))
  rw [visible,e,r.broad.trace]

theorem normal : NormalF h₁ := by
  rw [r.eq]; exact r.broad.normal.smul _

theorem pins : pins s i (mid s G i h₁) = 0 := by
  rw [← pins_sight, ← visible, r.trace]
  exact (congrArg (Soft.pins s i) r.free.symm).trans (pins_keep ..)

theorem fine [PlaneTheory] (t) : Fine s h₁ t (-collar s) := by
  rw [r.eq]
  exact Clip.fine r.stage (r.broad.shell.mono le_rfl (by xpay s.weight_pos [])) _

theorem band [PlaneTheory] : Band s i h₁ := ⟨r.profile, fun t => (r.fine t).mono Clip.radial⟩

theorem lip {H δ} (gh : Calm s H) (c : ClosePilot G H δ) (pv : Price p v) :
    Price (p+δ-localToll s) (h₁ - test s H i v) := by
  have r' : Listener s H i v := ⟨r.toTestIn,r.stage,gh⟩
  rw [r.eq,r'.eq,← map_sub]
  exact Clip.price (r.broad.lip r'.broad c pv)

theorem add {v'} (r' : Listener s G i v') : test s G i (v+v') = h₁ + test s G i v' := by
  rw [(Listener.mk (r.toTestIn.add r'.toTestIn) r.stage r.calm).eq,r.eq,r'.eq,← map_add]
  exact congrArg (clip s) (by simpa only [add_zero] using r.ticket.add r'.ticket)

theorem smul (c : KC) : test s G i (c • v) = c • h₁ := by
  rw [(Listener.mk (r.toTestIn.smul c) r.stage r.calm).eq,r.eq,← map_smul]
  exact congrArg (clip s) (by simpa only [smul_zero] using r.ticket.smul c)

theorem rev : test s G (-i) (revR v) = revF h₁ := by
  rw [(Listener.mk r.toTestIn.revR r.stage r.calm).eq,r.eq,← Clip.rev_eq]
  exact congrArg (clip s) (by simpa only [revF_zero] using r.ticket.rev)

theorem conjugate : test s G (-i) (conjR v) = bar h₁ := by
  rw [(Listener.mk r.toTestIn.conjR r.stage r.calm).eq,r.eq,← Clip.bar_eq]
  exact congrArg (clip s) (by simpa only [bar_zero] using r.ticket.conjugate)

end Listener

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]
variable [Kick] [ProfileTheory] [Edge]

theorem test_tools [ReedRows] (hs : s.Valid) :
    Tools s (test s) (TestIn s) conjR revR (fee s) where
  lip g h hv c pv :=
    ((Listener.mk hv hs g).lip h c pv).mono (sub_le_sub_left (by xpay s.weight_pos []) _)
  linear {G} g := by
    have r {i v} (hv : TestIn s i v) : Listener s G i v := ⟨hv,hs,g⟩
    refine ⟨test_zero s G,fun h k => (r h).add (r k),fun c h => (r h).smul c,
      fun h => (r h).conjugate,fun h => (r h).rev,
      fun h p => ((r h).price p).mono (by linarith only [fee_pos s]), ?_⟩
    intro D R _ U i v ri rv h
    apply ReedRows.ribbon s.bandN (TestIn s) (fun _ _ h => h.pad)
      _ (test_zero s G) (fun _ _ _ h => (r h).price) ri rv h
    intro V sub hv p pv
    have rp := rows_seat (ri.mono sub) .rzero (rv.rmono sub)
      (fun _ hx => (r (hv _ hx)).ticket) (fun _ _ => .zero) pv
    exact (Clip.rows (s := s) rp).rcongr (fun _ hx => (r (hv _ hx)).eq.symm)

end

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {i : Beat} {w d p : ℝ}
variable {f h : MF} {a : Song} {v : Ribbon}

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]
variable [PlaneTheory] [ProfileTheory] [Kick] [Edge]

/-- Compare to the plane Jacobi field. The label change is a pure phase,
fixing both the displayed slice and (by Gaussian pinning of the field) the
track. Its commutator is small on the slightly wider slab. -/
theorem Listener.compare (r : Listener s G i v) (pad : Pad (freqLow s) v)
    (pv : Price p v) (x u : K) (hx : Price (-s.bandR) x) :
    Price (p + s.fy 0.4)
      (onSlice (test s G i v) (x,u) - onSlice (shade s i v) (x,u)) := by
  let b := (lab s i).b
  let m : K4 → KC := fun X => KC.phase (b * X 0)
  let h := shade s i v
  let f : MF := fun X => m X • h X
  let δ := s.fy 0.48
  let q := p - crumb s / 2 - 6*mild s
  have wm : s.bandN ≤ mild s := by xpay s.weight_pos []
  have mn := (mild_pos s).le
  have g := PlaneProbe.good r.stage
  have kp := Kick.plane r.stage r.tick r.static
  have a : ShadeSpec s i v h := PlaneProbe.spec r.stage kp pad r.free
  have uh := a.uniform.mono' (show freqLow s ≤ s.bandN by xpay s.weight_pos [])
  have ph (X) (hx : X ∈ apron s) : Price q (h X) :=
    PlaneProbe.estimate r.stage kp mn (PlaneProbe.of_spec a _) pv X
      ((show Price (-collar s) (X 2) from hx).high (by xpay s.weight_pos []))
  have pb : Price δ b := (lab_price r.stage r.tick).2.mono
    (by unfold δ; xpay s.weight_pos [])
  have uf : UniformZ s.bandN f :=
    let ub := uniform_phase (pb.mono (show -s.bandN ≤ δ by unfold δ; xpay s.weight_pos []))
    let um : UniformZ s.bandN m :=
      ⟨((LiftsOn.const b).mul (LiftsOn.id.apply (0 : Fin 4))).phase, fun X =>
        (ub.hol (X 0)).comp (Hol.id.apply 0) (fun _ hy => (show High _ _ from hy).apply 0)⟩
    um.smul uh
  have ff : Flo (lab s i) f := by
    let l : Label := ((b,0),0)
    have e : l + tint s i = lab s i :=
      Prod.ext (Prod.ext (add_zero _) ((add_zero _).trans (lab_q s i).symm)) (zero_add _)
    have fm : Flo l m := by
      intro X y z k _
      change KC.phase (b*(X 0 + y)) =
        KC.phase (b*y + 0*z + 2*K.pi*(0*k)) * KC.phase (b*X 0)
      rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero, add_comm, mul_add, KC.phase_add]
    rw [← e]
    exact fm.smul a.flo
  have tr : sight s i (track (lab s i) s.rest 0 f) = v := by
    have e := (PlaneProbe.tracks r.stage).retime (x := (0:K)) (tint s i) (lab s i) b 0
      (Reg.of_uniform uh) a.normal.sym (fun X _ => a.normal.row X)
    have z : (lab s i).ell - (tint s i).ell = 0 := sub_self _
    simp only [z,zero_mul,add_zero] at e
    exact (congrArg (sight s i) e).trans a.trace
  have pf (X) (hx : X ∈ apron s) : Price q (f X) :=
    ((Price.phase _).smul (ph X hx)).mono (zero_add _).ge
  have near (X) (hx : X ∈ apron s) := near_plane r.stage r.calm (X := X) hx
  have defect (X) (hx : X ∈ apron s) : Price (q+δ-110*mild s) (s.rest.L f X) := by
    have rh := Reg.of_uniform uh
    have e : s.rest.L (f-m X • h) = s.rest.L f := by
      rw [g.valid.field.L_sub (.of_uniform uf) (rh.const_smul _),
        g.valid.field.L_smul rh,a.jacobi,smul_zero,sub_zero]
    rw [← e]
    apply price_L (h := f-m X • h) g.valid.live mn (near X hx).right
      (((uf.mono' wm).hol X).sub (((UniformZ.const (m X)).smul (uh.mono' wm)).hol X))
    intro Y hy
    have md : Price δ (m Y - m X) := by
      apply Price.phase_sub
      rw [← mul_sub]
      exact (pb.mul ((show High _ _ from hy).apply 0).price).mono (le_add_of_nonneg_right mn)
    change Price _ (m Y • h Y - m X • h Y)
    rw [← sub_smul]
    exact (md.smul (ph Y (disc_apron hx mn hy))).mono (add_comm _ _).le
  have m1 : m (section4 x u) = 1 :=
    show KC.phase (b*0) = _ by rw [mul_zero,KC.phase_zero]
  have core : section4 x u ∈ Soft.core s := hx
  have ef : f (section4 x u) = h (section4 x u) := by unfold f; rw [m1,one_smul]
  change Price _ (test _ _ _ _ (section4 x u) - h (section4 x u))
  rw [r.core_eq core, ← ef]
  have ans := r.broad.stability g wm near uf ff (a.normal.smul _) tr pf defect
    (section4 x u) (narrow_core core).price
  have bound : s.fy 0.4 ≤
      -(crumb s / 2) - 6*mild s + s.fy 0.48 - 110*mild s - fee s/4 := by xpay s.weight_pos []
  exact ans.mono (by unfold q; linarith only [bound])

end

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

/-! ### Preservation of high data -/

variable [Zoom] {l : Label} {w : ℝ}

structure Height (l : Label) (w : ℝ) (f : K4 → KC) : Prop where
  reg : Reg f
  flo : Flo l f
  slice (x) : Tall l.ell w (fun u => f (section4 x u))

namespace Height

variable {f g : K4 → KC}

theorem zero : Height l w 0 := ⟨.zero,.zero,fun _ => Tall.zero⟩

theorem add (hf : Height l w f) (hg : Height l w g) : Height l w (f+g) :=
  ⟨hf.reg.add hg.reg,hf.flo.add hg.flo, fun x => (hf.slice x).add (hg.slice x)⟩

theorem smul (hf : Height l w f) (c : KC) : Height l w (c • f) :=
  ⟨hf.reg.const_smul _,hf.flo.const_smul _,fun x => (hf.slice x).smul _⟩

theorem mul (hf : Height l w f) {r} (hg : J.Sleeve r w g) :
    Height l w (g*f) :=
  ⟨hg.reg.mul hf.reg,(zero_add l) ▸ hg.still.flo.mul hf.flo,
    fun x => (hf.slice x).mul (periodic_slice hg.still x) (uniform_slice hg.lifts hg.hol x)⟩

theorem round (hf : Height l w f) (x) : Round l.ell (fun u => f (section4 x u)) where
  reg :=
    let ⟨r,u⟩ := hf.reg
    .of_uniform (uniform_slice u.lifts
      (shell_uniform (le_max_left 0 r) (u.mono' (le_max_right _ _))) _)
  twist u m hm := by
    rw [section_shift_angle,hf.flo _ _ _ _ hm,ph,mul_zero,mul_zero,add_zero,zero_add]; rfl

variable [IntegrationTheory]

theorem slice_add (hf : Height l w f) (x) (Y : K4) :
    Tall l.ell w (fun u => f (section4 x u + Y)) := by
  have e (u) : f (section4 x u + Y) =
      ph l (Y 0) (Y 1) 0 • f (section4 (x + Y 2) (u + Y 3)) := by
    simpa [section4] using hf.flo.from_section (section4 x u + Y)
  rw [funext e]
  exact ((hf.slice _).translate (hf.round _) _).smul (ph l _ _ _)

theorem D [ArcTheory] [TransferTheory] [FilterTheory] (hf : Height l w f) (i) :
    Height l w (Cal.D i f) where
  reg := hf.reg.D i
  flo := hf.flo.D hf.reg.holAt i
  slice x := by
    obtain ⟨r,h⟩ := hf.reg
    let v (Y : K4) (u) := f (section4 x u + Y)
    have e (u) : Cal.D i f (section4 x u) =
        difZ (fun Y => v Y u) 0 (Pi.single i 1) := by
      rw [Cal.D_zoom]
      exact difZ_congr_line (.of_forall fun _ => by rw [zero_add])
    rw [funext e]
    refine Tall.dif_family (v := v) (r := r)
      (fun _ _ => ((liftsOn_section (.const _) .id).add (.const _)).post h.lifts)
      (fun u => (h.hol (section4 x u)).comp ((Hol.const _).add .id) ?_)
      (fun Y _ => hf.slice_add x Y) _
    intro Y hy
    simpa only [mem_disc,add_sub_cancel_left,sub_zero] using hy

variable [GenericTheory]

omit [GenericTheory] [IntegrationTheory] in
theorem update_section (x u y) : Function.update (section4 x u) 2 y = section4 y u := by
  funext j
  fin_cases j <;> rfl

theorem stitch0 (hf : Height l w f) : Height l w (stitch 1 0 f) where
  reg := reg_stitch hf.reg (.one (le_refl 0)) _
  flo := stitch_flo (.one (le_refl 0)) _ hf.flo
  slice x := by
    simp only [stitch,update_section,zero_mul,
      show ∀ u, section4 x u 2 = x from fun _ => rfl]
    apply Tall.integral (boxZ 0 x) (a := fun y u => f (section4 y u))
    · exact (liftsOn_section (.fst .id) (.snd .id)).post hf.reg.lifts
    · exact fun _ _ => hf.slice _

omit [GenericTheory] [IntegrationTheory] in
theorem tall_scalarK {u : K → KC} {m} (hu : Tall m w u) (c : K) :
    Tall m w (c • u) := by
  convert hu.smul (algebraMap K KC c) using 1
  funext x
  exact Algebra.smul_def ..

omit [GenericTheory] [IntegrationTheory] in
theorem tall_mulK {u : K → KC} {m} (hu : Tall m w u)
    {x : K → K} (ux : UniformZ w x) (px : Periodic x) :
    Tall m w (fun v => x v • u v) := by
  convert hu.mul (g := fun v => (x v : KC))
    (fun v _ hk => congrArg (algebraMap K KC) (px v _ hk)) ux.ofK using 1
  funext v
  exact Algebra.smul_def ..

variable [ArcTheory] [TransferTheory] [FilterTheory]

omit [GenericTheory] in
theorem radial (hf : Height l w f) (n) : Height l w (radialD n f) := by
  induction n with
  | zero => rwa [radialD_zero]
  | succ n ih => rw [radialD_succ]; exact ih.D _

variable {x : K → K}

omit [GenericTheory] in
theorem tall_taylor (hf : Height l w f) (ux : UniformZ w x) (px : Periodic x) (n) :
    let g u := radialTaylor n f (section4 (x u) u)
    Lifts g ∧ Tall l.ell w g := by
  simp only [radialTaylor,update_section,
    show ∀ u, section4 (x u) u 2 = x u from fun _ => rfl]
  constructor
  · exact LiftsOn.sum fun j _ => (ux.lifts.pow j).smul
      ((LiftsOn.const _).smul ((liftsOn_section (.const _) .id).post (hf.radial j).reg.lifts))
  · induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]; exact Tall.zero
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (tall_mulK (tall_scalarK ((hf.radial n).slice 0) _)
        (ux.pow n) (fun _ _ hk => congrArg (· ^ n) (px _ _ hk)))

variable [ElemTheory] [FourierTheory]

theorem graph (hf : Height l w f) {z b m a} (ha : 0 ≤ a) (tube : Tube 1 m a 0 z f)
    (ux : UniformZ w x) (px : Periodic x) (lt : z < b) (hx : Price b x) :
    Tall l.ell w (fun u => f (section4 (x u) u)) := by
  apply Tall.limit ((liftsOn_section ux.lifts .id).post hf.reg.lifts)
  intro p
  obtain ⟨n,hn⟩ := approx_radialTaylor ha tube hf.reg.lifts hf.flo lt p
  obtain ⟨a,b'⟩ := hf.tall_taylor ux px n
  refine ⟨_,a,b', fun u => ?_⟩
  rw [Pi.sub_apply,← neg_sub]
  exact (hn _ (hx.apply u)).neg

end Height

abbrev HighField (l : Label) (w : ℝ) := Entrywise (Height l w)

theorem ffixed [GenericTheory] [IntegrationTheory] [ElemTheory] [FourierTheory]
    {q : ℕ → MF} {f} (hq : ∀ n, HighField l w (q n))
    (rf : Reg f) (ff : Flo l f) (e : Convs q f) :
    HighField l w f := by
  intro i j
  refine ⟨rf.entry i j, ff.entry i j, fun x => Tall.limit
    ((liftsOn_section (.const _) .id).post (rf.entry i j).lifts) ?_⟩
  intro p
  obtain ⟨n,hn⟩ := (e p).exists
  exact ⟨_,(liftsOn_section (.const x) .id).post (hq n i j).reg.lifts,
    (hq n i j).slice x,fun _ => (hn _).entry i j⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]
variable [ProfileTheory] [FourierTheory]

theorem Casing.high {G : Rest} {k a d} {g : MF}
    (c : Casing G l k a d 0 g) (m : Ride G (Height l w))
    (hg : HighField l w g) :
    HighField l w (through k a d G 0 g) := by
  unfold through
  simp only [map_zero]
  refine c.launch.transfer .zero c.seed _ (fun _ _ => Height.zero)
    (fun _ _ hq _ hf => ffixed hq hf.reg hf.flo)
    (fun _ hf h => m.accelerate c.air.good.valid (fun _ _ => Height.zero) h hf.reg) ?_
  intro q hq h i j
  have o := c.launch.response_load c.seed hq
  refine ⟨o.reg.entry i j, o.flo.entry i j,fun x => ?_⟩
  have u := (hg i j).add (h i j).stitch0.stitch0
  convert Height.tall_scalarK (u.slice x) (bow (d-k) x) using 1
  funext t
  rw [Dial.response, Dial.crop_apply, Dial.double_eq, Matrix.smul_apply,
    Pi.add_apply, Matrix.add_apply]
  simp_rw [stitch_entry]
  rw [Dial.χ,Dial.pitch]
  change bow _ (slope 1 _) • _ = _
  rw [slope_one]
  rfl

end

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {i : Beat} {w d p : ℝ}
variable {f h : MF} {a : Song} {v : Ribbon}

theorem ride_height [ProfileTheory] [IntegrationTheory] [ArcTheory]
    [TransferTheory] [FilterTheory]
    {l} (g : Calm s G) (t : Thin s G w) :
    Ride (pen s G) (Height l w) where
  zero := .zero
  add := Height.add
  scalar c _ hf := hf.smul c
  base j _ hf := hf.mul ((coat_pen g t).field.base.apply j)
  mu_inv hf := hf.mul (coat_pen g t).field.mu_inv
  D j _ hf := hf.D j

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [Surface] [ElemTheory]
variable [ProfileTheory] [FourierTheory] [Kick]

theorem Listener.high (r : Listener s G i v) (wn : w ≤ s.bandN)
    (t : Thin s G w) (pl : Price (-w) (lab s i)) (av : Above w v) :
    HighField (lab s i) w (probe s G i v) := by
  have z := r.ticket.roundIn
  rw [call_zero] at z
  rw [probe,seat,call_zero]
  apply z.caseThrough.high (ride_height r.calm t)
  intro j k
  exact ⟨z.caseThrough.seed.reg.entry j k,z.caseThrough.flo.entry j k,
    fun x => z.spec.tall z.kick r.static wn t pl av x j k⟩

variable [Edge]

theorem tall_test (r : Listener s G i v) (wn : w ≤ s.bandN)
    (t : Thin s G w) (pl : Price (-w) (lab s i)) (av : Above w v)
    {x : K → K} (ux : UniformZ w x) (px : Periodic x) (hx : Price (-s.bandR) x)
    (j k) :
    Tall (lab s i).ell w (fun u => test s G i v (section4 (x u) u) j k) := by
  convert (r.high wn t pl av j k).graph (bandN_pos s).le
    ((r.ticket.roundIn.caseThrough.tube 0).entry j k) ux px (b := -s.bandR)
    (by xpay s.weight_pos []) hx using 1
  funext u
  rw [r.core_eq (show section4 (x u) u ∈ core s from hx.apply u)]

/-! ### Contracts -/

variable [PlaneTheory]

theorem test_rules (hs : s.Valid) (g : Calm s G) : TestRules s G := by
  have r {i v} (hv : TestIn s i v) : Listener s G i v := ⟨hv,hs,g⟩
  exact {
    band := fun hv => (r hv).band
    normal := fun hv => (r hv).normal
    jacobi := fun hv => (r hv).jacobi
    trace := fun hv => (r hv).trace
    uniform := fun hv => (r hv).uniform
    broad := fun hv pad => ⟨_,(r hv).broad.toBroad, ((r hv).thinner pad).1,
      fun _ pv => ((r hv).ticket.price Price.zero pv).mono
        (sub_le_sub_left (by xpay s.weight_pos []) _),
      (r hv).core_eq⟩
    compare := fun hv pad _ => (r hv).compare pad
    upper {w v} t wn hv av {x a} ux px hx ua pa j k :=
      tall_test (r hv) wn t (by rw [lab_zero]; exact .zero) av ux px hx j k a
        ⟨.of_uniform ua, fun u m hm => by
          rw [pa u m hm,lab_zero]
          rw [show Label.ell 0 = 0 from rfl,neg_zero,zero_mul,KC.wave_zero,one_mul]⟩ ua
    green hv pv belt sym pin sign reg flo side pos := by
      have e := (Surface.half hs g).green hv.tick (r hv).band (r hv).normal ((r hv).price pv)
        (fun _ hx => (r hv).support hx) (r hv).pins (r hv).jacobi
        belt sym pin sign reg flo side pos
      rw [← visible, (r hv).trace] at e
      exact e.mono (by linarith only [fee_pos s]) }

theorem seed_rules (hs : s.Valid) (g : Calm s G) : SeedRules s G := by
  have r {i v} (hv : NeedleIn s i v) : Listener s G i v :=
    ⟨⟨hv.pad,hv.free,hv.tick,hv.static⟩,hs,g⟩
  refine ⟨?_,fun hv t _ => ((r hv).fine t).mono (neg_nonpos.mpr (collar_pos s).le),
    fun gh c hv => (r hv).lip gh c⟩
  intro i v hv t ht
  let w := s.fy (9*s.w)
  have av : Above w v := by
    intro a pa
    apply hv.high a
    apply Zed.mem_set.mpr
    obtain ⟨pos,ex⟩ := spool_canonical s
    have e : High (-freqLow s) a.key.val :=
      pa.high (by unfold w; xpay s.weight_pos [])
    have b := (e.abs_lt ex.low).le
    apply Zed.val_le.mp
    rw [Zed.val_abs]
    rwa [abs_of_pos pos] at b
  have thin : Thin s G w :=
    (g.thin_min hs).mono (by unfold w; xpay s.weight_pos [])
  have pl : Price (-w) (lab s i) :=
    (lab_price hs hv.tick).1.mono (by unfold w; xpay s.weight_pos [])
  have gr := Grid.ξ thin.2
  exact tall_test (r hv) (x := fun u => t * s.ξ u)
    (by unfold w; xpay s.weight_pos []) thin pl av
    ((UniformZ.const t).smul gr.uniform) (fun _ _ hm => by dsimp; rw [gr.periodic _ _ hm])
    (fun u => (ht.mul (gr.price u)).mono (by linarith only [bandR_pos s]))

omit [Zoom] [Request] [Design] [Forecast]

theorem test_law [ReedRows] : Test where
  rules := test_rules
  tools := test_tools
  shade := fun hs => PlaneProbe.rules hs
  badge := Reset.badge_rules
  reset := Reset.reset
  recover := recover

theorem jaw : Jaw where
  rapid := rapid
  seed := seed_rules
  low := gap_true

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.Cauchy.test_law
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.Cauchy.jaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy
