module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.PhaseGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Wave interactions

At fixed time and position we give tests on the three Taylor coefficient
blocks of the system in addition to the slot symbols. Compute the
frozen vertex on real wave inputs.

* Match opposite gravity waves and take polarization trace.
* For the outgoing wave mode of a sum, project with the left reading.
  The result vanishes to angular order two. Here the two ingredients are
  CEFE kinetic angular cancellation and the response mixed angular law.
* Extend to complex waves and to the modal symbol.

This section does not use any subprincipal information.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open CEFE.Wave Filter
local notation "ii" => Complex.I

structure Test (r : Reply) (c : Canvas) (s : Sys I layout) (t : ℝ) (x : V 3) : Prop where
  regular : (c.slice t x).Regular
  cd {ξ} : ξ ≠ 0 → ContDiffAt ℝ 1 (fun η => c.pixel t (x,η)) ξ
  L (ξ) : s.L.top t (x,ξ) = (c.pixel t (x,ξ)).L
  U₀ (ξ) : s.U₀.top t (x,ξ) = ι₂ * (c.pixel t (x,ξ)).M
  U₁ (ξ) : s.U₁.top t (x,ξ) = ι₂ * (c.pixel t (x,ξ)).N
  V₀ (ξ) : s.V₀.top t (x,ξ) = (c.pixel t (x,ξ)).V₀
  V₁ (ξ) : s.V₁.top t (x,ξ) = (c.pixel t (x,ξ)).V₁
  wave (ξ) (ne : ξ ≠ 0) (σ) : s.wave σ t 0 (x,ξ) = (c.pixel t (x,ξ)).wave r σ
  q₀ (l m) : s.q₀ t x *ᵥ outer (enc l) (enc ((0,m) : In₀)) =
    enc ((c.slice t x).dPM r l m)
  q₁ (l k) : s.q₁ t x *ᵥ outer (enc l) (enc ((0,k) : In₁)) =
    enc ((c.slice t x).dRT l k)
  q₂ (m n) : s.q₂ t x *ᵥ outer (enc ((0,m) : In₀)) (enc ((0,n) : In₀)) =
    enc ((c.slice t x).RB r m n)

namespace Pixel

def clash₁ (p q : Pixel) (r : Reply) (σ τ) (u v) :=
  p.b.dPM r (p.waveLow σ u) (q.mid r τ v)

def clash₀ (p q : Pixel) (r : Reply) (σ τ) (u v) :=
  q.b.dRT (p.waveLow σ u) (q.top r τ v) + p.b.RB r (p.mid r σ u) (q.mid r τ v)

def hit (p : Pixel) (r : Reply) (σ) (u : Voice) := p.play r σ *ᵥ enc u
end Pixel

namespace Test

variable {r : Reply} {c : Canvas} {s : Sys I layout} {t : ℝ} {x : V 3}
  (T : Test r c s t x)
include T
local notation:max "pix " a:arg => Canvas.pixel c t (x,a)

lemma valid {ξ} (h : ξ ≠ 0) : (pix ξ).Valid := ⟨T.regular,h⟩

variable [FeedbackAPI] [LiftAPI]

section
variable {ξ η : V 3} (hx : ξ ≠ 0) (hy : η ≠ 0) (σ τ : Bool) (u v : Voice)
include hx hy

lemma frozen₁ :
    s.frozen₁ t x ξ η ((pix ξ).hit r σ u) ((pix η).hit r τ v) =
    ii • enc ((pix ξ).clash₁ (pix η) r σ τ u v) := by
  rw [Sys.frozen₁, T.L,T.U₀, Pixel.hit, Pixel.hit, (T.valid hx).L_play,
    ← Matrix.mulVec_mulVec, (T.valid hy).M_play, Matrix.mulVec_smul, ι₂_enc,
    map_smul, Matrix.mulVec_smul, T.q₀]
  rfl

lemma frozen₀ :
    s.frozen₀ t x ξ η ((pix ξ).hit r σ u) ((pix η).hit r τ v) =
    -enc ((pix ξ).clash₀ (pix η) r σ τ u v) := by
  rw [Sys.frozen₀, T.L,T.U₁,T.U₀,T.U₀, Pixel.hit,Pixel.hit, (T.valid hx).L_play]
  simp only [← Matrix.mulVec_mulVec, (T.valid hy).N_play, (T.valid hy).M_play,
    (T.valid hx).M_play,Matrix.mulVec_neg,Matrix.mulVec_smul,ι₂_enc,map_neg,map_smul,
    LinearMap.smul_apply, T.q₁,T.q₂]
  have hb z : (pix z).b = c.slice t x := rfl
  rw [← mul_smul,Complex.I_mul_I,neg_one_smul,← neg_add,← enc_add,Pixel.clash₀,hb,hb]

end
end Test

/-! ## Gravity trace -/

lemma Canvas.rev_pixel (c : Canvas) (t : ℝ) (x ξ : V 3) :
    c.pixel t (x,-ξ) = (c.pixel t (x,ξ)).rev := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun σ => ?_))
  cases σ
  · exact signedLong_reverse (σ := true) _ _ _
  · exact signedLong_reverse (σ := false) _ _ _

lemma Canvas.lift_col [LiftAPI] (c : Canvas) (r : Reply) (t : ℝ) (z) (σ j) :
    (c.lift σ t z).col j = (c.pixel t z).hit r σ (polUnit j,0) := by
  rw [Canvas.lift,Lift_col, Pixel.hit, Pixel.play_grav]
  rfl

namespace Pixel
variable (p : Pixel) (r : Reply) (σ : Bool)

lemma rev_waveLow (v) : p.rev.waveLow (!σ) v = p.waveLow σ v := by
  rw [waveLow,rev_u]; rfl

lemma rev_waveHigh (v) : p.rev.waveHigh r (!σ) v = -p.waveHigh r σ v := by
  rw [waveHigh,rev_a,mo,rev_k,((r.bi_mo _).left _).map_neg]
  exact Prod.ext neg_zero.symm rfl

lemma rev_mid (v) : p.rev.mid r (!σ) v = -p.mid r σ v := by
  rw [mid,rev_waveLow,rev_waveHigh, show p.rev.ξ = -p.ξ from rfl, (bi_long₃.left _).map_neg]
  rfl

lemma rev_top (v) : p.rev.top r (!σ) v = p.top r σ v := by
  rw [top,rev_waveHigh, show p.rev.ξ = -p.ξ from rfl, (bi_long₃.left _).map_neg,
    (bi_long₃.right _).map_neg, neg_neg]
  rfl

lemma Ok.matched_clash [LiftAPI] [MaxwellAPI] {p r}
    (h : Ok p) (hr : Reply.Law r) (w) :
    -p.clash₀ p.rev r σ (!σ) (w,0) (w,0) =
      (dotPol (p.pol σ w) (p.pol σ w) / 4) • emit p.b (plane p.m σ p.ξ) := by
  rw [clash₀, rev_top, rev_mid, ((p.b.bi_RB hr).right _).map_neg, neg_add, neg_neg]
  exact h.matched hr σ w

lemma Ok.sum_clash [LiftAPI] [MaxwellAPI] {p r}
    (h : Ok p) (hr : Reply.Law r) :
    (∑ j, -enc (p.clash₀ p.rev r σ (!σ) (polUnit j,0) (polUnit j,0))) =
      (2:ℝ)⁻¹ • enc (emit p.b (plane p.m σ p.ξ)) := by
  have e : ∑ j, dotPol (p.pol σ (polUnit j)) (p.pol σ (polUnit j)) = 2 :=
    LiftAPI.trace_tt (h.normal σ)
  simp only [← enc_neg,h.matched_clash σ hr,enc_smul,← Finset.sum_smul,← Finset.sum_div,e]
  norm_num

end Pixel

namespace Test
variable {r : Reply} {c : Canvas} {s : Sys I layout} {t : ℝ} {x : V 3}
  (T : Test r c s t x)
  [LiftAPI] [FeedbackAPI] (hr : r.Law) (σ : Bool) {ξ : V 3} (hx : ξ ≠ 0)
include T hr hx

lemma mean [MaxwellAPI] :
    let b := c.slice t x
    (∑ j, let v := (c.lift σ t (x,ξ)).col j
          s.frozen₀ t x ξ (-ξ) v (star v)) =
      (2:ℝ)⁻¹ • enc (emit b (plane b.cof σ ξ)) := by
  have he (j) : star ((c.lift σ t (x,ξ)).col j) = (c.lift (!σ) t (x,-ξ)).col j := by
    rw [Canvas.lift_reverse]; rfl
  simp only [he]
  simp only [c.lift_col r, T.frozen₀ hx (neg_ne_zero.mpr hx)]
  rw [Canvas.rev_pixel]
  exact (T.valid hx).ok.sum_clash σ hr

lemma lift : s.wave σ t 0 (x,ξ) * c.lift σ t (x,ξ) = c.lift σ t (x,ξ) := by
  rw [T.wave ξ hx]
  ext i j
  suffices (c.pixel t (x,ξ)).wave r σ *ᵥ (c.lift σ t (x,ξ)).col j =
      (c.lift σ t (x,ξ)).col j by exact congrFun this i
  rw [c.lift_col r, Pixel.hit, Matrix.mulVec_mulVec, (T.valid hx).wave_play hr]

end Test

/-! ## Outgoing test -/

namespace Pixel
open scoped PolyFamily
variable (p : Pixel) (r : Reply) (σ : Bool)

def echo (x : Out₁) (y : Out₀) : Voice :=
  (-p.left σ y.ea, p.listenAux r σ x.potential (-y.force - contract3 p.ξ (tail x.flux)))

variable {p r} [FeedbackAPI]

lemma echo_smul (hr : r.Law) (x y) (s : ℝ) :
    p.echo r σ (s • x) (s • y) = s • p.echo r σ x y := by
  have h : Lin (fun z : Out₁ × Out₀ => p.echo r σ z.1 z.2) := by
    have h₁ : Lin (fun z : Out₁ × Out₀ => z.2.ea) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have h₂ : Lin (fun z : Out₁ × Out₀ =>
        (z.1.potential,-z.2.force - contract3 p.ξ (tail z.1.flux))) := (plin% _)
    exact ((p.lin_left σ).comp h₁).neg.pair ((p.lin_listenAux σ hr).comp h₂)
  exact h.map_smul s (x,y)

lemma Valid.echo (h : p.Valid) (hr : r.Law) (x y) :
    p.listen r σ *ᵥ (p.V₁ *ᵥ (ii • enc x) + p.V₀ *ᵥ (-enc y)) =
      ii • enc (p.echo r σ x y) := by
  apply smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)
  dsimp only
  rw [← Matrix.mulVec_smul, ← mul_smul,neg_mul, Complex.I_mul_I,neg_neg, one_smul]
  refine probe_ext fun c => ?_
  rw [p.probe_listen _ hr,h.ok.shade_solve,h.listen_solve, probe_csmul,
    mul_assoc,Complex.I_mul_I,mul_neg_one,neg_neg,probe_minus,probe_neg,neg_neg,
    probe_enc,probe_enc,probe_enc]
  exact echo_smul σ hr x y c.re

end Pixel

namespace Pixel
variable (o p q : Pixel) (r : Reply) (σ τ υ : Bool)

/-- Aux outgoing response generated by a variation on wave p,
with request `w` fixed, listened to at o. -/
def crossListen (u : Voice) (w : Request) :=
  let d := p.b.reflect r (p.waveLow σ u) w
  o.listenAux r υ d.1 (-p.b.conn (p.a σ u.1) (r.resp p.m w).2 -
    contract3 o.ξ (tail d.2))

def mixed (u : Voice) (w : Request) :=
  r.mixedTest p.m p.b.Ω σ p.ξ u.1 (p.lng σ u) w υ o.ξ

lemma cross_eq (he : o.m = p.m) (u w) :
    o.crossListen p r σ υ u w =
      (o.φ υ - o.φ (!υ))⁻¹ • r.unbase p.m (-o.mixed p r σ υ u w) := by
  have e := p.low_cof σ u
  rw [leg_eq] at e
  simp only [crossListen,Backdrop.reflect,listenAux,mo,k,he,mixed,Reply.mixedTest,e]
  rw [show p.b.cof = p.m from rfl]
  have h (x y z : V 4) : -x-y-z = -(y+x+z) := by abel
  simp only [Backdrop.conn,a,t,n,h]

lemma Valid.cross_self {p r} (hp : Valid p) (hr : Reply.Law r) (u) {w : Request}
    (hw : w.1.IsSymm) : p.crossListen p r σ σ u w = 0 := by
  rw [cross_eq _ _ _ _ _ rfl,mixed,hr.mixed hp.adapt _ _ hp.ne _ _ hw,neg_zero,
    (hr.lin_unbase _).zero,smul_zero]

def angle (u : Voice) : Angle := (p.t σ,p.n σ,u.1,p.lng σ u)

def ringOut (u v : Voice) : Voice :=
  o.echo r υ (p.clash₁ q r σ τ u v) (p.clash₀ q r σ τ u v)

variable [MaxwellAPI] [LiftAPI]

omit [MaxwellAPI] [LiftAPI] in
lemma force_add (x y : Out₀) : (x+y).force = x.force+y.force := rfl
omit [MaxwellAPI] [LiftAPI] in
lemma ea_add (x y : Out₀) : (x+y).ea = x.ea+y.ea := rfl

omit [MaxwellAPI] [LiftAPI] in
lemma ea_proj (b : Backdrop) (g h w) :
    Out₀.ea (g,b.ex h,w) = EA b.cof h := rfl

omit [MaxwellAPI] [LiftAPI] in
lemma force_proj (g h w) : Out₀.force (g,h,w) = w := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma ring_aux {p q r} (hp : Ok p) (hq : Ok q) (hr : Reply.Law r) (u v) :
    (o.ringOut p q r σ τ υ u v).2 =
      o.crossListen p r σ υ u (r.planeAsk q.m τ q.ξ v.2) := by
  simp only [ringOut,echo,clash₁,clash₀,hq.dRT_top,force_add,force_proj,zero_add,Out₁.potential,Out₁.flux,
    Backdrop.dPM_end hr hp.frame]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma ring_grav [FeedbackAPI] {q} (hq : Ok q)
    (eo : o.m = p.m) (eq : q.m = p.m) (u v) :
    (o.ringOut p q r σ τ υ u v).1 =
      -(coframeTerm p.m p.b.Ω (o.t υ) (o.n υ) (p.angle σ u) (q.angle τ v) +
        p.b.Ω • (2 : ℝ)⁻¹ • bracketTerm p.m (o.t υ) (o.n υ) (p.angle σ u) (q.angle τ v)) := by
  simp only [ringOut,echo,clash₀,hq.dRT_top,Backdrop.RB,ea_add,ea_proj,Backdrop.sqBB]
  rw [(o.lin_left _).map_add]
  simp only [(bi_hWedge.right _).map_smul, (FeedbackAPI.linear_EA _).map_smul,
    (o.lin_left _).map_smul]
  rewrite [show legs (p.waveLow σ u).U = p.leg σ u from rfl, leg_eq, ← hq.freq,
    show (p.mid r σ u).h.a = p.a σ u.1 from rfl,
    show (q.mid r τ v).h.a = q.a τ v.1 from rfl,
    show p.a σ = waveA p.m (p.t σ) (p.n σ) from rfl,
    show q.a τ = waveA q.m (q.t τ) (q.n τ) from rfl,
    show p.b.cof = p.m from rfl, show q.b.cof = q.m from rfl, eq,
    show p.b.e = colegs p.m from rfl]
  simp only [left,eo,coframeTerm,bracketTerm,angle]

end Pixel

/-! ## Vanishing to second order -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Rest (x : ℝ → X) : Prop := x 0 = 0 ∧ HasDerivAt x 0 0

namespace Rest
variable {x y : ℝ → X}

lemma congr (h : Rest x) (e : y =ᶠ[𝓝 0] x) : Rest y :=
  ⟨e.eq_of_nhds.trans h.1,h.2.congr_of_eventuallyEq e⟩

lemma pair {z : ℝ → Y} (h : Rest x) (k : Rest z) : Rest (fun t => (x t,z t)) :=
  ⟨Prod.ext h.1 k.1,h.2.prodMk k.2⟩

lemma neg (h : Rest x) : Rest (fun t => -x t) :=
  ⟨by simp only [h.1,neg_zero],by simpa only [neg_zero] using! h.2.neg⟩

lemma add (h : Rest x) (k : Rest y) : Rest (fun t => x t + y t) :=
  ⟨by simp only [h.1,k.1,add_zero],by simpa only [add_zero] using! h.2.add k.2⟩

lemma lin [FiniteDimensional ℝ X] {f : X → Y}
    (h : Rest x) (hf : Lin f) : Rest (fun t => f (x t)) :=
  ⟨by simp only [h.1,hf.zero],by
    have := hf.cl.hasFDerivAt.comp_hasDerivAt _ h.2
    rw [Function.comp_def, map_zero] at this
    exact this⟩

lemma smul {s : ℝ → ℝ} (h : Rest x) (ds : DifferentiableAt ℝ s 0) :
    Rest (fun t => s t • x t) :=
  ⟨by simp only [h.1,smul_zero],by
    simpa only [h.1,smul_zero,add_zero] using! ds.hasDerivAt.smul h.2⟩

lemma const_smul (h : Rest x) (s : ℝ) : Rest (fun t => s • x t) :=
  h.smul (differentiableAt_const _)

lemma csmul [NormedSpace ℂ X] (h : Rest x) (s : ℂ) : Rest (fun t => s • x t) :=
  ⟨by simp only [h.1,smul_zero],by simpa only [smul_zero] using! h.2.const_smul s⟩

lemma of_f (d : HasFDerivAt x (0 : ℝ →L[ℝ] X) 0) (h : x 0 = 0) : Rest x :=
  ⟨h,d.hasDerivAt⟩

lemma prod {f : ℝ → X × Y} (h : Rest (fun t => (f t).1)) (k : Rest (fun t => (f t).2)) :
    Rest f := h.pair k

end Rest
end

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma bi_apply : Bi (fun (m : Matrix ι κ ℂ) v => m *ᵥ v) :=
  ⟨fun _ => ⟨fun _ _ => Matrix.add_mulVec .., fun _ _ => Matrix.smul_mulVec ..⟩,
    fun _ => ⟨fun _ _ => Matrix.mulVec_add .., fun _ _ => Matrix.mulVec_smul ..⟩⟩

lemma Rest.apply {v : ℝ → κ → ℂ} {m : ℝ → Matrix ι κ ℂ} (hv : Rest v)
    (hm : DifferentiableAt ℝ m 0) :
    Rest (fun t => m t *ᵥ v t) := by
  constructor
  · simp only [hv.1,Matrix.mulVec_zero]
  have := ((bi_apply.cl.hasFDerivAt.comp_hasDerivAt _ hm.hasDerivAt).clm_apply hv.2)
  rw [hv.1,map_zero,map_zero,add_zero] at this
  exact this

end

/-- A path testing angular order on a triad. -/
structure Chord (σ τ υ : Bool) (p q : ℝ → V 3) : Prop where
  dp : ContDiffAt ℝ 1 p 0
  dq : ContDiffAt ℝ 1 q 0
  hp : p 0 ≠ 0
  hq : q 0 ≠ 0
  hs : p 0 + q 0 ≠ 0
  ap : oriented σ (p 0) = oriented υ (p 0 + q 0)
  aq : oriented τ (q 0) = oriented υ (p 0 + q 0)

namespace Chord
variable {σ τ υ : Bool} {p q : ℝ → V 3} (h : Chord σ τ υ p q)
include h

lemma swap : Chord τ σ υ q p :=
  ⟨h.dq,h.dp,h.hq,h.hp,
    by rw [add_comm]; exact h.hs,by rw [add_comm]; exact h.aq,by rw [add_comm]; exact h.ap⟩

lemma np (m) : normal m σ (p 0) = normal m υ (p 0 + q 0) := by
  rw [← normal_oriented m σ h.hp,h.ap,normal_oriented m υ h.hs]

lemma nq (m) : normal m τ (q 0) = normal m υ (p 0 + q 0) := by
  rw [← normal_oriented m τ h.hq,h.aq,normal_oriented m υ h.hs]

lemma near : ∀ᶠ y in 𝓝 0, p y ≠ 0 ∧ q y ≠ 0 ∧ p y + q y ≠ 0 :=
  (h.dp.continuousAt.eventually_ne h.hp).and
    ((h.dq.continuousAt.eventually_ne h.hq).and
      ((h.dp.add h.dq).continuousAt.eventually_ne h.hs))

end Chord

lemma cd_self {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {n : ℕ∞ω} : ContDiffAt ℝ n (fun y => y) x := contDiffAt_id

lemma route {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : X} {f : X → Y} {g : Y → Z} (df : ContDiffAt ℝ 1 f x)
    (dg : ContDiffAt ℝ ∞ g (f x)) : ContDiffAt ℝ 1 (fun y => g (f y)) x :=
  (dg.of_le (by decide)).comp x df

namespace Pixel
variable [LiftAPI] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → Pixel} {x : X} (df : ContDiffAt ℝ 1 f x) (h : (f x).Ok)
  (σ : Bool) {u : X → Voice} (du : ContDiffAt ℝ 1 u x)
include df h du

lemma cd_lng : ContDiffAt ℝ 1 (fun y => (f y).lng σ (u y)) x :=
  ((lin_long σ).cd df).clm_apply
    (cd_polAt σ (lin_m.cd df) (lin_ξ.cd df) h.frame h.ne du.fst)

lemma cd_angle : ContDiffAt ℝ 1 (fun y => (f y).angle σ (u y)) x :=
  (route df (cd_t cd_self h σ)).prodMk
    ((route df (cd_n cd_self h σ)).prodMk (du.fst.prodMk (cd_lng df h σ du)))
end Pixel

namespace Test
variable {r : Reply} {c : Canvas} {s : Sys I layout} {t : ℝ} {x : V 3}
  (T : Test r c s t x)
include T
local notation:max "pix " a:arg => Canvas.pixel c t (x,a)
local notation "M" => (Backdrop.cof (c.slice t x))

lemma cd_path {p : ℝ → V 3} (dp : ContDiffAt ℝ 1 p 0) (hp : p 0 ≠ 0) :
    ContDiffAt ℝ 1 (fun y => pix (p y)) 0 :=
  (T.cd hp).comp 0 dp

lemma unit {p : ℝ → V 3} (dp : ContDiffAt ℝ 1 p 0) (hp : p 0 ≠ 0) (σ) :
    ∀ᶠ y in 𝓝 0, dot ((pix (p y)).n σ) ((pix (p y)).n σ) = 1 :=
  (dp.continuousAt.eventually_ne hp).mono fun _ h => (T.valid h).ok.normal _

variable [LiftAPI] [MaxwellAPI] [FeedbackAPI] [InteractionAPI]
  (hr : r.Law) {σ τ υ : Bool} {p q : ℝ → V 3}
  (h : Chord σ τ υ p q)
include hr h

lemma echo_rest {u v : ℝ → Voice} (du : ContDiffAt ℝ 1 u 0)
    (dv : ContDiffAt ℝ 1 v 0) :
    Rest (fun y => (pix (p y + q y)).ringOut (pix (p y)) (pix (q y))
      r σ τ υ (u y) (v y)) := by
  have hp := (T.valid h.hp).ok
  have hq := (T.valid h.hq).ok
  have ho := (T.valid h.hs).ok
  have dp := T.cd_path h.dp h.hp
  have dq := T.cd_path h.dq h.hq
  have d₀ := T.cd_path (h.dp.add h.dq) h.hs
  have hm : Adapt M := (T.valid h.hs).adapt
  have n : (1 : ℕ∞ω) ≠ 0 := by decide
  have mb z : (pix z).m = M := rfl
  have bb z : (pix z).b = c.slice t x := rfl
  have xb z : (pix z).ξ = z := rfl
  apply Rest.prod
  · have ha := InteractionAPI.angular hm (c.slice t x).Ω
      ((route d₀ (Pixel.cd_t cd_self ho υ)).differentiableAt n)
      ((route d₀ (Pixel.cd_n cd_self ho υ)).differentiableAt n)
      ((Pixel.cd_angle dp hp σ du).differentiableAt n)
      ((Pixel.cd_angle dq hq τ dv).differentiableAt n) (ho.size _)
      (T.unit (h.dp.add h.dq) h.hs _) (T.unit h.dp h.hp _) (T.unit h.dq h.hq _)
      (h.np M) (h.nq M)
    refine ((Rest.of_f ha.1.2 ha.1.1).add (((Rest.of_f ha.2.2 ha.2.1).const_smul (2:ℝ)⁻¹).const_smul
      (c.slice t x).Ω)).neg.congr ?_
    filter_upwards [h.near] with y hy
    rw [Pixel.ring_grav (pix (p y + q y)) (pix (p y)) _ _ _ _ (T.valid hy.2.1).ok rfl rfl, mb, bb]
  · have gap := align_zero hm.toTimeFrame (h.dp.differentiableAt n)
      (h.dq.differentiableAt n) h.hp h.hq h.hs h.ap h.aq
    have mx : Rest (fun y => (pix (p y + q y)).mixed (pix (p y))
        r σ υ (u y) (r.planeAsk M τ (q y) (v y).2)) := by
      simp only [Pixel.mixed, mb, bb, xb]
      have hh := hr.angular hm (c.slice t x).Ω σ τ υ (h.dp.differentiableAt n)
        (h.dq.differentiableAt n) (du.fst.differentiableAt n)
        ((Pixel.cd_lng dp hp σ du).differentiableAt n) (dv.snd.differentiableAt n)
        h.hp h.hq h.hs ((h.np M).trans (h.nq M).symm) gap
      dsimp only at hh
      unfold Rest
      exact hh
    have dg := ((route d₀ (Pixel.cd_φ cd_self ho υ)).sub
      (route d₀ (Pixel.cd_φ cd_self ho (!υ)))).inv (ho.gap υ)
    refine ((mx.neg.lin (hr.lin_unbase M)).smul (dg.differentiableAt n)).congr ?_
    filter_upwards [h.near] with y hy
    rw [Pixel.ring_aux _ _ _ _ (T.valid hy.1).ok (T.valid hy.2.1).ok hr,
      Pixel.cross_eq (pix (p y + q y)) (pix (p y)) _ _ _ rfl, mb, mb, xb]
    rfl

/-- Outgoing voice of an ordered product, on complex wave inputs. -/
def ferry (_T : Test r c s t x) (σ τ υ) (ξ η) (a b) :=
  (pix (ξ+η)).listen r υ *ᵥ
    s.frozenRaw t x ξ η (ξ+η)
      ((pix ξ).play r σ *ᵥ a) ((pix η).play r τ *ᵥ b)

lemma ferry_real {u v : ℝ → Voice} (du : ContDiffAt ℝ 1 u 0) (dv : ContDiffAt ℝ 1 v 0) :
    Rest (fun y => T.ferry σ τ υ (p y) (q y) (enc (u y)) (enc (v y))) := by
  refine (((T.echo_rest hr h du dv).lin lin_enc).csmul ii).congr ?_
  filter_upwards [h.near] with y hy
  rw [ferry, Sys.frozenRaw, ← Pixel.hit, ← Pixel.hit,
    T.frozen₁ hy.1 hy.2.1, T.frozen₀ hy.1 hy.2.1, T.V₀, T.V₁,
    (T.valid hy.2.2).echo _ hr, Pixel.ringOut]

section
omit hr h [LiftAPI] [MaxwellAPI] [FeedbackAPI] [InteractionAPI]

lemma ferry_left (σ τ υ ξ η a b z) :
    T.ferry σ τ υ ξ η (a + ii • b) z =
      T.ferry σ τ υ ξ η a z + ii • T.ferry σ τ υ ξ η b z := by
  simp only [ferry,Matrix.mulVec_add,Matrix.mulVec_smul,Sys.frozenRaw,Sys.frozen₁,Sys.frozen₀,
    map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add]
  abel

lemma ferry_right (σ τ υ ξ η a b z) :
    T.ferry σ τ υ ξ η z (a + ii • b) =
      T.ferry σ τ υ ξ η z a + ii • T.ferry σ τ υ ξ η z b := by
  simp only [ferry,Matrix.mulVec_add,Matrix.mulVec_smul,Sys.frozenRaw,Sys.frozen₁,Sys.frozen₀,
    map_add,map_smul,smul_add]
  abel

end

lemma ferry_rest {u v : ℝ → CV Voice} (du : ContDiffAt ℝ 1 u 0)
    (dv : ContDiffAt ℝ 1 v 0) :
    Rest (fun y => T.ferry σ τ υ (p y) (q y) (u y) (v y)) := by
  have get {a : ℝ → Voice} (da : ContDiffAt ℝ 1 a 0) :
      Rest (fun y => T.ferry σ τ υ (p y) (q y) (enc (a y)) (v y)) := by
    refine ((T.ferry_real hr h da (cd_dec dv)).add ((T.ferry_real hr h da
      (cd_dec (dv.const_smul (-ii)))).csmul ii)).congr ?_
    filter_upwards with y
    rw [← ferry_right, enc_dec]
  refine ((get (cd_dec du)).add ((get (cd_dec (du.const_smul (-ii)))).csmul ii)).congr ?_
  filter_upwards with y
  rw [← ferry_left, enc_dec]

lemma raw_rest (u v) :
    Rest (fun y =>
      s.wave υ t 0 (x,p y + q y) *ᵥ
        s.frozenRaw t x (p y) (q y) (p y + q y)
          (s.wave σ t 0 (x,p y) *ᵥ u) (s.wave τ t 0 (x,q y) *ᵥ v)) := by
  have du := route (T.cd_path h.dp h.hp)
    (Pixel.cd_listen σ cd_self (T.valid h.hp).ok hr)
  have dv := route (T.cd_path h.dq h.hq)
    (Pixel.cd_listen τ cd_self (T.valid h.hq).ok hr)
  have do₀ := route (T.cd_path (h.dp.add h.dq) h.hs)
    (Pixel.cd_play υ cd_self (T.valid h.hs).ok hr)
  have he := T.ferry_rest hr h ((bi_apply.left u).cd du) ((bi_apply.left v).cd dv)
  refine (he.apply (do₀.differentiableAt (by decide))).congr ?_
  filter_upwards [h.near] with y hy
  rw [T.wave _ hy.2.2,T.wave _ hy.1,T.wave _ hy.2.1]
  simp only [Pixel.wave,← Matrix.mulVec_mulVec,ferry]

lemma modal_rest (u v) :
    Rest (fun y => s.modal .sym (.inl σ) (.inl τ) (.inl υ) t x
      (p y) (q y) (p y + q y) u v) := by
  refine (((T.raw_rest hr h u v).add (T.raw_rest hr h.swap v u)).csmul (2:ℂ)⁻¹).congr ?_
  filter_upwards with y
  rw [Sys.modal, Sys.frozen,Matrix.mulVec_smul,Matrix.mulVec_add,add_comm (q y) (p y)]
  rfl
end Test

lemma null_of_test [LiftAPI] [MaxwellAPI] [FeedbackAPI] [InteractionAPI]
    {r : Reply} (hr : r.Law) {c : Canvas} {s : Sys I layout}
    (T : ∀ t x, Test r c s t x) : NullQuadratic s .sym := by
  intro σ τ υ t x u v
  dsimp only
  intro p q hp hq hs ap aq
  constructor
  · have h : Chord σ τ υ (fun _ => p) (fun _ => q) :=
      ⟨contDiffAt_const,contDiffAt_const,hp,hq,hs,ap,aq⟩
    exact ((T t x).modal_rest hr h u v).1
  · intro a b
    have h : Chord σ τ υ (fun y => p + y • a) (fun y => q + y • b) := by
      constructor
      · exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
      · exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
      all_goals simp only [zero_smul,add_zero]; assumption
    exact ((T t x).modal_rest hr h u v).2.deriv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
