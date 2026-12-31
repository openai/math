module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ReplayWork.ReplaySession
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegram

/-!
# Regularity of the prepaid drive via replay

ADS qpre. Pair a response driven by the force against homogeneous
variations. Such tests are constructed by replaying around the actual
background, here with new momenta of the finer width of the receipt;
in particular we can use a response itself as test momentum.

We only need regularity along paths of the resulting *drive*.
Pairing with the responses elsewhere on the same arc suffices to check
this (the pairing measures squared error of arc approximation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RingWork

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom] [Tidy] [Portal] [Solo] [Kiosk.Feedback]

open Ext Echo Kin Kiosk ReplayWork PairWork
open scoped Matrix

/- Work under a common collection of the upstream theories. -/

set_option linter.unusedSectionVars false

structure Room where
  q : Pilot
  σ : Speed
  μ : Marks
  χ : Signal
  T : ℝ

namespace Room
variable (r : Room)

abbrev N := panel r.q (some r.μ)

abbrev desk (X) := Desk.mk r.q (s 486) r.σ (some r.μ) X

def seat (P X p) := (r.desk X).raw P p r.χ

def probe (P X p η) := (r.seat P X p).test η

def Q (w p) := (lead r.q w r.σ p).Q

def b (w p) := (solo r.q w r.σ p (some r.μ) r.χ).sound

def force (w p f) := toRes (r.b w p).1 f

def due (w p f) :=
  prepay r.N (r.Q w p) (r.b w p) (cutValve r.q.width) (r.force w p f)

/-- The bare solution property only depends on the strip. -/
def Solves (w p f Λ) :=
  ∃ h, Tangent r.N r.σ (r.Q w p) (r.b w p) h ∧
    SameB ftn (dLoad r.N r.σ (r.Q w p) (r.b w p) r.χ h) (-r.due w p f) ∧
    dmom r.σ (r.b w p).1 h.1 = 0 ∧ dDrive r.σ h.1 = Λ

structure Called (P X p f) : Prop where
  post : Post r.q P X r.σ p r.μ r.χ r.T f

structure Got (P X p f Λ) : Prop extends r.Called P X p f where
  receipt : Receipt r.q P X r.σ p r.μ r.χ r.T f Λ
  solves : r.Solves P.s p f Λ

def charge := 3 * (1 + r.σ.d0)

abbrev Admits (X : Plan) := X.Signal (s 486) (s 819)

variable {r}
variable {P P' X X' : Plan} {p p' Λ Λ' η : WallTen} {f f' : LabTen}

/-! ## Pairing determination -/

variable [ArcTheory] [PhasePaletteTheory] [SoloTheory] [HearTheory]
  [CollarTheory] [BridgeTheory] [PairDefiniteTheory]
  [TorusTheory] [Telegram] [Kin.ForceTheory]

namespace Called

theorem got (h : r.Called P X p f) : ∃ Λ, r.Got P X p f Λ := by
  obtain ⟨Λ, g, s⟩ := (Telegram.reply h.post).2.2
  exact ⟨Λ, h, g, s⟩

theorem enabled (h : r.Called P X p f) :
    Enabled r.q (s 486) P r.σ p (some r.μ) r.χ := by
  have hk : (c 114 : ℝ) ≤ s 486 := by zprice []
  have e := h.post.enabled
  refine ⟨⟨e.valid.mono hk, e.cold, by zprice [], e.speed, e.face.mono hk, e.signal, e.cost⟩,
    e.worthy, ?_, e.absent, e.present⟩
  exact { e.axled with axial_inv := e.axled.axial_inv.mono (by zprice []) }

theorem ok (h : r.Called P X p f) : (r.seat P X p).OK :=
  ok_raw h.enabled h.post.valid h.post.cold h.post.refines

theorem charge_ne (h : r.Called P X p f) : r.charge ≠ 0 :=
  h.ok.ne

theorem mandate (h : r.Called P X p f) :
    Mandate r.N r.σ (r.Q P.s p) (r.b P.s p) (cutValve r.q.width) (r.force P.s p f) :=
  (Telegram.reply h.post).1

theorem due_neat (h : r.Called P X p f) : NeatB ftn (r.due P.s p f) :=
  (prepaid h.mandate).neat

theorem probe_neat (h : r.Called P X p f) (he : Admits X η) :
    NeatB ftn (r.probe P X p η) :=
  (h.ok.test he).tangent.neat

theorem pair (h : r.Called P X p f) (hs : r.Solves P.s p f Λ) (he : Admits X η) :
    r.charge * pairW η Λ = weigh ftn (r.due P.s p f) (r.probe P X p η) := by
  have hb : (r.seat P X p).b = r.b P.s p := b_raw
  have hc : (r.seat P X p).song = r.χ := song_raw
  obtain ⟨j, t, hl, hm, rfl⟩ := hs
  rw [← hb] at t hm hl
  rw [← hc] at hl
  exact (h.ok.test he).respond h.ok t hm hl

end Called

theorem Got.admits (h : r.Got P X p f Λ) : Admits X Λ :=
  ⟨h.receipt.signal, h.receipt.face,
    fun _ _ => (h.receipt.price _ _).mono (by zprice [h.post.high])⟩

theorem pair_diag (h : r.Got P X p f Λ) (hs : r.Solves P.s p f Λ') :
    pairW Λ (Λ - Λ') = 0 := by
  rw [pw_sub]
  exact sub_eq_zero.mpr (mul_left_cancel₀ h.charge_ne
    ((h.pair h.solves h.admits).trans (h.pair hs h.admits).symm))

/-- Distinct plan witnesses cannot make the output ambiguous. The
probe for each witness can test *both* solutions: their common
background and prescription are determined by the strip. -/
theorem unique (he : P.s = P'.s)
    (h : r.Got P X p f Λ) (h' : r.Got P' X' p f Λ') : Λ = Λ' := by
  have e := pair_diag h (he.symm ▸ h'.solves)
  have e' := pair_diag h' (he ▸ h.solves)
  have s := h.receipt.signal.sub h'.receipt.signal
  obtain ⟨_, w⟩ := s.smooth
  apply sub_eq_zero.mp
  refine PairDefiniteTheory.definite s.toPerW w (fun x =>
    ⟨2, (h.receipt.face.order x).sub (h'.receipt.face.order x)⟩) ?_
  rw [pw_sub', e, pw_sub]
  rw [pw_sub] at e'
  rw [sub_eq_zero.mp e', sub_self, sub_self]

theorem deliver (r : Room) (w : Strip) :
    ∃ D : WallTen → LabTen → WallTen,
      ∀ {P X p f}, P.s = w → r.Called P X p f → r.Got P X p f (D p f) := by
  have h (p f) : ∃ Λ, ∀ P X, P.s = w → r.Called P X p f → r.Got P X p f Λ := by
    by_cases he : ∃ P X, P.s = w ∧ r.Called P X p f
    · obtain ⟨P, X, e, h⟩ := he
      obtain ⟨Λ, g⟩ := h.got
      refine ⟨Λ, fun _ _ e' h' => ?_⟩
      obtain ⟨_, g'⟩ := h'.got
      rwa [unique (e.trans e'.symm) g g']
    exact ⟨0, fun _ _ e g => (he ⟨_, _, e, g⟩).elim⟩
  choose D hD using h
  exact ⟨D, fun e g => hD _ _ _ _ e g⟩

/-! ## Phase covariance -/

def twistW (φ : Phase) (p : WallTen) : WallTen := fun θ => p (θ+φ)

theorem shift_admits (hv : X.Valid (s 486)) (he : Admits X η) (φ) :
    Admits X (twistW φ η) := by
  have face := he.face.shift hv φ
  refine ⟨⟨⟨face.perW, _, face.regularZ⟩, fun _ => he.signal.atf _,
    fun _ => he.signal.odd _, ?_, fun _ => he.signal.invt _⟩, face, fun _ => he.price _⟩
  intro θ t x
  simp only [twistW, add_right_comm θ _ φ]
  exact he.signal.deck ..

variable [GenericTheory] [IntegrationTheory] [KBridgeTheory]

theorem pair_shift (he : Admits X η) (hp : Admits X p) (φ) :
    pairW (twistW φ η) (twistW φ p) = pairW η p := by
  let g θ x := ((η θ x)ᵀ * p θ x).trace
  have h : Lifts (Function.uncurry g) := by
    change LiftsOn (fun a => ∑ i, ∑ j, Function.uncurry η a j i * Function.uncurry p a j i) Set.univ
    exact LiftsOn.sum fun _ _ => LiftsOn.sum fun _ _ =>
      (he.face.regularZ.liftsOn.entry _ _).mul (hp.face.regularZ.liftsOn.entry _ _)
  have per (x) : Phase.Per (fun θ => g θ x) := by
    intro θ j hj
    exact congrArg₂ (fun A B : KMat 3 3 => (Aᵀ * B).trace)
      (he.signal.phase x θ j hj) (hp.signal.phase x θ j hj)
  change wholeW (fun θ => g (θ+φ)) = wholeW g
  rw [whole_swap, whole_swap h]
  · simp_rw [Phase.haar_translate (lifts_phase h _) (per _)]
  · exact (LiftsOn.pair ((LiftsOn.fst .id).add (.const _)) (.snd .id)).post h

theorem var_translate {φ} {u v : K → Burden}
    (h : ∀ z ∈ delta, Translate φ (u z) (v z)) : Translate φ (varB u) (varB v) := by
  constructor
  · intro θ x hx
    exact difZ_congr (ev_delta.mono fun _ hz => (h _ hz).bulk _ _ hx) _
  · funext T
    have e := ev_delta.mono fun _ hz => congrFun (h _ hz).screen T
    apply Prod.ext
    · funext n
      exact difZ_congr (e.mono fun _ hh => congrArg (fun a : Knob => a.1 n) hh) _
    · exact Prod.ext
        (difZ_congr (e.mono fun _ hh => congrArg (fun a : Knob => a.2.1) hh) _)
        (difZ_congr (e.mono fun _ hh => congrArg (fun a : Knob => a.2.2) hh) _)

theorem relation (σ : Speed) (φ : Phase) :
    Lab.Relation σ σ (fun θ θ' => θ = θ'+φ) :=
  ⟨rfl, rfl, ⟨_, 0, rfl⟩, by rintro _ _ rfl; exact add_right_comm ..,
    by rintro _ _ rfl _; exact add_right_comm ..⟩

theorem shift_probe (h : r.Called P X p f) {φ}
    (h' : r.Called P X (twistW φ p) f') (he : Admits X η) :
    Translate φ (r.probe P X p η) (r.probe P X (twistW φ p) (twistW φ η)) := by
  apply var_translate
  intro z hz
  have u := (h.ok.probe he).ok z hz
  have v := (h'.ok.probe (shift_admits h.post.valid he φ)).ok z hz
  have o := SoloTheory.orb_rerun h.enabled h'.enabled u.change v.change rfl rfl (relation _ φ)
    (by rintro _ _ rfl; rfl) (by rintro _ _ rfl; rfl)
  exact ⟨fun _ _ hx => (o.agree rfl hx).symm, o.knob.symm⟩

lemma district_shell : district r.N ⊆ fieldShell ftn := by
  intro x hx
  refine ⟨le_trans ?_ hx.1, hx.2⟩
  unfold Kiosk.rim
  nlinarith [mul_pos (show 0 < ftn from mon_pos _) (mon_pos r.N.q.width)]

theorem shift_due (h : r.Called P X p f) {φ}
    (h' : r.Called P X (twistW φ p) f')
    (hf : ∀ θ x, x ∈ district r.N → f' θ x = f (θ+φ) x) :
    Translate φ (r.due P.s p f) (r.due P.s (twistW φ p) f') := by
  obtain ⟨e, o⟩ := SoloTheory.orb h.enabled h'.enabled rfl (relation _ φ)
    (by rintro _ _ rfl; rfl)
  have t : Translate φ (r.b P.s p) (r.b P.s (twistW φ p)) :=
    ⟨fun _ _ hx => (o.agree rfl hx).symm, o.knob.symm⟩
  change r.Q P.s p = r.Q P.s (twistW φ p) at e
  unfold due
  have m := h.mandate
  rw [e] at m ⊢
  refine prepay_translate m h'.mandate t (fun θ x hx => ?_)
  simp only [force, toRes, EE.Spot.vol, t.bulk θ x (district_shell hx), hf θ x hx]

theorem twist (h : r.Got P X p f Λ) {φ}
    (h' : r.Got P X (twistW φ p) f' Λ')
    (hf : ∀ θ x, x ∈ district r.N → f' θ x = f (θ+φ) x) :
    Λ' = twistW φ Λ := by
  have step {η} (he : Admits X η) : pairW (twistW φ η) (Λ' - twistW φ Λ) = 0 := by
    rw [pw_sub, pair_shift he h.admits, sub_eq_zero]
    apply mul_left_cancel₀ h.charge_ne
    rw [h'.pair h'.solves (shift_admits h.post.valid he φ), h.pair h.solves he]
    have u := shift_due h.toCalled h'.toCalled hf
    have v := shift_probe h.toCalled h'.toCalled he
    exact weigh_ops.weigh_translate φ h.due_neat (h.probe_neat he)
      u.bulk u.screen v.bulk v.screen
  apply sub_eq_zero.mp
  have a := step h.admits
  have a' := step (shift_admits h.post.valid h'.admits (-φ))
  rw [show twistW φ (twistW (-φ) Λ') = Λ' from funext fun θ =>
    congrArg Λ' (add_neg_cancel_right θ φ)] at a'
  apply PairDefiniteTheory.definite_face (f := Λ' - twistW φ Λ)
    (h'.receipt.face.sub (shift_admits h.post.valid h.admits φ).face)
  rw [pw_sub', a, a', sub_self]

/-! ## Arcs -/

lemma path_var {g : K → K → Burden}
    (hl : ∀ t ∈ delta, PathB ftn (g t))
    (hr : ∀ z ∈ delta, PathB ftn (fun t => g t z)) :
    PathB ftn (fun t => varB (g t)) := by
  constructor
  · intro θ x hx
    apply arc_difZ
    · intro t ht; simpa only [smul_eq_mul, mul_one, zero_add] using (hl t ht).bulk θ x hx
    · intro z hz; simpa only [smul_eq_mul, mul_one, zero_add] using (hr z hz).bulk θ x hx
  intro y
  have a : Arc (fun t => difZ (fun z => readK (g t z).2 y) 0 1) := by
    apply arc_difZ
    · intro t ht; simpa only [smul_eq_mul, mul_one, zero_add] using (hl t ht).screen y
    · intro z hz; simpa only [smul_eq_mul, mul_one, zero_add] using (hr z hz).screen y
  apply a.congr
  intro t ht
  have b := (hl t ht).screen y
  have c := b.atZ zero_mem_delta
  exact Prod.ext (c.difZ_fst 1).symm
    ((c.difZ_snd 1).symm.trans (Prod.ext
      ((b.snd.atZ zero_mem_delta).difZ_fst 1).symm
      ((b.snd.atZ zero_mem_delta).difZ_snd 1).symm))

variable [ElemTheory]

lemma arc_rt {g : K → K} (ha : Arc g) (he : ∀ z ∈ delta, ExactPrice 0 (g z)) :
    Arc (fun z => SmoothBranching.ADS.Cal.rt (g z)) := by
  have h0 := he _ zero_mem_delta
  have b : Arc (fun z => |g z|) := by
    have h := (ha.pow 2).sqrt (p := 0) (by zprice [h0])
      (fun z hz => by zprice [h0, he z hz])
    apply h.congr
    intro z _
    simpa only [sq_abs] using K.sqrt_sq (abs_nonneg (g z))
  exact b.sqrt (p := 0) (by zprice [h0]) (fun z hz => by zprice [h0, he z hz])

structure Beat (r : Room) (P X : Plan) (p : K → WallTen) (f : K → LabTen) : Prop where
  called (z) : z ∈ delta → r.Called P X (p z) (f z)
  arises : Arises p
  small : ∀ z ∈ delta, ∀ θ x, Price (s 830) (p z θ x - p 0 θ x)
  arc : ∀ θ x, x ∈ district r.N → Arc (fun z => f z θ x)

namespace Beat

variable {p : K → WallTen} {f : K → LabTen}

theorem take (h : r.Beat P X p f) : Take (fun z => r.seat P X (p z)) :=
  ⟨fun _ hz => (h.called _ hz).ok, .const (h.called _ zero_mem_delta).enabled.valid,
    h.arises, fun _ => .const _, fun _ _ => .const _, fun _ => .const _⟩

theorem skinny (h : r.Beat P X p f) : Skinny (fun z => r.seat P X (p z)) :=
  fun z hz => SoloTheory.axes_thin (h.called z hz).enabled (h.called 0 zero_mem_delta).enabled
    (fun θ x => (h.small z hz θ x).mono (by zprice []))

theorem probe_path (h : r.Beat P X p f) (he : Admits X η) :
    PathB ftn (fun z => r.probe P X (p z) η) := by
  have t (z) (hz : z ∈ delta) := (h.called z hz).ok.probe he
  apply path_var
  · exact fun z hz => (t z hz).path (skinny_fixed (fun _ => rfl))
  · intro y hy
    have c : Take (fun z => (r.seat P X (p z)).probe η y) :=
      ⟨fun z hz => (t z hz).ok y hy, h.take.slide, h.arises, h.take.χ,
        fun θ x => .const ((0 + y • η) θ x), h.take.dχ⟩
    exact c.path h.skinny

theorem b_path (h : r.Beat P X p f) : PathB ftn (fun z => r.b P.s (p z)) := by
  simpa only [seat, b_raw] using! h.take.path h.skinny

theorem force_arc (h : r.Beat P X p f) (θ x) (hx : x ∈ district r.N) :
    Arc (fun z => r.force P.s (p z) (f z) θ x) := by
  have hb := h.b_path.bulk θ x (district_shell hx)
  have he (z) (hz : z ∈ delta) : ExactPrice 0 ((r.b P.s (p z)).1 θ x).det :=
    (SoloTheory.soloed (h.called z hz).enabled).det θ x (district_shell hx)
  have hi := hb.matrix_invZ (fun _ hz => (he _ hz).price) (he _ zero_mem_delta).low
  simp only [force, toRes, div_eq_mul_inv]
  exact (((Arc.const 2).mul (arc_rt hb.detZ he)).mul (.const _)).smul
    ((hi.mul (h.arc θ x hx)).mul hi)

theorem due_path (h : r.Beat P X p f) : PathB ftn (fun z => r.due P.s (p z) (f z)) :=
  prepay_path (fun _ hz => (h.called _ hz).mandate) h.b_path h.take.axes h.skinny h.force_arc
    (fun _ hz => (Telegram.reply (h.called _ hz).post).2.1)

theorem drive (h : r.Beat P X p f) {D : K → WallTen}
    (hd : ∀ z ∈ delta, r.Got P X (p z) (f z) (D z)) : Arises D := by
  have c := h.called 0 zero_mem_delta
  apply PairDefiniteTheory.arc c.post.valid (fun z hz => (hd z hz).receipt.face)
    (fun z hz => (hd z hz).receipt.price)
  intro t ht
  have he := (hd t ht).admits
  have a := weigh_ops.arc_weigh h.due_path (h.probe_path he)
    (fun _ hz => (h.called _ hz).due_neat) (fun _ hz => (h.called _ hz).probe_neat he)
  apply ((Arc.const r.charge⁻¹).mul a).congr
  intro z hz
  beta_reduce
  rw [← (hd z hz).pair (hd z hz).solves he, inv_mul_cancel_left₀ c.charge_ne]

end Beat

theorem send (r : Room) (w : Strip) :
    ∃ D, Melodic r.q w r.σ r.μ r.χ r.T D := by
  obtain ⟨D, g⟩ := r.deliver w
  refine ⟨D, fun e h => (g e ⟨h⟩).receipt, ?_, ?_⟩
  · intro P X p p' f f' e h h' φ hp hf
    have e' : p' = twistW φ p := funext hp
    subst p'
    exact fun θ => congrFun (twist (g e ⟨h⟩) (g e ⟨h'⟩) hf) θ
  · intro P X p f e h hp hs ha
    have b : r.Beat P X p f := ⟨fun z hz => ⟨h z hz⟩, hp, hs, ha⟩
    exact b.drive (fun _ hz => g e ⟨h _ hz⟩)

theorem theory : RingTheory where
  send q w σ μ χ T := send ⟨q, σ, μ, χ, T⟩ w

end Room

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Pulse.RingWork.Room.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RingWork
