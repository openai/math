module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals.Ink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Potential
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickGaussNet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus

/-!
# Playback

Gaussian estimates, clipped or global, and physical amplitudes (Rh2).
Environment to carry through the remaining estimates:

* `run`, `sing`, `solo` a frame: Wick-evaluate a noise array; play to a real
  field; scalar version (Unit channel). For a whole stock: `lead`, `play`.
  See `Packet.bill`, `.bound`, `.amplitude`, `.light`.
* `Display`: fields indexed by toss, agreeing with a stock up to a paid
  remainder. If only Z and V¹ slots this will be our blur (`Veil`).
  Scalar versions `Cast`, `Blur`.
* `send` fields through an operator, in particular a `Machine` with
  standard order bounds and reality. Display passes through a machine
  of order 0 (roof clip on the stock side; `Display.send`). Sending through
  an order −1 machine even veils the field (A becomes a V¹). The
  covariances are separate.
* `Checkout` asks the key pair test prices; we'll pay them via
  covariances.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped FastInstances Matrix ComplexConjugate
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat Stat.Rf Filter

local notation "N" => Freq.N

section
open scoped Ultra.Auction Ultra.Grow
variable {I J : Type} {L P : Hy Type} [Freq]
variable {S : Session} {t : Rate} {b : Budget}

/-! ## Gaussian estimates -/

abbrev Holes (L : Hy Type) (n : ℕ) := Family (L ≃ (Fin n → NoiseSlot))

variable {F : Pad P L I} {n : ℕ}

section
variable [MaskTheory] [Finite I]

/-- Pay the HS density to read out all coefficients. -/
lemma Ink.input (h : Ink b (mask false) true F t)
    (ht : t.lo ≤ t.hi) {d} (hd : Regular t d) :
    Cost b (mask false) false (fun i k => rise d (F i k)) (N ^ t.price (d+1.5)) := by
  obtain ⟨w,g,hw,hg,he⟩ := h.envelope ht
  let W : Hy (FSeq 3 I) := fun k => ((height k ^ d * w k : ℝ) : ℂ)
  have k : OBall b 1 (vecOp (diagOp W)) (N ^ t.price (d+1.5)) := by
    rw [← Wt.one_prod_one]
    apply rBall_vec_diagOp.mpr
    simpa only [mul_one] using density ht hw hd
  refine ((hg.open_.contract (MaskOBd.of_ball k).const).trans (by fgrow [])).congr ?_
  filter_upwards [he] with _ e
  funext i j
  rw [← e, rise_apply, dress, diagOp_apply, tsum_eq_single j.2]
  · rw [vecOp_apply, mat_diagOp]
    simp [W,mul_comm,mul_assoc,mul_left_comm]
  · intro l ne
    rw [vecOp_apply, mat_diagOp]
    simp [Ne.symm ne]

variable [WickTheory] [∀ [UIdx], Fintype L] {f : Roll L I}

lemma Sample.wick_bill (hs : Sample S F f) (h : Ink b (mask false) true F t)
    (ht : t.lo ≤ t.hi) {d} (hd : Regular t d) (e : Holes L n) :
    ∀ᶠ ω in S.hp,
      OBall b (vsob d) (wickEval e ω.dice (f ω)) (N ^ t.price (d+1.5)) := by
  filter_upwards [hs,S.dice.eventually ((h.input ht hd).open_.wickEval_vec e)] with ω hs hp
  obtain ⟨p,he⟩ := hs
  have k := hp p
  refine (((RBd.of_ball (.of_forall (bd_unrise d))).ap k).trans (by fgrow [])).congr ?_
  filter_upwards [he] with _ eq
  rw [eq,map_wickEval']
  congr 1
  funext i
  change rise _ (rise _ _) = _
  rw [rise_rise,neg_add_cancel,rise_zero]

end

section

omit [Freq] in
lemma rise_supp {d} {V : Set (Idx I)} {u : FSeq 3 I} (hu : Supported V u) :
    Supported V (rise d u) :=
  fun k hk => by rw [rise_apply,hu k hk,mul_zero]

omit [Freq] in
lemma band_of {r} {u : FSeq 3 I} (h : Supported (fball r) u) :
    Stencil.Band r u :=
  fun _ hk => h _ fun hi => hk.not_ge ((norm_le_brk _).trans (mem_fball.mp hi))

variable [MaskTheory] [Fintype I]

/-- Pay the same density for a spatial point evaluation. -/
lemma Ink.audience (h : Ink b (mask false) true F t)
    (hs : Ev (∀ v i, Supported (roof N) (F v i)))
    (ht : t.lo ≤ t.hi) {d} (hd : Regular t d) (x : Hy (V 3)) (j : Hy I) :
    Open b (mask false) (fun v i => vsynth (rise d (F v i)) x j)
      (N ^ t.price (d+1.5)) := by
  obtain ⟨w,g,hw,hg,he⟩ := h.envelope ht
  let W : Hy (FSeq 3 I) := fun k => ((height k ^ d * w k : ℝ) : ℂ)
  have o : OBall b 1 (fun k => W (k,j) * osc k x) (N ^ t.price (d+1.5)) := by
    refine ((density ht hw hd).pr (w := 1) j).dom fun k => ?_
    simpa only [norm_mul, norm_osc,mul_one,pr_apply] using Budget.Bound.rfl
  have m := hg.open_.pull (n := (mask false).prod (mask true))
    (fun l => (l.1,l.2,j))
    (.of_forall fun e => Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
    (.of_forall fun _ _ => rfl)
  refine ((m.test (MaskOBd.of_ball o).const).trans (by fgrow [])).congr ?_
  filter_upwards [he,hs] with _ e s
  funext v i
  have sy := (band_of (rise_supp (d:=d) (s v i))).pr j
  rw [vsynth_apply,synth_eq (summable_of_ne_finset_zero sy)]
  refine tsum_congr fun k => ?_
  rw [pr_apply, rise_apply, ← e,dress,diagOp_apply]
  simp only [W, Complex.ofReal_mul]
  ring

variable [WickTheory] [∀ [UIdx], Fintype L]

lemma Ink.showing (h : Ink subpow (mask false) true F t)
    (hs : Ev (∀ v i, Supported (roof N) (F v i)))
    (ht : t.lo ≤ t.hi) {d} (hd : Regular t d)
    (e : Holes L n) (j : Hy I) :
    ∀ᶠ (g : Family Dice) in odds, ∀ x : Hy (V 3), Ev (x ∈ Stencil.points 3 (N^2/2)) →
      ∀ p : Family P, ‖vsynth (rise d (wickEval e g (F p))) x j‖ ≲ₛ N ^ t.price (d+1.5) := by
  have net :
      ∀ᶠ u in gaussNet NoiseSlot (Real.log N) (V 3),
        ∀ p : Family P, ‖vsynth (rise d (wickEval e u.2 (F p))) u.1 j‖ ≲ₛ N ^ t.price (d+1.5) := by
    filter_upwards [gaussNet.of_bound_adaptive (Real.log N)
      (fun x g p => ‖vsynth (rise d (wickEval e g (F p))) x j‖)] with u hu
    apply hu
    filter_upwards [(h.audience hs ht hd u.1 j).wickEval e] with g hg
    intro p
    simp only [map_wickEval',wickEval_pi]
    have b : Real.log N ≲ₛ 1 := Freq.huge.log_subpow
    exact (hg p).trans (.mul_right .rfl (Budget.PowClosed.const n (by aprice [b])))
  have hs' : NetSize (Real.log N) (Stencil.points 3 (N^2/2)) := by
    refine NetSize.of_poly (by aprice []) (Stencil.points_poly _ ?_ ?_) <;> aprice []
  exact (gaussNet.all hs' net).filter_mono (gauss_le (by aprice []))

end

/-! ## Playing a frame -/

abbrev Strip (I : Type) := Toss → Hy (FSeq 3 I)

def run (c : Grade) (a : Frame c I) : Strip I :=
  fun ω => c.wick ω.dice (a ω)

abbrev sing (c : Grade) (a : Frame c I) : Shot (I → ℝ) :=
  fun ω => playReel (run c a ω)

abbrev lead (u : Stock I) : Strip I := fun ω => value ω.dice (u ω)
abbrev play (u : Stock I) : Shot (I → ℝ) := fun ω => playReel (lead u ω)

/-- Unit is our scalar channel. -/
abbrev Line := FSeq 3 Unit
abbrev solo (c : Grade) (a : Frame c Unit) : Shot ℝ :=
  fun ω => fun x => sing c a ω x ()

variable {c : Grade} {a : Frame c I}

lemma push_run (c : Grade) (a : Frame c I) (T : Hy (FOp 3 I J)) (ω : Toss) [UIdx] :
    run c (Signals.push T a) ω = T (run c a ω) :=
  (map_wickEval' ..).symm

namespace Packet

lemma sound (h : Packet S c a) :
    ∀ᶠ ω in S.hp, Ev (vflipConj (run c a ω) = run c a ω ∧ Supported (roof N) (run c a ω)) := by
  filter_upwards [h.shape] with ω ho
  filter_upwards [ho] with _ g
  unfold run Grade.wick
  constructor
  · rw [map_wickEval]; exact congrArg _ (funext fun i => (g i).1)
  · intro k hk; rw [wickEval_pi]
    have r : (fun i => a ω i k) = 0 := funext fun i => (g i).2 k hk
    rw [r,map_zero]

variable [Fintype I]

lemma quick (h : Packet S c a) : ∀ᶠ ω in S.hp, VQuick (run c a ω) :=
  h.sound.mono fun _ h => ⟨h.mono fun r => r.1, fun _ =>
    h.mono fun r => (band_of r.2).fin.fits _⟩

variable [MaskTheory] [WickTheory] {d : ℝ}

lemma bill (h : Packet S c a) (hd : Regular (toneLine c) d) :
    ∀ᶠ ω in S.hp,
      OBall (budget c) (vsob d) (run c a ω) (N ^ (toneLine c).price (d+1.5)) := by
  obtain ⟨_,_,f,s⟩ := h
  exact s.wick_bill f.white_ink (line_ok ..) hd c.slots

variable [Later]

lemma bound (h : Packet S c a) (hd : Regular (toneLine c) d) (j : Hy I) :
    ∀ᶠ ω in S.hp, ∀ x : Hy (V 3),
      ‖vsynth (rise d (run c a ω)) x j‖ ≲ₛ N ^ (toneLine c).price (d+1.5) := by
  obtain ⟨_,_,f,s⟩ := id h
  have k := (f.white_ink.mono (budget_le c)).showing f.supp (line_ok ..) hd c.slots j
  filter_upwards [h.sound, s, S.dice.eventually k] with ω ho hs hk
  obtain ⟨p,hp⟩ := hs
  have hb := ho.mono fun r => (band_of (rise_supp (d:=d) r.2)).pr j
  intro x
  refine Stencil.bound_synth (by aprice []) hb (fun y hy => ?_) x
  exact (Budget.Bound.of_ev_eq (by
    filter_upwards [hp] with _ e; rw [e]; rfl)).trans (hk _ hy p)

end Packet

lemma Packet.a_row [MaskTheory] [Fintype I] {a : Frame .a I} (h : Packet S .a a) :
    ∀ᶠ ω in S.hp, ∀ (x : Hy (V 3)) (j : Hy I),
      OBall sharp 1 (fun i => vsynth (a ω i) x j) 1 := by
  obtain ⟨_,_,f,s⟩ := h
  filter_upwards [s] with ω h
  obtain ⟨p,hp⟩ := h
  intro x j
  have k := MaskOBd.single_iff.mp ((f.white_ink.audience (t := lineA)
    f.supp le_rfl (d := 0) (.inl rfl) x j).fix p)
  simp only [rise_zero,priceA,zero_add, neg_add_cancel,Real.rpow_zero] at k
  exact k.congr (by filter_upwards [hp] with _ e; rw [e])

lemma play_sum (u : Stock I) (ω) [UIdx] :
    play u ω = ∑ c, sing c (fun ω => u ω c) ω := by
  rw [play,lead,value_apply,map_sum]
  rfl

lemma Pack.quick [Fintype I] {u : Stock I} (h : Pack S u) :
    ∀ᶠ ω in S.hp, VQuick (lead u ω) := by
  filter_upwards [eventually_all.mpr fun c => (h.packet c).sound] with ω ho
  refine ⟨?_,fun _ => ?_⟩ <;>
    filter_upwards [eventually_all.mpr ho] with _ g <;>
    rw [lead,value_apply]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => (g c).1
  · exact (band_of (supported_sum fun c _ => (g c).2)).fin.fits _

/-! ## Cost tables -/

section
omit [Freq]

def amp (c : Grade) : ℝ :=
  (toneLine c).fee + (1.5 - (toneLine c).center)

/-- Everyday Sobolev exponents, including `S.s - 1`. -/
lemma ordinary (c : Grade) {d : ℝ} (hd : -0.5 < d) :
    Regular (toneLine c) d ∧ (toneLine c).price (d+1.5) = d + amp c := by
  have cc : (toneLine c).center ≤ 1 := by
    cases c <;> norm_num [toneLine,line,white,lineA]
  have k : (toneLine c).center < d + 1.5 := by linarith
  refine ⟨.inr k.ne', ?_⟩
  rw [Rate.above (line_ok ..) k.le, (line_range _ _).2]
  unfold amp
  ring

lemma amp_le : amp c ≤ 0 ∧ (c ≠ .a → amp c ≤ -0.73) := by
  cases c <;> norm_num [amp,toneLine,line,white,lineA]

def weakGrade (c : Grade) := c = .w1 ∨ c = .w3 ∨ c = .w5

lemma weak_amp (hc : weakGrade c) : amp c ≤ -1.1 := by
  rcases hc with rfl|rfl|rfl <;> norm_num [amp,toneLine,line,white]

def lightAmp (c : Grade) := (toneLine c).price (-1+1.5)

lemma lighting (c : Grade) :
    Regular (toneLine c) (-1) ∧ lightAmp c ≤ -1 ∧
      (c ≠ .a → lightAmp c ≤ -1.73) := by
  cases c <;> norm_num [Regular,lightAmp,toneLine,line,white,lineA,Rate.price,max_def]

end

/-! ## Physical tools -/

/-- Put a scalar field on the Unit channel. -/
def mono : ℝ →L[ℝ] Unit → ℝ := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id _ _

def enter : (V 3 → ℝ) →ₗ[ℝ] V 3 → Unit → ℝ :=
  mono.toLinearMap.compLeft _

def exitField : (V 3 → Unit → ℝ) →ₗ[ℝ] V 3 → ℝ :=
  (LinearMap.proj ()).compLeft _

def strip : (V 3 → ℝ) →ₗ[ℝ] Line := reel.comp enter

def singLine : Line →ₗ[ℝ] V 3 → ℝ := exitField.comp playReel

omit [Freq] in
lemma exit_enter (f) : exitField (enter f) = f := rfl

omit [Freq] in
lemma enter_exit (f) : enter (exitField f) = f := rfl

omit [Freq] in
lemma strip_replay [Harmony] {u : Hy Line} (h : VQuick u) :
    Ev (strip (singLine u) = u) := h.replay

omit [Freq] in
lemma sing_strip [Harmony] [TorBoxAPI] {f : Stage ℝ} (h : Smooth f) :
    Ev (singLine (strip f) = f) :=
  (h.map mono).play_reel.mono (fun e => congrArg exitField e)

omit [Freq] in
lemma sob_strip {d : ℝ} {f : Stage ℝ} {r : Hy ℝ} (h : Sob b.Bound d f r) :
    OBall b (vsob d) (strip f) r := (h.map mono).reel

omit [Freq] in
lemma of_strip [Harmony] [TorBoxAPI] {d : ℝ} {f : Stage ℝ} {r : Hy ℝ} (h : Smooth f)
    (g : OBall b (vsob d) (strip f) r) :
    Sob b.Bound d f r :=
  (((h.map mono).vquick.sob g).congr (h.map mono).play_reel).map (ContinuousLinearMap.proj ())

section
omit [Freq]
variable [Harmony] [TorBoxAPI]

lemma reel_wind [Fintype I] {f : Stage (I → ℝ)} (h : Smooth f) (d : ℝ) :
    Ev (reel (wind d f) = rise d (reel f)) := by
  filter_upwards [h.channel_wind d] with _ e
  funext k
  exact congrFun (e (ContinuousLinearMap.proj k.2)) k.1

lemma wind_play [Fintype I] {u : Hy (FSeq 3 I)} (h : VQuick u) (d : ℝ) :
    Ev (wind d (playReel u) = playReel (rise d u)) := by
  filter_upwards [reel_wind h.smooth d,(h.smooth.wind d).play_reel,h.replay] with _ e r p
  rw [p] at e
  exact r.symm.trans (congrArg playReel e)

lemma strip_wind {f : Stage ℝ} (h : Smooth f) (d : ℝ) :
    Ev (strip (wind d f) = rise d (strip f)) := by
  filter_upwards [h.channel_wind d] with _ e
  funext k
  exact congrFun (e (ContinuousLinearMap.id ℝ ℝ)) k.1

end

lemma charge_wide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TorBoxAPI] {u : Stage E} (h : Active u 1)
    {d : ℝ} (hp : ∀ x : Hy (V 3), ‖u x‖ ≲ₛ N ^ d) : Wide u (N ^ d) :=
  ⟨h.improve (GBound.tor_of_eval h.smooth.per h.smooth.cont hp) (by aprice []), hp⟩

lemma save [Later] {D : Hy Type} {p : Family (Gauge D)} {v : Family D} {A B : Hy ℝ}
    (h : GBound subpow.Bound p v A) (g : A ≺ₛ B) : GBound sharp.Bound p v B := by
  have k : GBound subpow.Little p v B := h.trans_rel (.inr g)
  exact (k.little_mono sharp_le).bound

/-! ## Physical amplitudes -/

section
variable [Fintype I]
variable [MaskTheory] [WickTheory] [Harmony] [Later]

namespace Packet

lemma sob (h : Packet S c a) {d : ℝ} (hd : -0.5 < d) :
    ∀ᶠ ω in S.hp, Sob subpow.Bound d (sing c a ω) (N ^ (d + amp c)) := by
  obtain ⟨r,e⟩ := ordinary c hd
  rw [← e]
  filter_upwards [h.bill r,h.quick] with ω g q
  exact q.sob (g.mono (budget_le c))

lemma active (h : Packet S c a) :
    ∀ᶠ ω in S.hp, Active (sing c a ω) 1 := by
  have k := eventually_countable_forall.mpr fun j : ℕ =>
    h.sob (d := j) (by have := Nat.cast_nonneg (α:=ℝ) j; linarith)
  filter_upwards [k] with ω g j
  exact (g j).trans (by aprice [(amp_le (c:=c)).1])

/-- Secondary packets are already cheap at reduced Sobolev order. -/
lemma minor_paid (hc : c ≠ .a) (h : Packet S c a) :
    ∀ᶠ ω in S.hp, Paid (S.s - 1) (sing c a ω) := by
  filter_upwards [h.active,h.sob (d := S.s - 1) (by linarith only [S.lower])] with ω hx hb
  exact ⟨hx,save hb (by aprice [S.upper,amp_le.2 hc])⟩

variable [TorBoxAPI]

lemma amplitude (h : Packet S c a) :
    ∀ᶠ ω in S.hp, Wide (sing c a ω) (N ^ amp c) := by
  obtain ⟨r,e⟩ := ordinary c (d := 0) (by norm_num)
  have k := eventually_all.mpr fun j : I => h.bound r j
  rw [e] at k
  simp only [rise_zero,zero_add] at k
  filter_upwards [h.active,k] with ω g b
  refine Wide.pi (fun j => charge_wide (g.map (ContinuousLinearMap.proj j)) (fun x => ?_))
  exact (subpow.of_bound (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (Complex.abs_re_le_norm _)))).trans (b j x)

lemma light (h : Packet S c a) :
    ∀ᶠ ω in S.hp, Wide (lighter (sing c a ω)) (N ^ lightAmp c) := by
  have k := eventually_all.mpr fun j : I => h.bound (lighting c).1 j
  filter_upwards [h.active,h.quick,k] with ω g q b
  refine Wide.pi (fun j => charge_wide (g.lighter.map (ContinuousLinearMap.proj j))
    (fun x => ?_))
  refine (subpow.of_bound (Bound.of_le (.of_forall (norm_nonneg _)) ?_)).trans (b j x)
  filter_upwards [wind_play q (-1)] with _ e
  change ‖wind (-1) (playReel _) x j‖ ≤ _
  rw [e]
  exact Complex.abs_re_le_norm _

end Packet

end

/-! ## The soft remainder and the blur

A display is a field covered by a pack up to a soft-shape, sharp-bill
remainder. This is a convenient intermediary for the end-chart rule.
A veil restricts this further: only Z and V¹ packets.
-/

/-- Act field-wise. -/
def acts {E G : Type} [AddZeroClass E] [AddZeroClass G] (T : Hy ((V 3 → E) →+ V 3 → G)) : Shot E →+ Shot G where
  toFun y := fun ω => T (y ω)
  map_zero' := by funext ω i; exact map_zero T
  map_add' y z := by funext ω i; exact map_add T (y ω) (z ω)

variable {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
variable [NormedSpace ℝ E] [NormedSpace ℝ G]

def up := acts enter.toAddMonoidHom
def down := acts exitField.toAddMonoidHom

lemma down_up (y) : down (up y) = y := rfl
lemma up_down (y) : up (down y) = y := rfl

/-- One turn of smoothing. -/
def glint [FiniteDimensional ℝ E] : Shot E →+ Shot E :=
  acts lighter.toAddMonoidHom

def Dues (S : Session) (d : ℝ) (y : Shot E) : Prop :=
  ∀ᶠ ω in S.hp, Paid d (y ω)

namespace Dues
variable {d : ℝ} {y z : Shot E}

lemma congr (h : Dues S d y) (k : ∀ᶠ ω in S.hp, Ev (y ω = z ω)) :
    Dues S d z := (h.and k).mono (fun _ h => h.1.congr h.2)

lemma zero : Dues S d (0 : Shot E) := .of_forall fun _ => Paid.zero

lemma add (h : Dues S d y) (k : Dues S d z) : Dues S d (y + z) :=
  (h.and k).mono (fun _ h => h.1.add h.2)

lemma neg (h : Dues S d y) : Dues S d (-y) := h.mono (fun _ h => h.neg)

lemma sub (h : Dues S d y) (k : Dues S d z) : Dues S d (y - z) :=
  (h.and k).mono (fun _ h => h.1.sub h.2)

lemma sum {s : Finset I} {f : I → Shot E} (h : ∀ i ∈ s, Dues S d (f i)) :
    Dues S d (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma lower (h : Dues S d y) {d'} (g : d' ≤ d) : Dues S d' y :=
  h.mono (fun _ h => h.lower g)

protected lemma up {y : Shot ℝ} (h : Dues S d y) : Dues S d (up y) :=
  h.mono (fun _ h => h.map mono)

protected lemma down {y : Shot (Unit → ℝ)} (h : Dues S d y) : Dues S d (down y) :=
  h.mono (fun _ h => h.map (ContinuousLinearMap.proj ()))

protected lemma glint [TorBoxAPI] [Harmony] [FiniteDimensional ℝ E]
    (h : Dues S (d-1) y) : Dues S d (glint y) := by
  filter_upwards [h] with ω h
  exact h.lighter.lower (by linarith)

end Dues

def slot (u : Stock I) (c : Grade) : Frame c I := fun ω => u ω c
def song (u : Stock I) (c) := sing c (slot u c)

lemma sing_zero (c) : sing c (I:=I) 0 = 0 := by
  funext ω i
  change playReel (c.wick ω.dice 0) = 0
  rw [map_zero,map_zero]

lemma play_zero : play (I:=I) 0 = 0 := by
  funext ω i
  change playReel (value ω.dice 0) = 0
  rw [map_zero,map_zero]

lemma play_add (u v : Stock I) : play (u+v) = play u + play v := by
  funext ω i
  change playReel (value ω.dice (u ω + v ω)) = _
  rw [map_add,map_add]; rfl

lemma play_neg (u : Stock I) : play (-u) = -play u := by
  funext ω i
  change playReel (value ω.dice (-u ω)) = _
  rw [map_neg,map_neg]; rfl

lemma play_as (u : Stock I) : play u = ∑ c, song u c := by
  funext ω i
  simp only [Finset.sum_apply]
  exact play_sum ..

/-- A pack not touching main coefficient or insertions. -/
def Quiet (u : Stock I) := ∀ c, c ≠ .z → c ≠ .v1 → slot u c = 0

variable {u v : Stock I}

namespace Quiet

lemma zero : Quiet (I:=I) 0 := fun _ _ _ => rfl

lemma add (h : Quiet u) (k : Quiet v) : Quiet (u+v) := by
  intro c b d
  change slot u c + slot v c = 0
  rw [h c b d,k c b d,add_zero]

lemma neg (h : Quiet u) : Quiet (-u) := by
  intro c b d
  change -slot u c = 0
  rw [h c b d,neg_zero]

lemma silent (h : Quiet u) (c) (b : c ≠ .z) (d : c ≠ .v1) :
    song u c = 0 := by rw [song,h c b d,sing_zero]

lemma at_slot (h : Quiet u) (ω : Toss) [UIdx] (c) (b : c ≠ .z) (d : c ≠ .v1) :
    u ω c = 0 := by
  change slot u c ω = _
  rw [h c b d]; rfl

end Quiet

/-- Display a field by a pack, up to a remainder. -/
structure Display (S : Session) [Fintype I] (u : Stock I) (y : Shot (I → ℝ)) : Prop
    extends Pack S u where
  owed : Dues S S.s (y - play u)

/-- Veiled difference. -/
def Veil (S : Session) [Fintype I] (y : Shot (I → ℝ)) :=
  ∃ u, Quiet u ∧ Display S u y

def Blur (S : Session) (y : Shot ℝ) := Veil S (up y)

section
variable [MaskTheory]

lemma Pack.zero : Pack (I:=I) S 0 := ⟨fun _ => Packet.zero,Thin.zero⟩

lemma Pack.add (h : Pack S u) (k : Pack S v) : Pack S (u+v) :=
  ⟨fun c => (h.packet c).add (k.packet c),h.thin.add k.thin⟩

lemma Pack.neg (h : Pack S u) : Pack S (-u) := ⟨fun c => (h.packet c).neg,h.thin.neg⟩

end

section
variable [Fintype I] {y z : Shot (I → ℝ)}

lemma Pack.display (h : Pack S u) : Display S u (play u) where
  toPack := h
  owed := by rw [sub_self]; exact Dues.zero

namespace Display

lemma congr (h : Display S u y) (e : ∀ᶠ ω in S.hp, Ev (y ω = z ω)) :
    Display S u z where
  toPack := h.toPack
  owed := h.owed.congr (e.mono fun _ he => he.mono fun h => congrArg (· - _) h)

lemma offset (h : Display S u y) (k : Dues S S.s (z-y)) :
    Display S u z where
  toPack := h.toPack
  owed := sub_add_sub_cancel z y (play u) ▸ k.add h.owed

variable [MaskTheory]

lemma paid (k : Dues S S.s y) : Display S 0 y :=
  ⟨Pack.zero, by rwa [play_zero, sub_zero]⟩

lemma add (h : Display S u y) (k : Display S v z) :
    Display S (u+v) (y+z) where
  toPack := h.toPack.add k.toPack
  owed := by rw [play_add,add_sub_add_comm]; exact h.owed.add k.owed

lemma neg (h : Display S u y) : Display S (-u) (-y) where
  toPack := h.toPack.neg
  owed := by
    rw [play_neg]
    convert h.owed.neg using 1
    abel

end Display

namespace Veil

lemma congr (h : Veil S y) (e : ∀ᶠ ω in S.hp, Ev (y ω = z ω)) :
    Veil S z :=
  let ⟨_,q,d⟩ := h
  ⟨_,q,d.congr e⟩

variable [MaskTheory]

lemma paid (k : Dues S S.s y) : Veil S y := ⟨_,Quiet.zero,.paid k⟩
lemma zero : Veil (I:=I) S 0 := .paid .zero

lemma add (h : Veil S y) (k : Veil S z) : Veil S (y+z) :=
  let ⟨_,q,d⟩ := h
  let ⟨_,r,p⟩ := k
  ⟨_,q.add r,d.add p⟩

lemma neg (h : Veil S y) : Veil S (-y) :=
  let ⟨_,q,d⟩ := h
  ⟨_,q.neg,d.neg⟩

lemma sub (h : Veil S y) (k : Veil S z) : Veil S (y-z) :=
  sub_eq_add_neg y z ▸ h.add k.neg

lemma sum {s : Finset J} {f : J → Shot (I → ℝ)} (h : ∀ i ∈ s, Veil S (f i)) :
    Veil S (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Veil
end

namespace Blur
variable {y z : Shot ℝ}

lemma congr (h : Blur S y) (e : ∀ᶠ ω in S.hp, Ev (y ω = z ω)) :
    Blur S z :=
  Veil.congr h (e.mono fun _ he => he.mono fun g => congrArg enter g)

variable [MaskTheory]

lemma paid (k : Dues S S.s y) : Blur S y := Veil.paid k.up
lemma zero : Blur S 0 := .paid .zero
lemma add (h : Blur S y) (k : Blur S z) : Blur S (y+z) := Veil.add h k
lemma neg (h : Blur S y) : Blur S (-y) := Veil.neg h
lemma sub (h : Blur S y) (k : Blur S z) : Blur S (y-z) := Veil.sub h k

lemma sum {s : Finset J} {f : J → Shot ℝ} (h : ∀ i ∈ s, Blur S (f i)) :
    Blur S (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Blur

/-! ## Single-grade charges -/

lemma single (c : Grade) (a : Frame c I) :
    ∃ u : Stock I, slot u c = a ∧ ∀ d, d ≠ c → slot u d = 0 := by
  classical
  refine ⟨fun ω => Pi.single c (a ω), ?_,fun d h => ?_⟩ <;>
    funext ω i <;> simp [slot, *]

lemma one_song (c : Grade) (hs : ∀ d, d ≠ c → slot u d = 0) :
    play u = sing c (slot u c) := by
  rw [play_as, Finset.sum_eq_single c]
  · rfl
  · intro d _ h; rw [song,hs d h,sing_zero]
  · simp

section
variable [MaskTheory] [Fintype I]

lemma Packet.veil_z {a : Frame .z I} (h : Packet S .z a) : Veil S (sing .z a) := by
  obtain ⟨u,rfl,hs⟩ := single .z a
  rw [← one_song _ hs]
  refine ⟨u,fun d hd _ => hs d hd,Pack.display ⟨?_,?_⟩⟩
  · intro d
    change Packet _ _ (slot u d)
    by_cases hd : d = .z
    · subst d; exact h
    · rw [hs d hd]; exact Packet.zero
  · change Thin _ (slot u .v1)
    rw [hs _ (by decide)]; exact Thin.zero

lemma Packet.veil_v {a : Frame .v1 I} (h : Packet S .v1 a) (k : Thin S a) :
    Veil S (sing .v1 a) := by
  obtain ⟨u,rfl,hs⟩ := single .v1 a
  rw [← one_song _ hs]
  refine ⟨u,fun d _ hd => hs d hd,Pack.display ⟨?_,k⟩⟩
  intro d
  change Packet _ _ (slot u d)
  by_cases hd : d = .v1
  · subst d; exact h
  · rw [hs d hd]; exact Packet.zero

lemma Packet.blur_z {a : Frame .z Unit} (h : Packet S .z a) : Blur S (solo .z a) :=
  h.veil_z

lemma Packet.blur_v {a : Frame .v1 Unit} (h : Packet S .v1 a) (k : Thin S a) :
    Blur S (solo .v1 a) := h.veil_v k

/-! ## Display estimates -/

variable [Harmony] [Later] [WickTheory]

lemma Veil.thin {y : Shot (I → ℝ)} (h : Veil S y) : Dues S (S.s-1) y := by
  obtain ⟨u,q,d⟩ := h
  suffices Dues S (S.s-1) (play u) from sub_add_cancel y (play u) ▸
    (d.owed.lower (by linarith)).add this
  rw [play_as]
  refine Dues.sum fun c _ => ?_
  by_cases e : c = .a
  · subst c; rw [q.silent _ (by decide) (by decide)]; exact Dues.zero
  exact (d.packet c).minor_paid e

lemma Blur.thin {y : Shot ℝ} (h : Blur S y) : Dues S (S.s-1) y :=
  (Veil.thin h).down

variable [TorBoxAPI]

section
omit [MaskTheory] [WickTheory]
variable [FiniteDimensional ℝ E] {v : Stage E} {s : ℝ}

lemma dues_light (h : Paid s v) (hs : 1/2 < s) :
    Wide (lighter v) N⁻¹ :=
  ⟨(h.small_active (by linarith)).lighter,
    fun x => (h.lighter.bill.mono sharp_le).tor_eval (by norm_num; linarith) x⟩

end

lemma Display.wide {y : Shot (I → ℝ)} (d : Display S u y) :
    ∀ᶠ ω in S.hp, Wide (y ω) 1 ∧ Wide (lighter (y ω)) N⁻¹ := by
  filter_upwards [d.owed,eventually_all.mpr fun c => (d.packet c).amplitude,
    eventually_all.mpr fun c => (d.packet c).light] with ω hr ha hb
  have g : Wide (play u ω) 1 := by
    simp only [play_sum]
    exact Wide.sum (fun c _ => (ha c).trans (by aprice [(amp_le (c:=c)).1]))
  have k : Wide (lighter (play u ω)) N⁻¹ := by
    simp only [play_sum,map_sum]
    exact Wide.sum (fun c _ => (hb c).trans (by aprice [(lighting c).2.1]))
  change Paid _ (y ω - play u ω) at hr
  have s : 1/2 < S.s := by linarith only [S.lower]
  constructor
  · simpa only [sub_add_cancel] using (hr.wide s).add g
  · simpa only [map_sub, sub_add_cancel] using (dues_light hr s).add k

omit [WickTheory] [TorBoxAPI] in
lemma Display.ready {y : Shot (I → ℝ)} (d : Display S u y)
    {q : Spect I} (hp : Proper S q u) : Ready S q (fun ω => reel (y ω)) := by
  apply hp.ready
  filter_upwards [d.owed,d.toPack.quick] with ω h k
  refine h.bill.reel.congr ?_
  filter_upwards [k.replay] with _ e
  change reel (y ω - playReel (lead u ω)) = _
  rw [map_sub,e]

end

/-! ## Scalar cast -/

omit [Freq] in
lemma light_exit (f) : lighter (exitField f) = exitField (lighter f) :=
  lighter_map (ContinuousLinearMap.proj ()) f

abbrev Cast (S : Session) (u : Stock Unit) (y : Shot ℝ) :=
  Display S u (up y)

abbrev part (u : Stock Unit) (c : Grade) := solo c (slot u c)

def coda (u : Stock Unit) (y : Shot ℝ) := y - ∑ c, part u c

lemma coda_add (u : Stock Unit) (y : Shot ℝ) :
    coda u y + ∑ c, part u c = y := sub_add_cancel ..

namespace Cast
variable {u : Stock Unit} {y : Shot ℝ}

lemma bounds [WickTheory] [TorBoxAPI] [Harmony] [MaskTheory] [Later]
    (d : Cast S u y) :
    ∀ᶠ ω in S.hp, Wide (y ω) 1 ∧ Wide (lighter (y ω)) N⁻¹ := by
  filter_upwards [d.wide] with ω g
  exact ⟨g.1.map (ContinuousLinearMap.proj ()),
    (g.2.map (ContinuousLinearMap.proj ())).congr
      (.of_forall (light_exit _).symm)⟩

lemma dues (d : Cast S u y) : Dues S S.s (coda u y) := by
  have h := d.owed.down
  rw [map_sub,play_as,map_sum] at h
  exact h

end Cast

/-! ## Playback through a machine

Only operator bounds and reality are needed here; stability of covariance
matching will be addressed separately.
-/

omit [Freq] in
abbrev Mirror (T : FOp 3 I J) :=
  ∀ u, vflipConj u = u → vflipConj (T u) = T u

structure Machine (s : ℝ) (T : Hy (FOp 3 I J)) : Prop where
  bd (d : ℝ) : OBd sharp (vsob (d+s)) (vsob d) T 1
  real : Ev (Mirror T)

/-- Roof projection. -/
abbrev trim : Hy (FOp 3 I I) := projOp (roof N)

abbrev clipped (T : Hy (FOp 3 I J)) : Hy (FOp 3 I J) := trim.comp T

def action (T : FOp 3 I J) : (V 3 → I → ℝ) →ₗ[ℝ] V 3 → J → ℝ :=
  playReel.comp ((T.restrictScalars ℝ).comp reel)

def send (T : Hy (FOp 3 I J)) : Shot (I → ℝ) →+ Shot (J → ℝ) :=
  acts (action T).toAddMonoidHom

def relay (T : Hy (FOp 3 I J)) (u : Stock I) : Stock J :=
  fun ω => fun c i => T (u ω c i)

omit [Freq] in
lemma mirror_proj (r : ℝ) : Mirror (I:=I) (projOp (fball r)) := by
  classical
  intro u hu
  funext k
  rw [vflipConj_apply]
  have h := congrFun hu k
  rw [vflipConj_apply] at h
  simp only [projOp_apply,mem_fball,freq_neg,brk_neg]
  split <;> simp [h]

lemma trimmer : Machine 0 (I:=I) trim where
  bd d := by rw [add_zero]; exact oBd_projOp ..
  real := .of_forall (mirror_proj _)

variable {T : Hy (FOp 3 I J)} {s : ℝ}

namespace Machine
open scoped FilterAll
variable (h : Machine s T)
include h

lemma clip : Machine s (clipped T) where
  bd d := ((oBd_projOp ..).comp (h.bd d)).trans (by fgrow [])
  real := h.real.mono fun g _ hu => mirror_proj _ _ (g _ hu)

lemma motion : Motion s (clipped T) where
  bd := h.clip.bd
  real := h.clip.real.mono fun g u _ => g u
  supp := .of_forall fun _ _ => supported_projOp _ _

omit [Freq] in
lemma weaken {s'} (hs : s ≤ s') : Machine s' T where
  real := h.real
  bd d := (h.bd d).wmono_ev (.of_forall (vsob_mono (by linarith))) (.of_forall le_rfl)

omit [Freq] in
lemma quick {q : Hy (FSeq 3 I)} (k : VQuick q) : VQuick (T q) where
  flip := filter_all _ => (¡h.real) q ¡k.flip
  fits d := by
    obtain ⟨_,a,_⟩ := h.bd d
    filter_upwards [a,k.fits (d+s)] with _ r p
    obtain ⟨_,p⟩ := p
    exact (Bd.ap r p).fits

variable [Fintype I] [Fintype J] [Harmony] [TorBoxAPI]
variable {f : Stage (I → ℝ)}

omit [Freq] in
lemma smooth (g : Smooth f) : Smooth (action T f) :=
  (h.quick g.vquick).smooth

omit [Freq] in
lemma replay (g : Smooth f) : Ev (reel (action T f) = T (reel f)) :=
  (h.quick g.vquick).replay

variable [Later]

lemma active (hs : s ≤ 0) (k : Active f 1) : Active (action T f) 1 := by
  intro i
  have b := (h.weaken hs).bd i
  rw [add_zero] at b
  exact (h.quick k.smooth.vquick).sob
    (((b.mono sharp_le).ap (k i).reel).trans (by fgrow []))

lemma paid (hs : s ≤ 0) {d} (k : Paid (d+s) f) : Paid d (action T f) :=
  ⟨h.active hs k.active,(h.quick k.active.smooth.vquick).sob
    (((h.bd d).ap k.bill.reel).trans (by fgrow []))⟩

lemma dues (hs : s ≤ 0) {d} {y : Shot (I → ℝ)} (k : Dues S (d+s) y) :
    Dues S d (send T y) :=
  k.mono (fun _ k => h.paid hs k)

end Machine

/-! ## Trimming

We only need bills through Sobolev order one; for the spill over the
roof we can always save four orders.
-/

set_option backward.isDefEq.respectTransparency.types false in
lemma spill_bd (d : ℝ) :
    OBd sharp (vsob (d+4)) (vsob d) (trim (I:=I) - LinearMap.id)
      (N ^ (-8 : ℝ)) := by
  classical
  let w : Hy (FSeq 3 I) := fun k => if height k ≤ N^2/2 then 0 else -1
  have e : Ev (diagOp w = trim - LinearMap.id) := by
    refine .of_forall (LinearMap.ext fun _ => funext fun k => ?_)
    simp only [LinearMap.sub_apply, Pi.sub_apply,LinearMap.id_apply,
      trim, roof, projOp_apply, mem_fball,diagOp_apply,w,height]
    split <;> simp
  refine (rBd_diagOp ?_).congr e
  intro k
  change height k ^ d * ‖w k‖ ≲[sharp] N ^ (-8 : ℝ) * height k ^ (d+4)
  have h : Ev (‖w k‖ = 0 ∨ (N^2/2 < height k ∧ ‖w k‖ = 1)) := by
    refine .of_forall ?_
    intro
    simp only [w]
    split
    · simp
    · rename_i he; exact .inr ⟨not_le.mp he,by simp⟩
  aprice [h]

section
variable [Fintype I] [Later] {f : Stage (I → ℝ)}

lemma outside (h : Active f 1) :
    OBall sharp (vsob 1) (reel f - trim (reel f)) N⁻¹ := by
  have k := ((spill_bd 1).mono sharp_le).ap
    (h.sob (by norm_num : (0:ℝ) ≤ 1+4)).reel
  refine (save k.neg (by aprice [])).congr ?_
  exact .of_forall (neg_sub ..)

variable [TorBoxAPI] [Harmony]

lemma spill (h : Active f 1) : Paid 1 (f - action trim f) := by
  have ha := h.sub (trimmer.active le_rfl h)
  refine ⟨ha,Sob.of_reel ha.smooth.per ha.smooth.cont ((outside h).congr ?_)⟩
  filter_upwards [trimmer.replay h.smooth] with _ e
  rw [map_sub,e]

variable [Fintype J]

lemma Machine.spill (m : Machine s T) (hs : s ≤ 0) {y : Shot (I → ℝ)}
    (h : ∀ᶠ ω in S.hp, Active (y ω) 1) :
    Dues S S.s (send T y - send (clipped T) y) := by
  filter_upwards [h] with ω h
  refine ((Signals.spill (m.active hs h)).lower (by linarith only [S.upper])).congr ?_
  filter_upwards [m.replay h.smooth] with _ e
  change _ - playReel (trim (reel (action T _))) = _
  rw [e]; rfl

end

/-! ## Sending displays -/

lemma Quiet.relay (h : Quiet u) (T : Hy (FOp 3 I J)) : Quiet (relay T u) := by
  intro c e b
  funext ω i k
  change T (u ω c k) = 0
  rw [h.at_slot ω c e b]; exact map_zero _

variable [Fintype I] [Fintype J] [Later] [Harmony]
variable {y : Shot (I → ℝ)}

omit [Fintype J] [Later] in
lemma Pack.send_play (h : Pack S u) (T : Hy (FOp 3 I J)) :
    ∀ᶠ ω in S.hp, Ev (send T (play u) ω = play (relay T u) ω) := by
  filter_upwards [h.quick] with ω h
  filter_upwards [h.replay] with _ e
  change playReel (T (reel (playReel (lead _ _)))) = _
  rw [e]
  exact congrArg playReel (map_value (T.restrictScalars ℝ) ω.dice (u ω))

omit [Fintype J] [Later] in
lemma Packet.send_sing (h : Packet S c a) (T : Hy (FOp 3 I J)) :
    ∀ᶠ ω in S.hp, Ev (sing c (Signals.push T a) ω = send T (sing c a) ω) := by
  filter_upwards [h.quick] with ω h
  filter_upwards [h.replay] with _ e
  change playReel (run c (Signals.push T a) ω) = playReel (T (reel (playReel (run c a ω))))
  rw [e,push_run]

variable [TorBoxAPI] [MaskTheory] [WickTheory]

lemma Display.send (h : Display S u y) (m : Machine 0 T) :
    Display S (relay (clipped T) u) (send T y) := by
  have d : Display S (relay (clipped T) u) (Signals.send (clipped T) y) := by
    refine ⟨h.toPack.push m.motion, ?_⟩
    refine (m.clip.dues le_rfl (h.owed.lower (by linarith))).congr ?_
    rw [map_sub]
    exact (h.toPack.send_play _).mono fun _ k => k.mono fun g => congrArg (_ - ·) g
  exact d.offset (m.spill le_rfl (h.wide.mono fun _ k => k.1.active))

lemma Veil.send (h : Veil S y) (m : Machine 0 T) : Veil S (send T y) :=
  let ⟨_,q,d⟩ := h
  ⟨_,q.relay _,d.send m⟩

/-- One order down, an arbitrary pack can be veiled:
    A turns to V¹; every secondary packet is paid. -/
lemma Packet.fade (h : Packet S c a) (m : Machine (-1) T) :
    Veil S (send T (sing c a)) := by
  by_cases e : c = .a
  · subst c
    have k := (down_packet h m.motion).veil_v (down_thin h m.motion)
    have b : Veil S (send (clipped T) (sing .a a)) :=
      k.congr (h.send_sing (clipped T))
    simpa only [sub_add_cancel] using (Veil.paid (m.spill (by norm_num) h.active)).add b
  · exact Veil.paid (m.dues (by norm_num) (h.minor_paid e))

lemma Pack.fade (h : Pack S u) (m : Machine (-1) T) :
    Veil S (send T (play u)) := by
  rw [play_as,map_sum]
  exact Veil.sum fun c _ => (h.packet c).fade m

/-! ## Assembling veils -/

def embed (i : I) : FOp 3 Unit I := (inj i).comp (pr ())

omit [Freq] [Later] [Harmony] [TorBoxAPI] [MaskTheory] [WickTheory] [Fintype I] in
lemma embed_machine (i : I) : Machine 0 (embed i) where
  bd d := by
    rw [add_zero]
    exact ((oBd_inj (sob d) i).comp (oBd_pr _ ())).trans (by ugrow [])
  real := .of_forall (by
    intro _ u hu
    funext k
    have h := congrFun hu (k.1,())
    rw [vflipConj_apply] at *
    simp only [embed,LinearMap.comp_apply,inj_apply,pr_apply,map_mul]
    change conj (Micro.unit i k.2) * conj (u (-k.1,())) = _
    rw [h]
    by_cases e : k.2 = i <;> simp [e])

omit [Freq] [Later] [Harmony] [TorBoxAPI] [MaskTheory] [WickTheory] in
lemma embed_sum (f : V 3 → I → ℝ) :
    (∑ i, action (embed i) (enter (fun x => f x i))) = playReel (reel f) := by
  change ∑ i, playReel (inj i (pr i (reel f))) = _
  rw [← map_sum,sum_inj_pr]

lemma Blur.smooth {y : Shot ℝ} (h : Blur S y) : ∀ᶠ ω in S.hp, Smooth (y ω) :=
  h.thin.mono fun _ k => k.active.smooth

lemma veil_pi (h : ∀ i, Blur S (fun ω => fun x => y ω x i)) : Veil S y := by
  have g : Veil S (∑ i, send (embed i) (up (fun ω => fun x => y ω x i))) :=
    Veil.sum fun i _ => Veil.send (h i) (embed_machine i)
  refine g.congr ?_
  filter_upwards [eventually_all.mpr fun i => (h i).smooth] with ω k
  filter_upwards [(Smooth.pi k).play_reel] with _ e
  simp only [Finset.sum_apply]
  exact (embed_sum _).trans e

end

/-! ## Pair tests needed for nonlinear calculations

The pair arguments will supply these bills via `Checkout`; thus we
can do the product calculations independently.
-/

/-- Convolution, writing the sum over the first input mode. -/
def join : Line →ₗ[ℂ] Line →ₗ[ℂ] Line :=
  LinearMap.compr₂ (convOp.flip.compl₁₂ (pr ()) (pr ())) (inj ())

lemma join_apply (a b : Line) (p : Idx Unit) :
    join a b p = convOp (pr () b) (pr () a) p.1 := by
  change inj () _ p = _
  rw [inj_apply]
  simp

lemma join_pr (a b : Line) :
    pr () (join a b) = convOp (pr () b) (pr () a) :=
  funext fun _ => join_apply ..

lemma join_eq (a b : Line) (p : Idx Unit) :
    join a b p = freqSum (fun l => b (p.1-l,()) * a (l,())) := by
  rw [join_apply,convOp_eq,scalarK_apply]
  rfl

lemma pr_ext {a b : Line} (h : pr () a = pr () b) : a = b :=
  funext fun p => congrFun h p.1

lemma join_comm {a : Line} (ha : FinSupp a) (b : Line) :
    join a b = join b a := by
  apply pr_ext
  rw [join_pr, join_pr,(ha.pr ()).conv_comm]

lemma join_real (a b : Line) :
    vflipConj (join a b) = join (vflipConj a) (vflipConj b) := by
  apply pr_ext
  rw [pr_vflipConj,join_pr,join_pr,pr_vflipConj,pr_vflipConj,flipConj_convOp]

attribute [irreducible] join

lemma strip_pr (f) : pr () (strip f) = analyze (fun x => (f x : ℂ)) := rfl

lemma strip_mul {f g : Stage ℝ} (hf : Smooth f) (hg : Smooth g) :
    Ev (strip (f*g) = join (strip f) (strip g)) := by
  filter_upwards [hf.cont,hg.cont] with _ hf hg
  apply pr_ext
  have cf : Continuous (fun x => (f x : ℂ)) := Complex.continuous_ofReal.comp hf
  have cg : Continuous (fun x => (g x : ℂ)) := Complex.continuous_ofReal.comp hg
  rw [join_pr,strip_pr,strip_pr,strip_pr,← mulOp_eq,
    mulOp_analyze (memLp_tvol cg _) (memLp_tvol cf _)]
  nth_rw 1 [mul_comm]
  exact congrArg analyze (funext fun _ => Complex.ofReal_mul ..)

/-- The complete tie. -/
def tie {I : Type} [Fintype I] (a b : I → Line) :=
  ∑ i, join (a i) (b i)

variable [Freq]

abbrev voice (u : Stock Unit) : Frame .a Unit := slot u .a
abbrev humOne (u : Stock Unit) (ω : Toss) : Family (NoiseSlot → Line) :=
  hSingle ω.dice (u ω)

abbrev Bill (d : ℝ) (x : Hy Line) := OBall sharp (vsob d) x N⁻¹

/-- Pair prices needed besides packet prices. Means, heavy before
gain or light after gain; and two special contributions from
contracting the first noise. -/
structure Checkout (S : Session) (u v : Stock Unit) (τ : Stage ℝ) : Prop where
  macro_fee : Macro τ 1
  heavy : ∀ᶠ ω in S.hp, Bill 0 (tie (voice u ω) (voice v ω) - strip τ)
  light : ∀ᶠ ω in S.hp, Bill S.s (tie (voice u ω) (fun i => rise (-1) (voice v ω i)))
  insert : ∀ᶠ ω in S.hp, Bill 0
    (tie (voice u ω) (humOne v ω) + tie (voice v ω) (humOne u ω))

lemma quiet_checkout {v : Stock Unit} (h : Quiet v) (S : Session) (u : Stock Unit) :
    Checkout S u v 0 := by
  have z : voice v = 0 := h _ (by decide) (by decide)
  have k (ω : Toss) [UIdx] : humOne v ω = 0 := by
    funext i
    simp only [humOne,hSingle,h.at_slot ω .h1 (by decide) (by decide),
      h.at_slot ω .h3 (by decide) (by decide)]
    simp
    exact map_zero (wick2 _)
  refine ⟨Macro.zero,.of_forall (fun _ => ?_),.of_forall (fun _ => ?_),
    .of_forall (fun _ => ?_)⟩ <;>
    simp [k,z,tie] <;> exact RBall.zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals
