module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.Neumann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketGreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbPath

/-!
# Rendering estimates and packet masks

Ch7–8, Ci6. For the palette renderer in both frame modes we
derive type/path bounds and packet response rules. This gives
the narrow masking operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow Ultra.ShowStd Ultra.UPar

open Param Ultra
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

variable [Scale] {x : Hy (V 4)} {f : Hy CFld} {d : Hy ℝ}

/-! ## Tiny coefficients -/

lemma amplify_tiny (ok : Scale.Ok) (h : Typed 1.1 0 f x)
    {z : Hy ℂ} (tiny : ‖z‖ ≺[powb] 1) (sd : Std YY d) :
    Typed 1 d (z • f) x := by
  have := ok.fact
  intro k sk
  have u : Typed 1.1 ((d + (k : ℝ)) + 0) (z • f) x :=
    (Typed.const (ok.negl_iff.mp tiny _ (by show_std [sd,sk]))).csmul h
  apply (u.jet sk).mono_each
  refine .of_forall ?_
  intro _ i hi
  linarith only [Nat.cast_nonneg (α := ℝ) i, (Nat.cast_le (α := ℝ)).mpr hi]

/-! ## Frame packets -/

variable [Clock] [Drum] {b : Hy Beam} {X : Hy CFld} {m : Frame}

namespace Frame
open scoped FilterAll

omit [Scale] [Clock] [Drum] in
lemma nn (m : Frame) : Ev (0 ≤ m.width) :=
  m.pos.mono le_of_lt

omit [Scale] [Clock] [Drum] in
lemma one (m : Frame) : Ev (m.width ≤ 1) :=
  m.third.mono (fun g => g.trans (by norm_num))

variable [ClockOK] [DrumOK] [CbLow]

lemma Test.bound [FocusTheory] (h : m.Test b X) (hx : InCh b.x)
    (hf : MicTyped m.width 1 f b.x) (nn : 1 ≲[powb] ‖pair X f‖) :
    b.freq ≲[sub] hh⁻¹ := by
  have := hx.ok.fact
  obtain ⟨a,s,g⟩ := cost_exists hx.ok nn
  have found := pair_found (m.lim hx) m.nn h hf.cont g
  have slow := home_slow (x := b.x) (m.lim hx)
  have feed : MicTyped m.width 1 (pull (m.curve b.x) b.x f) 0 := by
    obtain ⟨_, sd, d⟩ := hf
    exact ⟨_, sd, fun y hy => slow.compose hy.zero (.of_forall zero_le_one) (d _ (slow.mic hy))⟩
  refine (found.freq hx.ok m.std m.nn s (.const _) feed).trans (.of_ev_eq ?_)
  exact m.one.mono fun le => by rw [max_eq_right le, Real.rpow_neg_one]

lemma Test.typed (h : m.Test b X) (hx : InCh b.x)
    {r : Hy ℝ} (sr : Std YY r) (le : Ev (m.width ≤ r)) (band : b.freq ≲[sub] hh ^ (-r))
    (y : Hy (V 4)) :
    Typed r 0 X y := by
  have := hx.ok.fact
  obtain ⟨u,fr⟩ := Freq.exists (k := b.k) hx.ok
    ((band.mono sub_le_powb).trans (hx.ok.powb_rpow (sr.map (-·))).1)
  have u := (fr.bound_iff hx.ok sr ((m.nn.and le).mono fun g => g.1.trans g.2)).mp band
  exact (Bent.typed h (m.lim hx) m.nn fr y).mono_p (filter_all _ => max_le ¡le ¡u)

lemma Test.std_type (h : m.Test b X) (hx : InCh b.x)
    (band : b.freq ≲[sub] hh⁻¹) (y : Hy (V 4)) :
    Typed 1 0 X y :=
  h.typed hx (.const _) m.one (by simpa only [Real.rpow_neg_one]) y

variable {a : Hy Dart} {F : Hy Palette}

lemma Active.wide (h : m.Active a) (y : Hy (V 4)) :
    Typed 1.1 0 a.out y :=
  h.out.typed h.center (.const _) (m.one.mono (fun g => g.trans (by norm_num))) h.band y

variable [FocusTheory]

/-- A dart costs one sample; above exponent 1 the sample is
negligible, so even there we can put the output in type 1. -/
lemma Active.typed (h : m.Active a) (sd : Std YY d)
    (feed : MicTyped m.width 1 (F a.b) a.b.x)
    (value : ∀ y : Hy (V 4), Mic m.width a.b.x y → ‖F a.b y‖ ≲[sub] hh ^ d)
    (y : Hy (V 4)) :
    Typed 1 d (a.emit F) y := by
  by_cases n : 1 ≲[powb] ‖pair a.rd (F a.b)‖
  · have := h.center.ok.fact
    have p := pair_bound h.rd feed.cont value
    have t := h.out.std_type h.center (h.rd.bound h.center feed n) y
    exact ((Typed.const p).csmul t).congr_cost (.of_forall (add_zero _))
  · exact amplify_tiny h.center.ok (h.wide y) n sd

/-! ## Local slices -/

omit [FocusTheory] in
lemma local_slice (m : Frame) (hx : InCh x) {K : Hy (Set (V 4))}
    (h : ∀ y : Hy (V 4), Ev (y ∈ K) → Mic m.width x y) :
    ∃ (ι : Type) (I : Hy (Finset ι)) (row : Hy (ι → Dart)),
      m.Slice K I row ∧
      ∀ i : Hy ι, Ev (i ∈ I) → m.Active (row i) ∧ Mic m.width x (row i).b.x := by
  have nl : NearTime (x 0) (x 0 - 1) := by
    apply NearTime.of_lim hx.ok
    unfold Lim
    simp only [sub_right_comm (b := (1:ℝ)), sub_self]
    ugrow []
  have nr : NearTime (x 0) (x 0 + 1) := by
    apply NearTime.of_lim hx.ok
    unfold Lim
    simp only [add_sub_cancel_left]
    ugrow []
  have time (y : Hy (V 4)) (hy : Ev (y ∈ K)) : Ev (y 0 ∈ Set.Icc (x 0 - 1) (x 0 + 1)) := by
    have g : Ev (|y 0 - x 0| ≤ 1) := by ugrow [(h y hy).time.tiny]
    exact g.mono fun g => by constructor <;> linarith only [abs_le.mp g]
  obtain ⟨ι,I,row,s⟩ := m.slice (nl.alive hx.alive) (nl.symm.trans nr)
    (fun _ hy => hx.mic (h _ hy)) time
  refine ⟨_,_,_,s,fun i hi => ?_⟩
  obtain ⟨a, _, mem, g⟩ := s.site _ hi
  exact ⟨a, (h _ mem).trans g⟩

lemma point
    (hx : InCh x) (sd : Std YY d)
    (feed : ∀ b : Hy Beam, Mic m.width x b.x →
      MicTyped m.width 1 (F b) b.x ∧
      (∀ y : Hy (V 4), Mic m.width b.x y → ‖F b y‖ ≲[sub] hh ^ d)) :
    Typed 1 (d-20) (m.render F) x := by
  have := hx.ok.fact
  let K : Hy (Set (V 4)) := Metric.ball x (hh ^ m.width)
  have localK (y : Hy (V 4)) (hy : Ev (y ∈ K)) : Mic m.width x y :=
    .of_pos m.std m.pos (.of_le (.of_forall (norm_nonneg _)) (hy.mono fun h => by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp h).le))
  obtain ⟨ι,I,row,s,site⟩ := m.local_slice hx localK
  have := s.nonempty
  refine (Typed.sum (f := fun i => (row i).emit F) (a := d) ?_ s.card).congr ?_
  · intro i hi
    obtain ⟨a,g⟩ := site _ hi
    exact a.typed sd (feed _ g).1 (feed _ g).2 _
  · filter_upwards [s.eq, hx.ok.rpow_pos m.width] with _ eq pos
    filter_upwards [Metric.ball_mem_nhds x pos] with y mem
    simpa only [Finset.sum_apply] using eq F y (.inl mem)

def LitAt (m : Frame) (d : Hy ℝ) (F : Hy Palette) (x : Hy (V 4)) :=
  ∀ b : Hy Beam, Mic m.width x b.x → ∀ y : Hy (V 4), Mic m.width b.x y → Typed 1 d (F b) y

lemma point_typed (hx : InCh x) (sd : Std YY d) (feed : m.LitAt d F x) :
    Typed 1 (d-20) (m.render F) x :=
  point hx sd (fun b hb => ⟨⟨d,sd, feed b hb⟩, fun y hy => (feed b hb y hy).val⟩)

lemma regular {F : Hy (ℝ → Palette)} (hx : InCh x) (sd : Std YY d)
    (feed : ∀ t : Hy ℝ, Lim t → m.LitAt d (F t) x)
    (reg : ∀ b : Hy Beam, Mic m.width x b.x →
      ∀ y : Hy (V 4), Mic m.width b.x y → Regular (fun t => F t b y)) :
    Regular (fun t => m.render (F t) x) := by
  have := hx.ok.fact
  refine ⟨d-20, sd.map (· - 20), .of_test (fun r hr => ?_)⟩
  have q : m.LitAt (d + r.cost) (r.onPath F) x := by
    intro b hb y hy
    have lease : PathLease 1 d (fun t => F t b) y :=
      ⟨.const _,sd,.of_forall zero_le_one,
        fun _ hz _ ht => feed _ ht b hb _ (hy.trans (hz.mono m.one)),
        fun _ hz => reg b hb _ (hy.trans (hz.mono m.one))⟩
    simp only [FDTest.apply]
    exact lease.test hr
  have v := (point_typed hx (sd.map₂ hr.cost _) q).val
  simp only [sub_add_eq_add_sub]
  exact Budget.Bound.trans (.of_ev_eq (.of_forall (by
    intro; rw [← r.map m.render F, FDTest.apply]))) v

omit [FocusTheory] in
lemma exact_at (hx : InCh x) {G : Hy Palette}
    (eq : ∀ b : Hy Beam, Mic m.width x b.x →
      ∀ y : Hy (V 4), Mic m.width b.x y → Ev (F b y = G b y)) :
    Ev (m.render F x = m.render G x) := by
  obtain ⟨ι,I,row,s,site⟩ := m.local_slice hx (K := {x})
    (fun y hy => Mic.of_eq (hy.mono (fun g => (Set.mem_singleton_iff.mp g).symm)))
  have p : Ev (∀ i ∈ I, (row i).emit F = (row i).emit G) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    obtain ⟨a,near⟩ := site _ hi
    exact (pair_eq_of_eq (Bent.supp a.rd) (eq _ near)).mono fun g => by
      rw [Dart.emit_apply,Dart.emit_apply,g]
  filter_upwards [p,s.eq] with _ p form
  rw [form F _ (.inl rfl), form G _ (.inl rfl), Finset.sum_congr rfl p]

end Frame

omit [Clock] [Drum] in
lemma micTyped_move {p r : Hy ℝ} (h : MicTyped p r f x) {y : Hy (V 4)} (near : Mic p x y) :
    MicTyped p r f y := by
  obtain ⟨v,s,t⟩ := h
  exact ⟨v,s, fun _ g => t _ (near.trans g)⟩

omit [Clock] [Drum] in
lemma pay_nn {z : Hy ℝ} (ok : Scale.Ok) (sd : Std YY d) (pay : hh ^ d ≲[sub] z) :
    1 ≲[powb] z :=
  (ok.powb_rpow sd).2.trans (pay.mono sub_le_powb)

omit [Clock] [Drum] in
lemma pay_transfer {E : Type} [SeminormedAddCommGroup E] {z w : Hy E} (ok : Scale.Ok)
    (sd : Std YY d) (pay : hh ^ d ≲[sub] ‖z‖)
    (diff : ‖z - w‖ ≺[powb] 1) :
    hh ^ d ≲[sub] ‖w‖ := by
  have e : Ev (‖z‖ ≤ ‖w‖ + ‖z - w‖) := .of_forall (norm_le_insert' ..)
  ugrow [e, pay, ok.powb_rpow sd, diff, sub_le_powb]

section
omit [Clock] [Drum]
variable [Fact Scale.Ok] {γ : Hy Bend} {p : Hy ℝ}

lemma pair_tiny (test : Bent γ p b X)
    (cont : MicCont p f b.x) (tiny : ∀ y : Hy (V 4), Mic p b.x y → ‖f y‖ ≺[powb] 1) :
    ‖pair X f‖ ≺[powb] 1 :=
  scaleOk.negl_iff.mpr fun _ s => pair_bound test cont
    (fun _ g => scaleOk.negl_iff.mp (tiny _ g) _ s)

lemma pair_finite (test : Bent γ p b X) {q : Hy ℝ} (feed : MicTyped p q f b.x) :
    ‖pair X f‖ ≲[powb] 1 := by
  have c := feed.cont
  obtain ⟨d,s,t⟩ := feed
  exact ((pair_bound test c (fun _ g => (t _ g).val)).mono sub_le_powb).trans
    (scaleOk.powb_rpow s).1

end

omit [Scale] [Clock] [Drum] in
lemma pair_at {X f g : CFld} (h : ∀ y, X y ≠ 0 → f y = g y) :
    pair X f = pair X g := by
  rw [pair_def, pair_def]
  congr 1
  funext y
  rcases eq_or_ne (X y) 0 with e|n
  · simp [e]
  · rw [h y n]

namespace Frame

variable [ClockOK] [DrumOK] [CbLow] {F : Hy Palette}

/-! ## Packet paths

A mismatch at a test beam has a witness dart; thus the input
mismatches here as well, on an aligned beam. This uses that
two atoms pairing directly are forced into alignment. -/

lemma witness (hx : InCh b.x) (test : m.Test b X)
    (pay : hh ^ d ≲[sub] ‖pair X (m.render F)‖) :
    ∃ a : Hy Dart, m.Active a ∧ Mic m.width b.x a.b.x ∧
      hh ^ (d+20) ≲[sub] ‖pair a.rd (F a.b)‖ * ‖pair X a.out‖ := by
  obtain ⟨ι,I,row,s,site⟩ := m.local_slice hx
    (K := Function.support X) (Bent.supp test)
  have e : Ev (pair X (m.render F) = ∑ i ∈ I, pair X ((row i).emit F)) :=
    s.eq.mono fun g => by
      rw [← map_sum]
      exact pair_at (fun y n => g F y (.inl n))
  obtain ⟨i,hi,g⟩ := sum_paid hx.ok s.card (pay.trans
    (.of_ev_eq (e.mono (congrArg norm))))
  exact ⟨row i,(site i hi).1,(site i hi).2, by
    simpa only [Dart.emit_apply, map_smul, smul_eq_mul, norm_mul] using g⟩

variable [FocusTheory]

lemma related {c : Hy Beam} {Y : Hy CFld}
    (hx : InCh b.x) (hb : b.freq ≲[sub] hh⁻¹)
    (h : m.Test b X) (g : m.Test c Y) (nn : 1 ≲[powb] ‖pair X Y‖) :
    Aligned m.width (m.curve b.x) b (m.curve c.x) c := by
  cases m with
  | narrow => exact align (pair_close hx hb h g nn) hx hb
  | thin =>
    have := hx.ok.fact
    obtain ⟨a,s,pay⟩ := cost_exists hx.ok nn
    obtain ⟨mic, recode⟩ := pair_bent lim_zero lim_zero thin.std thin.nn s h g pay
    exact Aligned.plane mic (recode b.k (Aligned.plane mic (by
      simp only [sub_self,norm_zero]
      ugrow [])))

structure Echo (m : Frame) (b c : Hy Beam) (Y : Hy CFld) : Prop where
  center : InCh c.x
  near : Aligned m.width (m.curve b.x) b (m.curve c.x) c
  test : m.Test c Y
  band : c.freq ≲[sub] hh⁻¹

variable {c : Hy Beam} {Y : Hy CFld}

omit [ClockOK] [DrumOK] [CbLow] [FocusTheory] in
lemma Echo.close (e : Echo narrow b c Y) : BeamClose b c :=
  haveI := e.center.ok.fact
  ⟨e.near.1,e.near.close⟩

omit [ClockOK] [DrumOK] [CbLow] [FocusTheory] in
lemma Echo.back (e : Echo m b c Y) : m.Test b Y :=
  haveI := e.center.ok.fact
  e.near.symm.bent e.test

lemma hear (hx : InCh b.x) (test : m.Test b X) (sd : Std YY d)
    (feed : ∀ c : Hy Beam, Mic m.width b.x c.x → MicTyped m.width 1 (F c) c.x)
    (pay : hh ^ d ≲[sub] ‖pair X (m.render F)‖) :
    ∃ (c : Hy Beam) (Y : Hy CFld), Echo m b c Y ∧
      hh ^ (d+20) ≲[sub] ‖pair Y (F c)‖ := by
  have := hx.ok.fact
  obtain ⟨a,h,near,p⟩ := witness hx test pay
  have le : ‖pair X a.out‖ ≲[sub] hh ^ (0:ℝ) :=
    pair_bound test (fun _ _ => (Bent.smooth h.out).mono fun g => g.continuous.continuousAt)
      (fun y _ => by simpa only [Real.rpow_zero] using Bent.value h.out y)
  simp only [Real.rpow_zero] at le
  have g : hh ^ (d+20) ≲[sub] ‖pair a.rd (F a.b)‖ := by ugrow [p,le]
  have band := h.rd.bound h.center (feed _ near) (pay_nn hx.ok (by show_std [sd]) g)
  have nn : 1 ≲[powb] ‖pair a.out X‖ := by
    refine .trans (pay_nn hx.ok (by show_std [sd]) p) ?_
    exact (pair_finite h.rd (feed _ near)).mul_left (.of_ev_eq (.of_forall (norm_pair_comm ..)))
  exact ⟨_,_,⟨h.center,(related h.center band h.out test nn).symm,h.rd,band⟩,g⟩

lemma inverse_pair (hx : InCh b.x) (test : m.Test b X)
    (hf : MicTyped m.width 1 f b.x) :
    ‖pair X (m.render (fun _ => f) - f)‖ ≺[powb] 1 := by
  have := hx.ok.fact
  refine pair_tiny test ?_ ?_
  · exact fun y hy => (hf.cont y hy).mono fun g =>
      (m.smooth _).continuous.continuousAt.sub g
  · exact fun y hy => m.inversion (hx.mic hy) (micTyped_move hf hy)

lemma mismatch (hx : InCh b.x) (test : m.Test b X) (sd : Std YY d)
    (hf : MicTyped m.width 1 f b.x)
    (feed : ∀ c : Hy Beam, Mic m.width b.x c.x → MicTyped m.width 1 (F c - f) c.x)
    (pay : hh ^ d ≲[sub] ‖pair X (m.render F - f)‖) :
    ∃ (c : Hy Beam) (Y : Hy CFld), Echo m b c Y ∧
      hh ^ (d+20) ≲[sub] ‖pair Y (F c - f)‖ := by
  refine hear (F := fun [UIdx] => F - (fun _ : Beam => f)) hx test sd feed ?_
  refine pay_transfer hx.ok sd pay ?_
  simp only [map_sub, sub_sub_sub_cancel_left]
  simpa only [map_sub] using inverse_pair hx test hf

end Frame

/-! ## Masking -/

open Packet.Frame Ultra.Frame Classical

def shade (p : Beam → Prop) : CFld →ₗ[ℂ] Palette where
  toFun f b := if p b then f else 0
  map_add' f g := by funext b; by_cases h : p b <;> simp [h]
  map_smul' z f := by funext b; by_cases h : p b <;> simp [h]

def tint : Hy ((Beam → Prop) → CFld →ₗ[ℂ] CFld) :=
  fun p => narrow.render.comp (shade p)

@[instance_reducible] def makeFilters : Filters := ⟨tint⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeFilters

section
omit [Scale]
variable [UIdx]

lemma tint_apply (p : Beam → Prop) (f : CFld) :
    tint p f = narrow.render (shade p f) := rfl

lemma tint_add {p q : Beam → Prop} (h : ∀ b, p b → ¬ q b) :
    tint (fun b => p b ∨ q b) = tint p + tint q := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.add_apply,tint_apply,tint_apply,tint_apply,← map_add]
  congr 1
  funext b
  by_cases g : p b
  · simp [shade, g, h b g]
  · simp [shade, g]

lemma tint_conj (p : Beam → Prop) (f : CFld) :
    star (tint p f) = tint (fun b => p b.neg) (star f) := by
  rw [tint_apply,tint_apply,narrow.conj]
  congr 1
  funext b
  by_cases h : p b.neg <;> simp [shade,h]

end

private def sign (f g : CFld) := g = f ∨ g = -f ∨ g = 0

omit [Clock] [Drum] in
private lemma sign_typed [Fact Scale.Ok] {g : Hy CFld} (h : Ev (sign f g))
    (t : Typed 1 d f x) : Typed 1 d g x := by
  rcases ev_or.mp h with e | h
  · exact t.congr (e.mono (fun e => e ▸ Filter.EventuallyEq.rfl))
  rcases ev_or.mp h with e | e
  · exact t.neg.congr (e.mono (fun e => e ▸ Filter.EventuallyEq.rfl))
  · exact Typed.zero.congr (e.mono (fun e => e ▸ Filter.EventuallyEq.rfl))

omit [Scale] [Clock] [Drum] in
private lemma sign_shade (p : Beam → Prop) (f : CFld) (b : Beam) :
    sign f (shade p f b) := by
  by_cases h : p b <;> simp [sign,shade,h]

variable [ClockOK] [DrumOK] [CbLow] [FocusTheory]
variable {p q : Hy (Beam → Prop)}

lemma tint_point (hx : InCh x) (hf : MicTyped (1/3) 1 f x)
    (sd : Std YY d) (g : ∀ y : Hy (V 4), Mic (1/3) x y → ‖f y‖ ≲[sub] hh ^ d) :
    Typed 1 (d - 20) (tint p f) x := by
  have := hx.ok.fact
  apply point (F := shade p f) (m := narrow) hx sd
  obtain ⟨a,s,t⟩ := hf
  intro b hb
  refine ⟨⟨a,s,fun _ hy => sign_typed (.of_forall (sign_shade p f b)) (t _ (hb.trans hy))⟩,
    fun y hy => .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (g _ (hb.trans hy))⟩
  exact .of_forall (by intro; by_cases u : p b <;> simp [shade,u])

lemma tint_reg {f : Hy (ℝ → CFld)} (hx : InCh x) (sd : Std YY d)
    (feed : ∀ t : Hy ℝ, Lim t → ∀ y : Hy (V 4), Mic (1/3) x y → Typed 1 d (f t) y)
    (reg : ∀ y : Hy (V 4), Mic (1/3) x y → Regular (fun t => f t y)) :
    Regular (fun t => tint p (f t) x) := by
  have := hx.ok.fact
  apply regular (m := narrow) (F := fun t => shade p (f t)) hx sd
  · exact fun _ ht _ hb _ hy => sign_typed (.of_forall (sign_shade ..))
      (feed _ ht _ (hb.trans hy))
  · intro b hb y hy
    by_cases h : Ev (p b)
    · exact (reg _ (hb.trans hy)).congr (fun _ _ => h.mono (fun h => by simp [shade,h]))
    · exact Regular.zero.congr (fun _ _ => (ev_not.mpr h).mono (fun h => by simp [shade,h]))

variable [NarrowAPI]

private lemma tint_shift {F : Hy Palette} {r : Hy CFld}
    (hx : InCh b.x) (hf : MicTyped (1/3) 1 f b.x) (sd : Std YY d)
    (h : Narrow (narrow.render F - r) b d)
    (cfg : Ev (sign f r ∧ ∀ c, sign f (F c) ∧
      sign f (F c - r) ∧ (F c - r ≠ 0 → p c))) :
    Narrow f b (d+20) ∧ ∃ c : Hy Beam, BeamClose b c ∧ Ev (p c) := by
  have := hx.ok.fact
  obtain ⟨a,s,t⟩ := hf
  have rt (y : Hy (V 4)) (hy : Mic (1/3) b.x y) : Typed 1 a r y :=
    sign_typed cfg.left (t _ hy)
  have mt : MicTyped (1/3) 1 (narrow.render F - r) b.x := by
    refine ⟨a-20,s.map (· - 20),fun y hy => ?_⟩
    exact (point_typed (m := narrow) (F := @F) (hx.mic hy) s (fun c hc z hz =>
      sign_typed (cfg.right.mono (fun g => (g c).1)) (t z ((hy.trans hc).trans hz)))).sub
      ((rt y hy).mono_cost (.of_forall (sub_le_self _ (by norm_num))))
  obtain ⟨X,test,pay⟩ := (narrow_iff_pair hx sd (mt.mod hx.ok)).mp h
  have mt' : MicTyped (1/3) 1 f b.x := ⟨a,s,t⟩
  obtain ⟨c,Y,e,g⟩ := mismatch (m := narrow) hx test sd ⟨a,s,rt⟩ (F := @F)
    (fun c hc => ⟨a,s, fun _ hz => sign_typed (cfg.right.mono (fun p => (p c).2.1))
        (t _ (hc.trans hz))⟩) pay
  have pos : Ev (0 < ‖pair Y (F c - r)‖) := by ugrow [g,hx.ok.pos]
  have res : Ev (p c ∧ ‖pair Y (F c - r)‖ = ‖pair Y f‖) := by
    filter_upwards [cfg.right,pos] with _ cfg pos
    have ne : F c - r ≠ 0 := fun h => by rw [h,map_zero,norm_zero] at pos; exact lt_irrefl _ pos
    refine ⟨(cfg c).2.2 ne, ?_⟩
    rcases (cfg c).2.1 with a | a | a
    · rw [a]
    · rw [a,map_neg,norm_neg]
    · exact (ne a).elim
  exact ⟨(narrow_iff_pair hx (sd.map (·+20)) (mt'.mod hx.ok)).mpr
    ⟨_,e.back,g.trans (.of_ev_eq res.right)⟩, c,e.close,res.left⟩

lemma tint_narrow
    (hx : InCh b.x) (hf : MicTyped (1/3) 1 f b.x) (sd : Std YY d)
    (h : Narrow (tint p f) b d) :
    Narrow f b (d+20) ∧ ∃ c : Hy Beam, BeamClose b c ∧ Ev (p c) := by
  refine tint_shift (F := fun [UIdx] => shade p f) (r := 0)
    (p := fun c => p c) hx hf sd ?_ (.of_forall ?_)
  · simpa only [tint_apply,sub_zero] using h
  · intro
    refine ⟨by simp [sign], fun c => ?_⟩
    by_cases h : p c <;> simp [shade, sign,h]

lemma tint_narrow_compl
    (hx : InCh b.x) (hf : MicTyped (1/3) 1 f b.x) (sd : Std YY d)
    (h : Narrow (f - tint p f) b d) :
    Narrow f b (d+20) ∧ ∃ c : Hy Beam, BeamClose b c ∧ Ev (¬ p c) := by
  refine tint_shift (F := fun [UIdx] => -(shade p f)) (r := -f)
    (p := fun c => ¬ p c) hx hf sd ?_ (.of_forall ?_)
  · simpa only [tint_apply,map_neg,neg_sub_neg] using h
  · intro
    refine ⟨by simp [sign], fun c => ?_⟩
    by_cases h : p c <;> simp [shade, sign,h]

lemma tint_narrow_diff
    (hx : InCh b.x) (hf : MicTyped (1/3) 1 f b.x) (sd : Std YY d)
    (h : Narrow (tint p f - tint q f) b d) :
    Narrow f b (d+20) ∧ ∃ c : Hy Beam, BeamClose b c ∧ Ev (p c ≠ q c) := by
  refine tint_shift (F := fun [UIdx] => shade p f - shade q f) (r := 0)
    (p := fun c => p c ≠ q c) hx hf sd ?_ (.of_forall ?_)
  · simpa only [tint_apply,sub_zero,map_sub] using h
  · intro
    refine ⟨by simp [sign], fun c => ?_⟩
    by_cases h : p c <;> by_cases g : q c <;> simp [shade, sign,h,g]

omit [FocusTheory] [NarrowAPI] in
lemma tint_congr {g : Hy CFld}
    (hx : InCh x)
    (pq : ∀ b : Hy Beam, Mic (1/3) x b.x → Ev (p b ↔ q b))
    (fg : ∀ y : Hy (V 4), Mic (1/3) x y → Ev (f y = g y)) :
    Ev (tint p f x = tint q g x) := by
  apply exact_at (m := narrow) (F := shade p f) (G := shade q g) hx
  intro b hb y hy
  filter_upwards [pq b hb,fg y (hb.trans hy)] with _ pq eq
  by_cases u : q b <;> simp [shade, pq,u,eq]

omit [Scale] in
lemma makeMaskAPI : @MaskAPI _ _ makeFilters := by
  have le : Ev (20 ≤ packetFee) := by upar
  let := makeFilters
  constructor
  · exact .of_forall (fun _ _ => narrow.smooth _)
  · exact .of_forall (fun _ _ => tint_add)
  · exact .of_forall tint_conj
  · exact fun hx => tint_congr hx
  · intro _ _ _ _ _ hx hf sd g
    have := hx.ok.fact
    exact (tint_point hx hf sd g).mono_cost (le.mono (fun g => by gcongr))
  · exact fun hx => tint_reg hx
  · exact fun hx hf sd h => (tint_narrow hx hf sd h).imp_left (fun n =>
      NarrowK.mono n hx.ok (le.mono (fun g => by gcongr)))
  · exact fun hx hf sd h => (tint_narrow_compl hx hf sd h).imp_left (fun n =>
      NarrowK.mono n hx.ok (le.mono (fun g => by gcongr)))
  · exact fun hx hf sd h => (tint_narrow_diff hx hf sd h).imp_left (fun n =>
      NarrowK.mono n hx.ok (le.mono (fun g => by gcongr)))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeMaskAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet
