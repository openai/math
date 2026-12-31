module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio.Enamel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.PigmentAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# The paint prescription and its polarization

Here we use the clean raw leading coefficients. To extract exact polar
maps we tint at the circuit flags. In particular on a dark pair we first
take the derivative of the product, then tint at the outer flags.

The main estimate is that this last tinting makes only a small error.
We prove this using a transverse finite difference, avoiding the need to
differentiate through long transport: the two products are polar up to
sufficient accuracy (as captured here by hypothesis `Lighting`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

section
open scoped FilterAll

open Ultra Param Code Geo Stab
open Iris (tint)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
local notation "ly" => Budget.level YY

/-! ## Formula -/

def duo [Built] [Pigment] [UIdx] (t : Trial) (g : Gate) (x : ℝ) : Proc :=
  Pigment.raw t (layout.sensorRight g) (tintAim true x) *
    Pigment.raw t (layout.sensorLeft g) (tintAim false x)

def prev (t : Trial) (g : Gate) (i : ℤ) : ℤ := i - ⌊t.N g.bank⌋

section
variable [Bench] [Stock] [Scope] [Rain]

def dye [UIdx] (t : Trial) (p : Span) (i : ℤ) (m : Fld) : Aim → ℝ :=
  (Rain.bow t p i).diffuse (field t) m

def touch [UIdx] (t : Trial) (p : Span) (i : ℤ) (b : Bool) (m : Fld) :=
  deriv (fun x => dye t p i m (tintAim b x)) 0

@[instance_reducible]
def paint [Flags] [Built] [Pigment] : Paint where
  ideal t p := tint (socketFlag t p.src) (socketFlag t p.dst) (Pigment.raw t p 0)
  act t p i m := dye t p i m 0
  pair t g := tint (socketFlag t (layout.sensorLeft g).src)
    (socketFlag t (layout.sensorRight g).dst) (deriv (duo t g) 0)
  sensor t g i m := touch t (layout.sensorLeft g) (prev t g i) false m +
    touch t (layout.sensorRight g) i true m

end

attribute [local instance] paint

/-! ## Transverse derivatives -/

def droplet (x : ℝ) : V 3 := tx 0 (x • Pi.single 0 1)

lemma norm_droplet (x : ℝ) : ‖droplet x‖ = ‖x‖ := by
  simp [droplet, norm_tx, norm_smul, Pi.norm_single]

lemma tint_norm (b : Bool) (x : ℝ) : ‖tintAim b x‖ = ‖x‖ := by
  cases b <;> simp [tintAim, Prod.norm_def, norm_tx, norm_smul, Pi.norm_single]

lemma tint_zero (b : Bool) : tintAim b 0 = 0 := by
  rw [← norm_eq_zero, tint_norm, norm_zero]

lemma tint_smul (b : Bool) (x : ℝ) : tintAim b x = x • tintAim b 1 := by
  cases b <;> simp [tintAim, ← tx_smul]

lemma tint_smaller {x : Hy ℝ} (h : ‖x‖ ≺[ly] 1) (b : Bool) :
    ‖tintAim b x‖ ≺[ly] 1 := by simpa only [tint_norm]

variable [Scale]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Aim → E)} {k : ℕ} {a x : Hy ℝ}

lemma tint_jet (b : Bool) (h : JetAt sub k a f (tintAim b x)) (hx : ‖x‖ ≺[ly] 1) :
    JetAt sub k a (fun y => f (tintAim b y)) x := by
  refine JetAt.comp_left ?_ h (sub_powers (.const _))
  have h1 := (JetAt.id (k := k) (hx.bound.mono level_le_sub)).smul
    (JetAt.const (Bill.const (tintAim b 1)).out) (sub_powers (.const _))
  simpa only [mul_one, ← tint_smul] using h1

variable {g : Hy (ℝ → E)}
lemma slope (h : JetAt sub 1 a g x) : Bill a (deriv g x) := by
  simpa only [mul_one] using! (Bill.apply (JetAt.fderiv (k := 0) h).val (Bill.const (1 : ℝ)))

lemma difference [CompleteSpace E] (ok : Scale.Ok)
    (h : ∀ y : Hy ℝ, ‖y‖ ≺[ly] 1 → JetAt sub 2 1 g y) :
    Bill step (step⁻¹ • (g step - g 0) - deriv g 0) := by
  have hs : ‖step - 0‖ ≺[ly] 1 := by
    ugrow [tiny ok (.refl step)]
  have h0 := FacePatch.small_self (b := ly) (0 : Hy ℝ)
  have seg (x : Hy ℝ) (hx : ‖x - 0‖ ≺[ly] 1) (z : Hy ℝ) (hz : Ev (z ∈ segment ℝ x 0)) :
      JetAt sub 2 1 g z :=
    h z (by simpa only [sub_zero] using halo_segment hx h0 hz)
  have b (x : Hy ℝ) (hx : ‖x - 0‖ ≺[ly] 1) :
      JetAt sub 1 1 (fun z => chord g (z, 0)) x :=
    JetAt.comp_left ((JetAt.id (by simpa only [sub_zero] using hx.bound.mono level_le_sub)).prodMk
      JetAt.zero) (JetAt.chord (seg x hx)) (sub_powers (.const _))
  have lip := halo_lipschitz b hs h0
  have j : Bill step (chord g (step, 0) 1 - chord g (0, 0) 1) := by
    have d : Bill step (chord g (step, 0) - chord g (0, 0)) :=
      lip.trans (by simp only [sub_zero]; exact Budget.Bound.abs .rfl)
    simpa using d.apply (.const 1)
  have cd : Ev (∀ z ∈ segment ℝ step 0, ContDiffAt ℝ 1 g z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (seg step hs z hz).cd.mono fun hz =>
      hz.of_le (by norm_num)
  refine j.congr ?_
  filter_upwards [cd, step_pos ok] with i hi hp
  rw [chord_diag, ← chord_apply_sub hi, sub_zero, ← map_smul,
      smul_eq_mul, inv_mul_cancel₀ hp.ne']
  rfl

end

/-! ## Polarization lemmas -/

section
variable {f g : Hy PolFlag} {a : Hy ℝ}

/-- Stable as its own pair. -/
lemma ready (hf : PolFlag.Sound f) : Paired a f f :=
  ⟨.self (.by_ly hf.good), .self (.by_ly hf.see), .self (.by_ly hf.put)⟩

/-- When two maps are close to polar, so is their product. -/
lemma trail_mul {m : Hy PolFlag} {A B : Hy Proc} {z z' : Hy ℂ}
    (hf : PolFlag.Sound f) (hg : PolFlag.Sound g) (hm : Ev m.Ok)
    (a : Flash m g A z) (b : Flash f m B z') :
    Rhyme err (A * B) (tint f g (A * B)) :=
  let h := a.tinting.mat b.tinting
  h.trans (((h.paint (ready hf) (ready hg)).rw_right
    (filter_all _ => (Iris.tint_eq (Iris.polar_mul (Iris.polar_tint ¡hm ¡hg.ok A)
      (Iris.polar_tint ¡hf.ok ¡hm B))))).symm)

lemma trail_diff (hf : PolFlag.Sound f) (hg : PolFlag.Sound g)
    {w : Hy (ℝ → Proc)} (ok : Scale.Ok)
    (hw : ∀ y : Hy ℝ, ‖y‖ ≺[ly] 1 → JetAt sub 2 1 w y)
    (hs : Rhyme err (w step) (tint f g (w step)))
    (h0 : Rhyme err (w 0) (tint f g (w 0))) :
    Rhyme step (deriv w 0) (tint f g (deriv w 0)) := by
  let B : Hy Proc := step⁻¹ • (w step - w 0)
  have h : Rhyme step B (deriv w 0) :=
    .of_right (small ok).bound
      (slope ((hw 0 (by simpa using small0)).of_le (.of_forall (by intro; decide))))
      (difference ok hw)
  have t := h.paint (ready hf) (ready hg)
  refine h.symm.trans (Rhyme.trans ⟨h.l, t.l, ?_⟩ t)
  have d := (hs.minus h0).diff
  dsimp only [B]
  simp only [Iris.tint_smul, Iris.tint_sub, ← smul_sub]
  refine ((Bill.real (.refl (step⁻¹))).smul d).relax (.of_ev_eq ?_)
  exact (step_pos ok).mono fun hp => inv_mul_cancel_left₀ hp.ne' _

end

/-! ## A sensor's two spans -/

variable [Cal.Device] [Cal.Program] [Built]

variable {t u : Hy Trial} {g : Hy Gate} {p : Hy Span}

section
variable [BuiltOK] (hg : Dark t g)
include hg

lemma left : InkSlot t (layout.sensorLeft g) :=
  ⟨filter_all _ => ((¡BuiltOK.valid).sensorLeft_ok (¡hg.1).1), hg.2⟩

lemma right : InkSlot t (layout.sensorRight g) :=
  ⟨filter_all _ => ((¡BuiltOK.valid).sensorRight_ok (¡hg.1).1), hg.2⟩

end

section
variable [Pigment] [PigmentOK]

omit [Scale] [Cal.Device] [Cal.Program] [Built] [Pigment] [PigmentOK] in
lemma small_zero {E : Type} [NormedAddCommGroup E] : ‖(0 : E)‖ ≺[ly] 1 := by
  simpa only [norm_zero] using small0

lemma raw_zero (hp : InkSlot t p) : Bill 1 (Pigment.raw t p 0) :=
  (PigmentOK.raw hp 0 small_zero).val

lemma raw_jet (hp : InkSlot t p) (b : Bool) (x : Hy ℝ) (hx : ‖x‖ ≺[ly] 1) :
    JetAt sub 2 1 (fun x => Pigment.raw t p (tintAim b x)) x :=
  tint_jet b ((PigmentOK.raw hp _ (tint_smaller hx b)).of_le (.of_forall (by intro; decide))) hx

lemma raw_slope (hp : InkSlot t p) (b : Bool) :
    Bill 1 (deriv (fun x => Pigment.raw t p (tintAim b x)) 0) :=
  slope ((raw_jet hp b 0 small_zero).of_le (.of_forall (by intro; decide)))

lemma duo_jet [BuiltOK] (hg : Dark t g) (x : Hy ℝ) (hx : ‖x‖ ≺[ly] 1) :
    JetAt sub 2 1 (duo t g) x := by
  simpa only [one_mul] using! (raw_jet (right hg) true x hx).bilinear Iris.mm
    (raw_jet (left hg) false x hx) (sub_powers (.const _))

def nick [UIdx] (t : Trial) (p : Span) (b : Bool) : Proc :=
  deriv (fun x => Pigment.raw t p (tintAim b x)) 0

lemma has_nick (hp : InkSlot t p) (b : Bool) :
    Ev (HasDerivAt (fun x => Pigment.raw t p (tintAim b x)) (nick t p b) 0) :=
  (raw_jet hp b 0 small_zero).cd.mono fun h =>
    (h.differentiableAt (by norm_num)).hasDerivAt

lemma bill_nick (hp : InkSlot t p) (b : Bool) : Bill 1 (nick t p b) :=
  raw_slope hp b

lemma duo_slope [BuiltOK] (hg : Dark t g) :
    Ev (let l := layout.sensorLeft g
        let r := layout.sensorRight g
        deriv (duo t g) 0 =
          nick t r true * Pigment.raw t l 0 + Pigment.raw t r 0 * nick t l false) := by
  filter_upwards [has_nick (right hg) true, has_nick (left hg) false] with i hr hl
  dsimp only
  rw [add_comm]
  simpa only [tint_zero] using! (ContinuousLinearMap.hasDerivAt_of_bilinear
    (B := Iris.mm) (fun _ => hr) (fun _ => hl)).deriv

end

/-! ## Using the flash estimates -/

variable [Pigment] [Bench] [Stock] [Flags]

def Lighting (t : Hy Trial) : Prop :=
  ∃ f : Hy (Hb.Cord → V 3 → PolFlag),
    (∀ c : Hy Hb.Cord, Ev (c ∈ circuit.cords) → Ev (f c 0 = Flags.flag (factory t.req) c)) ∧
    ∀ p : Hy Span, InkSlot t p → ∀ (w : Hy Aim) (y z : Hy (V 3)), Drops w y z →
      Ev ((f p.src.cord y).Ok) ∧
      ∃ v : Hy ℂ, Flash (f p.src.cord y) (f p.dst.cord z) (Pigment.raw t p w) v

section
omit [Pigment]

omit [Bench] [Stock] [Flags] in
lemma src (hp : InkSlot t p) : Ev (p.src.cord ∈ circuit.cords) :=
  cord_mem (hp.1.mono Span.Ok.src)

omit [Bench] [Stock] [Flags] in
lemma dst (hp : InkSlot t p) : Ev (p.dst.cord ∈ circuit.cords) :=
  cord_mem (hp.1.mono Span.Ok.dst)

lemma sound_src [FlagsOK] (hp : InkSlot t p) : PolFlag.Sound (socketFlag t p.src) :=
  FlagsOK.sound hp.2.1.tiny (src hp)

lemma sound_dst [FlagsOK] (hp : InkSlot t p) : PolFlag.Sound (socketFlag t p.dst) :=
  FlagsOK.sound hp.2.1.tiny (dst hp)

end

lemma flash_slot (light : Lighting t) (hp : InkSlot t p) :
    ∃ z : Hy ℂ, Flash (socketFlag t p.src) (socketFlag t p.dst) (Pigment.raw t p 0) z := by
  obtain ⟨_, zero, f⟩ := light
  obtain ⟨z, h⟩ := (f p hp _ _ _ drops_zero).2
  exact ⟨z, h.reflag (zero _ (src hp)) (zero _ (dst hp))⟩

omit [Cal.Device] [Cal.Program] [Built] [Pigment] [Bench] [Stock] [Flags] in
lemma drop_tint {x : Hy ℝ} (hx : x ≲[sub] step) :
    Drops (tintAim false x) 0 (droplet x) ∧ Drops (tintAim true x) (droplet x) 0 := by
  have d : Drop (droplet x) :=
    ⟨.of_forall (tx_zero ..), by simpa only [norm_droplet] using! hx.abs⟩
  exact ⟨⟨drop_zero, d, .of_forall rfl⟩, d, drop_zero, .of_forall (by
    intro; rw [tx_zero_zero]; rfl)⟩

lemma trail_dark [FlagsOK] [BuiltOK] (light : Lighting t) (hg : Dark t g)
    {x : Hy ℝ} (hx : x ≲[sub] step) :
    Rhyme err (duo t g x)
      (tint (socketFlag t (layout.sensorLeft g).src) (socketFlag t (layout.sensorRight g).dst)
        (duo t g x)) := by
  obtain ⟨_, zero, f⟩ := light
  obtain ⟨-, _, l⟩ := f _ (left hg) _ _ _ (drop_tint hx).1
  obtain ⟨ok, _, r⟩ := f _ (right hg) _ _ _ (drop_tint hx).2
  exact trail_mul (sound_src (left hg)) (sound_dst (right hg)) ok
    (r.reflag (.of_forall rfl) (zero _ (dst (right hg))))
    (l.reflag (zero _ (src (left hg))) (.of_forall rfl))

section
variable [Rain] [Scope]

lemma raw_ideal (light : Lighting t) (hp : InkSlot t p) :
    Rhyme err (Pigment.raw t p 0) (Paint.ideal t p) :=
  let ⟨_, h⟩ := flash_slot light hp
  h.tinting

lemma ideal (light : Lighting t) (hp : InkSlot t p) :
    ‖Paint.ideal t p‖ ≲[ly] 1 :=
  let ⟨_, h⟩ := flash_slot light hp
  h.ideal hp.2.1.ok

variable [FlagsOK]

lemma polar (hp : InkSlot t p) :
    Ev (Polar (socketFlag t p.src) (socketFlag t p.dst) (Paint.ideal t p)) :=
  filter_all _ => (Iris.polar_tint ¡(sound_src hp).ok ¡(sound_dst hp).ok _)

lemma glint_eq (hp : InkSlot t p) :
    Ev (glint t p = ttDiag (socketFlag t p.src) (socketFlag t p.dst) (Pigment.raw t p 0)) :=
  filter_all _ => (Iris.diag_tint ¡(sound_src hp).ok ¡(sound_dst hp).ok _)

lemma tt (light : Lighting t) (hp : InkSlot t p) (k : Hy (Fin 2)) :
    ‖glint t p k‖ ≐[ly] 1 :=
  let ⟨_, h⟩ := flash_slot light hp
  (Budget.SameOrder.of_ev_eq
    (filter_all _ => by rw [¡(glint_eq hp)])).trans (h.tt hp.2.1.ok k)

variable [BuiltOK]

lemma polar_pair (hg : Dark t g) :
    Ev (Polar (socketFlag t (layout.sensorLeft g).src)
      (socketFlag t (layout.sensorRight g).dst) (Paint.pair t g)) :=
  filter_all _ => (Iris.polar_tint ¡(sound_src (left hg)).ok ¡(sound_dst (right hg)).ok _)

lemma raw_pair [PigmentOK] (light : Lighting t) (hg : Dark t g) :
    Rhyme step (deriv (duo t g) 0) (Paint.pair t g) :=
  trail_diff (sound_src (left hg)) (sound_dst (right hg)) hg.2.1.ok (duo_jet hg)
    (trail_dark light hg .rfl) (trail_dark light hg .zero)

end

/-! ## Stable setting -/

section
omit [Bench] [Stock] [Flags]
variable [PigmentOK] (ht : InkSlot t p) (hu : InkSlot u p)
    (e : Ev (t.Twist u (hh ^ (0.98 : ℝ))))
include ht hu e

lemma raw_twist :
    Rhyme (hh ^ (0.1 : ℝ)) (Pigment.raw t p 0) (Pigment.raw u p 0) :=
  ⟨raw_zero ht, raw_zero hu, (PigmentOK.stable ht hu e 0 small_zero).val⟩

lemma nick_twist (b : Bool) :
    Rhyme (hh ^ (0.1 : ℝ)) (nick t p b) (nick u p b) := by
  refine ⟨bill_nick ht b, bill_nick hu b, ?_⟩
  refine (slope (tint_jet b (PigmentOK.stable ht hu e _ (tint_smaller small_zero b))
    small_zero)).congr ?_
  filter_upwards [has_nick ht b, has_nick hu b] with i a b
  exact (a.sub b).deriv

end

variable [PigmentOK]

omit [Bench] [Stock] [Flags] in
lemma duo_twist [BuiltOK] (ht : Dark t g) (hu : Dark u g)
    (e : Ev (t.Twist u (hh ^ (0.98 : ℝ)))) :
    Rhyme (hh ^ (0.1 : ℝ)) (deriv (duo t g) 0) (deriv (duo u g) 0) :=
  (((((nick_twist (right ht) (right hu) e true).mat (raw_twist (left ht) (left hu) e)).add
    ((raw_twist (right ht) (right hu) e).mat (nick_twist (left ht) (left hu) e false))).rw_left
      ((duo_slope ht).mono Eq.symm)).rw_right ((duo_slope hu).mono Eq.symm))

variable [FlagsOK]

omit [Pigment] [PigmentOK] in
lemma flag_twist (ht : Trial.Live t) (hu : Trial.Live u)
    (e : Ev (t.Twist u (hh ^ (0.98 : ℝ)))) {s : Hy Hb.Socket} (hs : Ev (s.cord ∈ circuit.cords)) :
    Paired (hh ^ (0.1 : ℝ)) (socketFlag t s) (socketFlag u s) :=
  let f := FlagsOK.sound ht.tiny hs
  let g := FlagsOK.sound hu.tiny hs
  let d := FlagsOK.twist ht hu e hs
  have l : hh ^ (0.8 : ℝ) ≲[sub] hh ^ (0.1 : ℝ) := ht.ok.rpow_le (by upar)
  ⟨⟨.by_ly f.good, .by_ly g.good, d.good.trans l⟩,
   ⟨.by_ly f.see, .by_ly g.see, d.see.trans l⟩,
   ⟨.by_ly f.put, .by_ly g.put, d.put.trans l⟩⟩

variable [Rain] [Scope]

lemma ideal_twist (ht : InkSlot t p) (hu : InkSlot u p)
    (e : Ev (t.Twist u (hh ^ (0.98 : ℝ)))) :
    Rhyme (hh ^ (0.1 : ℝ)) (Paint.ideal t p) (Paint.ideal u p) :=
  (raw_twist ht hu e).paint (flag_twist ht.2.1 hu.2.1 e (src ht))
    (flag_twist ht.2.1 hu.2.1 e (dst ht))

lemma pair_twist [BuiltOK] (ht : Dark t g) (hu : Dark u g)
    (e : Ev (t.Twist u (hh ^ (0.98 : ℝ)))) :
    Rhyme (hh ^ (0.1 : ℝ)) (Paint.pair t g) (Paint.pair u g) :=
  (duo_twist ht hu e).paint (flag_twist ht.2.1 hu.2.1 e (src (left ht)))
    (flag_twist ht.2.1 hu.2.1 e (dst (right ht)))

end

/-! ## Reader response -/

section
open Ultra Param Geo Code Stab
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
attribute [local instance] paint

variable [Bench] [Stock] [Scope] [Rain]

lemma dye_smul [UIdx] (t : Trial) (p : Span) (i : ℤ) (c : ℝ) (m : Fld) (w : Aim) :
    dye t p i (c • m) w = c * dye t p i m w := by
  have d : (fun x => fderiv ℝ EAlg.Reduced.decode (field t x) ((c • m) x)) =
      c • (fun x => fderiv ℝ EAlg.Reduced.decode (field t x) (m x)) :=
    funext fun x => map_smul _ c _
  rw [dye, dye, Bow.diffuse, Bow.diffuse, d, Bichar.action_smul, mul_neg]

lemma touch_smul [UIdx] (t : Trial) (p : Span) (i : ℤ) (b : Bool) (c : ℝ) (m : Fld) :
    touch t p i b (c • m) = c * touch t p i b m := by
  simp only [touch, dye_smul, deriv_const_mul_field]

variable [Pigment] [Built] [Flags]

lemma sensor_smul [UIdx] (t : Trial) (g : Gate) (i : ℤ) (c : ℝ) (m : Fld) :
    Paint.sensor t g i (c • m) = c * Paint.sensor t g i m := by
  simp only [Paint.sensor, touch_smul, mul_add]

variable [Scale]

section
omit [Bench] [Stock] [Scope] [Rain] [Pigment] [Built] [Flags]
variable {m : Hy Fld} {a : Hy ℝ}

lemma read_iff :
    ReadCost a m ↔ ∀ x : Hy (V 4), JetAt sub kReader (hh ^ a) m x := by
  simp only [ReadCost, Jet, mul_zero, sub_zero]
  exact forall_congr' fun _ => ⟨fun h => JetAt.of_iter h.1 h.2, fun h => ⟨h.cd, fun _ => h.iter⟩⟩

lemma reduce (ok : Scale.Ok) (hm : ReadCost a m) :
    ReadCost 0 ((hh ^ a)⁻¹ • m) :=
  read_iff.mpr fun x => ((read_iff.mp hm x).const_smul (.refl ((hh ^ a)⁻¹))).mono
    (.of_ev_eq ((ok.rpow_pos a).mono fun p => by rw [Real.rpow_zero, inv_mul_cancel₀ p.ne']))

lemma reduce0 (ok : Scale.Ok) (hm : ReadCost a m) (ha : Ev (0 ≤ a)) : ReadCost 0 m :=
  read_iff.mpr fun x => (read_iff.mp hm x).mono (ok.rpow_le ha)

end

variable [Cal.Device] [Cal.Program] [Ink] [PigmentAPI]
variable {t : Hy Trial} {g : Hy Gate} {p : Hy Span}
variable {m : Hy Fld} {a : Hy ℝ}

section
omit [Flags]

lemma dye_jet (hp : InkSlot t p) (i : Hy ℤ) (hm : ReadCost a m)
    (w : Hy Aim) (hw : ‖w‖ ≺[Budget.level YY] 1) :
    JetAt sub 3 (hh ^ a) (dye t p i m) w := by
  have h := (hp.visible i).diffuse (reduce hp.2.1.ok hm) w hw
  change JetAt sub 3 1 (dye _ _ _ _) w at h
  refine FacePatch.jet_congr ((h.const_smul (.refl (hh ^ a))).mono
    (.of_ev_eq (.of_forall (mul_one _)))) ?_
  filter_upwards [hp.2.1.ok.rpow_pos a] with i e
  funext x
  rw [dye_smul, smul_eq_mul, mul_inv_cancel_left₀ e.ne']

lemma touch_jet (hp : InkSlot t p) (i : Hy ℤ) (b : Bool) (hm : ReadCost a m) :
    JetAt sub 1 (hh ^ a) (fun x => dye t p i m (tintAim b x)) 0 :=
  tint_jet b ((dye_jet hp i hm _ (tint_smaller small_zero b)).of_le (.of_forall (by intro; decide)))
    small_zero

lemma touch_bill (hp : InkSlot t p) (i : Hy ℤ) (b : Bool) (hm : ReadCost a m) :
    Bill (hh ^ a) (touch t p i b m) :=
  slope (touch_jet hp i b hm)

end

lemma sensor [BuiltOK] (hg : Dark t g) (i : Hy ℤ) (hm : ReadCost a m) :
    Bill (hh ^ a) (Paint.sensor t g i m) :=
  (touch_bill (left hg) _ _ hm).add (touch_bill (right hg) _ _ hm)

lemma act (hp : InkSlot t p) (i : Hy ℤ) (hm : ReadCost a m) :
    Bill (hh ^ a) (Paint.act t p i m) :=
  (dye_jet hp i hm 0 small_zero).val

lemma phase_gap (hp : InkSlot t p) (i : Hy ℤ) (hm : ReadCost a m) :
    Bill (hh ^ a) (inkPhase t p i m - 1) := by
  simp only [inkPhase, add_sub_cancel_left]
  simpa only [one_mul] using (Bill.const Complex.I).mul (act hp i hm).complex

lemma phase (hp : InkSlot t p) (i : Hy ℤ) (hm : ReadCost 0 m) :
    Bill 1 (inkPhase t p i m) := by
  have h := phase_gap hp i hm
  simp only [Real.rpow_zero] at h
  simpa only [sub_add_cancel] using h.add (.const 1)

lemma ink_pitch (hp : InkSlot t p) (i : Hy ℤ) (hm : ReadCost 0 m) :
    Bill (hh ^ pigmentGain) (Ink.jet t p i m 0 - inkPhase t p i m • Pigment.raw t p 0) :=
  (hp.visible i).leading hm

lemma pitch (light : Lighting t) (hp : InkSlot t p) (i : Hy ℤ) (hm : ReadCost 0 m) :
    Rhyme (hh ^ paintGain) (Ink.jet t p i m 0) (inkPhase t p i m • Paint.ideal t p) := by
  have ok := hp.2.1.ok
  have le : err ≲[sub] hh ^ paintGain := (le_step ok).trans (ok.rpow_le (by upar))
  have small : hh ^ paintGain ≺[sub] 1 :=
    ok.strict_rpow (show Std YY paintGain by upar) (by upar)
  have r := (Rhyme.self (phase hp i hm)).csmul ((raw_ideal light hp).relax le)
  exact (Rhyme.of_right small.bound r.l ((ink_pitch hp i hm).relax
    (ok.rpow_le (by upar)))).trans r

variable [PigmentOK]

lemma first (hp : InkSlot t p) (i : Hy ℤ) (b : Bool) (hm : ReadCost 0 m) :
    Bill (hh ^ pigmentGain) (Ink.jet t p i m {tintArg b} -
      (inkPhase t p i m • nick t p b +
        (Complex.I * touch t p i b m) • Pigment.raw t p 0)) := by
  refine Bill.rw_right ((hp.visible i).first hm b) ?_
  filter_upwards [(touch_jet hp i b hm).cd, has_nick hp b] with n cd nick
  have d := (cd.differentiableAt (by simp)).hasDerivAt.ofReal_comp
  simpa only [tint_zero] using!
    (((d.const_mul Complex.I).const_add 1).smul nick).deriv

/-! ## First derivative through double reader cost

Extract the scalar phase, including its effect on the transverse
derivative; the remaining dependence is through the sensor and our
fixed leading matrices.
-/

@[upar_def] def readFee : Hy ℝ := 0.4 * ι
@[upar_def] def bothFee : Hy ℝ := 0.8 * ι
local notation "fee" => hh ^ readFee
local notation "two" => hh ^ bothFee

omit [Bench] [Stock] [Scope] [Rain] [Pigment] [Built] [Flags]
    [Cal.Device] [Cal.Program] [Ink] [PigmentAPI] [PigmentOK] in
lemma both (ok : Scale.Ok) :
    fee ≲[sub] 1 ∧ two ≲[sub] 1 ∧ fee * fee ≲[sub] two :=
  ⟨(ok.strict_rpow (by upar) (by upar)).bound, (ok.strict_rpow (by upar) (by upar)).bound,
   (Budget.Bound.of_ev_eq (ok.pos.mono fun e => (Real.rpow_add e _ _).symm)).trans
    (ok.rpow_le (by upar))⟩

lemma pull (hp : InkSlot t p) (i : Hy ℤ) (b : Bool) (hm : ReadCost readFee m) :
    Rhyme two (Ink.jet t p i m 0) (inkPhase t p i m • Pigment.raw t p 0) ∧
    Rhyme two (Ink.jet t p i m {tintArg b}) (inkPhase t p i m •
      (nick t p b + (Complex.I * touch t p i b m) • Pigment.raw t p 0)) := by
  have ok := hp.2.1.ok
  have m0 := reduce0 ok hm (by upar)
  have ph := phase hp i m0
  have le : hh ^ pigmentGain ≲[sub] two := ok.rpow_le (by upar)
  constructor
  · refine .of_right (both ok).2.1 ?_ ((ink_pitch hp i m0).relax le)
    simpa using ph.smul (raw_zero hp)
  have s : Bill fee ((Complex.I * touch t p i b m) • Pigment.raw t p 0) := by
    simpa using ((Bill.const Complex.I).mul (touch_bill hp i b hm).complex).smul (raw_zero hp)
  refine .of_right (both ok).2.1 ?_ (((first hp i b m0).relax le).chain (Bill.rev ?_))
  · simpa using ph.smul ((bill_nick hp b).add (s.relax (both ok).1))
  · simp only [smul_add, add_sub_add_left_eq_sub]
    simpa only [sub_smul, one_smul] using ((phase_gap hp i hm).smul s).relax (both ok).2.2

section
omit [Bench] [Stock] [Scope] [Rain] [Pigment] [Built] [Flags]
  [Cal.Device] [Cal.Program] [Ink] [PigmentAPI] [PigmentOK] [Scale]

private lemma combine (l r L R : Proc) (a b z w : ℂ) :
    (w • (R + b • r)) * (z • l) + (w • r) * (z • (L + a • l)) =
    (z * w) • ((R * l + r * L) + (a + b) • (r * l)) := by
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      ← smul_add, ← smul_add, ← mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.smul_mul, add_smul]
  congr 1
  abel

lemma prev_eq {t : Trial} {g : Gate} {j i : ℤ} (h : (j : ℝ) + t.N g.bank = i) :
    prev t g i = j := by
  have e : t.N g.bank = ((i - j : ℤ) : ℝ) := by rw [Int.cast_sub, ← h]; abel
  rw [prev, e, Int.floor_intCast, sub_sub_cancel]

end

variable [BuiltOK] {j i : Hy ℤ}

def tandem [UIdx] (t : Trial) (g : Gate) (j i : ℤ) (m : Fld) :=
  (inkPhase t (layout.sensorLeft g) j m * inkPhase t (layout.sensorRight g) i m) •
    (deriv (duo t g) 0 + (Complex.I * Paint.sensor t g i m) •
      (Pigment.raw t (layout.sensorRight g) 0 * Pigment.raw t (layout.sensorLeft g) 0))

lemma pair_jet (hg : Dark t g) (h : Ev ((j : ℝ) + t.N g.bank = i))
    (hm : ReadCost readFee m) :
    Rhyme two (pairJet t g j i m) (tandem t g j i m) := by
  obtain ⟨a, b⟩ := pull (left hg) j false hm
  obtain ⟨c, d⟩ := pull (right hg) i true hm
  refine ((d.mat a).add (c.mat b)).rw_right ?_
  filter_upwards [h, duo_slope hg] with k h e
  dsimp only at e
  rw [combine, tandem, e]
  simp only [Paint.sensor, prev_eq h, Complex.ofReal_add, mul_add]

lemma pair_lead [FlagsOK] (light : Lighting t) (hg : Dark t g)
    (h : Ev ((j : ℝ) + t.N g.bank = i)) (hm : ReadCost readFee m) :
    Rhyme two (pairJet t g j i m) (pairLead t g j i m) := by
  have ok := hg.2.1.ok
  have m0 := reduce0 ok hm (by upar)
  have le : step ≲[sub] two := ok.rpow_le (by upar)
  have join : Bill 1 (inkPhase t (layout.sensorLeft g) j m *
      inkPhase t (layout.sensorRight g) i m) := by
    simpa using (phase (left hg) j m0).mul (phase (right hg) i m0)
  have k : Bill 1 (Complex.I * Paint.sensor t g i m) := by
    simpa using (Bill.const Complex.I).mul (sensor hg i m0).complex
  exact (pair_jet hg h hm).trans ((Rhyme.self join).csmul
    (((raw_pair light hg).add ((Rhyme.self k).csmul
      (((raw_ideal light (right hg)).mat (raw_ideal light (left hg))).relax
        (le_step ok)))).relax le))

end

/-! ## Execution and summary -/

open Ultra Param Geo Code Stab Feas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
attribute [local instance] paint

lemma tint_comp {W : Work} {P : Plan} {x : Var ℝ} (b : Bool) (h : Comp P W x) :
    Comp P W (tintAim b x) := by
  have d : Comp P W (droplet x) := by
    apply Comp.pi_fixed
    intro i
    cases i using Fin.cases with
    | zero => exact .zero
    | succ i => exact (h.smul (Spin.comp_single (n := 2) 0 .one)).app i
  cases b with
  | false => exact .prod .zero (Spin.comp_tx .zero d)
  | true => exact .prod d .zero

variable [Cal.Device] [Cal.Program] [Built] [Pigment]

def Samples : Prop :=
  ∀ [Session] {q : Precision} {W : Work} {t : Var Trial} {p : Hy Span},
    Trial.Feasible q W t → (∀ [Point], Active W → InkSlot t p) →
      ∀ {w : Var Aim}, Comp (plan q) W w →
      (∀ [Point], Active W → ‖w‖ ≺[Budget.level YY] 1) →
      Comp (plan q) W (Pigment.raw t p w)

variable [Bench] [Stock] [Flags] [FlagsOK]

section
variable [Session] {q : Precision} {W : Work} {t : Var Trial}
    (ct : Trial.Feasible q W t)
include ct

omit [Pigment] in
lemma flag_comp {s : Hy Hb.Socket} (hs : ∀ [Point], Active W → Ev (s.cord ∈ circuit.cords)) :
    PolFlag.Feasible q W (socketFlag t s) := by
  by_cases h : Ev (s.cord ∈ circuit.cords)
  · exact FlagsOK.comp ct h
  · constructor <;> exact Comp.zero.congr (.of (fun a => (h (hs a)).elim))

variable [Scope] [Rain]

lemma ideal_comp (samples : Samples) {p : Hy Span} (hp : ∀ [Point], Active W → InkSlot t p) :
    Comp (plan q) W (Paint.ideal t p) :=
  Iris.comp_tint (flag_comp ct fun a => src (hp a)) (flag_comp ct fun a => dst (hp a))
    (samples ct hp .zero (fun _ => small_zero))

lemma pair_comp [PigmentOK] [BuiltOK] (samples : Samples)
    {g : Hy Gate} (hg : ∀ [Point], Active W → Dark t g) :
    Comp (plan q) W (Paint.pair t g) := by
  refine Iris.comp_tint (flag_comp ct fun a => src (left (hg a)))
    (flag_comp ct fun a => dst (right (hg a))) (Comp.deriv (duo t g) ?_ ?_)
  · intro _ a y h
    simp only [zero_add]
    refine (duo_jet (hg a) y ?_).mono_budget q.sub_le
    have := h.antitone (Budget.level_mono YY_le_TicketLvl)
    ugrow [this]
  intro y cy hy
  simp only [zero_add]
  have h [Point] (a : Active W) : ‖y‖ ≺[Budget.level YY] 1 := by
    ugrow [(hy a).antitone (Budget.level_mono YY_le_TicketLvl)]
  exact (samples ct (fun a => right (hg a)) (tint_comp true cy)
    (fun a => tint_smaller (h a) true)).mat_mul
    (samples ct (fun a => left (hg a)) (tint_comp false cy)
      (fun a => tint_smaller (h a) false))

end

variable [Scope] [Rain] [PigmentOK] [BuiltOK] [Ink] [PigmentAPI]

def Split : Prop :=
  ∀ [Scale] {t : Hy Trial} {g : Hy Gate},
    Ev (g ∈ layout.emitters) → Wired t g.outBank →
    ∀ j : Hy (Fin 2),
    ‖let k := fun b => glint t (polarLeft g j b) * glint t (polarRight g j b)
     k false 0 * k true 1 - k true 0 * k false 1‖ ≐[Budget.level YY] 1

theorem palette (light : ∀ [Scale] {t : Hy Trial}, Trial.Live t → Lighting t)
    (split : Split) (samples : Samples) :
    PaletteOK where
  polar := polar
  ideal h := ideal (light h.2.1) h
  tt h := tt (light h.2.1) h
  leading h i := fun {_} hm => (pitch (light h.2.1) h i hm).diff
  act h i := fun {_ _} hm => (act h i hm).scalar
  act_smul _ := .of_forall fun {_} i c m => dye_smul _ _ i c m _
  stable ht hu e := (ideal_twist ht hu e).diff
  ideal_comp ct := ideal_comp ct samples
  split := split
  pair_polar := polar_pair
  pair h := (raw_pair (light h.2.1) h).r
  pair_leading g := fun {_ _} h {_} hm => (pair_lead (light g.2.1) g h hm).diff
  sensor h i := fun {_ _} hm => (sensor h i hm).scalar
  sensor_smul _ := .of_forall fun {_} i c m => sensor_smul _ _ i c m
  pair_stable ht hu e := (pair_twist ht hu e).diff
  pair_comp ct := pair_comp ct samples

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio
