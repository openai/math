module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Level
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic

/-!
# Closure of field predicates

Most predicates used to build exterior histories are linear over real
scalars of controlled growth (no exponent loss), and are insensitive to
eventual equality. `Shift.logmix` and `Shift.sweep` are the rules for
logarithmic interpolation. In nonlinear histories (trivial monodromy)
we can freely duplicate either component.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK

section Rotation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem rot_one (f : Duo E) (b : Bool) : rotate 1 f b = f b := by
  cases b <;> simp [rotate, Replay.probe]

private theorem rot_zero (z : ℂ) (b : Bool) : rotate z (0 : Duo E) b = 0 := by
  simp [rotate]

private theorem rot_add (z : ℂ) (f g : Duo E) (b : Bool) :
    rotate z (f + g) b = rotate z f b + rotate z g b := by
  simp only [rotate, Pi.add_apply, smul_add]
  exact add_sub_add_comm ..

private theorem rot_smul (z : ℂ) (a : ℝ) (f : Duo E) (b : Bool) :
    rotate z (a • f) b = a • rotate z f b := by
  simp only [rotate, Pi.smul_apply, smul_sub]
  rw [smul_comm _ a, smul_comm _ a]

namespace Twist

variable {s : Site} {z : ℂ} {Ω : Set (V 4)} {f g : Duo (V 4 → E)}

theorem zero : Twist s z Ω (0 : Duo (V 4 → E)) :=
  fun _ _ b => (rot_zero z b).symm

theorem add (hf : Twist s z Ω f) (hg : Twist s z Ω g) :
    Twist s z Ω (f + g) := by
  intro x hx b
  simp only [Pi.add_apply, hf x hx, hg x hx]
  exact (rot_add ..).symm

theorem smul (hf : Twist s z Ω f) (a : ℝ) : Twist s z Ω (a • f) := by
  intro x hx b
  simp only [Pi.smul_apply, hf x hx]
  exact (rot_smul ..).symm

theorem neg (hf : Twist s z Ω f) : Twist s z Ω (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub (hf : Twist s z Ω f) (hg : Twist s z Ω g) : Twist s z Ω (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem copy (hf : Twist s 1 Ω f) (b : Bool) : Twist s 1 Ω (fun _ => f b) := by
  intro x hx c
  simp only [hf x hx, rot_one]

end Twist
end Rotation

variable {w : Theater} {r : Ask} {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Hy (Set (V 4))} {A B a : Hy ℝ}

private theorem jet_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {f : Hy (E → F)} {x : Hy E}
    (hf : SmoothJetAt b A f x) (a : Hy ℝ) :
    SmoothJetAt b (a * A) (a • f) x := by
  have ha : ‖a‖ ≲[b] a := by ugrow []
  exact (JAt.const ha).smul hf

namespace Price

variable {f g : Hy (Duo (V 4 → E))}

theorem zero : Price w r Ω A (E := E) 0 :=
  fun _ _ _ => JAt.zero

theorem congr (hf : Price w r Ω A f) (e : Ev (f = g)) : Price w r Ω A g :=
  fun b x hx => (hf b x hx).congr (e.mono fun h => by dsimp; rw [h])

theorem add (hf : Price w r Ω A f) (hg : Price w r Ω A g) : Price w r Ω A (f + g) :=
  fun b x hx => (hf b x hx).add (hg b x hx)

theorem mono (hf : Price w r Ω A f) (h : A ≲[w.scale.sub] B) :
    Price w r Ω B f :=
  fun b x hx => (hf b x hx).mono (h.mul .rfl)

theorem rescale (hf : Price w r Ω A f) (a : Hy ℝ) :
    Price w r Ω (a * A) (a • f) := by
  intro b x hx
  simp only [mul_assoc]
  exact jet_scale (hf b x hx) a

theorem smul (hf : Price w r Ω A f) (ha : a ≲[w.scale.sub] 1) :
    Price w r Ω A (a • f) :=
  (hf.rescale a).mono (ha.mul_left .rfl)

theorem neg (hf : Price w r Ω A f) : Price w r Ω A (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : Price w r Ω A f) (hg : Price w r Ω A g) : Price w r Ω A (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : Price w r Ω A f) (b : Bool) : Price w r Ω A (fun _ => f b) :=
  fun _ => hf b

end Price

namespace PriceFast

variable {f g : Hy (Duo (V 4 × ℝ → E))}

theorem zero : PriceFast w r Ω A (E := E) 0 :=
  fun _ _ _ _ => JAt.zero

theorem congr (hf : PriceFast w r Ω A f) (e : Ev (f = g)) : PriceFast w r Ω A g :=
  fun b x θ hx => (hf b x θ hx).congr (e.mono fun h => by dsimp; rw [h])

theorem add (hf : PriceFast w r Ω A f) (hg : PriceFast w r Ω A g) : PriceFast w r Ω A (f + g) :=
  fun b x θ hx => (hf b x θ hx).add (hg b x θ hx)

theorem mono (hf : PriceFast w r Ω A f) (h : A ≲[w.scale.sub] B) :
    PriceFast w r Ω B f :=
  fun b x θ hx => (hf b x θ hx).mono (h.mul .rfl)

theorem rescale (hf : PriceFast w r Ω A f) (a : Hy ℝ) :
    PriceFast w r Ω (a * A) (a • f) := by
  intro b x θ hx
  simp only [mul_assoc]
  exact jet_scale (hf b x θ hx) a

theorem smul (hf : PriceFast w r Ω A f) (ha : a ≲[w.scale.sub] 1) :
    PriceFast w r Ω A (a • f) :=
  (hf.rescale a).mono (ha.mul_left .rfl)

theorem neg (hf : PriceFast w r Ω A f) : PriceFast w r Ω A (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : PriceFast w r Ω A f) (hg : PriceFast w r Ω A g) : PriceFast w r Ω A (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : PriceFast w r Ω A f) (b : Bool) : PriceFast w r Ω A (fun _ => f b) :=
  fun _ => hf b

end PriceFast

namespace Sound

variable {f g : Hy (Duo (V 4 → E))}

theorem zero : Sound w r Ω (E := E) 0 :=
  ⟨.of_forall Twist.zero, .of_forall fun _ _ _ _ => rfl,
    fun _ _ _ => JAt.zero⟩

theorem congr (hf : Sound w r Ω f) (e : Ev (f = g)) : Sound w r Ω g :=
  ⟨hf.twist.mp (e.mono fun h => by rw [h]; exact id),
    hf.support.mp (e.mono fun h => by rw [h]; exact id),
    fun b x hx => (hf.jets b x hx).congr (e.mono fun h => by dsimp; rw [h])⟩

theorem add (hf : Sound w r Ω f) (hg : Sound w r Ω g) : Sound w r Ω (f + g) :=
  ⟨(hf.twist.and hg.twist).mono fun ⟨u, v⟩ => u.add v,
    (hf.support.and hg.support).mono fun ⟨u, v⟩ x hx hn b =>
      by simp only [Pi.add_apply, u x hx hn, v x hx hn, add_zero],
    fun b x hx => (hf.jets b x hx).add (hg.jets b x hx)⟩

theorem smul (hf : Sound w r Ω f) (ha : a ≲[w.scale.sub] 1) :
    Sound w r Ω (a • f) :=
  ⟨hf.twist.mono fun h => h.smul a,
    hf.support.mono fun h x hx hn b => by simp only [Pi.smul_apply, h x hx hn, smul_zero],
    fun b x hx => (jet_scale (hf.jets b x hx) a).mono (ha.mul_left .rfl)⟩

theorem neg (hf : Sound w r Ω f) : Sound w r Ω (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : Sound w r Ω f) (hg : Sound w r Ω g) : Sound w r Ω (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : Sound w .run Ω f) (b : Bool) : Sound w .run Ω (fun _ => f b) :=
  ⟨hf.twist.mono fun h => Twist.copy h b,
    hf.support.mono fun h x hx hn _ => h x hx hn b, fun _ => hf.jets b⟩

theorem price (hf : Sound w r Ω f) : Price w r Ω 1 f := by
  intro b x hx
  simp only [one_mul]
  exact hf.jets b x hx

end Sound

namespace SoundFast

variable {f g : Hy (Duo (V 4 × ℝ → E))}

theorem zero : SoundFast w r Ω (E := E) 0 :=
  ⟨.of_forall fun _ => Twist.zero, .of_forall fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => JAt.zero⟩

theorem congr (hf : SoundFast w r Ω f) (e : Ev (f = g)) : SoundFast w r Ω g :=
  ⟨hf.twist.mp (e.mono fun h => by rw [h]; exact id),
    hf.support.mp (e.mono fun h => by rw [h]; exact id),
    fun b x θ hx => (hf.jets b x θ hx).congr (e.mono fun h => by dsimp; rw [h])⟩

theorem add (hf : SoundFast w r Ω f) (hg : SoundFast w r Ω g) : SoundFast w r Ω (f + g) :=
  ⟨(hf.twist.and hg.twist).mono fun ⟨u, v⟩ θ => (u θ).add (v θ),
    (hf.support.and hg.support).mono fun ⟨u, v⟩ x hx hn b θ =>
      by simp only [Pi.add_apply, u x hx hn, v x hx hn, add_zero],
    fun b x θ hx => (hf.jets b x θ hx).add (hg.jets b x θ hx)⟩

theorem smul (hf : SoundFast w r Ω f) (ha : a ≲[w.scale.sub] 1) :
    SoundFast w r Ω (a • f) :=
  ⟨hf.twist.mono fun h θ => (h θ).smul a,
    hf.support.mono fun h x hx hn b θ => by simp only [Pi.smul_apply, h x hx hn, smul_zero],
    fun b x θ hx => (jet_scale (hf.jets b x θ hx) a).mono (ha.mul_left .rfl)⟩

theorem neg (hf : SoundFast w r Ω f) : SoundFast w r Ω (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : SoundFast w r Ω f) (hg : SoundFast w r Ω g) : SoundFast w r Ω (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : SoundFast w .run Ω f) (b : Bool) : SoundFast w .run Ω (fun _ => f b) :=
  ⟨hf.twist.mono fun h θ => Twist.copy (h θ) b,
    hf.support.mono fun h x hx hn _ => h x hx hn b, fun _ => hf.jets b⟩

theorem price (hf : SoundFast w r Ω f) : PriceFast w r Ω 1 f := by
  intro b x θ hx
  simp only [one_mul]
  exact hf.jets b x θ hx

end SoundFast

namespace Wide

variable {f g : Hy (Duo (V 4 → E))}

theorem zero : Wide w r (E := E) 0 :=
  ⟨Sound.zero, .of_forall fun _ => rfl⟩

theorem congr (hf : Wide w r f) (e : Ev (f = g)) : Wide w r g :=
  ⟨hf.toSound.congr e, hf.puncture.mp (e.mono fun h => by rw [h]; exact id)⟩

theorem add (hf : Wide w r f) (hg : Wide w r g) : Wide w r (f + g) :=
  ⟨hf.toSound.add hg.toSound,
    (hf.puncture.and hg.puncture).mono fun ⟨s, t⟩ b =>
      by simp only [Pi.add_apply, s, t, add_zero]⟩

theorem smul (hf : Wide w r f) (ha : a ≲[w.scale.sub] 1) :
    Wide w r (a • f) :=
  ⟨hf.toSound.smul ha, hf.puncture.mono fun h b =>
    by simp only [Pi.smul_apply, h, smul_zero]⟩

theorem neg (hf : Wide w r f) : Wide w r (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : Wide w r f) (hg : Wide w r g) : Wide w r (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : Wide w .run f) (b : Bool) : Wide w .run (fun _ => f b) :=
  ⟨hf.toSound.copy b, hf.puncture.mono fun h _ => h b⟩

theorem slow (hf : Wide w r f) : Slow w r f := by
  have t : ∀ s : Site, s.exterior ⊆ X := by
    rintro s _ ⟨b, y, -, rfl⟩
    exact into_ne b _
  exact ⟨hf.twist.mono fun h x hx => h x (t _ hx),
    hf.support.mono fun h x hx => h x (t _ hx),
    fun b x hx => hf.jets b x (hx.mono fun h => t _ h)⟩

end Wide

namespace Tape

variable {f g : Hy (Duo (V 4 → E))}

theorem zero : Tape w r (E := E) 0 :=
  ⟨Wide.zero, .of_forall fun _ _ _ => rfl⟩

theorem congr (hf : Tape w r f) (e : Ev (f = g)) : Tape w r g :=
  ⟨hf.toWide.congr e, hf.quiet.mp (e.mono fun h => by rw [h]; exact id)⟩

theorem add (hf : Tape w r f) (hg : Tape w r g) : Tape w r (f + g) :=
  ⟨hf.toWide.add hg.toWide,
    (hf.quiet.and hg.quiet).mono fun ⟨s, t⟩ x hx b =>
      by simp only [Pi.add_apply, s x hx, t x hx, add_zero]⟩

theorem smul (hf : Tape w r f) (ha : a ≲[w.scale.sub] 1) :
    Tape w r (a • f) :=
  ⟨hf.toWide.smul ha, hf.quiet.mono fun h x hx b =>
    by simp only [Pi.smul_apply, h x hx, smul_zero]⟩

theorem neg (hf : Tape w r f) : Tape w r (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : Tape w r f) (hg : Tape w r g) : Tape w r (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : Tape w .run f) (b : Bool) : Tape w .run (fun _ => f b) :=
  ⟨hf.toWide.copy b, hf.quiet.mono fun h x hx _ => h x hx b⟩

end Tape

namespace Phase

variable {f g : Hy (Duo (V 4 → ℝ))}

theorem zero : Phase w r 0 :=
  ⟨Sound.zero, .of_forall fun _ _ _ _ => rfl⟩

theorem congr (hf : Phase w r f) (e : Ev (f = g)) : Phase w r g :=
  ⟨hf.toSound.congr e, hf.lane.mp (e.mono fun h => by rw [h]; exact id)⟩

theorem add (hf : Phase w r f) (hg : Phase w r g) : Phase w r (f + g) :=
  ⟨hf.toSound.add hg.toSound,
    (hf.lane.and hg.lane).mono fun ⟨s, t⟩ x hx hn b =>
      by simp only [Pi.add_apply, s x hx hn, t x hx hn, add_zero]⟩

theorem smul (hf : Phase w r f) (ha : a ≲[w.scale.sub] 1) :
    Phase w r (a • f) :=
  ⟨hf.toSound.smul ha, hf.lane.mono fun h x hx hn b =>
    by simp only [Pi.smul_apply, h x hx hn, smul_zero]⟩

theorem neg (hf : Phase w r f) : Phase w r (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : Phase w r f) (hg : Phase w r g) : Phase w r (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : Phase w .run f) (b : Bool) : Phase w .run (fun _ => f b) :=
  ⟨hf.toSound.copy b, hf.lane.mono fun h x hx hn _ => h x hx hn b⟩

end Phase

namespace Faint

variable {f g : Hy (Duo (V 4 → E))}

theorem zero : Faint w r (E := E) 0 :=
  fun _ => Price.zero

theorem congr (hf : Faint w r f) (e : Ev (f = g)) : Faint w r g :=
  fun n => (hf n).congr e

theorem add (hf : Faint w r f) (hg : Faint w r g) : Faint w r (f + g) :=
  fun n => (hf n).add (hg n)

theorem smul (hf : Faint w r f) (ha : a ≲[w.scale.sub] 1) :
    Faint w r (a • f) :=
  fun n => (hf n).smul ha

theorem neg (hf : Faint w r f) : Faint w r (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : Faint w r f) (hg : Faint w r g) : Faint w r (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : Faint w r f) (b : Bool) : Faint w r (fun _ => f b) :=
  fun n => (hf n).copy b

end Faint

namespace Roll

variable {f g : Hy (Duo (V 4 × ℝ → E))}

theorem zero : Roll w r (E := E) 0 :=
  ⟨SoundFast.zero, fun _ _ => .of_forall fun _ _ _ => .of_forall fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => JAt.zero⟩

theorem congr (hf : Roll w r f) (e : Ev (f = g)) : Roll w r g :=
  ⟨hf.toSoundFast.congr e,
    fun d hd => (hf.lane d hd).mp (e.mono fun h => by rw [h]; exact id),
    fun b c i y θ h => (hf.decay b c i y θ h).congr (e.mono fun q => by dsimp; rw [q])⟩

theorem add (hf : Roll w r f) (hg : Roll w r g) : Roll w r (f + g) :=
  ⟨hf.toSoundFast.add hg.toSoundFast,
    fun d hd => ((hf.lane d hd).and (hg.lane d hd)).mono fun ⟨u, v⟩ x hx hn =>
      ((u x hx hn).and (v x hx hn)).mono fun y ⟨s, t⟩ b θ =>
        by simp only [Pi.add_apply, s, t, add_zero],
    fun b c i y θ h => (hf.decay b c i y θ h).add (hg.decay b c i y θ h)⟩

theorem smul (hf : Roll w r f) (ha : a ≲[w.scale.sub] 1) :
    Roll w r (a • f) :=
  ⟨hf.toSoundFast.smul ha,
    fun d hd => (hf.lane d hd).mono fun h x hx hn =>
      (h x hx hn).mono fun y t b θ => by simp only [Pi.smul_apply, t, smul_zero],
    fun b c i y θ h => (jet_scale (hf.decay b c i y θ h) a).mono (ha.mul_left .rfl)⟩

theorem neg (hf : Roll w r f) : Roll w r (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : Roll w r f) (hg : Roll w r g) : Roll w r (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : Roll w .run f) (b : Bool) : Roll w .run (fun _ => f b) :=
  ⟨hf.toSoundFast.copy b,
    fun d hd => (hf.lane d hd).mono fun h x hx hn => (h x hx hn).mono fun _ t _ => t b,
    fun _ => hf.decay b⟩

end Roll

namespace Wave

variable {f g : Hy (Duo (V 4 × ℝ → E))}

theorem zero : Wave w r n (E := E) 0 :=
  ⟨Roll.zero, 0, .of_forall fun _ _ _ => Musical.zero⟩

theorem congr (hf : Wave w r n f) (e : Ev (f = g)) : Wave w r n g :=
  ⟨hf.toRoll.congr e,
    hf.music.imp fun _ t => t.mp (e.mono fun h => by rw [h]; exact id)⟩

theorem add (hf : Wave w r n f) (hg : Wave w r n g) : Wave w r n (f + g) :=
  ⟨hf.toRoll.add hg.toRoll, by
    obtain ⟨j, hj⟩ := hf.music
    obtain ⟨k, hk⟩ := hg.music
    exact ⟨max j k, (hj.and hk).mono fun ⟨s, t⟩ x hx b =>
      ((s x hx b).mono (le_max_left ..)).add ((t x hx b).mono (le_max_right ..))⟩⟩

theorem smul (hf : Wave w r n f) (ha : a ≲[w.scale.sub] 1) :
    Wave w r n (a • f) :=
  ⟨hf.toRoll.smul ha,
    hf.music.imp fun _ t => t.mono fun h x hx b => (h x hx b).const_smul a⟩

theorem neg (hf : Wave w r n f) : Wave w r n (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : Wave w r n f) (hg : Wave w r n g) : Wave w r n (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg f g).symm)

theorem copy (hf : Wave w .run n f) (b : Bool) : Wave w .run n (fun _ => f b) :=
  ⟨hf.toRoll.copy b, hf.music.imp fun _ t => t.mono fun h x hx _ => h x hx b⟩

end Wave

/-! ## Individual rows -/

namespace SlowRow

variable {f k : Hy (Duo Film)}

theorem zero : SlowRow w r 0 :=
  ⟨Sound.zero, Phase.zero, Tape.zero, Tape.zero, fun _ => .zero,
    fun _ => .of_forall fun _ => rfl, fun _ => Faint.zero, fun _ => .of_forall fun _ => rfl⟩

theorem congr (hf : SlowRow w r f) (e : Ev (f = k)) : SlowRow w r k :=
  ⟨hf.g.congr (e.mono fun h => by rw [h]), hf.p.congr (e.mono fun h => by rw [h]),
    hf.β.congr (e.mono fun h => by rw [h]), hf.j.congr (e.mono fun h => by rw [h]),
    fun i => .trans (.of_ev_eq (e.mono fun h => by rw [h])) (hf.q i),
    fun hp => (hf.fixed hp).mp (e.mono fun h => by rw [h]; exact id),
    fun hp => (hf.faint hp).congr (e.mono fun h => by rw [h]),
    fun hp => (hf.unpinned hp).mp (e.mono fun h => by rw [h]; exact id)⟩

theorem add (hf : SlowRow w r f) (hk : SlowRow w r k) : SlowRow w r (f + k) :=
  ⟨hf.g.add hk.g, hf.p.add hk.p, hf.β.add hk.β, hf.j.add hk.j, fun i => (hf.q i).add (hk.q i),
    fun hp => ((hf.fixed hp).and (hk.fixed hp)).mono fun ⟨s, t⟩ i =>
      by simp only [Pi.add_apply, map_add, s, t, add_zero],
    fun hp => (hf.faint hp).add (hk.faint hp),
    fun hp => ((hf.unpinned hp).and (hk.unpinned hp)).mono fun ⟨s, t⟩ i =>
      by simp only [Pi.add_apply, map_add, s, t, add_zero]⟩

theorem smul (hf : SlowRow w r f) (ha : a ≲[w.scale.sub] 1) :
    SlowRow w r (a • f) :=
  ⟨hf.g.smul ha, hf.p.smul ha, hf.β.smul ha, hf.j.smul ha, fun i => ha.mul_left (hf.q i),
    fun hp => (hf.fixed hp).mono fun h i => by simp only [Pi.smul_apply, map_smul, h, smul_zero],
    fun hp => (hf.faint hp).smul ha,
    fun hp => (hf.unpinned hp).mono fun h i =>
      by simp only [Pi.smul_apply, map_smul, h, smul_zero]⟩

theorem neg (hf : SlowRow w r f) : SlowRow w r (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : SlowRow w r f) (hk : SlowRow w r k) : SlowRow w r (f - k) :=
  (hf.add hk.neg).congr (.of_forall (sub_eq_add_neg f k).symm)

theorem copy (hf : SlowRow w .run f) (b : Bool) : SlowRow w .run (fun _ => f b) :=
  ⟨hf.g.copy b, hf.p.copy b, hf.β.copy b, hf.j.copy b, fun _ => hf.q b,
    fun hp => (hf.fixed hp).mono fun h _ => h b, fun hp => (hf.faint hp).copy b,
    fun hp => (hf.unpinned hp).mono fun h _ => h b⟩

end SlowRow

-- preserve "pure wave"

private theorem add_wave {f g : Film} (hf : f = Film.wave f.v) (hg : g = Film.wave g.v) :
    f + g = Film.wave (f + g).v := by
  rw [map_add, hf, hg]
  apply Film.ext <;> simp [Film.wave]

private theorem mul_wave {f : Film} (hf : f = Film.wave f.v) (a : ℝ) :
    a • f = Film.wave (a • f).v := by
  rw [map_smul, hf]
  apply Film.ext <;> simp [Film.wave]

namespace Row

variable {f k : Hy (Duo Film)}

theorem zero : Row w r n 0 :=
  ⟨SlowRow.zero, Wave.zero, fun _ => .of_forall fun _ => rfl, fun _ => .of_forall fun _ => rfl⟩

theorem congr (hf : Row w r n f) (e : Ev (f = k)) : Row w r n k :=
  ⟨hf.toSlowRow.congr e, hf.v.congr (e.mono fun h => by rw [h]),
    fun t => (hf.odd t).mp (e.mono fun h => by rw [h]; exact id),
    fun t => (hf.two t).mp (e.mono fun h => by rw [h]; exact id)⟩

theorem add (hf : Row w r n f) (hk : Row w r n k) : Row w r n (f + k) :=
  ⟨hf.toSlowRow.add hk.toSlowRow, hf.v.add hk.v,
    fun t => ((hf.odd t).and (hk.odd t)).mono fun ⟨s, u⟩ i => add_wave (s i) (u i),
    fun t => ((hf.two t).and (hk.two t)).mono fun ⟨s, u⟩ i =>
      by simp only [Pi.add_apply, map_add, s, u, add_zero]⟩

theorem smul (hf : Row w r n f) (ha : a ≲[w.scale.sub] 1) :
    Row w r n (a • f) :=
  ⟨hf.toSlowRow.smul ha, hf.v.smul ha,
    fun t => (hf.odd t).mono fun h i => mul_wave (h i) a,
    fun t => (hf.two t).mono fun h i => by simp only [Pi.smul_apply, map_smul, h, smul_zero]⟩

theorem neg (hf : Row w r n f) : Row w r n (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : Row w r n f) (hk : Row w r n k) : Row w r n (f - k) :=
  (hf.add hk.neg).congr (.of_forall (sub_eq_add_neg f k).symm)

theorem copy (hf : Row w .run n f) (b : Bool) : Row w .run n (fun _ => f b) :=
  ⟨hf.toSlowRow.copy b, hf.v.copy b, fun t => (hf.odd t).mono fun h _ => h b,
    fun t => (hf.two t).mono fun h _ => h b⟩

theorem raise (hf : Row w r n f) : Shift w r n (Optic.raise n f) :=
  (Shift.mono le_rfl (P1.const (d := 0) 1) hf).congr (.of_forall (by
    intro
    funext b
    simp only [one_smul, Optic.raise]))

end Row

theorem Wave.spin {v : Hy (Duo WaveFn)} (hv : Wave w r n v) (ne : n ≠ 2) :
    Row w r n (spin v) :=
  ⟨⟨Sound.zero, Phase.zero, Tape.zero, Tape.zero, fun _ => .zero,
     fun _ => .of_forall fun _ => rfl, fun _ => Faint.zero, fun _ => .of_forall fun _ => rfl⟩,
   hv, fun _ => .of_forall fun _ => rfl, fun h => (ne h).elim⟩

/-! ## Whole histories -/

namespace Shift

variable {x y : Hist (Duo Film)} {m d : ℕ}

theorem weaken (hx : Shift w r m @x) (le : n ≤ m) : Shift w r n x := by
  induction hx with
  | zero => exact .zero
  | mono hm hp hh => exact .mono (le.trans hm) hp hh
  | add _ _ i j => exact i.add j
  | congr _ e i => exact i.congr e

theorem smul (hx : Shift w r n @x) (ha : a ≲[w.scale.sub] 1) :
    Shift w r n (a • x) := by
  induction hx with
  | zero => exact zero.congr (.of_forall (smul_zero _).symm)
  | @mono m d p f hm hp hf =>
    refine (mono hm hp (hf.smul ha)).congr (.of_forall ?_)
    intro
    funext b
    simp only [Pi.smul_apply]
    rw [smul_comm _ a, smul_comm _ a]
  | add _ _ i j => exact (i.add j).congr (.of_forall (smul_add ..).symm)
  | congr _ e i => exact i.congr (e.mono fun h => by dsimp; rw [h])

theorem neg (hx : Shift w r n x) : Shift w r n (-x) :=
  (hx.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ x))

theorem sub (hx : Shift w r n x) (hy : Shift w r n y) : Shift w r n (x - y) :=
  (hx.add hy.neg).congr (.of_forall (sub_eq_add_neg x y).symm)

theorem copy (hx : Shift w .run n @x) (b : Bool) :
    Shift w .run n (fun t _ => x t b) := by
  induction hx with
  | zero => exact .zero
  | mono hm hp hh => exact mono hm hp (hh.copy b)
  | add _ _ i j => exact i.add j
  | congr _ e i => exact i.congr (e.mono fun h => by dsimp; rw [h])

theorem smul_log (hx : Shift w r n @x) {p : ℝ → ℝ} (hp : P1 d p) :
    Shift w r n (fun b => p (Real.log b) • x b) := by
  induction hx with
  | zero => exact zero.congr (.of_forall (funext fun _ => (smul_zero _).symm))
  | mono hm hq hf =>
    refine (mono hm (hp.mul hq) hf).congr (.of_forall ?_)
    intro
    funext b
    simp only [mul_smul]
    exact smul_comm ..
  | add _ _ i j => exact (i.add j).congr (.of_forall (funext fun _ => (smul_add ..).symm))
  | congr _ e i => exact i.congr (e.mono fun h => by dsimp; rw [h])

theorem sum {ι : Type*} {s : Finset ι} {u : Hy (ι → ℝ → Duo Film)}
    (hu : ∀ i ∈ s, Shift w r n (u i)) : Shift w r n (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (zero : Shift w r n 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).add (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem logmix {v : Hy (Fin (d+1) → ℝ → Duo Film)} (hv : ∀ j, Shift w r n (v j)) :
    Shift w r n (logmix v) := by
  have h (j : Fin (d+1)) : Shift w r n (fun b => P1.pw d j.val (Real.log b) • v j b) :=
    (hv j).smul_log (P1.pw_poly (Nat.lt_succ_iff.mp j.isLt))
  refine (sum (s := Finset.univ)
    (u := fun (j : Fin (d+1)) b => P1.pw d j.val (Real.log b) • v j b)
    (fun j _ => h j)).congr (.of_forall ?_)
  intro
  funext b
  exact Finset.sum_apply ..

theorem sweep {v : Hy (Fin (d+1) → Duo Film)} (hv : ∀ j, Row w r n (v j)) :
    Shift w r n (sweep n v) :=
  logmix fun j => (hv j).raise

theorem kick {Γ : Hy WaveFn} (h : Wave w .run 1 (fun _ => Γ)) :
    Shift w .run 1 (kick Γ) := by
  refine (h.spin (by decide)).raise.congr (.of_forall ?_)
  intro
  funext b
  simp only [raise, pow_one]
  rfl

end Shift

namespace Form

variable {x y : Hist (Duo Film)} {Γ : Hy WaveFn} {bg : Hist Film}

theorem congr (hx : Form w r Γ bg x) (e : Ev (x = y)) : Form w r Γ bg y :=
  ⟨hx.amplitude, fun h => (hx.start h).congr (e.mono fun he => by rw [he]),
    hx.absent, hx.back, fun h => (hx.active h).congr e⟩

theorem copy (hx : Form w .run Γ bg x) (b : Bool) : Form w .run Γ bg (fun t _ => x t b) :=
  ⟨hx.amplitude, fun h => (hx.start h).copy b, hx.absent, hx.back,
    fun h => (hx.active h).copy b⟩

theorem u_shift (hx : Form w r Γ bg x) : Shift w r 1 x := by
  cases r with
  | run =>
    have t := hx.start (by decide)
    exact ((t.weaken (by decide)).add (.kick hx.amplitude)).congr (.of_forall (sub_add_cancel ..))
  | reply => exact (hx.active rfl).weaken (by split <;> decide)

theorem back_shift (hx : Form w r Γ bg x) : Shift w .run 1 (twice bg) := by
  by_cases h : r.linear
  · refine (((hx.back h).weaken (by decide)).add (.kick hx.amplitude)).congr ?_
    exact .of_forall (funext fun _ => funext fun _ => sub_add_cancel ..)
  · exact Shift.zero.congr ((hx.absent h).mono fun he => by rw [he]; rfl)

end Form

/-! ## After evaluation -/

variable {m : ℕ}

theorem power_cost (le : m ≤ n) :
    w.scale.a ^ n ≲[w.scale.sub] w.scale.a ^ m := by
  induction le with
  | refl => exact .rfl
  | step _ ih =>
    simp only [pow_succ]
    exact ih.mul_right w.scale.a_sub.bound

theorem knob_bound_iff {f : Hy (Duo Film)} {b : Budget} :
    ‖knob f‖ ≲[b] A ↔ ∀ i : Bool, (f i).q ≲[b] A := by
  constructor
  · intro h i
    refine .trans (.of_abs_le (.of_forall ?_)) h
    intro
    cases i
    · exact (Complex.abs_re_le_norm (knob f)).trans (le_abs_self _)
    · exact (Complex.abs_im_le_norm (knob f)).trans (le_abs_self _)
  · intro h
    exact .trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (Complex.norm_le_abs_re_add_abs_im (knob f)))) ((h false).abs.add (h true).abs)

namespace EvenFilm

variable {f k : Hy (Duo Film)}

theorem zero : EvenFilm w r n 0 :=
  ⟨Price.zero, Price.zero, Price.zero, Price.zero, knob_bound_iff.mpr fun _ => .zero⟩

theorem congr (hf : EvenFilm w r n f) (e : Ev (f = k)) : EvenFilm w r n k :=
  ⟨hf.g.congr (e.mono fun h => by rw [h]), hf.p.congr (e.mono fun h => by rw [h]),
    hf.β.congr (e.mono fun h => by rw [h]), hf.j.congr (e.mono fun h => by rw [h]),
    .trans (.of_ev_eq (e.mono fun h => by rw [h])) hf.q⟩

theorem add (hf : EvenFilm w r n f) (hk : EvenFilm w r n k) : EvenFilm w r n (f + k) :=
  ⟨hf.g.add hk.g, hf.p.add hk.p, hf.β.add hk.β, hf.j.add hk.j,
    knob_bound_iff.mpr fun i => (knob_bound_iff.mp hf.q i).add (knob_bound_iff.mp hk.q i)⟩

theorem weaken (hf : EvenFilm w r n f) (le : m ≤ n) : EvenFilm w r m f :=
  have h := power_cost (w := w) le
  ⟨hf.g.mono h, hf.p.mono h, hf.β.mono h, hf.j.mono h, hf.q.trans h⟩

theorem rescale (hf : EvenFilm w r n f)
    (ha : a * w.scale.a ^ n ≲[w.scale.sub] w.scale.a ^ m) :
    EvenFilm w r m (a • f) :=
  ⟨(hf.g.rescale a).mono ha, (hf.p.rescale a).mono ha, (hf.β.rescale a).mono ha,
    (hf.j.rescale a).mono ha,
    knob_bound_iff.mpr fun i => .trans (.mul .rfl (knob_bound_iff.mp hf.q i)) ha⟩

theorem smul (hf : EvenFilm w r n f) (ha : a ≲[w.scale.sub] 1) :
    EvenFilm w r n (a • f) :=
  hf.rescale (ha.mul_left .rfl)

theorem neg (hf : EvenFilm w r n f) : EvenFilm w r n (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : EvenFilm w r n f) (hk : EvenFilm w r n k) : EvenFilm w r n (f - k) :=
  (hf.add hk.neg).congr (.of_forall (sub_eq_add_neg f k).symm)

theorem copy (hf : EvenFilm w r n f) (b : Bool) : EvenFilm w r n (fun _ => f b) :=
  ⟨hf.g.copy b, hf.p.copy b, hf.β.copy b, hf.j.copy b,
    knob_bound_iff.mpr fun _ => knob_bound_iff.mp hf.q b⟩

end EvenFilm

namespace WaveFilm

variable {f k : Hy (Duo Film)}

theorem zero : WaveFilm w r n 0 :=
  PriceFast.zero

theorem congr (hf : WaveFilm w r n f) (e : Ev (f = k)) : WaveFilm w r n k :=
  PriceFast.congr hf (e.mono fun h => by dsimp; rw [h])

theorem add (hf : WaveFilm w r n f) (hk : WaveFilm w r n k) : WaveFilm w r n (f + k) :=
  PriceFast.add hf hk

theorem weaken (hf : WaveFilm w r n f) (le : m ≤ n) : WaveFilm w r m f :=
  PriceFast.mono hf (power_cost le)

theorem rescale (hf : WaveFilm w r n f)
    (ha : a * w.scale.a ^ n ≲[w.scale.sub] w.scale.a ^ m) :
    WaveFilm w r m (a • f) :=
  (PriceFast.rescale hf a).mono ha

theorem smul (hf : WaveFilm w r n f) (ha : a ≲[w.scale.sub] 1) :
    WaveFilm w r n (a • f) :=
  hf.rescale (ha.mul_left .rfl)

theorem neg (hf : WaveFilm w r n f) : WaveFilm w r n (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : WaveFilm w r n f) (hk : WaveFilm w r n k) : WaveFilm w r n (f - k) :=
  (hf.add hk.neg).congr (.of_forall (sub_eq_add_neg f k).symm)

theorem copy (hf : WaveFilm w r n f) (b : Bool) : WaveFilm w r n (fun _ => f b) :=
  PriceFast.copy hf b

end WaveFilm

namespace WaveEven

variable {f k : Hy (Duo Film)}

theorem zero : WaveEven w r n 0 := by
  unfold WaveEven
  simp only [Pi.zero_apply, map_zero, add_zero]
  exact PriceFast.zero

theorem congr (hf : WaveEven w r n f) (e : Ev (f = k)) : WaveEven w r n k :=
  PriceFast.congr hf (e.mono fun h => by dsimp; rw [h])

theorem add (hf : WaveEven w r n f) (hk : WaveEven w r n k) : WaveEven w r n (f + k) :=
  (PriceFast.add hf hk).congr (.of_forall (by
    intro
    funext i z
    simp only [Pi.add_apply, map_add]
    exact add_add_add_comm ..))

theorem weaken (hf : WaveEven w r n f) (le : m ≤ n) : WaveEven w r m f :=
  PriceFast.mono hf (power_cost le)

theorem rescale (hf : WaveEven w r n f)
    (ha : a * w.scale.a ^ n ≲[w.scale.sub] w.scale.a ^ m) :
    WaveEven w r m (a • f) :=
  ((PriceFast.rescale hf a).mono ha).congr (.of_forall (by
    intro
    funext i z
    simp only [Pi.smul_apply, map_smul, smul_add]))

theorem smul (hf : WaveEven w r n f) (ha : a ≲[w.scale.sub] 1) :
    WaveEven w r n (a • f) :=
  hf.rescale (ha.mul_left .rfl)

theorem neg (hf : WaveEven w r n f) : WaveEven w r n (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : WaveEven w r n f) (hk : WaveEven w r n k) : WaveEven w r n (f - k) :=
  (hf.add hk.neg).congr (.of_forall (sub_eq_add_neg f k).symm)

theorem copy (hf : WaveEven w r n f) (b : Bool) : WaveEven w r n (fun _ => f b) :=
  PriceFast.copy hf b

end WaveEven

namespace ShiftFilm

variable {f k : Hy (Duo Film)}

theorem zero : ShiftFilm w r n 0 :=
  ⟨EvenFilm.zero, WaveFilm.zero, WaveEven.zero⟩

theorem congr (hf : ShiftFilm w r n f) (e : Ev (f = k)) : ShiftFilm w r n k :=
  ⟨hf.slow.congr e, hf.wave.congr e, hf.even.congr e⟩

theorem add (hf : ShiftFilm w r n f) (hk : ShiftFilm w r n k) : ShiftFilm w r n (f + k) :=
  ⟨hf.slow.add hk.slow, hf.wave.add hk.wave, hf.even.add hk.even⟩

theorem smul (hf : ShiftFilm w r n f) (ha : a ≲[w.scale.sub] 1) :
    ShiftFilm w r n (a • f) :=
  ⟨hf.slow.smul ha, hf.wave.smul ha, hf.even.smul ha⟩

theorem neg (hf : ShiftFilm w r n f) : ShiftFilm w r n (-f) :=
  (hf.smul (a := -1) (.neg .rfl)).congr (.of_forall (neg_one_smul ℝ f))

theorem sub (hf : ShiftFilm w r n f) (hk : ShiftFilm w r n k) : ShiftFilm w r n (f - k) :=
  (hf.add hk.neg).congr (.of_forall (sub_eq_add_neg f k).symm)

theorem copy (hf : ShiftFilm w r n f) (b : Bool) : ShiftFilm w r n (fun _ => f b) :=
  ⟨hf.slow.copy b, hf.wave.copy b, hf.even.copy b⟩

theorem weaken (hf : ShiftFilm w r n f) (le : m ≤ n) : ShiftFilm w r m f :=
  have h : evenUp m ≤ evenUp n := by unfold evenUp; omega
  ⟨hf.slow.weaken h, hf.wave.weaken le, hf.even.weaken h⟩

end ShiftFilm

namespace Level

variable {x y : Hy (Duo Film)} {Γ : Hy WaveFn}

theorem congr (hx : Level w r Γ x) (e : Ev (x = y)) : Level w r Γ y :=
  ⟨hx.toSlowRow.congr e, hx.roll.congr (e.mono fun h => by rw [h]),
    hx.periodic.mp (e.mono fun h => by rw [h]; exact id), hx.slow.congr e,
    fun h => (hx.nonlinear h).congr (e.mono fun t => by rw [t]),
    fun h => (hx.linear h).congr e, hx.even.congr e⟩

theorem copy (hx : Level w .run Γ x) (b : Bool) : Level w .run Γ (fun _ => x b) :=
  ⟨hx.toSlowRow.copy b, hx.roll.copy b, hx.periodic.mono fun h u hu _ => h u hu b,
    hx.slow.copy b, fun h => (hx.nonlinear h).copy b, fun h => (hx.linear h).copy b,
    hx.even.copy b⟩

end Level

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
