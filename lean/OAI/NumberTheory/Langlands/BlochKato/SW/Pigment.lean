module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Chisel
public import OAI.NumberTheory.Langlands.Permit

/-!
# Pigments for relative readings

Cables as pulses; common hue; realizable readings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Analysis.Langlands

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T}
  {r : Roll K} {k : ℕ}

abbrev Ages (B : Movie K n 1) (T : Type) := ∀ k, T → Age (B.C.G k)

/-- Wire register. -/
abbrev SpoolLab (B : Movie K n 1) (k : ℕ) :=
  ALab.ofFinite (Sq n → B.D.W k)

/-- Convert a column reading to a hom. -/
def spoolHom (B : Movie K n 1) (k : ℕ) :
    Reel.Read B.D n 1 k →+ ((WordsLab B k) →+ (SpoolLab B k)) where
  toFun A := ⟨⟨fun x => blowUp n A *ᵥ x, mulVec_zero _⟩, mulVec_add _⟩
  map_zero' := AddMonoidHom.ext fun x => by
    change blowUp n (0 : Reel.Read B.D n 1 k) *ᵥ x = 0
    rw [blowUp_zero,zero_mulVec]
  map_add' A B := AddMonoidHom.ext fun x => by
    change blowUp n (A+B) *ᵥ x = _
    rw [blowUp_add,add_mulVec]
    rfl

namespace Hall
variable (H) (f : Ages B T)

/-- Relative wire before taking n columns. -/
def transfer (c : Cable T) (l : B.C.A k) :=
  if (H.seat c.1).patch = .rel ∧ c.2 = false then
    (H.seat c.1).colored H.gear (l⁻¹)
  else 0

def pulse (k) (c : Cable T) :
    Pulse (B.C.G k) (B.C.A k) (WordsLab B k) (SpoolLab B k) :=
  ⟨f k c.1, fun l => spoolHom B k (H.transfer c l)⟩

end Hall

namespace Seat

lemma realizes {g : Gear B} {s : Seat} (sw : B.SW) (e : s.patch = .rel) :
    (B.enc B.d).Realizes k (fun l => s.colored g ((if s.low then l⁻¹ else l)⁻¹)) := by
  have pal := sw.palette B.d
  have both : B.d ∈ Set.Icc B.d B.d := ⟨le_rfl,le_rfl⟩
  simp only [colored,signal,twist,color,e,ite_true]
  cases el : s.low
  · simp only [Bool.false_eq_true,ite_false,expo,map_inv,_root_.zpow_neg,zpow_natCast,
      inv_pow,inv_inv,Units.val_pow_eq_pow_val]
    cases s.right B
    · exact pal.O_inv k B.d both
    · exact pal.tilde_inv k B.d both
  · simp only [ite_true,inv_inv,expo,zpow_natCast,Units.val_pow_eq_pow_val]
    cases s.right B
    · exact pal.O k B.d both
    · exact pal.tilde k B.d both

lemma dye_mask (z : Patch.rel.X B.C k) :
    Patch.rel.Mask z ↔ B.C.dye k (B.C.label k z.2) = 1 := by
  rw [B.C.dye_label]; rfl

lemma pigment (sw : B.SW) {z : Patch.rel.X B.C k} (hz : Patch.rel.Mask z) :
    B.C.pigment k (B.C.label k z.2) = 1 := by
  trans GField.res sw.mask (B.C.dye k (B.C.label k z.2))
  · simp [Reel.pigment,Reel.dye]
  · rw [(dye_mask z).mp hz,map_one]

end Seat

namespace Stock

variable {d : Drum T} {f : Ages B T} {b L : ℝ} (h : Stock H r b d f L) (sw : B.SW)

include h sw

lemma slot (s : T) : (B.C.stencil k).Slot (f k s) := by
  have hs := h.sound.seat s
  have pigment (z : Patch.rel.X B.C k) (hz : f k s z ≠ 0) :
      B.C.pigment k (B.C.label k z.2) = 1 := by
    apply Seat.pigment sw
    by_contra e
    exact hz ((h.fits.rel ..).trans (Seat.depth_off fun hz' => e hz'.2.2))
  obtain ⟨x,y,xy,u⟩ := hs.short
  refine ⟨fun z => (hs.nonneg (C:=B.C) (k:=k) .rel z).trans_eq (h.fits.rel k s z).symm, ?_, ⟨x,y,xy,?_⟩,
    fun z w hz hw => (pigment z hz).trans (pigment w hw).symm⟩
  · intro z w e g
    change B.C.label k z.2 = B.C.label k w.2 at g
    simp only [h.fits.rel,Seat.depth,Set.indicator_apply,Seat.life, Set.mem_ofPred_eq,Seat.dye_mask,g,
      Patch.y,e]
  · intro z hz
    exact (h.fits.rel ..).trans (Seat.depth_off fun h => hz (u h.2.1))

lemma eligible (c : Cable T) (a : WordFree B.D.ℓ.val k (SpoolLab B k)) :
    (H.pulse f k c).Eligible (B.enc B.d) (H.seat c.1).low (b*L) := by
  refine ⟨h.slot sw c.1, fun z => ?_, ?_, a⟩
  · apply le_trans _ h.thick
    have e := (h.sound.seat c.1).thickness .rel z
    rw [← h.fits.rel] at e
    simpa only [Patch.fee,ite_mul,one_mul] using! e
  · refine Reel.Encoder.Realizes.map (A:=fun g =>
      H.transfer c (if (H.seat c.1).low then g⁻¹ else g)) ?_ (spoolHom B k)
    by_cases e : (H.seat c.1).patch = .rel ∧ c.2 = false
    · simp only [Hall.transfer,ite_eq_left e]
      exact Seat.realizes sw e.1
    · simp only [Hall.transfer,ite_eq_right e]
      exact Reel.Encoder.Realizes.zero

lemma chord [Fintype T] (k) : (B.C.stencil k).Chord (H.pulse f k) :=
  ⟨fun c => h.slot sw c.1, fun c c' => h.aligned k c.1 c'.1⟩

end Stock

variable [Fintype T]

/-- Cable tap for the mask of a relative pulse. -/
def tap (B : Movie K n 1) (k : ℕ) (c : Cable T) :
    PinsLab B T k →+ SpoolLab B k where
  toFun z i := z (c,i)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma tap_onto : Function.Surjective (fun z c => tap B k (T:=T) c z) :=
  fun u => ⟨fun (c,i) => u c i, rfl⟩

abbrev Hall.strings (H : Hall B T) (f : Ages B T) (k) (c : Cable T) :=
  (H.pulse f k c).maskWith (tap B k c)

lemma Hall.strings_read (H : Hall B T) (f : Ages B T)
    (z : Patch.rel.X B.C k) (c : Cable T) (hz : (H.seat c.1).depth .rel z ≠ 0)
    (x : Tape B T k) :
    (H.strings f k c).read (B.C.label k z.2) x =
      (H.head fun _ => Patch.rel.label z).get x c := by
  have hp : (H.seat c.1).patch = .rel := by
    by_contra e
    exact hz (Seat.depth_off fun h => e h.1.symm)
  change blowUp n (H.transfer c _) *ᵥ x.1 + _ = H.sample c _ *ᵥ x.1 + _
  have : blowUp n (H.transfer c (B.C.label k z.2)) = H.sample c (Patch.rel.label z) := by
    simp only [Hall.transfer,hp,true_and, Hall.sample]
    cases c.2 <;> rfl
  rw [this]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.SW
