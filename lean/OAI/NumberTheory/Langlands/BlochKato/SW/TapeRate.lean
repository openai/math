module

public import OAI.NumberTheory.Langlands.BlochKato.SW.TicketLaw
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous

/-!
# Thermal estimates on tape

Rates, tape sound requests, uniform bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Filter _root_.MeasureTheory Lab EN _root_.Matrix
open scoped Classical

private lemma rate_stripe (X : Geo finiteKit) (M : Type) [Fintype M]
    (W : Type) [Finite W] [Nonempty W] (h : rate X (Lab.ofFinite W) = 1) :
    rate X (Lab.ofFinite (M → W)) = Fintype.card M := by
  let p : Parts (Lab.ofFinite (M → W)) (fun _ : M => Lab.ofFinite W) :=
    ⟨fun i x => x i, fun _ => Lab.isMap_finiteKit .., Function.bijective_id⟩
  rw [Tone.rate_parts X p]
  simp [h]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}
variable [Fintype T] {k : ℕ}

/-- Rate of the tape. -/
def tapeMass (n : ℕ) (T : Type) [Fintype T] :=
  bulk n + (Fintype.card (ReelIx n T) : ℝ)

def UnitSpeed (B : Movie K n 1) (X : Geo finiteKit) (k : ℕ) :=
  rate X (Lab.ofFinite (B.D.W k)) = 1

namespace UnitSpeed
variable {X : Geo finiteKit} (h : UnitSpeed B X k)
include h

lemma voice : rate X (Voice B k) = bulk n := by
  simpa [Voice, Payload, FilmIx, Reel.HidIx, bulk] using rate_stripe X (FilmIx n) _ h

lemma speaker : rate X (Speaker B k) = block n := by
  simpa [Speaker, Cal.Sq, block] using rate_stripe X (Cal.Sq n) _ h

lemma tape : rate X (Tape B T k) = tapeMass n T := by
  rw [Tape,rate_prod,h.voice]
  exact congrArg _ (rate_stripe X _ _ h)

end UnitSpeed

/-- Head tone invariant under changing pair of inputs without changing
output comparisons on active seats. -/
lemma Head.congr {d : T → ℝ} (hd : ∀ s, 0 ≤ d s)
    {u v : Head B T k} {x y z w}
    (e : ∀ c : Cable T, d c.1 ≠ 0 → (u.get x c = u.get y c ↔ v.get z c = v.get w c)) :
    u.tone d x y = v.tone d z w := by
  refine le_antisymm
    ((u.le _ _ _ (v.nonneg hd _ _)).mpr fun c hc => ?_)
    ((v.le _ _ _ (u.nonneg hd _ _)).mpr fun c hc => ?_)
  · by_cases h : d c.1 = 0
    · rw [h]; exact v.nonneg hd ..
    · exact v.at_le _ _ _ (mt (e c h).mpr hc)
  · by_cases h : d c.1 = 0
    · rw [h]; exact u.nonneg hd ..
    · exact u.at_le _ _ _ (mt (e c h).mp hc)

/-- Packet addition. -/
def combine (x y : Tape B T k) : Tape B T k :=
  (x.1+y.1,x.2+y.2)

lemma Hall.get_add (H : Hall B T) (l) (x y : Tape B T k) (c) :
    (H.head l).get (combine x y) c = (H.head l).get x c + (H.head l).get y c := by
  dsimp only [head,Head.feed,combine]
  rw [mulVec_add]
  exact add_add_add_comm ..

/-- Cap outside and inside the band. -/
def Deck.loud (D : Deck) := Real.exp D.span * 2

lemma Deck.loud_pos (D : Deck) : 0 < D.loud := by unfold loud; positivity

namespace Hall.Sound

variable (h : H.Sound)
include h

lemma add (a) (z : Patch.X B.C k a) (x y w) :
    H.sound a z (combine x w) (combine y w) = H.sound a z x y :=
  Head.congr (h.temps a z) fun _ _ => by simp [H.get_add]

lemma requests (a) (z : Patch.X B.C k a) : Requests (H.sound a z) :=
  ⟨H.sound_good .., h.sound a z, fun x y v => by
    simpa [combine] using h.add a z x y (0,v)⟩

omit [Fintype T] in
lemma cap_temps (a) (z : Patch.X B.C k a) (s) : H.temps a z s ≤ H.loud := by
  unfold Hall.temps
  by_cases e : z ∈ (H.seat s).life a
  · rw [Seat.depth_of e]
    refine mul_le_mul ?_ ((h.seat s).cap _).2 ((h.seat s).cap _).1 (Real.exp_pos _).le
    unfold Seat.h
    split
    · exact Real.exp_le_exp.mpr ((neg_le_abs _).trans ((h.seat s).zone e).2)
    · exact Real.one_le_exp H.span_nonneg
  · rw [Seat.depth_off e]; exact H.loud_pos.le

lemma bound (a) (z : Patch.X B.C k a) (x y) : |H.sound a z x y| ≤ H.loud := by
  rw [abs_of_nonneg (h.sound ..)]
  exact (Head.le _ _ _ _ H.loud_pos.le).mpr fun _ _ => h.cap_temps ..

lemma dist {X : Geo finiteKit} (g : UnitSpeed B X k) (a) (z : Patch.X B.C k a) :
    dist ((H.sound a z).state X) 0 ≤ H.loud * √(tapeMass n T) := by
  rw [← g.tape]
  exact Tone.dist_state_zero_le _ (h.bound a z)

lemma soft (W : Wave B) (a) : Soft (fun i (z : W.X a i) => H.sound a z) := by
  unfold Hall.sound Head.tone
  refine Soft.ofParts
    (fun _ => a.crisp_label.comp (fun l => (H.head fun _ => l).parts)) ?_
  rintro (_|c)
  · exact Calm.const _
  · exact (((h.seat c.1).tight W).calm _)

end Hall.Sound

end OAI.NumberTheory.Langlands.BlochKato.SW
