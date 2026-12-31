module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Guard
public import OAI.NumberTheory.Langlands.BlochKato.SW.Syllables
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.BlochKato.InkAPI
import OAI.NumberTheory.Langlands.BlochKato.WordFree
import OAI.NumberTheory.Langlands.BlochKato.PlanRead

/-!
# Performing pulses

Grant the chord and bill the catalyst.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Analysis.Langlands

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

class EmitAdds : Prop where
  extend {G : Geo finiteKit} {A : ALab finiteKit} {x : State G A.lab}
    (hx : EmitsPos A x) (B : ALab finiteKit) :
    EmitsPos (A.prod B) (x ⊗ₑ (0 : State G B.lab))
  lon_pos {G : Geo finiteKit} {A : ALab finiteKit} {x : State G A.lab}
    (hx : EmitsPos A x) : 0 ≤ lon x

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} [Fintype T]
  {r : Roll K} {k : ℕ} {E : Engine (B.C.surface r k)}
  {d : Drum T} {f : ∀ k, T → Age (B.C.G k)} {L : ℝ} {ρ : ℕ → ℝ} {q : E.remote.Refs (Voice B k)}

/-- Charge on the mask extension. -/
lemma charge_bill {A : Show B E T} (rig : A.rig = E.remote.tens q 0) (j) :
    charge A j = E.remote.bill j q := by
  rw [charge,rig,Remote.bill]
  let : Fintype (B.C.surface r k).Bad := (E.remote.test j).inst
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun p _ => congrArg (_ * ·) (show lon (_ ⊗ₑ 0) = _ by rw [lon_tens,lon_zero,add_zero])

namespace Stock

variable [EmitAdds]
  (st : Stock H r (ρ B.d) d f L) (sw : B.SW)
  (v : UnitSpeed B E.X k) (pe : E.Permit B.enc ρ)
  (g : E.Grants B.enc ρ L (WordsLab B k) q)

include st v g

lemma charge_cap {A : Show B E T} (rig : A.rig = E.remote.tens q 0) (j) :
    charge A j ∈ Set.Icc 0 (block n * H.cap) := by
  rw [charge_bill rig]
  refine ⟨finsum_nonneg fun p => mul_nonneg (logPrime_pos _).le
    (EmitAdds.lon_pos (g.positive _ p)), (g.bill j).trans ?_⟩
  exact (congrArg (L * ·) v.voice).trans_le st.cap

include sw pe

lemma contribute (free : WordFree B.D.ℓ.val k (SpoolLab B k))
    {A : Show B E T} (ha : A.Valid) (nt : H.Notated A.s)
    (e : A.s.relOnly = (B.C.stencil k).chord (B.C.surface r k) (H.strings f k))
    (rig : A.rig = E.remote.tens q 0) :
    d.pay n ≤ E.cost A.plan := by
  rw [st.fits.pay st.sound v,E.cost_plan]
  have pos : E.remote.Positive (BothLab B T k) A.rig :=
    rig.symm ▸ (fun i p => EmitAdds.extend (g.positive _ _) (PinsLab B T k))
  refine le_trans ?_ (pe.axes ha (nt.positive st.sound) pos)
  rw [rig,e]
  refine le_trans ?_ (pe.assemble (st.chord sw k) (fun c => (H.seat c.1).low)
    tap_onto g.positive)
  refine Finset.sum_le_sum fun c _ => ?_
  have w := g.priceMask (st.eligible sw c free)
  exact w

end Stock

namespace Stock
variable (st : Stock H r (ρ B.d) d f L)

open Stencil

private lemma chord_tone (st : Stock H r (ρ B.d) d f L) (z : TimeGroup (B.C.G k)) :
    ((B.C.stencil k).chord (B.C.surface r k) (H.strings f k)).rel z = H.sound .rel z := by
  let h := H.head fun _ => Patch.rel.label z
  let d := H.temps .rel z
  rw [rel_chord]
  funext x y
  rw [map_peak (fun t : Tone _ => t x y) (fun _ _ => rfl) rfl]
  let u (c : Cable T) := if h.get x c = h.get y c then 0 else d c.1
  trans peak u
  · apply congrArg
    funext c
    simp only [Pi.smul_apply,smul_eq_mul,Pulse.tone,Tone.single]
    rw [show (H.strings f k c).age = f k c.1 from rfl,
      show (B.C.stencil k).label = B.C.label k from rfl,st.fits.rel]
    by_cases e : d c.1 = 0
    · simp [u,e]; exact fun _ => e
    · simp [H.strings_read f z c e,u,h,d,Hall.temps]
  · change peak u = h.tone d x y
    refine le_antisymm (peak_le.mpr ⟨st.sound.sound .., fun c => ?_⟩)
      ((h.le _ _ _ (peak_nonneg u)).mpr fun c hc => ?_)
    · unfold u
      split
      · exact st.sound.sound ..
      · exact h.at_le _ _ _ ‹_›
    · simpa only [show u c = d c.1 from ite_eq_right hc] using le_peak u c

include st

lemma inscription (sw : B.SW) (k) :
    ∃ s : Notes B T r k, s.Valid ∧ H.Notated s ∧
      s.relOnly = (B.C.stencil k).chord (B.C.surface r k) (H.strings f k) := by
  have c := st.chord sw k
  refine st.sound.inscribe (valid_chord _ _ _
    (fun j => (c.slot j).nonneg) (fun j => (c.slot j).narrow) c.aligned)
    (funext (st.chord_tone)) ?_
  rw [← relOnly_chord,Script.axis_relOnly_read]

theorem broadcast [Engine.PrefixAPI] [EmitAdds] (sw : B.SW)
    (hk : 1 ≤ k) (hw : E.Works) (hs : E.SplitOK)
    (v : UnitSpeed B E.X k) (pe : E.Permit B.enc ρ) :
    ∃ A : Show B E T, Broadcast H d A := by
  have free : WordFree B.D.ℓ.val k (WordsLab B k) := (WordFree.word _ _).pi _
  obtain ⟨q,g⟩ := pe.grants hk st.positive free
  obtain ⟨s,ha,nt,e⟩ := st.inscription sw k
  let A : Show B E T := ⟨s,E.remote.tens q 0⟩
  have hp : A.plan.Valid := plan_valid ha
  exact ⟨A, nt, hp, ⟨_,rfl⟩,
    st.contribute sw v pe g ((WordFree.word _ _).pi _) ha nt e rfl,
    st.charge_cap v g rfl, st.guard nt hp hk hw hs g rfl⟩

end Stock

end OAI.NumberTheory.Langlands.BlochKato.SW
