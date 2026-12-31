module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Life
import OAI.NumberTheory.Langlands.BlochKato.Cal.ChannelTable

/-!
# Wiring on masked legs

Relative-leg position limits. Circuit operations of uncoloring a
present badge. Rounded scalar circuit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {p : Nat.Primes}

namespace Wave

variable (W)

abbrev address (j : ℤ) (i) (z : W.Ray p i) := B.C.blur _ (B.C.leg _ j z)

abbrev path (w : W.Dot p) := LegList.around (C:=B.C) w.u (fun z => W.k z.1) Sigma.snd

lemma crisp_label (b) (i) : Crisp (W.label (p:=p) b i) :=
  (patch p b).crisp_label.pull (W.measurable_pull b i)

def position (w : W.Dot p) (j : ℤ) : TimeGroup B.C.base.G :=
  (.ofAdd (w.eval (W.pitch (.leg j))), w.eval (fun i z => (W.address j i z).2))

def Lit (w : W.Dot p) (j : ℤ) :=
  ∀ᶠ z in w.f, B.C.paint (W.address j z.1 z.2).2 = 1

lemma compact_eval (w : W.Dot p) {E : Type*} [TopologicalSpace E] [T2Space E]
    [CompactSpace E] [Nonempty E] (g : ∀ i, W.Ray p i → E) :
    Tendsto (fun z => g z.1 z.2) w.f (𝓝 (w.eval g)) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds'
    (w.1.map (fun z : W.Ω p => g z.1 z.2)) univ_mem
  rw [w.eval_eq (x:=x) hx]
  exact hx

lemma position_lim (w : W.Dot p) (j : ℤ) :
    Tendsto (fun z => W.address j z.1 z.2) w.f (𝓝 (W.position w j)) := by
  have t : Tendsto (fun z => (W.address j z.1 z.2).1) w.f
      (𝓝 (.ofAdd (w.eval (W.pitch (.leg j))))) :=
    (W.calm_pitch p (.leg j)).tendsto w
  have l := t.prodMk_nhds (W.compact_eval w (fun i z => (W.address j i z).2))
  exact l

lemma tunes [NeZero n] (w : W.Dot p) :
    Tunes (pattern B) w.u (fun z => W.k z.1) (fun z => W.pick z.1) (W.path w)
      (W.circuit w) :=
  Pattern.tunes ..

variable {W} {w : W.Dot p} {j : ℤ}

namespace Lit

lemma paint (h : W.Lit w j) : B.C.paint (W.position w j).2 = 1 :=
  tendsto_nhds_unique ((B.C.paint.continuous.tendsto _).comp ((continuous_snd.tendsto _).comp (W.position_lim w j)))
    (tendsto_const_nhds.congr' (EventuallyEq.symm h))

lemma path (h : W.Lit w j) :
    W.path w (fun z => W.label (.leg j) z.1 z.2) (W.position w j) :=
  ⟨j, rfl, h.paint, W.position_lim w j⟩

lemma dye (h : W.Lit w j) :
    ∀ᶠ z in w.f, B.C.dye _ (W.label (.leg j) z.1 z.2) = 1 :=
  h.mono fun _ => (B.C.dye_record_eq_one ..).mpr

end Lit

variable [NeZero n]

lemma round (w : W.Dot p) (x : Bool) (a : ℝ) :
    W.circuit w (raw B x) (raw B x) (fun z => W.pick z.1 a • 1) (a • 1) := by
  rw [← Complex.coe_smul]
  cases x
  · exact (W.tunes w).rounded (.c () none) 1 1 tendsto_const_nhds
  · exact (W.tunes w).rounded (.d () none) 1 1 tendsto_const_nhds

end Wave

namespace Badge

def wash (b : Badge H) (z : W.Ω p) :=
  (b.seat.twist B (W.label b.beam z.1 z.2))⁻¹

namespace Present

variable {b : Badge H} {w : W.Dot p}

lemma lit (h : b.Present w) {j} (e : b.beam = .leg j) : W.Lit w j := by
  have t := h.life
  rw [e] at t
  exact t.mono fun _ hz => hz.2.2

lemma time (h : b.Present w) {j} (e : b.beam = .leg j) :
    (W.position w j).1.toAdd = b.y := by
  have t := h.pitch
  rw [e] at t
  exact w.eval_eq t

variable [NeZero n]

lemma wash (h : b.Present w) (hs : B.SW) :
    W.circuit w (b.seat.stamp B) (raw B b.right)
      (fun z => (b.wash z).val • 1) (b.seat.glow B b.y • 1) := by
  unfold Seat.stamp right Badge.wash Seat.twist Seat.glow
  by_cases k : ∃ j, b.beam = .leg j
  · obtain ⟨j,e⟩ := k
    have hl := h.lit e
    have sub : (pattern B).e none - (pattern B).e b.seat.color = -expo B b.seat.color := by
      simp [expo]
    rw [e,← Complex.coe_smul]
    cases b.seat.right B
    · have t := (W.tunes w).c hl.path () b.seat.color none 1 1
      rw [sub,Int.cast_neg,neg_neg,h.time e] at t
      simpa only [_root_.zpow_neg] using! t
    · have t := (W.tunes w).dWire hl.path (valid_pattern hs) hl.dye hl.paint
        () b.seat.color none 1 1
      rw [sub,Int.cast_neg,neg_neg,h.time e] at t
      simpa only [_root_.zpow_neg] using! t
  · have c : b.seat.color = none := by
      rw [Seat.color,← h.atPatch]
      cases e : b.beam <;> first |rfl |exact (k ⟨_,e⟩).elim
    simp [c,expo]
    exact (W.circuit w).id _

end Present
end Badge

end OAI.NumberTheory.Langlands.BlochKato.SW
