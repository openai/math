module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Attune.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Print
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ManeuverTransfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelAligned

/-!
# Reader constructors

## Labels across performances

Along an attunement X → Y. In both cases, a comparison of coefficients
by Along, with Harmonious (compatible with phase) and a two-sided
size comparison (so rays align).

* Self-attunement where the pitches move compatibly. This is the
adjacent-depth reader, `Advance.reader`.
* Target performance has actions at nominal twists (a cabinet
performance in the application), and pitches are an exact match.
This is the motion reader, `Vibrant.reader`.

The labels are seen at peaks via local conditions (Keeps, Carries)
using **the standard section-level transaction of Along**. For
positive glints we use this at the high corner, extending labels
to all four corners if their twists are compatible too.
-/

public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf

open _root_.CategoryTheory CategoryTheory SharedCat Dawn P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J I' J' : Type}
  {v : I → ℝ} {u : J → ℝ} {v' : I' → ℝ} {u' : J' → ℝ}
  {o : Voice}
  {X : Perf C T v u} {Y : Perf C T v' u'}
  {σ τ : State T (o.axes T)} {F : List (Edge ℝ)}
  {D : X.Player o} {E : Y.Player o}

namespace Attune

variable {ρ : J' → J} (q : X.Attune Y ρ)


lemma paired (rev : Lin (u ∘ ρ) u') (D : X.Player o) (E : Y.Player o) (σ) (f : Forest F) :
    PairedPM (X.W o).rays (q.tm o) (D.stave σ F) (E.stave σ F) := by
  obtain ⟨g,b,l⟩ := Twist.reindexMap_aligned (u := (Budget.basic u).u) (I := ↥(o.axes T)) ρ
    (Budget.basic_linLe_reindex q.lin).lin
    (((Budget.basic_lin_inv u).comp ρ).trans (rev.trans (Budget.basic_lin _)))
  have h : (q.tm o).Aligned (X.W o).rays (Y.W o).rays := by
    refine ⟨g,b,fun i t w => ?_⟩
    rw [tm,row, Context.Zone.step_tm_lin]
    exact congrArg LegTwist.plain (l i t w)
  exact ⟨D.stavePM σ f,h.pMat (E.stavePM σ f)⟩

end Attune


namespace Player

open Classical in
private def writeReader {vv : Viewer D.P}
    (f : ∀ σ F, Forest F → ∀ d, vv.Look ((D.stave σ F).obj (X.height σ d)))
    (inc : ∀ σ {d d'} (h : d ≤ d'),
      vv.Follows (f σ [] (by simp) d) (f σ [] (by simp) d')
        ((D.model σ).map (homOfLE ((X.pitch _).monotone h))))
    (π : ∀ σ {F} (k : Forest F) (d),
      vv.Follows (f σ [] (by simp) d) (f σ F k d)
        ((D.π σ F).app _))
    (wire : ∀ {e σ τ} (r : Run e σ τ) (d),
      vv.Follows (f σ [e] (by simp) d) (f τ [e] (by simp) d)
        ((D.play r).app _ _ (X.pitch_step o r d).le)) :
    { R : D.Reader vv // ∀ σ F h d, R.act σ F d = f σ F h d } := by
  let g := fun σ F d => if h : Forest F then f σ F h d else 0
  have e : ∀ σ F h d, g σ F d = f σ F h d := fun _ _ h _ => dite_eq_left h
  refine ⟨⟨g, ?_, ?_, ?_⟩, e⟩
  · intros
    rw [e _ _ (by simp), e _ _ (by simp)]
    apply inc
    assumption
  · intro σ F l k d
    rw [e _ _ (by simp), e _ _ k]
    apply π
  · intros
    rw [e _ _ (by simp), e _ _ (by simp)]
    apply wire

end Player

namespace Attune

section

variable {ρ : J → J}
  (q : X.Attune X ρ) (D)
  {O : D.P ⥤ D.P} [O.Additive]
  (a : D.paint.Along D.paint (q.row o) O)

/-- One-sided pitch condition and the reader compatibility
criterion along a self-attunement. -/
structure Advance : Prop where
  pay σ d : q.tm o (X.height σ d) ≤ X.height σ d
  rev : Lin (u ∘ ρ) u
  harm : q.Harmonious D D a

namespace Advance

variable {q D a} (h : q.Advance D a)

private def writing :=
  Player.writeReader (D := D) (vv := Txn.moving O)
    (fun σ _ k d => (q.txn D D a σ k).move (q.paired h.rev D D σ k) (h.pay σ d))
    (by intro σ x y w; exact Txn.move_le _ _ _ _ ((X.pitch _).monotone w))
    (by intro σ F k d; exact (q.natRel_π D D a σ k).move ..)
    (by intro e σ τ r d
        exact (h.harm.rel_echo r).move _ _ (q.echo_agrees_play D r) _ _
          (X.pitch_step o r d).le)

/-- The adjacent-depth reader. -/
def reader : D.Reader (Txn.moving O) := h.writing.val


variable {d : Form} (k : Forest F) {x : D.P}

lemma sees {b : Seal (D.stave σ F) (X.height σ d) x} {f}
    (p : (q.txn D D a σ k).Keeps b (𝟙 _) f) :
    (Txn.moving O).Sees b (h.reader.act σ F d) f := by
  rw [reader,h.writing.property σ F k d]
  exact p.sees ..

lemma reads {b : Glint (D.stave σ F) (X.height σ d) x} {f}
    (p : (q.txn D D a σ k).TracksGlint b f) :
    (Txn.moving O).Reads b (h.reader.act σ F d) f := by
  rw [reader,h.writing.property σ F k d]
  exact p.reads ..

end Advance
end
end Attune

/-! ### Nominal readers -/

/-- Convenient name for nominal pitch (especially in defeq tests). -/
@[expose, reducible] def noteHeight (Y : Perf C T v' u') {s} (σ : State T s) (d : Form) :=
  Y.song.pitch σ d

lemma note_step {e : Edge ℝ} (s : Run e σ τ) (d : Form) :
    Y.noteHeight σ d + Y.song.step s.live = Y.noteHeight τ d := by
  have k : Y.noteHeight τ d - Y.noteHeight σ d = Y.song.step s.live :=
    (Y.song.pitch_sub σ τ d).trans (Y.song.bias_run s)
  rw [← k, add_sub_cancel]

namespace Player

/-- Motion data on physical staves. Actions at nominal twists;
nominal fee on run wires. -/
structure Amplifier (E : Y.Player o) (B : Bimod.{0} E.P) where
  theta (σ : _) (F : _) : Theta B (E.panel σ F)
  π (σ : _) (F : _) :
    (theta σ []).Natural (theta σ F)
      (Functor.whiskerLeft (Y.scale _).functor (E.π σ F))

  wire {e σ τ : _} (r : Run e σ τ) :
    Theta.Plays (Y.scale _) (theta σ [e]) (theta τ [e]) (Y.song.step r.live) (E.play r)

end Player

namespace Attune

variable {ρ : J' → J}
  (q : X.Attune Y ρ) (D E)
  {O : D.P ⥤ E.P} [O.Additive]
  (a : D.paint.Along E.paint (q.row o) O)

/-- Pitch equality and compatibility along attunement. -/
structure Vibrant : Prop where
  same : q.Equal
  rev : Lin (u ∘ ρ) u'
  harm : q.Harmonious D E a

namespace Vibrant

variable {q D E a} (h : q.Vibrant D E a)
  {B : Bimod.{0} E.P} (m : E.Amplifier B)

include h in
lemma match_note σ d :
    Y.scale _ (Y.noteHeight σ d) = q.tm o (X.height σ d) :=
  (h.same.pitch o σ d).symm


private def writing :=
  Player.writeReader (D := D) (vv := Txn.listener O B)
    (fun σ F k d => (q.txn D E a σ k).tune (q.paired h.rev D E σ k) (m.theta σ F)
      (h.match_note σ d))
    (by intro σ x y w
        exact Txn.tune_le _ _ _ _ _ ((Y.song.pitch _).monotone w) ((X.pitch _).monotone w))
    (by intro σ F k d; exact (q.natRel_π D E a σ k).tune _ _ (m.π σ F) _)
    (by intro e σ τ r d
        exact (h.harm.rel h.same r).tune _ _ (m.wire r) _ _ (note_step r d).le
          (X.pitch_step o r d).le)

/-- The motion reader. -/
def reader : D.Reader (Txn.listener O B) := (h.writing m).val

variable {d : Form} (k : Forest F) {x : D.P}

lemma sees {b : Seal (D.stave σ F) (X.height σ d) x} {f}
    (p : (q.txn D E a σ k).Carries (m.theta σ F) (Y.noteHeight σ d) b (𝟙 _) f) :
    (Txn.listener O B).Sees b ((h.reader m).act σ F d) (B.edge f) := by
  rw [reader,(h.writing m).property σ F k d]
  exact p.sees ..

lemma reads {g : Glint (D.stave σ F) (X.height σ d) x} {f n}
    (p : (q.txn D E a σ k).Carries (m.theta σ F) n g.hat g.pin f)
    (hg : Txn.ArmAngles (q.tm o) (Y.scale _) g.pane (Y.noteHeight σ d) n) :
    (Txn.listener O B).Reads g ((h.reader m).act σ F d) (B.edge f) := by
  rw [reader,(h.writing m).property σ F k d]
  exact p.reads _ _ hg


end Vibrant
end Attune
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf
