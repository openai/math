module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Alpine
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Replay
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Repeatable moon and annual tacks
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Filter _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {V : UFrame J}
    {T : Theme J}
variable [Serre.Available.{0}]
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
variable {t : Twin} {F G : Face} {s : ℕ → ℕ} {n : T.Records}
variable {π : (W.bind R).Reindex V}

open Cache Sweep Cuisine DG Probe
variable {Z : Type}

variable {w : Years K T} {h : Perch w V t.fx t.fy n}

abbrev row (π : (W.bind R).Reindex V) (h : Perch w V F G n) (i : L) :
    Perch (w.pull (π.piece i)) (R i) F G (n.pull (π.piece i)) :=
  ⟨h.toConfig.pull (π.piece i)⟩

abbrev rowMoon (π : (W.bind R).Reindex V) (l : Aglet J) (i : L) : Aglet (H i) :=
  ⟨fun j => l.w (π.piece i j), l.width⟩

omit [Serre.Available] in
lemma rows (π : (W.bind R).Reindex V) {p : J → Prop} (a : ∀ᶠ j in V.f, p j) :
    ∀ᶠ i in W.f, ∀ᶠ j in (R i).f, p (π.piece i j) :=
  π.tendsto'.eventually a

omit [Serre.Available] in
lemma use_rows (π : (W.bind R).Reindex V) {k : J → Supply.Kit} {r : J → Set ℕ} {a : J → Tokens}
    (u : Usage V k F r a) :
    ∀ᶠ i in W.f, Usage (R i) (k ∘ (π.piece i)) F (r ∘ (π.piece i)) (a ∘ (π.piece i)) := by
  obtain ⟨_, bt, b⟩ := u.spare.batchSpare
  obtain ⟨_, st, s⟩ := u.spare.roleSpare
  filter_upwards [rows π u.valid, rows π u.fits, rows π u.regular,
    rows π u.roles, rows π b, rows π s] with i v t n j q z
  exact ⟨⟨v, t⟩, n, j, ⟨_, bt, q⟩, ⟨_, st, z⟩⟩

namespace Thermo

lemma Satellite.rows (π : (W.bind R).Reindex V) {o : Thermo t} {τ : Task Z} {l : Aglet J}
    (c : o.Satellite h τ l)
    (e : ∀ᶠ j in V.f, (l.w j).width = l.width) :
    ∀ᶠ i in W.f, o.Satellite (row π h i) τ (rowMoon π l i) := by
  filter_upwards [Mountain.rows π e, use_rows π c.1.usage] with i a b
  exact ⟨⟨b, (Approaches.const c.1.width.supports).congr (a.mono fun _ u => u.symm)⟩, c.2⟩

end Thermo

namespace Beam

abbrev light (b : Beam F) (w : Years K T) (p : w.Buttons) (i : ℕ) (n) :=
  w.beacon p (b.lot i) F n

abbrev tack (b : Beam F) (w : Years K T) (p : w.Buttons) (i : ℕ) (n) (y : ℚ) :=
  (b.light w p i n).ruler.sheet (bundle _ (fun _ => y))

variable {b : Beam F} {i : ℕ} {p : w.Buttons}

lemma gleams [Forge.DialLaw]
    (g : w.Grown V p s F n) (ok : (b.lot i).Ok F s) :
    (b.light w p i n).Valid ((w.stage V).bill F n) b.stencil 1 (.id _) :=
  let ⟨_, g⟩ := g
  g.beacon ok

lemma tacks [Forge.DialLaw]
    (g : w.Grown V p s F n) (ok : (b.lot i).Ok F s) (y) :
    ∃ q, (b.tuner ((w.stage V).bill F n).studio).Tuned q y ∧ q.val = b.tack w p i n y :=
  let a := (gleams g ok).calibrated
  ⟨_, ⟨a.rank _, a.label _⟩, rfl⟩

omit [Serre.Available] in
lemma light_pull (f : I → J) :
    b.light (w.pull f) (fun j => p (f j)) i (n.pull f) =
      (b.light w p i n).retake f :=
  Years.beacon_pull _ f

end Beam

abbrev rowSheet {N : J → Ac.{0}} {D : Type} (f : I → J)
    (s : Sheet N D) : Sheet (fun j => N (f j)) D :=
  ⟨fun j => s.box (f j), s.tag.retake f⟩

omit [Serre.Available] in
lemma Beam.tack_pull (b : Beam F) {i : ℕ} {p : w.Buttons} (f : I → J) (y) :
    b.tack (w.pull f) (fun j => p (f j)) i (n.pull f) y =
      rowSheet f (b.tack w p i n y) := by
  unfold tack
  rw [light_pull]
  rfl

namespace Thermo

abbrev lamp (o : Thermo t) (p : w.Buttons) (h : Perch w V t.fx t.fy n) :=
  o.X.light h.ex p o.d n

abbrev tack (o : Thermo t) (p : w.Buttons) (h : Perch w V t.fx t.fy n) :=
  o.Y.tack h.ey p o.d n

variable {o : Thermo t} {p : w.Buttons}

omit [Serre.Available] in
lemma lamp_row (i) :
    o.lamp (fun j => p (π.piece i j)) (row π h i) =
      (o.lamp p h).retake (π.piece i) :=
  Beam.light_pull (w := h.ex) _

omit [Serre.Available] in
lemma tack_row (i) (y) :
    o.tack (fun j => p (π.piece i j)) (row π h i) y =
      rowSheet (π.piece i) (o.tack p h y) :=
  Beam.tack_pull (w := h.ey) _ _ _

variable [Forge.DialLaw] {τ : Task Z} {g : Grant Z w V n}

namespace Permit
variable (a : o.Permit p s h g τ)
include a

lemma lamp :
    (o.lamp p h).Valid h.billX o.X.stencil 1 (.id _) :=
  Beam.gleams a.validAt.gx (a.ready.x.lot a.ready.dx)

variable [GeneralizedBooleanAlgebra Z] [MintLaw]

lemma tack (y) (l) :
    ∃ q, (o.kite h g τ l).y.Tuned q y ∧ q.val = o.tack p h y :=
  Beam.tacks a.validAt.gy (a.ready.y.lot a.ready.dy) y

end Permit
end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
