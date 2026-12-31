module

public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Wires.Offset
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Linarith

/-!
# Gauge algebra

Change gauges of through matrices. Only the `Raised` relation passes
through Laurent matrices; otherwise working integrally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open CategoryTheory.Langlands.Powrs

variable {B : Cloud}
variable {X Y Z : B.N}
local notation "R" => B.R.active.wr
local notation "Pu" => B.R.stored.Supports ⊥

variable [B.Central] {s t d : ℝ}

/-- A gauge with explicit inverse up to nonnegative scalar cost. Pure. -/
structure Gauge (X : B.N) where
  g : B.W.Mat X X
  h : B.W.Mat X X
  k : ℝ
  nonneg : 0 ≤ k
  pg : Pu g
  ph : Pu h
  hg : h ≫ₐ g = B.W.scalar k X

variable (G : Gauge X)

lemma Gauge.rg : B.W.Reaches G.g G.k := by
  intro d
  have e := (B.W.period_scalar G.k X).reaches d
  rw [← G.hg, B.W.coeff_seq, Mor.range_seq] at e
  exact e.trans (Mor.push_le_range ..)

lemma Gauge.gh : G.g ≫ₐ G.h = B.W.scalar G.k X := by
  apply G.rg.cancel_left rfl
  rw [Mor.seq_assoc, G.hg, B.W.scalar_seq]

def Gauge.flip : Gauge X :=
  ⟨G.h, G.g, G.k, G.nonneg, G.ph, G.pg, G.gh⟩

lemma Gauge.rh : B.W.Reaches G.h G.k := G.flip.rg

def Gauge.one (X : B.N) : Gauge X :=
  ⟨aid _, aid _, 0, le_rfl, B.R.stored.supports_aid ..,
    B.R.stored.supports_aid .., by rw [B.W.scalar_zero, Mor.aid_seq]⟩

def Gauge.extBy (Y : B.N) : Gauge (X ⊗ₒ Y) :=
  ⟨R G.g Y, R G.h Y, G.k, G.nonneg, G.pg.wr _, G.ph.wr _,
    by rw [← Active.wr_seq, G.hg, B.scalar_wr]⟩

/-- Arrow after gauge change and scaling. -/
def Raised (H : Gauge Y) (s : ℝ) (a f : B.W.Mat X Y) : Prop :=
  mono 0 (G.g ≫ₐ f) = mono s (a ≫ₐ H.g)

variable {G} {H : Gauge Y} {J : Gauge Z}
variable {a b f g : B.W.Mat X Y}

lemma raised_zero :
    Raised G H 0 a f ↔ G.g ≫ₐ f = a ≫ₐ H.g :=
  B.W.mono_inj 0

lemma Raised.uniq (hf : Raised G H s a f) (hg : Raised G H s a g) : f = g :=
  G.rg.cancel ((B.W.mono_inj 0).mp (hf.trans hg.symm))

lemma Raised.compare (hf : Raised G H s a f) (hg : Raised G H t b g)
    (est : s = t) (eab : a = b) : f = g := by
  subst t b
  exact hf.uniq hg

lemma raised_nil : Raised G H s 0 0 := by
  have e (u : ℝ) : mono u (0 : B.W.Mat X Y) = 0 :=
    add_left_cancel (a := mono u 0) (by rw [← mono_add, add_zero, add_zero])
  rw [Raised, Mor.seq_zero, Mor.zero_seq, e, e]

lemma Raised.add (hf : Raised G H s a f) (hg : Raised G H s b g) :
    Raised G H s (a+b) (f+g) := by
  unfold Raised at *
  rw [Mor.seq_add, Mor.add_seq, mono_add, mono_add, hf, hg]

lemma Raised.sub (hf : Raised G H s a f) (hg : Raised G H s b g) :
    Raised G H s (a-b) (f-g) := by
  unfold Raised at *
  apply add_right_cancel (b := mono 0 (G.g ≫ₐ g))
  rw [← mono_add, ← Mor.seq_add, sub_add_cancel, hf, hg,
    ← mono_add, ← Mor.add_seq, sub_add_cancel]

lemma Raised.seq {b g : B.W.Mat Y Z} (hf : Raised G H s a f) (hg : Raised H J t b g) :
    Raised G J (s+t) (a ≫ₐ b) (f ≫ₐ g) := by
  unfold Raised at *
  calc
    _ = mono 0 (G.g ≫ₐ f) ≫ₐ mono 0 g := by rw [mono_seq, add_zero, Mor.seq_assoc]
    _ = mono s a ≫ₐ mono 0 (H.g ≫ₐ g) := by rw [hf, mono_seq, mono_seq, Mor.seq_assoc]
    _ = _ := by rw [hg, mono_seq, Mor.seq_assoc]

private lemma mshift (ht : 0 ≤ t) (s : ℝ) (f : B.W.Mat X Y) :
    mono s (B.W.scalar t X ≫ₐ f) = mono (s+t) f := by
  rw [mono_shift (show s ≤ s+t by linarith), add_sub_cancel_left]
  rfl

lemma raised_iff :
    Raised G H s a f ↔ mono G.k f = mono s (G.h ≫ₐ a ≫ₐ H.g) := by
  constructor
  · intro h
    have e := congrArg (mono 0 G.h ≫ₐ ·) h
    rwa [mono_seq, ← Mor.seq_assoc, G.hg, mshift G.nonneg,
      mono_seq, zero_add, zero_add, zero_add] at e
  · intro h
    have e := congrArg (mono (-G.k) G.g ≫ₐ ·) h
    rw [mono_seq, mono_seq, ← Mor.seq_assoc G.g G.h, G.gh,
      mshift G.nonneg, neg_add_cancel, show -G.k+s+G.k=s by linarith] at e
    exact e

/-- A possible change of gauge, when integral. -/
def rise (G : Gauge X) (H : Gauge Y) (s : ℝ) (a : B.W.Mat X Y) :
    B.W.Mat X Y :=
  Classical.epsilon (Raised G H s a)

lemma rise_ok (h : B.W.Delay (G.h ≫ₐ a ≫ₐ H.g) (G.k - s)) :
    Raised G H s a (rise G H s a) := by
  obtain ⟨f,hf⟩ := (B.W.offset_mono _ G.k s).mpr h
  exact Classical.epsilon_spec (show ∃ f, Raised G H s a f from ⟨f,raised_iff.mpr hf.symm⟩)

lemma Raised.delay_after (hf : Raised G H s a f) (x : B.W.Mat Z X) (d : ℝ) :
    B.W.Delay (x ≫ₐ f) d ↔
      B.W.Delay (x ≫ₐ G.h ≫ₐ a ≫ₐ H.g) (d + G.k - s) := by
  have e := congrArg (mono 0 x ≫ₐ ·) (raised_iff.mp hf)
  rw [mono_seq, mono_seq, zero_add, zero_add] at e
  rw [← B.W.offset_mono, ← e, B.W.offset_mono, add_sub_cancel_right]

lemma Raised.delay (hf : Raised G H s a f) (d : ℝ) :
    B.W.Delay f d ↔ B.W.Delay (G.h ≫ₐ a ≫ₐ H.g) (d + G.k - s) := by
  rw [← B.W.offset_mono, ← raised_iff.mp hf, B.W.offset_mono, add_sub_cancel_right]

lemma raised_clear {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (eq : s + d = e) :
    Raised G H s a f ↔
      B.W.scalar d X ≫ₐ G.g ≫ₐ f =
        B.W.scalar e X ≫ₐ a ≫ₐ H.g := by
  rw [Raised, ← B.W.mono_inj (-d), mshift hd, mshift he, neg_add_cancel,
    show -d+e=s by linarith]

lemma Raised.paid (hf : Raised G H s a f) (hs : s ≤ G.k) :
    B.W.scalar (G.k-s) X ≫ₐ f = G.h ≫ₐ a ≫ₐ H.g := by
  rw [← B.W.mono_inj s, mshift (sub_nonneg.mpr hs), add_sub_cancel,
    raised_iff.mp hf]

private lemma can_clear (s : ℝ) : ∃ d e, 0 ≤ d ∧ 0 ≤ e ∧ s + d = e := by
  exact ⟨_, _, le_max_left 0 (-s), by linarith [le_max_right 0 (-s)], rfl⟩

lemma Raised.wr (hf : Raised G H s a f) (Z : B.N) :
    Raised (G.extBy Z) (H.extBy Z) s (R a Z) (R f Z) := by
  obtain ⟨_,_,hd,he,eq⟩ := can_clear s
  rw [raised_clear hd he eq] at hf ⊢
  simpa only [Gauge.extBy, Active.wr_seq, B.scalar_wr] using congrArg (R · Z) hf

omit [B.Central] in
lemma pure_fix (hf : Pu f) (m : B.S.Move) : B.R.stored.move m f = f :=
  hf.fix (fun t ht => by rw [le_bot_iff.mp ht, B.S.act_bot, B.S.act_bot])

lemma Raised.move (hf : Raised G H s a f) (m : B.S.Move) :
    Raised G H s (B.R.stored.move m a) (B.R.stored.move m f) := by
  obtain ⟨_,_,hd,he,eq⟩ := can_clear s
  rw [raised_clear hd he eq] at hf ⊢
  simpa only [B.R.stored.move_seq, B.scalar_move, pure_fix G.pg, pure_fix H.pg]
    using congrArg (B.R.stored.move m) hf

lemma Raised.pure (hf : Raised G H s a f) (ha : Pu a) : Pu f := by
  intro m n hm
  exact (hf.move m).compare (hf.move n) rfl (ha hm)

lemma scalar_pure (X : B.N) (s : ℝ) : Pu (B.W.scalar s X) := by
  intro m n hm
  rw [B.scalar_move, B.scalar_move]

lemma raised_price (G : Gauge X) (hs : 0 ≤ s) :
    Raised G G s (aid _) (B.W.scalar s X) := by
  rw [raised_clear (le_refl 0) hs (add_zero s), B.W.scalar_zero, Mor.aid_seq,
    Mor.aid_seq, B.W.scalar_seq]

lemma raised_aid (G : Gauge X) : Raised G G 0 (aid _) (aid _) := by
  rw [raised_zero, Mor.seq_aid, Mor.aid_seq]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
