module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Chimes

/-!
# The cast of a word

Word estimates (ADS jbelt) and detection geometry are conveniently
phrased after ordering the signed letters. In particular, we need
the probe words to come with a casting as in the detector templates,
with sign control on the long list of legs. This supplies geometry
for the long-word wavefront argument as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Det

variable [Zoom]

abbrev Cast (b : Book) (N : ℕ) := Quire N → ℤˣ × b.Wave

variable {a b : Book} {N : ℕ}

def Cast.ink (σ : Cast b N) : Ink b.Wave := Finset.univ.val.map σ
def Cast.Represents (σ : Cast b N) (w : Word b.Wave) := σ.ink = w.ink
def Cast.Ahead (σ : Cast b N) := ∀ i : Fin N, (σ (.inr i)).1 = 1

section
variable [Request] [Design] [Forecast]

def Book.sreed (s : Stage) (b : Book) (i : ℤˣ × b.Wave) : Reed :=
  if i.1 = 1 then b.reed s i.2 else (b.reed s i.2).opp

def Cast.score (σ : Cast b N) (s : Stage) (y : K) : Score N :=
  fun i =>
    let r := b.sreed s (σ i)
    ((r.B - y * r.q, r.q), r.2)

def Book.TannerWF (s : Stage) (b : Book) : Prop :=
  ∀ p : b.Probe, ∃ y N, ∃ σ : Cast b N, σ.Represents (b.probe p) ∧ σ.Ahead ∧
    ∃ w, Arranged s.model w ∧ Shadows ((σ.score s y).shape s) w

end

namespace Cast

variable {σ : Cast b N} {w : Word b.Wave}

theorem Represents.len (h : σ.Represents w) : w.len = 5 + N := by
  rw [Word.len, ← h, ink]
  simp [Quire]

theorem Represents.mem (h : σ.Represents w) {i : ℤˣ × b.Wave} :
    i ∈ w.ink ↔ ∃ j, σ j = i := by rw [← h, ink]; simp

theorem Represents.mem_support (h : σ.Represents w) (j) :
    (σ j).2 ∈ w.support :=
  Word.mem_support_iff.mpr ⟨_, h.mem.mpr ⟨j, rfl⟩⟩

theorem Represents.dot {M : Type} [AddCommGroup M] (h : σ.Represents w)
    (f : b.Wave → M) :
    w.dot f = ∑ j, ((σ j).1 : ℤ) • f (σ j).2 := by
  have he := Word.dot_word w.ink f
  rw [Word.word_ink, ← h, ink, Multiset.map_map] at he
  exact he

def push (e : InBook a b) (ρ : Cast a N) : Cast b N :=
  fun i => ((ρ i).1, e.wave (ρ i).2)

theorem Represents.push {ρ : Cast a N} {v : Word a.Wave}
    (h : ρ.Represents v) (e : InBook a b) :
    (ρ.push e).Represents (v.push e.wave) := by
  rw [Represents, Word.ink_push e.wave.injective, ← h, Ink.push, ink, ink,
    Multiset.map_map]
  rfl

end Cast

variable [Request] [Design] [Forecast]

theorem Cast.score_push {e : InBook a b} (h : e.Respects) (ρ : Cast a N)
    (s : Stage) (y : K) :
    (ρ.push e).score s y = ρ.score s y := by
  funext i
  simp only [Cast.score, Cast.push, Book.sreed, Book.reed, Book.note, Book.lab,
    h.freq, h.voice]

theorem Book.TannerWF.push {s : Stage} {e : InBook a b} (ha : a.TannerWF s)
    (h : e.Respects) (hf : e.Full .tanner) :
    b.TannerWF s := by
  intro p
  obtain ⟨p, rfl⟩ := hf.probe rfl p
  obtain ⟨y,N,ρ,hr,hd,w,hw,hsh⟩ := ha p
  refine ⟨y, N, ρ.push e, ?_, hd, w, hw, ?_⟩
  · rw [h.probe]
    exact hr.push e
  · rw [ρ.score_push h]
    exact hsh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
