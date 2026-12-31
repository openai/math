module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Star

/-!
# Cheapness and matching regimes
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)} {S : Finset (Place ℚ)}
  {k : ℝ} {x y : ℕ} {a c : ℝ} {d : Paint K}

open scoped _root_.Topology

def arc := Real.log 2 / 100

lemma arc_pos : 0 < arc := div_pos (Real.log_pos (by norm_num)) (by norm_num)

def Vanish (r : ℝ) (p : Gauge K → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ H : ℝ, 0 < H →
    ∀ᶠ l in atBot, ∀ F, Needle F r l H → p ⟨δ,F⟩

variable {q : Floor K} {b : Boom K} {G r : ℝ}

namespace Star
variable {v : ℕ → ℝ} {h : Space b q x y v d}

def wink (s : Star h G r) : Filter (Gauge K) :=
  (𝓝[>] 0).bind fun δ => s.far.map fun a => ⟨δ,a.F⟩

lemma wink_mem (s : Star h G r) {p : Gauge K → Prop} :
    (∀ᶠ g in s.wink, p g) ↔
      ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ a in s.far, p ⟨δ,a.F⟩ := Iff.rfl

instance (s : Star h G r) [s.far.NeBot] : s.wink.NeBot := by
  constructor
  intro bot
  have bad : ∀ᶠ _ in s.wink, False := by rw [bot]; exact eventually_bot
  obtain ⟨_,b⟩ := ((s.wink_mem).mp bad).exists
  exact b.exists.choose_spec

lemma wink_vanish (s : Star h G r) {p : Gauge K → Prop} (v : Vanish r p) : ∀ᶠ g in s.wink, p g := by
  rw [s.wink_mem]
  filter_upwards [self_mem_nhdsWithin] with δ d
  filter_upwards [s.far_lag.eventually (v _ d _ s.high)] with a e
  exact e _ a.needle

end Star

variable {D D' : Day K E}

/-- Small kernels requirement. -/
def Tiny (M : Mallet T L D.scalar) (q : Floor K) (S : Finset (Place ℚ)) (k : ℝ) : Prop :=
  ∀ ⦃b x y d c⦄ (p : Pier b q k x y d c),
    ∀ᶠ G in atTop, ∀ s : Star p.toSpace G arc,
      Tendsto (fun g => T.target.length
        ((g : Gauge K).read (T:=T) S x y D c (b.cuts x) d).ker) s.wink (𝓝 0) ∧
      Tendsto (fun g => T.target.length
        ((g : Gauge K).cert S x y M (b.cuts x) d).ker) s.wink (𝓝 0)

/-- Extended generators have matched readings. Required separately from small kernels. -/
structure Resonance (M : Mallet T L D.scalar) (M' : Mallet T L D'.scalar)
    (S : Finset (Place ℚ)) (k : ℝ) : Prop where
  spark {x y c J d} (n : x ≠ y) (j : Bits J) (s : Spark L S k x y c d) :
    Vanish arc (fun g => (g.badge S x y M M' c J d).Match (s.insert M J) (s.insert M' J))
  lunge {x y c J d} (n : x ≠ y) (j : Bits J) (t : Lunge L S k x y c J d) :
    Vanish arc (fun g => (g.badge S x y M M' c J d).Match (t.burn M) (t.burn M'))

variable {M : Mallet T L D.scalar} {M' : Mallet T L D'.scalar}

lemma Resonance.lace (h : Resonance M M' S k)
    (m : Tiny M q S k) (m' : Tiny M' q S k)
    (p : Pier b q k x y d c)
    (l : Kindled M S k x y c (b.cuts x) d)
    (r : Kindled M' S k x y c (b.cuts x) d) :
    Nonempty (Lace M M' S k x y c (b.cuts x) d) := by
  obtain ⟨G,f,f'⟩ := ((m p).and (m' p)).exists
  obtain ⟨s,ns⟩ := Star.exists_far p.toSpace p.cold G arc_pos
  let J := b.cuts x
  have bit : Bits J := .forest p.legal.tree.forest
  have cheap : Badge.Cheap s.wink (fun g => g.badge S x y M M' c J d) :=
    ⟨(f s).1,(f' s).1,(f s).2,(f' s).2⟩
  have a (t : Spark L S k x y c d) := s.wink_vanish (h.spark p.ne bit t)
  obtain ⟨e,g⟩ := cheap.adapt l.stone r.stone l.finite r.finite
    (l.fills.mono (by rintro _ ⟨t,rfl⟩; exact ⟨_,a t⟩))
    (r.fills.mono (by rintro _ ⟨t,rfl⟩; exact ⟨_,a t⟩))
  exact ⟨⟨l,r,e,fun t => g _ _ (a t),fun t => g _ _ (s.wink_vanish (h.lunge p.ne bit t))⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
