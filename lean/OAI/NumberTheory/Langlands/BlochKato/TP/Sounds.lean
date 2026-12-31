module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Bound

/-! # Arch unary laws -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K}

namespace Octave

variable {u : Cadre.Chords} (A : Octave D u) (T : TanShift D.E)

structure Sounds : Prop where
  rise_refl {d} : BoxHigh D.b d → ∀ x, A.rise T d d x = x
  rise_trans {d v w} : BoxHigh D.b d → d ≤ v → v ≤ w → ∀ x,
    A.rise T v w (A.rise T d v x) = A.rise T d w x
  rise_injective {d v} : BoxHigh D.b d → d ≤ v → Function.Injective (A.rise T d v)
  cut_iff {i a p v d w} : BoxSplit D.b i a p v d w → ∀ x y,
    A.cut T v d w x = y ↔ x - A.rise T d v y ∈ LinearMap.range (A.rise T w v)
  cut_add {i a p v d w} : BoxSplit D.b i a p v d w → ∀ x,
    A.rise T d v (A.cut T v d w x) + A.rise T w v (A.cut T v w d x) = x
  thin {d i} : boxWidth D.b d i = 0 → Subsingleton (A.Plot T d)
  rise_ball {d v} : BoxHigh D.b d → d ≤ v → ∀ {r : ℝ}, 0 ≤ r →
    MapsTo (A.rise T d v) ((A.cloud T d).ball r.toNNReal)
      ((A.cloud T v).ball (A.loudness*r).toNNReal)
  rise_bound {d v} : BoxHigh D.b d → d ≤ v →
    (A.cloud T d).Bound (A.cloud T v) (A.rise T d v) A.loudness 0
  cut_bound {i a p v d w} : BoxSplit D.b i a p v d w → ∀ {H : ℝ}, 2 ≤ H →
    (A.cloud T v).Bound (A.cloud T d) (A.cut T v d w)
      (H^A.loudness) (A.loudness * boxVol D.b d / H)
  rise_tame {d v} : BoxHigh D.b d → d ≤ v → ∀ {x}, x ∈ (A.cloud T d).tame →
    A.rise T d v x ∈ (A.cloud T v).tame
  cut_tame {i a p v d w} : BoxSplit D.b i a p v d w →
    ∀ {x}, x ∈ (A.cloud T v).tame → A.cut T v d w x ∈ (A.cloud T d).tame
  rise_lat {d v} : BoxHigh D.b d → d ≤ v → ∀ x,
    A.rise T d v ((A.lattice d).lat T x) = (A.lattice v).lat T (T.extend (D.boost u d v) x)
  cut_lat {i a p v d w} : BoxSplit D.b i a p v d w → ∀ x,
    A.cut T v d w ((A.lattice v).lat T x) = (A.lattice d).lat T (T.extend (D.shear u v d w) x)
  rise_proj {d v} : BoxHigh D.b d → d ≤ v → ∀ x,
    A.rise T d v ((A.lattice d).proj T x) = (A.lattice v).proj T (T.extend (D.boost u d v) x)
  cut_proj {i a p v d w} : BoxSplit D.b i a p v d w → ∀ x,
    A.cut T v d w ((A.lattice v).proj T x) = (A.lattice d).proj T (T.extend (D.shear u v d w) x)
  proj_boost {d v} : d ≤ v → ∀ (m) [NeZero m] x,
    ((D.chordTower u v).proj m (D.boost u d v x)).val = ((D.chordTower u d).proj m x).val
  proj_shear {i a p v d w} : BoxSplit D.b i a p v d w → ∀ (m) [NeZero m] x,
    ((D.chordTower u v).proj m x).val - ((D.chordTower u d).proj m (D.shear u v d w x)).val ∈
      D.X (u.atM m) w

end Octave

namespace Braid

variable {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)

structure Endorsed : Prop extends B.strings.Sounds T where
  rank (d) : (B.cloud T d).rank = .ofReal (2 * boxVol D.b d)
  multi {i a v d} : BoxHigh D.b v → ∀ {g : Finset (Pole K)}, Grid.Apart g →
    Pole.width (Grid.whole g) = boxWidth D.b v i →
    (∀ p ∈ g, BoxSplit D.b i a p v d (v - Finsupp.single i p)) →
    ∀ {r H : ℝ}, 0 ≤ r → 2 ≤ H →
    T.target.h
      {x | ∀ p ∈ g, B.cut T v d (v - Finsupp.single i p) x ∈ (B.cloud T d).ball r.toNNReal}
      ((B.cloud T v).ball (H^B.loudness*r).toNNReal) ≤
        .ofReal (B.loudness * boxVol D.b v / H)

structure Tuned : Prop extends B.keys.Sounds T where
  rank (d) : (B.keys.cloud T d).rank = .ofReal (boxVol D.b d)
  reflect {d v} : BoxHigh D.b d → d ≤ v → ∀ {r : ℝ}, 0 ≤ r → ∀ {x},
    B.keys.rise T d v x ∈ (B.keys.cloud T v).ball r.toNNReal →
    x ∈ (B.keys.cloud T d).ball (B.keys.loudness*r).toNNReal

end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
