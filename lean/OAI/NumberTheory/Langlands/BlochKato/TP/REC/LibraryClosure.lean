module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.LibraryAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Study.Develop
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig.Spy

/-!
# Saturation and the library of measured experiments
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream Crown
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)}
  {S : Finset (Place ℚ)}

lemma Study.tests (s : Study E F J) (h : {x | s.b x = 1}.Infinite) (y) :
    Nonempty (s.Test y) := by
  obtain ⟨x, ⟨hx, hx'⟩, xy⟩ := (h.sdiff s.v.support.finite_toSet).exists_notMem_finset {y}
  obtain ⟨e,he⟩ := heavy (K:=K) (width s.b s.v y + 1)
  exact ⟨⟨x,e,⟨hx, by simpa using hx'⟩, by simpa using xy, he⟩⟩

lemma ratio_finite (b : ℕ → ℝ) (v : Poles K) : ratio b v ≠ ⊤ :=
  ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

section

variable [Fintype J] {M : Roll F J} {spin : F.Spin} {d : Shift (HD I K)} {η : ℝ}

/-- Unpacked criteria. Keeping this interface avoids large defeq checks. -/
structure Light (b : ℕ → ℝ) (v : Poles K)
    (recov : Recovers S η M spin d) (m : ℝ≥0∞) : Prop where
  infinite : {x | b x = 1}.Infinite
  finite : m ≠ ⊤
  mass {A : Set ℕ} (ha : A.Nontrivial) {x x'}
      (hx : b x = 1) (hx' : b x' = 1) (vx : v x = 0) (vx' : v x' = 0) :
    (Gaze.duo (recov.observe ha x) (recov.observe ha x')).mass = m
  spy {A : Set ℕ} (ha : A.Nontrivial) {x y} (hy : y ∈ A) (xy : x ≠ y)
      {e : Seam K} (he : Heavy (width b v y + 1) e) :
    ∀ᶠ δ in Filter.atTop,
      ((probe S d M x y e).pull (selectLeaf y)).ker δ = (recov.observe ha x).ker δ

lemma Study.from_light (s : Study E F J) {r : s.Recovery η} {m}
    (h : Light s.b s.v r m) : Study.Exposed r m where
  tests := s.tests h.infinite
  finite := h.finite
  mass ha _ _ hx hx' := h.mass ha hx.1 hx'.1 hx.2 hx'.2
  spy ha _ hi t := h.spy ha hi t.ne t.heavy

end

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  [PaletteAPI K] [Fabric.ForestTheorem]

variable [Fintype J] {p : Panel K} {M : Roll F J} {spin : F.Spin}

namespace Rig

variable [DecidableEq J] (r : Rig p S M spin) {w : ℝ≥0∞} (stock : Stock E p.b S M spin w)
  {v : Poles K} (hv : Warm p.b v)

include stock

lemma light {η : ℝ} (hη : 0 < η) :
    Light p.b v (r.book.recovers hv hη) (w * ratio p.b v) where
  infinite := stock.infinite
  finite := ENNReal.mul_ne_top stock.finite (ratio_finite _ _)
  mass ha _ _ hx hx' vx vx' := by
    obtain ⟨_,hb,hxb,hxb',h⟩ := stock.mass hx hx'
    exact (r.duo_width hv hη ha hb (r.book.recovers hv hη) hxb hxb' vx vx').trans
      (congrArg (· * _) h)
  spy ha := r.spy hη _ ha

lemma exposed {η : ℝ} (hη : 0 < η) :
    Study.Exposed (s:=(⟨p.b, S, M, spin, v, offset I v⟩ : Study E F J))
      (r.book.recovers hv hη) (w * ratio p.b v) :=
  Study.from_light _ (r.light stock hv hη)

include r hv

lemma edition :
    (⟨p.b, S, M, spin, v, offset I v⟩ : Study E F J).Edition (w * ratio p.b v) where
  finite := ENNReal.mul_ne_top stock.finite (ratio_finite _ _)
  tests := Study.tests _ stock.infinite
  recovery := r.book.recovers hv
  mass h := (r.exposed stock hv h).mass
  spy h := (r.exposed stock hv h).spy
  eta T _ h _ := Study.album_congr T (fun _ => r.book.eta _ _ h)
  displays _ _ h := (r.exposed stock hv h).displays

omit hv

lemma library : Library E p.b S M spin w where
  toBook := r.book
  edition h _ e := by cases e; exact r.edition stock h

end Rig

variable (K) in
public theorem libraryAPI : LibraryAPI K :=
  ⟨fun r => r.library⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
