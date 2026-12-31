module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Drip
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.MalletPP

/-!
# Focused testing and one-digit detector criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point}

open scoped _root_.Topology

variable {D : Day K E}
  {q : Floor K} {S : Finset (Place ℚ)} {k r C : ℝ}
  {x y : ℕ} {d : Paint K} {c : ℝ}

  {b : Boom K} {G : ℝ}

abbrev Gauge.shoot (g : Gauge K) (S : Finset (Place ℚ)) (x y) (D : Day K E) (c J d) :
    Cells (D.bulb x c) (g.cuts x y J) d 1 ⟶t g.target S x y D J d :=
  ((g.arrow S x y D c J).map le_rfl).H 1

/-- One-digit meromorphic criterion for both readings. -/
structure Dew (D : Day K E) (S : Finset (Place ℚ)) (k r : ℝ) : Prop where
  shoot (g : Gauge K) {l h H c} (p : Glare g l h H k c) {x y} (n : x ≠ y)
      (J d) (le : d ≤ d + toll K S y (r*g.δ)) :
    E.length ((g.shoot S x y D c J d).f 1).ker ≤
      loss E ((D.bulb x c).F 1) (g.cuts x y J) le
  step {δ} (pos : 0 < δ) (y J d) (le : d ≤ d + toll K S y (r*δ)) :
    E.length ((D.step y δ J d 1).f 1).ker ≤ loss E (D.base.F 1) J le

def Strums (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] : Prop :=
  ∀ {R : Type} [Ring R] {A : Fabric R (Paint K)}, A.Weft → A.Chord

structure Focused (g : Gauge K) (S : Finset (Place ℚ)) (x y : ℕ) (q : Floor K)
    (D : Day K E) (c : ℝ) (J : Set (Paint K)) (d : Paint K) : Prop where
  source : Clear D.p (Cells (D.bulb x c) J d 1)
  inject : Injective (((((D.bulb x c).F 1).res (Set.subset_insert (g.tip x y) J) d)).H 1)
  target : Clear D.p (g.target S x y D J d)
  base : Clear D.p (Cells D.base (g.cuts x y J) (g.outD S y d) 1)
  forest : Forest (shortRoad K) (g.cuts x y J)
  universal {R : Type} [Ring R] {A : Fabric R (Paint K)} :
    q.Deck A → (A.slot (g.cuts x y J) (g.outD S y d)).Pure 1

variable (p : Pier b q k x y d c)

lemma focused [Fabric.ForestTheorem] (str : Strums K) (S : Finset (Place ℚ))
    (w : Dawn D q k) :
    ∀ᶠ G in atTop, ∀ s : Star p.toSpace G arc,
      ∀ᶠ g in s.wink, Focused g S x y q D c (b.cuts x) d := by
  obtain ⟨G,dr⟩ := p.legal.drop p.toSpace.pit
  filter_upwards [eventually_ge_atTop G] with G' gg s
  rw [s.wink_mem]
  have sm (v : ℝ) : ∀ᶠ δ in 𝓝[>] (0:ℝ), v * δ ≤ s.ε :=
    (show Continuous (v * ·) by fun_prop).continuousWithinAt.eventually
      (ge_mem_nhds (by simpa using s.tiny))
  filter_upwards [self_mem_nhdsWithin,sm k,sm S.card] with δ d0 sk sc
  apply Eventually.of_forall
  intro a
  have dp {R : Type} [Ring R] {A : Fabric R (Paint K)} {u}
      (wa : Woven q u A) (we : A.Weft) : b.Drop q u A x p.toSpace.pit G' := by
    obtain ⟨_,_,i,j,k,l,n,v,r⟩ := dr wa (str we)
    exact ⟨_,_,i,j,k,l,n.trans gg,v,r⟩

  let g : Gauge K := ⟨δ,a.F⟩
  have t : Forest (shortRoad K) (g.cuts x y (b.cuts x)) := a.tree.forest
  have mn := hem_nonneg x (mul_nonneg w.pos.le p.nonneg)

  have ms : s.Mood (hem x (k*c)) d :=
    ⟨fun _ _ => le_rfl, by simpa [p.ne.symm] using s.tiny.le,0,
      by simpa using s.tiny.le,by simp⟩
  have mb : s.Mood 0 (g.outD S y d) :=
    ⟨fun i _ => mn i,s.tiny.le,coin K S δ,by simpa using sc,rfl⟩
  have mt : s.Mood (hem y (k*δ)) (g.outD S y d) :=
    ⟨fun i n => by simpa [n] using mn i, by simpa using sk, mb.slide⟩
  have sx := w.bulb x p.nonneg
  have ty := w.bulb y (le_of_lt d0)
  refine ⟨w.clear p, (a.focus ms (sx.woven 1) (dp (sx.woven _) (sx.weft _))).2,
    ty.clear t (a.focus mt (ty.woven 1) (dp (ty.woven _) (ty.weft _))).1,
    w.base.clear t (a.focus mb (w.base.woven 1) (dp (w.base.woven _) (w.base.weft _))).1,t,?_⟩
  intro R _ A deck
  have wa : Woven q 0 A := ⟨deck.loom,deck.boost⟩
  exact (a.focus mb wa (dp wa deck.toWeft)).1

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
