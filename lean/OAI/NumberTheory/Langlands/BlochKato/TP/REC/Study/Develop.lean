module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Study.Snap
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Closure

/-!
# Developing saturated experiments
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC.Study

open Scale Studio CX CX.Stream Crown Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)} [Fintype J]
variable {D : Type} {u : Ultrafilter D} {κ} (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)
variable {s : Study E F J} {η : ℝ} {A : Set ℕ} {x x' y : ℕ} {m : ℝ≥0∞}

structure Exposed (r : s.Recovery η) (m : ℝ≥0∞) : Prop where
  tests (y : ℕ) : Nonempty (s.Test y)
  finite : m ≠ ⊤
  mass {a : Set ℕ} (ha : a.Nontrivial) {i j} (hi : s.Free i) (hj : s.Free j) :
    (duo r ha i j).mass = m
  spy {a : Set ℕ} (ha : a.Nontrivial) {i} (hi : i ∈ a) (t : s.Test i) :
    ∀ᶠ δ in atTop,
      (t.scan.pull (selectLeaf i)).ker δ = (r.observe ha t.x).ker δ

variable {T}

lemma Room.small (room : s.Room T η) (r : s.Recovery η) (ha : A.Nontrivial) :
    ∀ᶠ i in u, Cardinal.mk (s.V η A) ≤ κ i :=
  room.mono fun _ h => (Cardinal.mk_congr (r.extend ha).toEquiv).le.trans h

namespace Exposed

variable {r : s.Recovery η} (p : Exposed r m) (room : s.Room T η)
include p

lemma free : ∃ i, s.Free i :=
  let ⟨t⟩ := p.tests 0; ⟨_, t.free⟩

lemma solo (ha : A.Nontrivial) (hx : s.Free x) :
    (r.observe ha x).mass = m := by
  simpa only [duo, REC.duo_self] using p.mass ha hx hx

include room

lemma left (ha : A.Nontrivial) (hx : s.Free x) (hx' : s.Free x') :
    (duo r ha x x').blur T = (r.observe ha x).blur T :=
  (Gaze.duo_left _ _).blur_eq T (room.small r ha)
    ((p.mass ha hx hx').trans (p.solo ha hx).symm)
    (by rw [p.solo ha hx]; exact p.finite)

lemma agree (ha : A.Nontrivial) (hx : s.Free x) (hx' : s.Free x') :
    (r.observe ha x).blur T = (r.observe ha x').blur T := by
  rw [← p.left room ha hx hx']
  exact (Gaze.duo_right _ _).blur_eq T (room.small r ha)
    ((p.mass ha hx hx').trans (p.solo ha hx').symm)
    (by rw [p.solo ha hx']; exact p.finite)

lemma scan (ha : A.Nontrivial) (hx : s.Free x) (hx' : s.Free x') (hy : y ∈ A) (t : s.Test y) :
    (t.scan.pull (selectLeaf y)).blur T = (duo r ha x x').blur T :=
  (Gaze.cofinal_blur T (p.spy ha hy t)).trans
    ((p.agree room ha t.free hx).trans (p.left room ha hx hx').symm)

lemma ker (ha : A.Nontrivial) (hx : s.Free x) (hx' : s.Free x') (hy : y ∈ A) :
    (s.snap T η A y).ker = (duo r ha x x').blur T := by
  have := p.tests y
  simp_rw [ker_snap, p.scan room ha hx hx' hy, iInf_const]

lemma negative : ∃ k, Negative (s.buddy T η) (s.snap T η Set.univ) k := by
  obtain ⟨_,hx⟩ := p.free
  exact ⟨_, fun ne => buddy_eq T r ne, fun y =>
    p.ker room Set.nontrivial_univ hx hx (Set.mem_univ y)⟩

lemma sight (ha : A.Nontrivial) (hx : s.Free x) (hx' : s.Free x') :
    s.Identifies T η A (duo r ha x x') :=
  let ⟨_, n⟩ := p.negative room
  identifies T r n ha _ (fun _ => p.ker room ha hx hx')

lemma length (ha : A.Nontrivial) : T.target.length (s.album T η A) = m := by
  have hx := p.free.choose_spec
  have h := p.sight room ha hx hx
  exact (T.target.length_equiv (Exists.choose h)).symm.trans
    ((Gaze.length _ T (room.small r ha)).trans (p.mass ha hx hx))

lemma displays : s.Displays T η r m where
  restriction hb sub := (p.negative room).choose_spec.restriction hb sub
  unique h := (p.negative room).choose_spec.unique h
  length ha := p.length room ha
  sight ha _ _ hx hx' := p.sight room ha hx hx'
  ker ha _ _ hx hx' _ hy := p.ker room ha hx hx' hy
  probe ha _ hy t :=
    (p.scan room ha t.free t.free hy t).trans (p.ker room ha t.free t.free hy).symm

end Exposed

end OAI.NumberTheory.Langlands.BlochKato.TP.REC.Study
