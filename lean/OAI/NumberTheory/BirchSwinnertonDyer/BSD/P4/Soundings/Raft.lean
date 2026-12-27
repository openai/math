module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Brisk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.PairedSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Radius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Compress

/-!
# Depth estimates on a paired system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Shore P3.Paired

variable {R : Realization}

open Subobject Local Splice

variable {s : Soundings} {S : Finset Nat.Primes}
variable {X : Pair (Shore R) ℤ} {p q : Nat.Primes}

abbrev basin (X : Pair (Shore R) ℤ) (p q : Nat.Primes) :=
  X.map (reefswell R p q)

structure Raft (X : Pair (Shore R) ℤ) (p : Nat.Primes) where
  m (i : ℤ) : (X.R i).Mobile p
  l : ℤ → ℝ

abbrev Raft.slot (x : Raft X p) : PairedSlot p (basin X p p) :=
  ⟨fun i => (x.m i).slot (x.l i)⟩

structure Chart (s : Soundings) (S : Finset Nat.Primes) (x : Raft X p) : Prop where
  seas : Seas X S
  brisk : s.Brisk X
  high (q i) : 1 ≤ s.β q i
  l (i) : x.l i = s.depth S i p

namespace Chart
variable {x : Raft X p} (c : s.Chart S x)
include c
variable {a b : ℝ}

lemma nonneg (i) : 0 ≤ x.l i := by rw [c.l]; exact depth_nonneg ..

lemma poly : Bound.Poly (↑) x.l := by rw [funext c.l]; exact depth_poly ..

lemma l_mem (hp : p ∈ S) (i) : x.l i = s.β p i :=
  (c.l i).trans (s.depth_mem hp)

lemma l_nonmem (hp : p ∉ S) (i) : x.l i = 0 :=
  (c.l i).trans (s.depth_nonmem hp)

lemma enlarge {T : Finset Nat.Primes} (h : S ⊆ T) (e : p ∈ S ↔ p ∈ T) :
    s.Chart T x :=
  ⟨c.seas.mono h, c.brisk, c.high, fun i => (c.l i).trans (s.depth_congr e)⟩

lemma takes (g : Shift X a b) : x.slot.Takes a b 0 0 := by
  intro k i
  erw [riff_map]
  apply (x.m i).move _ (g.reaches k i)
  rw [c.l, c.l]
  exact ((c.brisk k i).stream (tag_near ..)).depth (c.seas k i) p

lemma move (g : Shift X a b) (i j : ℤ) :
    MapsTo ((basin X p p).complex.d i j)
      ((x.slot.term i).U a 0) ((x.slot.term j).U b 0) :=
  (c.takes g).d g.le le_rfl i j

end Chart

open Filter

lemma deep_flood {Y Z : Shore R} (y : Y.Mobile p) (z : Z.Mobile p)
    {f : Y ⟶ Z} {a b : ℝ} (h : f.Reaches a b) (β γ u : ℝ) :
    ∀ᶠ t in atTop, MapsTo ((reefswell R p p).map f)
      ((y.slot β).U a t) ((z.slot γ).U b u) := by
  obtain ⟨k,hk⟩ := f.high p (Splice.depth p γ u)
  obtain ⟨n,hn⟩ := depth_tail p β k
  exact (eventually_ge_atTop (n : ℝ)).mono fun _ he =>
    y.move_depth z h (hk.mono (hn.trans (Splice.depth_mono _ _ he)) le_rfl)

lemma Raft.deep (x : Raft X p) {a b : ℝ} (g : Shift X a b) (i : ℤ) (u : ℝ) :
    ∃ t, MapsTo ((basin X p p).complex.d i (i+1))
      ((x.slot.term i).U a t) ((x.slot.term (i+1)).U b u) := by
  let H := basin X p p
  have e (n : ℤ) : ∀ᶠ t in atTop, ∀ k, MapsTo (H.blocks.get k n)
      (x.slot.U a t n) (x.slot.U b u (k.dst n)) := by
    refine eventually_all.mpr fun k => ?_
    erw [Blocks.map_get]
    exact deep_flood _ _ (g.get k n) _ _ u
  choose v hv using fun n => (e n).exists
  have h : Pass H.blocks (fun n => x.slot.U a (v n) n) (x.slot.U b u) := fun k n => hv n k
  refine ⟨max (v (i-1)) (v i), ?_⟩
  rw [Pair.complex_d]
  exact (h.d _ _).mono ((std H.R i).subobj_mono
    ((x.slot.lane _).anti _ (le_max_left ..))
    ((x.slot.lane _).anti _ (le_max_right ..))) le_rfl

/-! ## Cuts at places other than the coefficient place -/

def beach (X : Pair (Shore R) ℤ) (p q : Nat.Primes) (i : ℤ) (d : ℝ) :
    Subobject ((basin X p q).R i) :=
  (X.R i).beach p q 0 d

abbrev edge (s : Soundings) (S : Finset Nat.Primes) (X : Pair (Shore R) ℤ)
    (p q : Nat.Primes) (i : ℤ) := beach X p q i (s.depth S i q)

lemma edge_anti (s : Soundings) {S T : Finset Nat.Primes} (h : S ⊆ T)
    (X : Pair (Shore R) ℤ) (p q : Nat.Primes) :
    s.edge T X p q ≤ s.edge S X p q :=
  fun i => (X.R i).beach_anti _ _ _ (s.depth_mono h _ _)

lemma edge_congr (s : Soundings) {S T : Finset Nat.Primes}
    (e : q ∈ S ↔ q ∈ T) (X : Pair (Shore R) ℤ) (p : Nat.Primes) :
    s.edge S X p q = s.edge T X p q := by
  funext i
  rw [edge, edge, s.depth_congr e]

namespace Raft
variable (x : Raft X p)
include x

lemma sand {i j : ℤ} (ne : q ≠ p) {f : X.R i ⟶ X.R j}
    {b d : ℝ} (h : f.Allows q b d) :
    MapsTo ((reefswell R p q).map f) (beach X p q i b) (beach X p q j d) := by
  obtain ⟨u,g⟩ := f.reaches 0
  erw [beach, beach, (x.m j).buoyant.beach_still q ne 0 u d]
  exact g.beach p q h

lemma edge_off (ne : q ≠ p) (i : ℤ) (r : ℝ) :
    (X.R i).beach p q r (s.depth S i q) = s.edge S X p q i :=
  (x.m i).buoyant.beach_still q ne _ _ _

lemma edge_reveals (ne : q ≠ p) (hq : q ∉ S) (i : ℤ) :
    imageSubobject (limMap ((X.R i).submerge p (.finite q))) = s.edge S X p q i := by
  erw [edge, s.depth_nonmem hq]
  exact (x.m i).buoyant.submerge_beach q ne 0

lemma fill (q : Nat.Primes) (i : ℤ) (d : ℝ) :
    Fill (fun n => beach X p q i (d + (n : ℝ))) := by
  apply ((x.m i).buoyant.beach_fill q 0).cofinal
  · exact fun _ _ e => (X.R i).beach_anti _ _ _ (by gcongr)
  · intro n
    obtain ⟨m,h⟩ := exists_nat_ge ((n : ℝ) - d)
    exact ⟨m, (X.R i).beach_anti _ _ _ (by linarith)⟩
  · intro n
    obtain ⟨m,h⟩ := exists_nat_ge (d + n)
    exact ⟨m, (X.R i).beach_anti _ _ _ h⟩
end Raft

namespace Chart
variable {x : Raft X p} (c : s.Chart S x)
include c

lemma stable (ne : q ≠ p) :
    Stable (basin X p q) (s.edge S X p q) := by
  intro k i
  erw [Blocks.map_get]
  exact x.sand ne ((c.brisk.stream k i).depth (c.seas.get k i) q)

lemma evaporates (ne : q ≠ p) :
    Evaporates (basin X p q)
      (fun n i => beach X p q i (s.β q i + (n : ℝ))) where
  fill _ := x.fill ..
  pass n k i := by
    erw [riff_map]
    apply x.sand ne
    apply ((c.brisk k i).gain (tag_near ..) q _ (Nat.cast_nonneg n)).mono le_rfl
    push_cast
    linarith [c.high q i, Nat.cast_nonneg (α := ℝ) n]

lemma light (ne : q ≠ p) (hq : q ∈ S)
    {U : ∀ i, Subobject ((basin X p q).R i)}
    (h : Stable (basin X p q) U) (e : U = s.edge S X p q) :
    ((air R.sat.RAb).obj h.restrict).Acyclic := by
  apply (c.evaporates ne).acyclic
  rw [e]
  funext i
  rw [edge, s.depth_mem hq, Nat.cast_zero, add_zero]

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings
