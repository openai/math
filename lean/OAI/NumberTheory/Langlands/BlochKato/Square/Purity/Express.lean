module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Reel
public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Swatch
import OAI.NumberTheory.Langlands.BlochKato.Square.SeamTiles
import OAI.NumberTheory.Langlands.CutLimit

/-!
# Expressing a lifted swatch by a lattice polynomial

At a collection of rows simultaneously. The same external unit
sections are allowed at every row. We do not need to introduce formal
syntax for the polynomial (with possibly infinite meets): a closure
predicate suffices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable {κ : Type}

/-- Pure lattice generation at unit coefficient. -/
structure Alphabet (A : Slots G ι S) (P : κ → Post G ι) (s : Set Wire)
    (M : (κ → Cut S) → Prop) : Prop where
  dye {Z} : Ivl.unit.Has Z → Supports s Z →
    M (fun i => Ivl.unit.cyl ((P i).box A) Z)
  slot (b V) : M (fun i => (P i).slot A b V)
  sup {X Y} : M X → M Y → M (X ⊔ Y)
  inf {X Y} : M X → M Y → M (X ⊓ Y)
  lub {J : Type} [Nonempty J] {X : J → κ → Cut S} {Y} :
    (∀ j, M (X j)) →
    (∀ i, IsLUB (Set.range (X · i)) (Y i)) → M Y

open _root_.Filter Set
open scoped Topology

/-- Since directed gaps scale, directed sups pass through the lift
(under the apartness conditions). -/
private theorem lift_lub {T I : Ivl S} {r : Reel T} (h : r.Ready I)
    {J : Type} [Nonempty J] [Preorder J] [IsDirectedOrder J]
    {X : J → Cut S} {Y} (hx : ∀ j, (I ⊗ᵥ T).Has (X j)) (hy : (I ⊗ᵥ T).Has Y)
    (dx : ∀ j, Apart r.G (X j)) (dy : Apart r.G Y)
    (m : Monotone X) (e : IsLUB (range X) Y) :
    IsLUB (range (fun j => r.lift I (X j))) (r.lift I Y) := by
  have t := Cut.tendsto_span_mono e.bddAbove m
  rw [Cut.span_eq e, tendsto_iff_dist_tendsto_zero] at t
  have l : Tendsto (fun j => r.lift I (X j)) atTop (𝓝 (r.lift I Y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    convert t.mul_const r.G.rk using 1
    · funext j
      rw [Cut.dist_eq_gap, Cut.dist_eq_gap, add_mul,
        h.gap (hx j) hy (dx j) dy, h.gap hy (hx j) dy (dx j)]
    · rw [zero_mul]
  constructor
  · rintro _ ⟨j, rfl⟩
    exact Cut.image_mono le_rfl (Ivl.cyl_mono _ _ (e.1 (mem_range_self j)))
  · exact fun _ h' => le_of_tendsto' l (fun j => h' (mem_range_self j))

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Arrangement for using expressions. `s` is a zone for external data.
`w` carries the thin amplifier. -/
structure Desk (A : Slots G ι S) (P : κ → Post G ι) (Q : Post G ι)
    (M : (κ → Cut S) → Prop) (s : Set Wire) (w : Wire)
    (r : Reel (Q.box A)) : Prop where
  seams : A.Seams
  small : Local s
  column : Q.wires ⊆ s
  separate (i) : Disjoint (P i).wires (insert w s)
  fresh : w ∉ s
  spool : Supports {w} r.G
  tap : Supports (insert w s) r.f
  letters : Alphabet A P (insert w s) M

namespace Desk

variable {A : Slots G ι S} {P : κ → Post G ι} {Q : Post G ι}
    {M : (κ → Cut S) → Prop} {s : Set Wire} {w : Wire}
    {r : Reel (Q.box A)} (h : Desk A P Q M s w r)

include h

theorem apart (i) : Apart (P i) Q :=
  (Post.apart_iff _).mpr ⟨_, h.small, Q.supports.mono h.column,
    (h.separate i).symm.mono_left (subset_insert ..)⟩

theorem spool_row (i) : Apart r.G (P i) :=
  ⟨_, _, Local.singleton _, (P i).wires_local, h.spool, (P i).supports,
    (h.separate i).symm.mono_left (singleton_subset_iff.mpr (mem_insert ..))⟩

theorem spool_column : Apart r.G Q :=
  ⟨_, _, Local.singleton _, h.small, h.spool, Q.supports.mono h.column,
    disjoint_singleton_left.mpr h.fresh⟩

theorem ready (i) : r.Ready ((P i).box A) where
  bare := (P i).bare_box _
  t := ((h.apart i).symm.boxP h.seams).symm.boxP h.seams
  g := ((h.spool_row i).boxP h.seams).symm
  f := ⟨_, _, (P i).wires_local, h.small.insert _, (P i).supports_box h.seams,
    h.tap, h.separate i⟩

/-- A term after lifting is expressible. Includes conditions on the term
to pass through further operations. -/
structure Reads (h : Desk A P Q M s w r) (N : κ → Cut S) : Prop where
  has (i) : ((P i).box A ⊗ᵥ Q.box A).Has (N i)
  free (i) : Apart r.G (N i)
  expr : M (fun i => r.lift ((P i).box A) (N i))

section

variable {h} {N W : κ → Cut S}

theorem Reads.sup (u : h.Reads N) (v : h.Reads W) :
    h.Reads (fun i => N i ⊔ W i) where
  has i := (u.has i).sup (v.has i)
  free i := (u.free i).supK (v.free i)
  expr := by
    rw [funext fun i => (h.ready i).sup (u.has i) (u.free i) (v.free i)]
    exact h.letters.sup u.expr v.expr

theorem Reads.inf (u : h.Reads N) (v : h.Reads W) :
    h.Reads (fun i => N i ⊓ W i) where
  has i := (u.has i).inf (v.has i)
  free i := (u.free i).infK (v.free i)
  expr := by
    rw [funext fun i => (h.ready i).inf (u.has i) (v.has i) (u.free i) (v.free i)]
    exact h.letters.inf u.expr v.expr

end

variable {X : κ → Cut S} {Y : Cut S}

theorem read_corect (hx : ∀ i, ((P i).box A).Has (X i)) (hy : (Q.box A).Has Y)
    (sx : ∀ i, Supports (P i).wires (X i)) (sy : Supports s Y)
    (mx : M X) :
    h.Reads (fun i => ((P i).box A).corect (Q.box A) (X i) Y) := by
  have st := (Q.supports_box h.seams).mono h.column
  have dy : Apart r.G Y :=
    ⟨_, _, Local.singleton _, h.small, h.spool, sy, disjoint_singleton_left.mpr h.fresh⟩
  have sg := h.spool.mono (singleton_subset_iff.mpr (mem_insert w s))
  have dx i : Apart r.G (X i) :=
    ⟨_, _, h.small.insert _, (P i).wires_local, sg, sx i, (h.separate i).symm⟩
  have df i : Apart r.f (X i) :=
    ⟨_, _, h.small.insert _, (P i).wires_local, h.tap, sx i, (h.separate i).symm⟩
  refine ⟨fun i => (hx i).corect hy,
    fun i => (h.ready i).g.symm.corectK r.apart (dx i) dy, ?_⟩
  have ex i := (h.ready i).corect (hx i) hy
    ⟨_, _, (P i).wires_local, h.small, ((P i).supports_box h.seams).prod (sx i),
      st.prod sy, (h.separate i).mono_right (subset_insert ..)⟩
    (dx i) (df i) dy
  rw [funext ex]
  exact h.letters.sup mx (h.letters.dye (r.tint_has _)
    (r.supports_tint (st.mono (subset_insert ..)) sg h.tap (sy.mono (subset_insert ..))))

private theorem lo : M (fun i => ((P i).box A).lo) := by
  rw [← funext fun i => (P i).slot_zero A false]
  exact h.letters.slot _ _

private theorem qlo : Supports s (Q.box A).lo :=
  ((Q.supports_box h.seams).mono h.column).loK

private theorem read_lo_corect (hy : (Q.box A).Has Y) (sy : Supports s Y) :
    h.Reads (fun i => ((P i).box A).corect (Q.box A) ((P i).box A).lo Y) :=
  h.read_corect (fun _ => Ivl.has_lo _) hy
    (fun i => ((P i).supports_box h.seams).loK) sy h.lo

private theorem read_zero :
    h.Reads (fun i => ((P i).box A ⊗ᵥ Q.box A).lo) :=
  h.read_lo_corect (Ivl.has_lo _) h.qlo

private theorem read_rect (hx : ∀ i, ((P i).box A).Has (X i)) (hy : (Q.box A).Has Y)
    (sx : ∀ i, Supports (P i).wires (X i)) (sy : Supports s Y) (mx : M X) :
    h.Reads (fun i => ((P i).box A).rect (Q.box A) (X i) Y) := by
  have t := (h.read_corect hx (Ivl.has_lo _) sx h.qlo mx).inf (h.read_lo_corect hy sy)
  refine Eq.mp (congrArg h.Reads (funext fun i => ?_)) t
  rw [Ivl.corect_lo_right (hx i), Ivl.corect_lo_left _ hy]
  exact (Ivl.rect_eq (hx i) hy r.bareT (h.ready i).t.symm).symm

private theorem read_panels (x x' y y') :
    h.Reads (fun i => ((P i).box A).rect (Q.box A)
      ((P i).panel A false x x') (Q.panel A false y y')) := by
  refine h.read_rect (fun i => (P i).has_panel h.seams ..) (Q.has_panel h.seams ..) ?_ ?_ ?_
  · intro i
    rw [(P i).panel_eq h.seams]
    exact ((P i).supports_slot h.seams _ _).infK ((P i).supports_slot h.seams _ _)
  · rw [Q.panel_eq h.seams]
    exact ((Q.supports_slot h.seams _ _).infK (Q.supports_slot h.seams _ _)).mono h.column
  · rw [funext fun i => (P i).panel_eq h.seams false x x']
    exact h.letters.inf (h.letters.slot ..) (h.letters.slot ..)

variable [T2Space G] [SecondCountableTopology G] [ZoomGeometry]

theorem read_band (j) :
    h.Reads (fun i => band A (P i) Q j) := by
  let B i := band A (P i) Q j
  have hb i := has_band h.seams (h.apart i) j
  have db (i) : Apart r.G (B i) :=
    ((h.spool_row i).prod h.spool_column).map
      (fun a => band A a.1 a.2 j) (fun _ => (smul_band _ _ h.seams ..).symm)
  -- Directed set of expressible tuples below the band tuple as cuts.
  -- Row-wise their lub is the band because all the generating tiles
  -- work even uniformly in the row. Then use lift_lub.
  let J := {X // h.Reads X ∧ X ≤ B}
  let z : J := ⟨_, h.read_zero, fun i => (hb i).1⟩
  have : Nonempty J := ⟨z⟩
  have : IsDirectedOrder J := by
    constructor
    rintro ⟨x, hx, lx⟩ ⟨y, hy, ly⟩
    exact ⟨⟨x ⊔ y, hx.sup hy, sup_le lx ly⟩,
      show x ≤ x ⊔ y from le_sup_left, show y ≤ x ⊔ y from le_sup_right⟩
  refine ⟨hb, db, h.letters.lub (fun x : J => x.prop.1.expr) fun i =>
    lift_lub (h.ready i) (fun x => x.prop.1.has i) (hb i) (fun x => x.prop.1.free i)
      (db i) (fun x y e => (show x.val ≤ y.val from e) i) ?_⟩
  constructor
  · rintro _ ⟨x, rfl⟩
    exact x.prop.2 i
  · intro c hc
    refine band_le_of h.seams (h.apart i) j (hc ⟨z, rfl⟩) ?_
    intro e e' a a' b b' t t'
    exact hc ⟨⟨_, h.read_panels ..,
      fun k => rect_le_band h.seams (h.apart k) j e e' t t'⟩, rfl⟩

theorem read_swatch (F) (hy : (Q.box A).Has Y) (sy : Supports s Y) (j) :
    h.Reads (fun i => swatch A (P i) Q F Y j) := by
  refine (h.read_lo_corect (Q.has_kernel h.seams _) ((Q.supports_kernel h.seams _).mono
    h.column)).sup ((h.read_band j).inf
      (h.read_corect (fun i => (P i).has_kernel h.seams _) hy
        (fun i => (P i).supports_kernel h.seams _) sy ?_))
  rw [funext fun i => (P i).kernel_sup_eq h.seams _]
  exact h.letters.sup (h.letters.slot ..) (h.letters.slot ..)

end Desk

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
