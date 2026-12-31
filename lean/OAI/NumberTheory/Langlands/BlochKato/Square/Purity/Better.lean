module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Letters
public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Optimize
public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Match
import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Improve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-!
# Improvement on actual fronds

Take rows and column on internal (packet lane) wires.
Choose a spare packet for the amplifier, and use simultaneous
transport to put the new external pigments on user wires.
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open Set
open scoped Pointwise

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Permute m into the user lane while fixing t. -/
private theorem toUser {m t : Set Wire} (lm : Local m) (lt : Local t)
    (d : Disjoint m t) :
    ∃ g : Sym, g • m ⊆ range user ∧ ∀ w ∈ t, g • w = w := by
  obtain ⟨h,k⟩ := lm.relocate (lane_local user lt)
  obtain ⟨g,u,f⟩ := lm.extend_fix lt (fun i => user (h • i.val))
    (fun _ _ e => Subtype.ext (MulAction.injective h (user.injective e)))
    (fun _ => rfl) d (fun i => disjoint_left.mp k ⟨_, i.property, rfl⟩)
  refine ⟨g, ?_, f⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨_, (u ⟨w,hw⟩).symm⟩

private theorem fresh {s : Set Wire} (ls : Local s) : ∃ b : Pack, b.wire ∉ s :=
  let ⟨g,d⟩ := (Local.singleton (default : Pack).wire).relocate ls
  ⟨g • default, disjoint_left.mp d ⟨_,rfl,rfl⟩⟩

variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S}
variable [DivisorTheory] [GeometryTheory]
variable [Setup A]
variable [Zoom] [ZoomGeometry] [SeamTheory] [Amplification]

variable {P : Bool → Post G ι} {Q : Post G ι}
    (pq : ∀ i, Couple (P i) Q)
    {x y l : Fronds A} {c : ℝ}

omit [DivisorTheory] [GeometryTheory] [Zoom] [ZoomGeometry] [SeamTheory] [Amplification] in
private theorem priced {g : Sym} {X L : Bool → Cut S}
    (hx : ∀ i, ev x (pq i).left = g • X i)
    (hl : ∀ i, ev l (pq i).left = g • L i) :
    harm (B := bouquet A) (P false).w (P true).w x c l =
      defect false true X c L := by
  rw [harm, ← gap_ev _ _ (pq false).left, ← gap_ev _ _ (pq true).left]
  rw [hx,hx,hl,hl,Cut.gap_smul,Cut.gap_smul]
  rfl

private theorem size_ev {R : Post G ι} (u : Inside R) :
    (R.box A).size (ev x u) = vol R.w - rk (x R.w) := by
  rw [← R.rk_box (A := A) bs, ← ev_rank x u, Cut.gap_of_ge (ev_has ..).2]
  unfold Ivl.size Ivl.rk
  abel

/-- Improvement if a matching seed y has sufficiently small loss. -/
theorem better {F : Packets G ι}
    {J : CompleteSublattice (Fronds A)} (inc : Includes J)
    (fp : weight F = (P false).w) (fq : weight F = Q.w)
    (m : ∀ i, Matches A (P i) Q F (ev x (pq i).left) (ev y (pq i).right))
    (gain : rk (x (P false).w) - rk (y (P false).w) <
      gap (x (P false).w) (l (P false).w))
    (hc : 0 ≤ c) :
    ∃ z ∈ J, harm (B := bouquet A) (P false).w (P true).w x c (l ⊔ z) <
      harm (B := bouquet A) (P false).w (P true).w x c l := by
  obtain ⟨t,lt,h⟩ := (Fronds.supported x).prod ((Fronds.supported y).prod (Fronds.supported l))
  simp only [supports_prod] at h
  let u := user '' t
  let r := ⋃ i, (P i).wires
  have lu : Local u := lt.image _
  have lr : Local r :=
    Local.iUnion (Cardinal.mk_lt_aleph0.le.trans Cardinal.aleph0_le_continuum)
      (fun i => (P i).wires_local)
  have q := (pq false).right
  have lanes : Disjoint u (range pkt) :=
    disjoint_right.mpr (by rintro _ ⟨w,rfl⟩ ⟨v,-,e⟩; exact pkt_user _ _ e.symm)
  have row i := (pq i).left
  have dq : Disjoint (r ∪ u) Q.wires := disjoint_union_left.mpr
    ⟨disjoint_iUnion_left.mpr (fun i => ((P i).apart_post Q).mp (pq i).apart),
      lanes.mono_right q.wires⟩

  obtain ⟨b,hb⟩ := fresh ((lr.union lu).union Q.wires_local)
  have db : Disjoint (r ∪ u) (insert b.wire Q.wires) :=
    disjoint_insert_right.mpr ⟨fun e => hb (.inl e), dq⟩
  have lb := Q.wires_local.insert b.wire
  obtain ⟨g,into0,fixes⟩ := toUser lb (lr.union lu) db.symm

  let s := Q.wires ∪ u
  have ls : Local s := Q.wires_local.union lu
  have free : b.wire ∉ s := fun e =>
    hb (e.elim Or.inr (fun o => .inl (.inr o)))
  have into : g • insert b.wire s ⊆ range user := by
    rw [← insert_union, smul_set_union, (supports_self u g (fun w e => fixes w (.inr e)))]
    exact union_subset into0 (image_subset_range ..)
  have wire i : (P i).wires ⊆ r ∪ u :=
    (subset_iUnion (fun j => (P j).wires) i).trans subset_union_left
  have sep i : Disjoint (P i).wires (insert b.wire s) := by
    rw [← insert_union, disjoint_union_right]
    exact ⟨db.mono_left (wire i), lanes.symm.mono_left (row i).wires⟩
  have fixrow i := ((P i).supports.mono (wire i)) g fixes
  have alpha := letters inc row (ls.insert _) fixrow into

  have sub i : (P i).wires ∪ u ⊆ r ∪ u := union_subset (wire i) subset_union_right
  have sx i := (ev_support' lt h.1 (row i)).mono (sub i)
  have sl i := (ev_support' lt h.2.2 (row i)).mono (sub i)
  have avoid i : Apart (ev x (row i), ev l (row i)) (insert b.wire Q.wires) :=
    ⟨_, _, lr.union lu, lb, (sx i).prod (sl i), supports_self _, db⟩

  have val : (Q.box A).size (ev y q) - ((P false).box A).size (ev x (row false)) <
      (ev l (row false)).gap (ev x (row false)) := by
    rw [size_ev, size_ev, fq.symm.trans fp, sub_sub_sub_cancel_left, gap_ev]
    exact gain

  obtain ⟨Z,⟨z,hz,e⟩,win⟩ := improve
    (P := P) (L := fun i => ev l (row i)) bs (pq false).laws (pq false).pl fp fq
    (fun i => ev_has x (row i)) (ev_has y q) m val (fun i => ev_has l (row i))
    ls subset_union_left (ev_support' lt h.2.1 q)
    b free sep avoid alpha true hc

  have ex i := (sx i g fixes).symm
  have el i := (sl i g fixes).symm
  refine ⟨z,hz,?_⟩
  rw [priced pq ex el,
    priced (L := (fun i => ev l (row i)) ⊓ Z) (l := l ⊔ z) pq ex]
  · exact win
  · intro i
    rw [ev_sup, e, Pi.inf_apply, Cut.smul_inf, ← el]

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
