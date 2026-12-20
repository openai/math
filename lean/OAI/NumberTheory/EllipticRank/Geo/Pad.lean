module

public import OAI.NumberTheory.EllipticRank.Geo.Routes
public import OAI.NumberTheory.EllipticRank.Geo.Drum
public import OAI.NumberTheory.EllipticRank.Geo.Limits

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

/-- Stage slots at selected nodes. -/
def Seat (X : Mask p) (x : Slot p) := x.house = false ∧ X x.node

/-- Packed pattern between seats of matching shares; not using cable fuels. -/
structure Parade (p : Stage) where
  X : Mask p
  Z : Mask p
  balanced : Close (p.e.s^10) (shareCount X) (shareCount Z)
  star : Piece p.stock
  packed : star.Packed p.e
  xs (x : Slot p) : x ∈ star.xs ↔ Seat X x
  zs (x : Slot p) : x ∈ star.zs → Seat Z x
  dark (y : Cable p) : Sum.inl y ∉ star.ys

namespace Parade
variable (r : Parade p)

inductive Key (p : Stage)
| star
| down (j : Layer p) (u : Node p)
| up (j : Layer p) (u : Node p)
| over (j : Layer p)
deriving Fintype

def Good : Key p → Prop
| .star => True
| .down _ u => ¬ r.Z u
| .up j u => j.Open ∧ ¬ r.X u
| .over j => j.Open

/-- Piece in the padded parade. Besides given star piece: cable
hub to stage outside Z, stage to next hub outside X, hub of Z to next hub
of X (no outgoing cables toward a next layer from top). -/
def event : (k : Key p) → r.Good k → Piece p.stock
| .star, _ => r.star
| .down j u, _ => (j.attic (· = u)).line (j.hall u) 1
| .up j u, g => (j.hall u).line ((j.next g.1).attic (· = u)) 1
| .over j, h => (j.attic r.Z).line ((j.next h).attic r.X) Hue.red.tag

theorem event_pack (k h) : (r.event k h).Packed p.e := by
  cases k with
  | star => exact r.packed
  | down j u => exact (j.descend u).packed
  | up j u => exact (j.ascend h.1 u).packed
  | over j => exact (j.forward h _ _ r.balanced).packed

def xKey (x : Slot p) : Key p :=
  if x.house then
    if r.Z x.node then .over x.layer else .down x.layer x.node
  else if r.X x.node then .star else .up x.layer x.node

private def prev (j : Layer p) : Layer p := ⟨j.val-1,by have := j.isLt; omega⟩

@[simp] private theorem prev_next (j : Layer p) (h) : prev (j.next h) = j :=
  Fin.ext (Nat.add_sub_cancel ..)

/- z decode. -/
private def zKey (x : Slot p) : Key p :=
  if x.house then
    if r.X x.node then .over (prev x.layer) else .up (prev x.layer) x.node
  else if r.Z x.node then .star else .down x.layer x.node

private def yKey : Label p → Key p := Sum.elim (fun y => r.xKey y.1) (fun _ => .star)

theorem x_decode {k h} {x : Slot p} (hx : x ∈ (r.event k h).xs) : r.xKey x = k := by
  cases k with
  | star =>
    obtain ⟨e,g⟩ := (r.xs x).mp hx
    simp [xKey,e,g]
  | down j u =>
    change x ∈ j.roof (· = u) at hx
    change ¬ r.Z u at h
    simp [xKey,hx.1,hx.2.1,hx.2.2,h]
  | up j u =>
    change x ∈ j.ground u at hx
    simp [xKey,hx.1,hx.2.1,hx.2.2,h.2]
  | over j =>
    change x ∈ j.roof r.Z at hx
    simp [xKey,hx.1,hx.2.1,hx.2.2]

private theorem z_decode {k h} {z : Slot p} (hz : z ∈ (r.event k h).zs) : r.zKey z = k := by
  cases k with
  | star =>
    obtain ⟨e,g⟩ := r.zs z hz
    simp [zKey,e,g]
  | down j u =>
    change z ∈ j.ground u at hz
    change ¬ r.Z u at h
    simp [zKey,hz.1,hz.2.1,hz.2.2,h]
  | up j u =>
    change z ∈ (j.next h.1).roof (· = u) at hz
    simp [zKey,hz.1,hz.2.1,hz.2.2,h.2]
  | over j =>
    change z ∈ (j.next h).roof r.X at hz
    simp [zKey,hz.1,hz.2.1,hz.2.2]
    exact prev_next j h

private theorem y_decode {k h} {y : Label p} (hy : y ∈ (r.event k h).ys) : r.yKey y = k := by
  cases k with
  | star =>
    cases y with
    | inl b => exact (r.dark b hy).elim
    | inr => rfl
  | _ =>
    rcases hy with ⟨x,hx,z,-,rfl⟩
    exact r.x_decode (h := h) (x := x) hx

def out := Piece.union (fun k : {k // r.Good k} => r.event k.val k.property)

private theorem out_pack : r.out.Packed p.e :=
  Piece.Packed.union (fun k => r.event_pack k.val k.property) {
    x := fun h g => Subtype.ext ((r.x_decode h).symm.trans (r.x_decode g))
    y := fun h g => Subtype.ext ((r.y_decode h).symm.trans (r.y_decode g))
    z := fun h g => Subtype.ext ((r.z_decode h).symm.trans (r.z_decode g))
  }

/-- Full activation criterion holds for padded gate. -/
theorem ready : Ready p.e p.stock p.L⁻¹ r.out.table := by
  refine Slot.bridge_ready r.out_pack (fun x h => Set.mem_iUnion.mpr ?_)
  cases e : x.house with
  | false =>
    by_cases g : r.X x.node
    · exact ⟨⟨.star,trivial⟩,(r.xs x).mpr ⟨e,g⟩⟩
    · exact ⟨⟨.up x.layer x.node,h,g⟩,rfl,e,rfl⟩
  | true =>
    by_cases g : r.Z x.node
    · exact ⟨⟨.over x.layer,h⟩,rfl,e,g⟩
    · exact ⟨⟨.down x.layer x.node,g⟩,rfl,e,rfl⟩

theorem seat_edge {x y z} (hx : Seat r.X x) :
    r.out.edge x y z ↔ r.star.edge x y z := by
  constructor
  · rintro ⟨⟨k,h⟩,e⟩
    have t := r.x_decode ((r.event_pack k h).good.x e)
    have s : r.xKey x = .star := by simp [xKey,hx.1,hx.2]
    have : k = .star := t.symm.trans s
    clear t
    subst k
    exact e
  · exact fun e => ⟨⟨.star,trivial⟩,e⟩

/-- Restriction to star inputs recovers given pattern there. -/
theorem seat_table {x y z} (hx : Seat r.X x) :
    r.out.table z x y = r.star.table z x y := by
  simp [Piece.table,r.seat_edge hx]

end Parade
end OAI.NumberTheory.EllipticRank.Geo
