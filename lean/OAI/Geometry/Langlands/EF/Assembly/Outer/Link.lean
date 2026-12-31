module

public import OAI.Geometry.Langlands.EF.Assembly.Outer.Layout
public import OAI.Geometry.Langlands.EF.Assembly.Outer.Semantics
public import OAI.Geometry.Langlands.EF.UniversalAPI
import OAI.Geometry.Langlands.EF.Universal.Pad
import OAI.Geometry.Langlands.EF.XorOps
import OAI.Geometry.Langlands.EF.DSLOps

/-!
# Harness from a universal XOR tensor

One bin: lookup graph tensor. Use universal XOR tensor to enforce
shift-symmetry in lanes after control pins. Reuse those pins across bins.
Settings carry these controls in addition to worker programs and demands.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Outer

namespace Shape

variable (d : Shape)

abbrev Box := d.Strip × (d.s.Core → d.Demand) × (d.s.Core → d.Reply)

abbrev Programs := d.s.Core → Prog d.s
abbrev Work := d.Programs × (Fin d.count → d.s.Core → d.Demand)

def raw := d.span * d.s.t
def limit := d.span * d.s.t^2
abbrev Code := Fin d.limit → Bool

end Shape

structure Funded (d : Shape) : Prop where
  pos : 0 < d.raw
  box : width d.Box ≤ d.raw
  u : universalVolume (d.s.n^6) d.raw ≤ d.limit
  setting : d.limit + width d.Work ≤ width (Setting d.s)
  link : width d.Programs + d.count * d.limit + d.busWidth ≤ d.s.e * d.s.t^8 / d.s.H

namespace Fabric

variable {d : Shape} {α : Type} [Bits α]
  {p : Page.Layout d.s (d.Port α)} {e : Flatten d.s}
variable (F : Fabric d p e)

/-- All requests in one bin. -/
def test (x : d.s.Lane → d.Box) : Prop :=
  ∀ l j, (x l).2.2 j = F.deliver ((x l).2.1 j) (fun t => (x t).1)

def Cheap : Prop := TV (d.raw * d.s.H) (fun x => iv (F.test x))

end Fabric

end OAI.Geometry.Langlands.EF.Assembly.Outer
end
end

noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly.Outer

variable {d : Shape} {α : Type} [Bits α]
  {p : Page.Layout d.s (d.Port α)} {e : Flatten d.s}

private structure Chip (F : Fabric d p e) where
  t : (d.s.Lane → d.Box × d.Code) → ℤ
  xv : XV d.limit t
  code : d.s.Lane → d.Code
  eval (x : d.s.Lane → d.Box) : t (fun l => (x l, code l)) = iv (F.test x)
  pack : d.Code × d.Work → Setting d.s
  pack_wire : Rewire pack
  read : Setting d.s → d.Code × d.Work
  read_wire : Rewire read
  left : Function.LeftInverse read pack

private theorem chip (u : UniversalTheorem) (h : Funded d)
    (F : Fabric d p e) (c : F.Cheap) : Nonempty (Chip F) := by
  have w : width d.Code = d.limit := by simp [Shape.Code]
  have two : ∀ x : ZMod 2, x+x=0 := by decide
  obtain ⟨t,ht,ut⟩ := u d.s.Lane d.Box d.Code (d.s.n^6) d.raw
    (fun _ => funext fun _ => two _) (d.s.card_lane.trans d.s.H_eq) h.pos h.box (by rw [w]; exact h.u)
  obtain ⟨code, eval⟩ := ut _ (by rw [← d.s.H_eq]; exact c)
  obtain ⟨f,g,hf,hg,left⟩ := Universal.rewire_embed
    (show width (d.Code × d.Work) ≤ width (Setting d.s) by
      rw [width_prod,w]
      exact h.setting)
  exact ⟨⟨t, ht.mono h.u, code, eval, f,hf,g,hg,left⟩⟩

namespace Chip

-- Wide products in State
set_option synthInstance.maxSize 512

variable {F : Fabric d p e} (C : Chip F)

private abbrev State (d : Shape) (α : Type) :=
  (d.Code × d.Work) × (d.Port α × d.Cable) × (d.s.Core → d.Arg)

private def input (F : Fabric d p e) (i : d.Index) (x : State d α) : d.Box :=
  (F.feed i x.2.1, x.1.2.2 (d.num i), fun j => F.view (x.2.2 j) i)

private theorem input_wire (i : d.Index) : Rewire (input F i) := by
  unfold input
  apply Rewire.pair
  · exact (F.feed_wire _).comp (.comp .fst .snd)
  apply Rewire.pair
  · exact fun j => Or.inl ⟨Sum.inl (.inr (.inr ⟨_,j⟩)), rfl⟩
  apply Rewire.pi
  intro j
  exact (F.view_wire i).comp (f := fun x : State d α => x.2.2 j)
    (fun k => Or.inl ⟨Sum.inr (.inr ⟨j,k⟩), rfl⟩)

private def gate (x : State d α) : ℤ :=
  iv ((fun j => (x.2.2 j).2.1) = x.1.2.1)

private theorem gate_cost : TV (width d.Programs) (gate (d := d) (α := α)) := by
  refine TV.eq.rewire (f := fun x : State d α => (fun j => (x.2.2 j).2.1, x.1.2.1)) ?_
  exact .pair (fun ⟨j,k⟩ => Or.inl ⟨Sum.inr (.inr ⟨j,.inr (.inl k)⟩), rfl⟩)
    (fun k => Or.inl ⟨Sum.inl (.inr (.inl k)), rfl⟩)

private def net (x : d.s.Lane → State d α) : ℤ :=
  (∏ᶠ l, gate (x l)) * ∏ᶠ i, C.t (fun l => (input F i (x l), (x l).1.1))

private theorem net_cost : XV (width d.Programs + d.count * d.limit) C.net := by
  let := Fintype.ofFinite d.Index
  refine ((XV.ofTV gate_cost).mul (XV.finprod fun i =>
    C.xv.rewire (.pair (input_wire i) (.comp .fst .fst)))).mono ?_
  simp [Shape.count, finsum_eq_sum_of_fintype]

private def setup (c : d.Cmd) (l : d.s.Lane) : d.Code × d.Work :=
  (C.code l, fun j => (c (l,j)).1, fun i j => (c (l,j)).2 i)

private theorem setup_wire : Rewire C.setup := by
  apply Rewire.pi
  intro l
  exact .pair (.const _) (.pair
    (fun ⟨j,k⟩ => Or.inl ⟨⟨(l,j),.inl k⟩,rfl⟩)
    (fun ⟨i,j,k⟩ => Or.inl ⟨⟨(l,j),.inr ⟨i,k⟩⟩,rfl⟩))

private theorem net_eq (c : d.Cmd) (z : d.s.Lane → d.Port α) (b : d.s.Lane → d.Cable)
    (y : Workers d.s → d.Arg) :
    C.net (fun l => (C.setup c l, (z l,b l), fun j => y (l,j))) =
      iv (y = F.target c z b) := by
  simp only [net, setup, gate, C.eval, ← iv_forall, ← iv_and]
  congr 1
  apply propext
  rw [funext_iff (f := y)]
  simp only [Fabric.target, F.store_iff, Prod.forall]
  exact ⟨fun h l j => ⟨congrFun (h.1 l) j, fun i => h.2 i l j⟩,
    fun h => ⟨fun l => funext fun j => (h l j).1, fun i l j => (h l j).2 i⟩⟩

include C in
private theorem harness (h : Funded d) : Nonempty (Harness F) := by
  refine ⟨{
    enc := fun c l => C.pack (C.setup c l)
    rewire := .pi fun l => C.pack_wire.comp ((Rewire.eval l).comp C.setup_wire)
    link := fun a z y => ∑ᶠ b : d.s.Lane → d.Cable, C.net (fun l => (C.read (a l), (z l, b l), fun j => y (l,j)))
    xv := ?_
    spec := ?_
  }⟩
  · have hw : Rewire (fun x : (Setting d.s × d.Port α × (d.s.Core → d.Arg)) × d.Cable =>
        (C.read x.1.1, (x.1.2.1,x.2), x.1.2.2)) :=
      .pair (C.read_wire.comp (.comp .fst .fst))
        (.pair (.pair (.comp .fst (.comp .snd .fst)) .snd) (.comp .snd (.comp .snd .fst)))
    exact (C.net_cost.rewire hw).trace.mono (by simpa [Shape.Cable] using h.link)
  · intro c z y
    simp only [C.left _, C.net_eq]

end Chip

public theorem router (u : UniversalTheorem)
    (sz : Sized d α) (fd : Funded d) (ft : Fits d)
    (cheap : ∀ F : Fabric d p e, F.Cheap)
    {run : File d.s × Prog d.s → ℤ}
    (ht : HasTag d.s.h d.s.h (d.s.r * d.s.t^4) (d.s.r * d.s.t^4) run) :
    Nonempty (Router d.s d.m d.k α p e run) := by
  obtain ⟨F⟩ := fabric sz p e
  obtain ⟨C⟩ := chip u fd F (cheap F)
  obtain ⟨H⟩ := C.harness fd
  exact H.router ft ht

end OAI.Geometry.Langlands.EF.Assembly.Outer
