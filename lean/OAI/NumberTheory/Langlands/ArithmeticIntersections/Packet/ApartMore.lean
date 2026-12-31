module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

variable {X Y Z : Type*} {x : X} {y : Y} {z : Z}

theorem Supported.fresh [SMul Sym X] (hx : Supported x) (tag : Tag) :
    ∃ w : Wire, w.tag = tag ∧ Apart x w := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨w,h,d⟩ := hs.exists_notMem tag
  exact ⟨w, h, apart_wire.mpr ⟨s,hs,hx,d⟩⟩

variable [MulAction Sym X]

theorem Supported.relocate [SMul Sym Y] (hx : Supported x) (hy : Supported y) :
    ∃ g : Sym, Apart (g • x) y := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨t,ht,hy⟩ := hy
  obtain ⟨g,d⟩ := hs.relocate ht
  exact ⟨g,_,_,hs.smul g,ht,hx.smul g,hy,d⟩

/--
If y and z are apart, can move arbitrary x apart from y while fixing z.
-/
theorem Supported.relocate_fix [SMul Sym Y] [SMul Sym Z] (hx : Supported x) (h : Apart y z) :
    ∃ g : Sym, Apart (g • x) y ∧ g • z = z := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨t,u,ht,hu,hy,hz,d⟩ := h
  obtain ⟨g,dg,hg⟩ := hs.relocate_fix ht hu (d.mono_left Set.inter_subset_right)
  exact ⟨g, ⟨_,_,hs.smul g,ht,hx.smul g,hy,dg⟩, hz g hg⟩

/-- Relocate local sets to disjoint sets fixing the respective nominal elements. -/
theorem Apart.relocate [SMul Sym Y] (h : Apart x y) {s t} (hs : Local s) (ht : Local t) :
    ∃ g f : Sym, g • x = x ∧ f • y = y ∧ Disjoint (g • s) (f • t) := by
  obtain ⟨g,hg,d⟩ := hs.supported.relocate_fix h.symm
  obtain ⟨f,hf,e⟩ := ht.supported.relocate_fix hg
  exact ⟨g,f,d,e,((hs.smul g).apart_iff (ht.smul f)).mp hf.symm⟩

variable {I : Type*} {W : I → Type*} [∀ i, SMul Sym (W i)] {w : ∀ i, W i}

theorem Apart.apply (h : Apart x w) (i : I) : Apart x (w i) :=
  h.map (fun f => f i) (fun _ => rfl)

theorem Supported.apart_pi [Finite I] (hx : Supported x)
    (h : ∀ i, Apart x (w i)) : Apart x w := by
  have aux (s : Finset I) : ∃ t, Local t ∧ Apart x t ∧ ∀ i ∈ s, Supports t (w i) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_,.empty,hx.apart (supports_self ∅),by simp⟩
    | @insert i s _ ih =>
      obtain ⟨t,ht,dt,hwt⟩ := ih
      obtain ⟨u,v,hu,hv,hx',hw,duv⟩ := h i
      have dv : Apart x v := hv.apart_set.mpr ⟨u,hu,hx',duv⟩
      refine ⟨_,ht.union hv,dt.union dv,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hjs
      · exact hw.mono Set.subset_union_right
      · exact (hwt j hjs).mono Set.subset_union_left
  let := Fintype.ofFinite I
  obtain ⟨t,ht,d,hw⟩ := aux Finset.univ
  exact d.of_support ht (supports_pi.mpr fun i => hw i (Finset.mem_univ i))

theorem apart_pi [Finite I] [Nonempty I] : Apart x w ↔ ∀ i, Apart x (w i) :=
  ⟨Apart.apply, fun h => (h (Classical.arbitrary I)).supported_left.apart_pi h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
