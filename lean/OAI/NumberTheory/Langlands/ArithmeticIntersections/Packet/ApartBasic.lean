module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SupportInter

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

variable {X Y Z : Type*} {x : X} {y : Y} {z : Z} {s t : Set Wire}

section Basic
variable [SMul Sym X] [SMul Sym Y] [SMul Sym Z]

theorem apart_comm : Apart x y ↔ Apart y x := ⟨Apart.symm, Apart.symm⟩

theorem Apart.supported_left (h : Apart x y) : Supported x := by
  obtain ⟨_, _, hs, _, hx, _⟩ := h
  exact ⟨_, hs, hx⟩

theorem Apart.supported_right (h : Apart x y) : Supported y := h.symm.supported_left

theorem Apart.mono (h : Apart x y) (hz : ∀ s, Local s → Supports s y → Supports s z) :
    Apart x z := by
  obtain ⟨s,t,hs,ht,hx,hy,d⟩ := h
  exact ⟨s,t,hs,ht,hx,hz t ht hy,d⟩

theorem Apart.imp (h : Apart x y) (hz : ∀ g : Sym, g • y = y → g • z = z) :
    Apart x z :=
  h.mono fun _ _ hy => hy.imp hz

theorem Apart.map (h : Apart x y) (f : Y → Z)
    (hf : ∀ g : Sym, f (g • y) = g • f y) : Apart x (f y) :=
  h.mono fun _ _ hy => hy.map f hf

theorem Apart.fst (h : Apart x (y,z)) : Apart x y := h.map Prod.fst (fun _ => rfl)
theorem Apart.snd (h : Apart x (y,z)) : Apart x z := h.map Prod.snd (fun _ => rfl)

theorem Supported.apart (hx : Supported x) (hy : Supports ∅ y) : Apart x y := by
  obtain ⟨s,hs,h⟩ := hx
  exact ⟨_,_,hs,.empty,h,hy,by simp⟩

theorem Local.apart_set (ht : Local t) :
    Apart x t ↔ ∃ s, Local s ∧ Supports s x ∧ Disjoint s t := by
  constructor
  · rintro ⟨s,u,hs,hu,hx,hut,d⟩
    exact ⟨s,hs,hx,d.mono_right ((hu.supports_iff ht).mp hut)⟩
  · rintro ⟨s,hs,hx,d⟩
    exact ⟨s,t,hs,ht,hx,supports_self t,d⟩

theorem Local.apart_iff (hs : Local s) (ht : Local t) :
    Apart s t ↔ Disjoint s t := by
  rw [ht.apart_set]
  exact ⟨fun ⟨_,hu,hus,d⟩ => d.mono_left ((hu.supports_iff hs).mp hus),
    fun d => ⟨s, hs, supports_self s, d⟩⟩

theorem apart_wire {w : Wire} :
    Apart x w ↔ ∃ s, Local s ∧ Supports s x ∧ w ∉ s := by
  constructor
  · rintro ⟨s,t,hs,ht,hx,hw,d⟩
    exact ⟨s,hs,hx, Set.disjoint_right.mp d ((ht.supports_wire_iff _).mp hw)⟩
  · rintro ⟨s,hs,hx,d⟩
    exact ⟨_,_,hs,.singleton w,hx,supports_wire w,by simpa⟩

@[simp] theorem apart_singleton {w : Wire} : Apart x ({w} : Set Wire) ↔ Apart x w := by
  simp [(Local.singleton w).apart_set, apart_wire]

theorem Local.apart_wire_iff (hs : Local s) {w : Wire} : Apart s w ↔ w ∉ s := by
  rw [← apart_singleton, hs.apart_iff (.singleton w)]
  simp

@[simp] theorem apart_wire_wire {w v : Wire} : Apart w v ↔ w ≠ v := by
  rw [← apart_singleton, apart_comm, (Local.singleton v).apart_wire_iff]
  simp

theorem Apart.of_support (h : Apart x t) (ht : Local t) (hy : Supports t y) : Apart x y := by
  obtain ⟨s,hs,hx,d⟩ := ht.apart_set.mp h
  exact ⟨_,_,hs,ht,hx,hy,d⟩

end Basic

section Joint
variable [MulAction Sym X] [SMul Sym Y] [SMul Sym Z]

theorem Apart.prod (h : Apart x y) (k : Apart x z) : Apart x (y,z) := by
  obtain ⟨s,t,hs,ht,hx,hy,d⟩ := h
  obtain ⟨s',t',hs',ht',hx',hz,d'⟩ := k
  exact ⟨_, _, hs.inter_left s', ht.union ht', hx.inter hx' hs hs',
    (hy.mono Set.subset_union_left).prod (hz.mono Set.subset_union_right),
    Set.disjoint_union_right.mpr
      ⟨d.mono_left Set.inter_subset_left, d'.mono_left Set.inter_subset_right⟩⟩

@[simp] theorem apart_prod : Apart x (y,z) ↔ Apart x y ∧ Apart x z :=
  ⟨fun h => ⟨h.fst,h.snd⟩, fun h => h.1.prod h.2⟩

@[simp] theorem prod_apart : Apart (y,z) x ↔ Apart y x ∧ Apart z x := by
  rw [apart_comm, apart_prod, apart_comm (x := y), apart_comm (x := z)]


@[simp] theorem apart_self : Apart x x ↔ Supports ∅ x := by
  constructor
  · rintro ⟨s,t,hs,ht,h,h',d⟩
    simpa [Set.disjoint_iff_inter_eq_empty.mp d] using h.inter h' hs ht
  · intro h; exact (h.supported .empty).apart h

theorem Apart.union (hs : Apart x s) (ht : Apart x t) : Apart x (s ∪ t) :=
  (hs.prod ht).imp fun g h => by
    have e : g • s = s ∧ g • t = t := by simpa using h
    rw [Set.smul_set_union, e.1, e.2]

theorem Local.apart_union (hs : Local s) (ht : Local t) :
    Apart x (s ∪ t) ↔ Apart x s ∧ Apart x t := by
  refine ⟨?_, fun h => h.1.union h.2⟩
  rw [(hs.union ht).apart_set, hs.apart_set, ht.apart_set]
  rintro ⟨u,hu,hx,d⟩
  exact ⟨⟨u,hu,hx,d.mono_right Set.subset_union_left⟩,
    ⟨u,hu,hx,d.mono_right Set.subset_union_right⟩⟩

end Joint

variable [MulAction Sym X] [MulAction Sym Y]

theorem Apart.smul (h : Apart x y) (g : Sym) : Apart (g • x) (g • y) := by
  obtain ⟨s,t,hs,ht,hx,hy,d⟩ := h
  refine ⟨_,_,hs.smul g,ht.smul g,hx.smul g,hy.smul g, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
  exact Set.disjoint_left.mp d ha ((smul_left_cancel g e) ▸ hb)


@[simp] theorem apart_smul (g : Sym) : Apart (g • x) (g • y) ↔ Apart x y :=
  ⟨fun h => by simpa using h.smul g⁻¹, fun h => h.smul g⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
