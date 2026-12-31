module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local.Locality
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Action.Pi

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

variable {X Y : Type*} {x : X} {y : Y} {s t : Set Wire}

section
variable [SMul Sym X] [SMul Sym Y]

/-- Has a local support. -/
def Supported (x : X) : Prop := ∃ s, Local s ∧ Supports s x

theorem Supports.mono (h : Supports s x) (hst : s ⊆ t) : Supports t x :=
  fun g hg => h g (fun w hw => hg w (hst hw))

theorem Supports.supported (h : Supports s x) (hs : Local s) : Supported x :=
  ⟨s, hs, h⟩

theorem Supports.of_fixed (h : ∀ g : Sym, g • x = x) : Supports s x :=
  fun g _ => h g

theorem Supports.imp (h : Supports s x) (hy : ∀ g : Sym, g • x = x → g • y = y) :
    Supports s y :=
  fun g hg => hy g (h g hg)

theorem Supports.map (h : Supports s x) (f : X → Y)
    (hf : ∀ g : Sym, f (g • x) = g • f x) : Supports s (f x) :=
  h.imp fun g e => (hf g).symm.trans (congrArg f e)

theorem Supported.map (h : Supported x) (f : X → Y)
    (hf : ∀ g : Sym, f (g • x) = g • f x) : Supported (f x) := by
  obtain ⟨s, hs, hx⟩ := h
  exact ⟨s, hs, hx.map f hf⟩

@[simp] theorem supports_prod :
    Supports s (x,y) ↔ Supports s x ∧ Supports s y := by
  simp [Supports, forall_and]

theorem Supports.prod (hx : Supports s x) (hy : Supports s y) : Supports s (x,y) :=
  supports_prod.mpr ⟨hx, hy⟩

@[simp] theorem supported_prod :
    Supported (x,y) ↔ Supported x ∧ Supported y := by
  simp only [Supported, supports_prod]
  constructor
  · exact fun ⟨s, hs, hx, hy⟩ => ⟨⟨s, hs, hx⟩, ⟨s, hs, hy⟩⟩
  · exact fun ⟨⟨s, hs, hx⟩, ⟨t, ht, hy⟩⟩ =>
      ⟨_, hs.union ht, hx.mono Set.subset_union_left, hy.mono Set.subset_union_right⟩

theorem Supported.prod (hx : Supported x) (hy : Supported y) : Supported (x,y) :=
  supported_prod.mpr ⟨hx, hy⟩
end

section
variable {I : Type*} {Z : I → Type*} [∀ i, SMul Sym (Z i)] {z : ∀ i, Z i}

theorem supports_pi : Supports s z ↔ ∀ i, Supports s (z i) :=
  ⟨fun h i g hg => congrFun (h g hg) i, fun h g hg => funext fun i => h i g hg⟩

theorem Supports.apply (h : Supports s z) (i : I) : Supports s (z i) :=
  supports_pi.mp h i

end

open Cardinal

theorem supported_pi {I : Type} (hi : #I ≤ 𝔠) {Z : I → Type*}
    [∀ i, SMul Sym (Z i)] {z : ∀ i, Z i} :
    Supported z ↔ ∀ i, Supported (z i) := by
  constructor
  · exact fun ⟨s,hs,h⟩ i => ⟨s,hs,h.apply i⟩
  intro h
  choose s hs hz using h
  exact ⟨_, Local.iUnion hi hs, supports_pi.mpr fun i => (hz i).mono (Set.subset_iUnion _ i)⟩

section
variable [MulAction Sym X]

theorem Supports.smul_eq (h : Supports s x) {g g' : Sym}
    (e : ∀ w ∈ s, g • w = g' • w) : g • x = g' • x := by
  apply inv_smul_eq_iff.mp
  rw [← mul_smul]
  exact h _ (fun w hw => by rw [mul_smul, e w hw, inv_smul_smul])

theorem Supports.smul (h : Supports s x) (g : Sym) : Supports (g • s) (g • x) := by
  intro f hf
  rw [← mul_smul]
  exact h.smul_eq fun w hw => by rw [mul_smul, hf _ ⟨w, hw, rfl⟩]

@[simp]
theorem supports_smul (g : Sym) : Supports (g • s) (g • x) ↔ Supports s x :=
  ⟨fun h => by simpa using h.smul g⁻¹, fun h => h.smul g⟩

theorem Supported.smul (h : Supported x) (g : Sym) : Supported (g • x) := by
  obtain ⟨s,hs,hx⟩ := h
  exact ⟨_, hs.smul g, hx.smul g⟩

end

theorem supports_wire (w : Wire) : Supports {w} w :=
  fun _ h => h w rfl

@[simp] theorem supported_wire (w : Wire) : Supported w :=
  (supports_wire w).supported (Local.singleton w)


theorem supports_self (s) : Supports s s := by
  intro g hg
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩; change g • x ∈ s; rwa [hg _ hx]
  · exact fun hw => ⟨w,hw,hg w hw⟩

theorem Local.supported (hs : Local s) : Supported s :=
  (supports_self s).supported hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
