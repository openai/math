module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Echo
public import OAI.NumberTheory.Langlands.FRep.Char
public import OAI.NumberTheory.Langlands.UOpsInduction
public import OAI.NumberTheory.Langlands.URep.Class.Terms
public import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Matching simple characters
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {G P : Type} [Group G] [TopologicalSpace G] [Group P] [TopologicalSpace P]
variable {r : G → P → Prop}

open URep.Class

private theorem faithful {x y : URep.Class G} (e : x.char = y.char) : x = y :=
  URep.Class.ext <| (x.semisimple.char_inj y.semisimple).mp (by rwa [char_toClass,char_toClass])

private theorem audible (X : UDual G) (y : URep.Class P)
    (m : ∀ g p, r g p → X.val.char g = y.char p)
    (l : ∀ g, ∃ p, r g p) : y ≠ 0 := by
  rintro rfl
  have e : X.val = 0 := faithful (by
    funext g
    obtain ⟨p,h⟩ := l g
    rw [m _ _ h,char_zero,char_zero]; rfl)
  have k := congrArg terms e
  rw [terms_val,terms_zero] at k
  simpa using congrArg Multiset.card k

private theorem atom (X : UDual G) (x x' : URep.Class G) (h : X.val = x + x') (nz : x ≠ 0) :
    X.val = x := by
  have n : x.terms.card ≠ 0 := by simpa [← terms_zero] using nz
  have k := congrArg (Multiset.card ∘ terms) h
  simp only [comp_apply,terms_val,terms_add,Multiset.card_add,Multiset.card_singleton] at k
  have z : x' = 0 := by
    rw [← terms_inj,terms_zero,← Multiset.card_eq_zero]
    omega
  rwa [z,add_zero] at h

private abbrev Channel (r : G → P → Prop) :=
  ∀ X : URep G, ∃ Y : URep P, ∀ g p, r g p → X.char g = Y.char p

private theorem channel (h : Channel r) (x : URep.Class G) :
    ∃ y : URep.Class P, ∀ g p, r g p → x.char g = y.char p := by
  obtain ⟨Y,m⟩ := h x.urep
  exact ⟨Y.cl,by rwa [Y.char_cl]⟩


private theorem tune
    (l : ∀ g, ∃ p, r g p) (s : ∀ p, ∃ g, r g p)
    (lr : Channel r) (rl : Channel (flip r)) (X : UDual G) :
    ∃ Y, Matched r X Y := by
  obtain ⟨y,m⟩ := channel lr X.val
  have nz := audible X y m l
  have : ∃ Y : UDual P, ∃ y', y = Y.val + y' := by
    obtain ⟨b,rfl⟩ := total_bijective.2 y
    induction b using Multiset.induction with
    | empty => simp at nz
    | cons Y b _ => exact ⟨_,_,total_cons ..⟩
  obtain ⟨Y,y',rfl⟩ := this
  obtain ⟨x,a⟩ := channel rl Y.val
  obtain ⟨x',b⟩ := channel rl y'
  have eq : X.val = x := by
    apply atom X x x' _ (audible Y x a s)
    apply faithful
    funext g
    obtain ⟨p,h⟩ := l g
    rw [m _ _ h,char_add,char_add,Pi.add_apply,Pi.add_apply,a _ _ h,b _ _ h]
  subst x
  exact ⟨Y,fun _ _ h => (a _ _ h).symm⟩


theorem Echo.of_all
    (l : ∀ g, ∃ p, r g p) (s : ∀ p, ∃ g, r g p)
    (pw : ∀ g p, r g p → ∀ n : ℕ, r (g ^ n) (p ^ n))
    (lr : ∀ X : URep G, ∃ Y : URep P, ∀ g p, r g p → X.char g = Y.char p)
    (rl : ∀ Y : URep P, ∃ X : URep G, ∀ g p, r g p → X.char g = Y.char p) : Echo r := by
  have b : Channel (flip r) := fun Y => (rl Y).imp fun _ m _ _ h => (m _ _ h).symm
  exact ⟨l,s,pw,tune l s lr b,fun Y =>
    (tune (r := flip r) s l b lr Y).imp fun _ m => m.symm⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
