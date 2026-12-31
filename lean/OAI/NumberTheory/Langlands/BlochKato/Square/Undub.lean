module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Inside

/-!
# Discharge lane-local equivariance back to nominal setting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open ArithmeticIntersections.Packet

open scoped Pointwise

variable {X Y Z : Type*} [MulAction Sym X] [MulAction Sym Y] [MulAction Sym Z]
  {x : X} {y : Y} {z : Z} {s t : Set Wire}

theorem Sent.supported {e g} (h : Sent e g x) : Supported x :=
  let ⟨s,l,m,_⟩ := h; ⟨s,l,m⟩

theorem Sent.inside {g} (h : Sent pkt g x) : Inside (g • x) := by
  rw [← h.act]
  exact .act h.supported

variable (X Y Z) in
/-- A function of an inside parameter and an unrestricted parameter;
output in packet+user lanes, equivariant independently in each lane.
The undubbed function applies to apart pairs instead. -/
structure Dub where
  raw : X → Y → Z
  across (g : Sym) {x : X} : Inside x → ∀ y, pkt.mapSym g • raw x y = raw (pkt.mapSym g • x) y
  along (g : Sym) {x : X} : Inside x → ∀ y, user.mapSym g • raw x y = raw x (g • y)
  supported (x : X) (y : Y) : Supported (raw x y)
  other : X → Z
  natural (g : Sym) (x : X) : other (g • x) = g • other x

namespace Dub

variable (D : Dub X Y Z)

theorem supports  (ls : Local s) (lt : Local t)
    (hx : Supports (pkt '' s) x) (hy : Supports t y) :
    Supports (pkt '' s ∪ user '' t) (D.raw x y) := by
  have ix : Inside x := ⟨_,ls,hx⟩
  refine crop_support (D.supported ..) ls lt ?_ ?_
  · intro g hg
    rw [D.across g ix,hx]
    rintro _ ⟨w,r,rfl⟩; simp [hg w r]
  · intro g hg
    rw [D.along g ix,hy g hg]

open scoped Classical in
def apply (x : X) (y : Y) :=
  if h : Apart x y then (sent_exists h).choose⁻¹ • D.raw (pkt.act x) y else D.other x

theorem apply_of_not (h : ¬ Apart x y) : D.apply x y = D.other x := dite_eq_right h

/-- Calculation rule. -/
theorem sent {g} (hx : Sent pkt g x) (hy : Sent user g y) :
    g • D.apply x y = D.raw (g • x) y := by
  have h := hx.apart hy
  rw [apply, dite_eq_left h, ← hx.act, ← mul_smul]
  set k := (sent_exists h).choose
  obtain ⟨hx',hy'⟩ := (sent_exists h).choose_spec
  obtain ⟨_,ls,m,i,i'⟩ := hx.common hx'
  obtain ⟨_,lt,n,j,j'⟩ := hy.common hy'
  apply D.supports ls lt (pkt.supports_act ls m) n
  rintro _ (⟨w,r,rfl⟩|⟨w,r,rfl⟩)
  · rw [← i' w r,mul_smul,inv_smul_smul,i w r,i' w r]
  · rw [← j' w r,mul_smul,inv_smul_smul,j w r,j' w r]

theorem apply_smul (g : Sym) (x : X) (y : Y) :
    D.apply (g • x) (g • y) = g • D.apply x y := by
  by_cases h : Apart x y
  · obtain ⟨k,hx,hy⟩ := sent_exists h
    apply smul_left_cancel (Sent.perm g k)
    rw [D.sent (hx.smul_pkt g) (hy.smul_user g)]
    simp only [Sent.perm,mul_smul,inv_smul_smul,D.sent hx hy]
    rw [hx.inside.user_fixed,D.along g hx.inside,D.across g hx.inside]
  · rw [D.apply_of_not (mt (apart_smul g).mp h), D.apply_of_not h,D.natural]

end Dub

end OAI.NumberTheory.Langlands.BlochKato.Square
