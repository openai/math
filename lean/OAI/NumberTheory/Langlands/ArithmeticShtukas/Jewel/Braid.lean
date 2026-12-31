module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Hitch
public import OAI.NumberTheory.Langlands.Lee
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet

/-! Purity in a hitch: represent the whole zigzag by a single aglet. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac
open LatticeModifications PIT Bench

private theorem as_wire (B : Bench) {X Y : B.N} {G : Type} [AddCommGroup G] {R : Graded B.N G}
    {g} (h : 0 = g) (f : Car R B.A g X Y) :
    ∃ u : B.Arr X Y, (Car.pure R B.A u).regrade h = f ∧
      ∀ r, B.s.Supports r f.arr → B.s.Supports r u := by
  subst g
  refine ⟨f.arr ≫ₐ B.F.map (R.eta Y).inv, ?_, fun r t => t.seq (B.s.supports_passive _ _)⟩
  change (_ ≫ₐ _) ≫ₐ _ = f.arr
  simp [← AF.map_seq]

namespace Rod
open _root_.CategoryTheory LatticeModifications DG Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F : Face} {m : S.Records} {n : T.Records}

abbrev skiff (a : Aglet I) : Skiff I Idle := ⟨a.w, a.width, 0⟩
abbrev Live (U : UFrame I) (x : Years K S) (F : Face) (m : S.Records)
    (a : Aglet I) := x.Leeward U F m (skiff a)
variable (U x F m)
abbrev Net := (net U x F m).Obj
abbrev Cord := thread U x.waters

abbrev iso (v w : Net U x F m) := (gen U x F m).obj v ≅ (gen U x F m).obj w

variable {U x F m} {a : Aglet I}

abbrev moon (v : Net U x F m) : Aglet I := ⟨v.1.w, v.1.width⟩
abbrev live (v : Net U x F m) : Live U x F m (moon v) :=
  ⟨v.2.usage, v.2.width⟩
abbrev cord (v : Net U x F m) : Cord U x := ⟨v.1.aux, v.2.bound⟩
abbrev seed (h : Live U x F m a) (X : Cord U x) : Net U x F m :=
  ⟨a.bed X.1, h.usage, h.width, X.2⟩

abbrev knot (h : Live U x F m a) (X Y : Cord U x)
    (i : iso U x F m (seed h X) (seed h Y)) :=
  Hitch (h.lee .direct) X Y i

inductive Braid : (v w : Net U x F m) → iso U x F m v w → Prop where
  | weave {a : Aglet I} {h : Live U x F m a} {X Y i} :
      knot h X Y i → Braid (seed h X) (seed h Y) i

theorem Braid.manifest {h : Live U x F m a} {X Y i}
    (b : Braid (seed h X) (seed h Y) i) : knot h X Y i := by
  obtain ⟨w, width⟩ := a
  obtain ⟨X, _⟩ := X
  obtain ⟨Y, _⟩ := Y
  cases b
  assumption

/-- Split a vertex into an aglet and a cord. -/
theorem split (v : Net U x F m) :
    ∃ (a : Aglet I) (h : Live U x F m a), ∃ X, v = seed h X :=
  ⟨_, live v, cord v, rfl⟩

namespace Braid
variable {v w z : Net U x F m} {i : iso U x F m v w}

theorem moon_eq (b : Braid v w i) : moon v = moon w := by cases b; rfl
theorem refl (v : Net U x F m) : Braid v v (Iso.refl _) :=
  weave (h := live v) (X := cord v) (Y := cord v) .refl
theorem symm (b : Braid v w i) : Braid w v i.symm := by
  cases b with
  | weave k => exact weave k.symm

theorem trans {j} (b : Braid v w i) (c : Braid w z j) : Braid v z (i ≪≫ j) := by
  obtain ⟨a', h', Z, rfl⟩ := split z
  cases b with
  | @weave a h X Y _ k =>
    have e : a = a' := c.moon_eq
    subst a'
    exact weave (k.trans c.manifest)

theorem edge (g : (net U x F m).edge v w) (s : moon v = moon w)
    (e : (gen U x F m).map g = i.hom) : Braid v w i := by
  obtain ⟨a, h, X, rfl⟩ := split v
  obtain ⟨b, k, Y, rfl⟩ := split w
  change a = b at s
  subst b
  apply weave
  choose f eq good using fun l => as_wire (x.waters l) ((sub_self _).symm) (g.shoot.val l)
  have sup : Thread.Supported x.portside (f : Thread.Arr X Y) :=
    g.legal.supports.mono fun l => good l _
  refine Hitch.link (R := h.lee .direct) (x := X) (y := Y) ⟨f, sup⟩ ?_
  rw [← e]
  let g' : (net U x F m).edge (seed h X) (seed h Y) :=
    ⟨Shoot.fromWire _ _ _ rfl f, (x.portOpen U F m).fromWire _ sup⟩
  change (gen U x F m).map g' = (gen U x F m).map g
  refine congrArg _ ?_
  have ee : g'.shoot = g.shoot := funext eq
  exact Hedge.Arrow.ext ee

end Braid
end Rod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
