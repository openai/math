module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetPuff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro

/-! # Jet transport predicates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Module Filter P2 P3 SharedCat LegTwist
open scoped SharedCat.Cut

/-- De Rham jet parameters. -/
structure Gale where
  a : ℝ
  b : ℝ
  τ : ℕ
  c : ℝ
  ab : a ≤ b
  bc : b ≤ c

namespace Gale
variable (A : Primary) (x y : Gale) (E : Cut Seam)
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I)

abbrev cut := x.τ • Leg.strip x.ab
abbrev Col := Vapor.RepCol (p := p) A x.a x.b x.τ x.c
abbrev Row := Vapor.RepRow (p := p) A x.a x.b x.τ x.c

abbrev Thick := Leg.Thick E x.a x.b y.a y.b x.τ y.τ

abbrev fore (i : I) := Wrd.ins (.plus A) i x.c

omit [Finite I] [LinearOrder I] in
lemma unary (i : I) : (x.fore A i).axes ⊆ {i} := by simp [fore]

/-- Conditions on slots for applying jet transport. Fee at first endpoint. -/
structure Wind (i j : I) (P : Pole) (ps : List (Cut (STw p I))) : Prop where
  ne : i ≠ j
  pays : Pays A E true P
  first : S.Killed ps (legCut i x.cut)
  second : S.Killed ps (legCut j y.cut)
  edge : S.Killed ps (edgeCut i j E)

variable {i j : I} {P : Pole} {ps : List (Cut (STw p I))}

abbrev op (i j : I) (P : Pole) (bg : Option (Wrd I)) :=
  (WAtom.tran A i j x.c y.c E true P).op.onRight bg

variable {A x y E S}

namespace Wind

variable (w : Wind A x y E S i j P ps)
variable (bg : Option (Wrd I)) (u v : A.obj.ι → Brume p)

include w in
lemma nonneg : 0 ≤ STw.ofTT p (op A x y E i j P bg).cost := by
  rw [WOp.cost_onRight]
  apply map_nonneg
  simp
  exact map_nonneg _ w.pays.nonneg

/-- Column equation after multiplying by p^k. -/
def ColEq (k : ℕ) : Prop :=
  (p ^ k : ℕ) • ((op A x y E i j P bg).eval S ps).prepend
      (S.puff _ bg (y.unary A j) w.second.moored_leg v) =
  (p ^ k : ℕ) • (Sat.ofNat (S.puff _ bg (x.unary A i) w.first.moored_leg u)).relax (w.nonneg bg)

/-- Row equation after multiplying by p^k. -/
def RowEq (k : ℕ) : Prop :=
  (p ^ k : ℕ) • ((op A x y E i j P bg).eval S ps).append
      (S.waft _ bg (x.unary A i) w.first.moored_leg u) =
  (p ^ k : ℕ) • (Sat.ofNat (S.waft _ bg (y.unary A j) w.second.moored_leg v)).relax (w.nonneg bg)

end Wind

variable (A x y E)

/-- Row transport formula uniformly in all sensors and representatives. -/
def WindRows (l : Dual ℚ_[p] (A.dR p)) (k : ℕ) : Prop :=
  ∀ ⦃R : Realization⦄ [R.World] ⦃I : Type⦄ [Finite I] [LinearOrder I]
    ⦃S : Sense R p I⦄ ⦃i j P ps⦄ (w : Wind A x y E S i j P ps)
    ⦃u v⦄, x.Row A l u → y.Row A l v → ∀ bg, w.RowEq bg u v k

def WindCols (u v : A.obj.ι → Brume p) (k : ℕ) : Prop :=
  ∀ ⦃R : Realization⦄ [R.World] ⦃I : Type⦄ [Finite I] [LinearOrder I]
    ⦃S : Sense R p I⦄ ⦃i j P ps⦄ (w : Wind A x y E S i j P ps)
    (bg : Option (Wrd I)), w.ColEq bg u v k

end Gale
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
