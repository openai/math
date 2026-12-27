module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Drape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Forest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.IArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Offers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BumpLight


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 Log SharedCat BSD.Bound Short
open scoped NNReal

variable {α : Type}

structure Job (R : Realization) [R.World] (M : ModelPlan) (n : ℕ∞) (b : Budget α) (I : Type)
    (S : Drapery R) where
  light : S.strict → b.Light
  B : α → AxBlock ℝ I
  A : α → AxBlock ℝ I
  Y : α → AxBlock ℝ Unit
  Z : α → AxBlock ℝ Unit
  trio (i : α) : M.Trio (B i) (A i) (Y i) (Z i)
  x : I
  O : α → Wrd I
  ok : M.OK n b B O
  c : α → ℝ
  hc : Lin b.u c
  a : Letter
  ha : a ∈ M.alphabet
  g : ℝ
  hg : a.poleHeight ≤ g
  price : ℝ
  cost : g < price
  paidUp : M.cost a ≤ price
  priced : S.strict → M.cost a = price
  δ : Matrix a.ι a.ι ℤ
  sq : δ * δ = 0
  commute : ∀ p σ, Commute (a.coeff.act p σ) (δ.castInt _)
  avail : ∀ {J : Type} (y : J) (d : ℝ),
    (WAtom.coeff (.ins a y d) (.ins a y d) δ).op.Avail
  offers : S.strict → ∃ U : AxBlock ℝ Unit → Prop, (∀ i, U (Y i) ∧ U (Z i)) ∧ Germ.Offers R U a δ g

namespace Job

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} {I β : Type}
    {b : Budget α} {b' : Budget β}
    {S : Drapery R} (j : Job R M n b I S)

/-- Insertion family. -/
@[instance_reducible]
def P (i : α) : Wrd I := Wrd.ins j.a j.x (j.c i) * j.O i

/-- Washed version. -/
@[instance_reducible]
def P₀ (i : α) : Wrd I := WW.base j.a.ι * j.O i

lemma validP (j : Job R M n b I (.ordinary R)) : M.Valid b j.B j.P :=
  (ModelPlan.Valid.ins (j.light rfl) j.ok.allows j.ha _ j.hc).mul j.ok.valid

lemma ok₀ : M.OK n b j.B j.P₀ :=
  j.ok.base_mul _

lemma okA : M.OK n b j.A j.O :=
  j.ok.replace_block fun i => (j.trio i).allowsA

def pop (i) : Wash {j.x} (j.P i) (j.P₀ i) :=
  .pop ..

def brush {J : Type} (y : J) (d : ℝ) : Brush ∅ (Wrd.ins j.a y d) (Wrd.ins j.a y d) :=
  .coeff _ _ _ _ (j.avail _ _)

def dP (i) : Brush ∅ (j.P i) (j.P i) := (j.brush _ _).right _

def bgP (f : ∀ i, Brush ∅ (j.O i) (j.O i)) (i) : Brush ∅ (j.P i) (j.P i) :=
  (f i).left _

@[instance_reducible]
def reindex (r : β → α) (le : (b.comp r).LinLe b') : Job R M n b' I S :=
  { j with
    light h := (j.light h).reindex le.le
    offers h := let ⟨_,k,l⟩ := j.offers h; ⟨_, fun i => k (r i), l⟩
    B := fun i => j.B (r i)
    A := fun i => j.A (r i)
    Y := fun i => j.Y (r i)
    Z := fun i => j.Z (r i)
    trio i := j.trio (r i)
    O := fun i => j.O (r i)
    ok := j.ok.reindex r le
    c := fun i => j.c (r i)
    hc := (j.hc.comp r).mono le.lin }

@[instance_reducible]
def pull (r : β → α) : Job R M n (b.comp r) I S :=
  j.reindex r .rfl

@[instance_reducible]
def bump : Job R M n b.bump I S :=
  j.reindex Prod.fst b.linLe_bump

def dur (L : ℝ≥0) : Cut (Ctrl b.u ℝ) :=
  ⟨j.hc.mult L, map_nonneg _ L.2⟩

/-- Use the catalogue price definitionally in ordinary jobs, but allow a
higher price in non-strict jobs (as in P5). -/
@[instance_reducible]
def tag : Letter → ℝ :=
  if S.strict then M.cost else fun _ => j.price

lemma tag_eq : j.tag j.a = j.price := by
  unfold tag
  split
  · exact j.priced ‹_›
  · rfl

lemma tag_nonneg : 0 ≤ j.tag j.a := by
  rw [tag_eq]
  exact (M.cost_nonneg _).trans j.paidUp

def delta : Cut (Ctrl b.u ℝ) :=
  j.dur ⟨j.tag j.a,j.tag_nonneg⟩

def H : Cut (Ctrl b.u ℝ) :=
  j.dur ⟨j.tag j.a + j.tag j.a, add_nonneg j.tag_nonneg j.tag_nonneg⟩

def X (L : ℝ≥0) : Cut (OTb b I) := iarch j.x (j.dur L)

def Δ : Cut (OTb b I) := iarch j.x j.delta

def π : Cut (OTb b I) := iarch j.x j.H

lemma H_eq : j.H = j.delta + j.delta := by
  apply Subtype.ext
  exact map_add j.hc.mult _ _

lemma π_eq : j.π = j.Δ + j.Δ := by
  rw [π, H_eq, iarch_add]
  rfl

lemma ctrl : WrdCtrl b.u j.P :=
  (WrdCtrl.ins j.a (fun _ => j.x) j.hc).mul j.ok.valid.ctrl

abbrev margin : I → Ctrl b.u ℝ :=
  (WrdCtrl.ins j.a (fun _ => j.x) j.hc).tab j.tag + j.ok.margin

lemma margin_apply [DecidableEq I] (y : I) :
    j.margin y = (if j.x = y then j.delta.val else 0) + j.ok.margin y :=
  congrArg (· + j.ok.margin y) (WrdCtrl.tab_ins _ j.hc j.a j.x y)

lemma tab_le : j.ctrl.tab M.cost ≤ j.margin := by
  classical
  intro y
  suffices (WrdCtrl.ins j.a (fun _ => j.x) j.hc).tab M.cost y ≤
      (WrdCtrl.ins j.a (fun _ => j.x) j.hc).tab j.tag y from
    add_le_add_left this (j.ok.margin y)
  rw [WrdCtrl.tab_ins _ j.hc, WrdCtrl.tab_ins _ j.hc, j.tag_eq]
  split
  · exact j.hc.mult.monotone' j.paidUp
  · exact le_rfl

lemma margin_nonneg : 0 ≤ j.margin :=
  (j.ctrl.tab_nonneg M.cost M.cost_nonneg).trans j.tab_le

lemma le_margin : j.ok.margin ≤ j.margin := by
  classical
  intro y
  rw [margin_apply]
  apply le_add_of_nonneg_left
  split
  · exact j.delta.2
  · exact le_rfl

lemma margin₀ : j.ok₀.margin = j.ok.margin := by
  funext y
  apply Ctrl.ext
  funext i
  exact zero_add _

def Wide (D : OTb b I) : Prop := D.WideWith j.margin

namespace Wide

variable {j} {D : OTb b I}

lemma wideWith (h : j.Wide D) : D.WideWith j.margin := h

lemma background (h : j.Wide D) : D.WideWith j.ok.margin :=
  h.wideWith.mono j.le_margin

lemma arch (h : j.Wide D) (s : Cut (Ctrl b.u ℝ)) : j.Wide (D + (iarch j.x s).val) := by
  rw [iarch_eq, val_archMark, heft_eq]
  exact h.wideWith.add_unary _ (map_nonneg _ s.2)

lemma half (h : j.Wide D) : j.Wide (D + j.Δ.val) := h.arch _

lemma shift (h : j.Wide D) : j.Wide (D + j.π.val) := h.arch _

variable [Finite I]

lemma reindex (h : j.Wide D) (r : β → α) (le : (b.comp r).LinLe b') :
    (j.reindex r le).Wide (D.reindex r le.lin) :=
  h.wideWith.reindex r le.lin

lemma pull (h : j.Wide D) (r : β → α) : (j.pull r).Wide (D.reindex r (.refl _)) :=
  h.reindex r .rfl

lemma bump (h : j.Wide D) : j.bump.Wide (D.reindex Prod.fst b.linLe_bump.lin) :=
  h.reindex _ _

end Wide
end Job
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
