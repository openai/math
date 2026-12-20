module

public import OAI.NumberTheory.BSD.C02.Mosaic.Credit
import OAI.NumberTheory.BSD.C02.Launch.Polar
import OAI.NumberTheory.HeckeWeil.G.Fee

/-!
# Product laws for height and credit

We use array formulas from Launch (the polarization step) and then
assemble over pairs of row indices. The box of two charts need not
be maximal; our refinement compatibility, in the form of pack lemmas
for arbitrary covers, handles the computations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G
open HeckeWeil.AR Shape

namespace Kit
variable {V : Type} {ν : V → ℝ} (K : Kit ν)
  {x y : Shape K.F} {a b : Atom K.F} {I J : Slots}
  {ι : Type} [Fintype ι] {r : ι → Shape K.F} {d : ∀ i, Inc (r i) x}

/-- Panel in product array. -/
def panel : Obj (K.S.X (reg I a ▣ reg J b)) ≃o K.G.Pt ((array I a).box (array J b)) :=
  Indicators.panel _

def left (p : K.G.Pt x) (y : Shape K.F) : K.G.Pt (x.box y) := K.G.box p ⊤
def right (x : Shape K.F) (q : K.G.Pt y) : K.G.Pt (x.box y) := K.G.box ⊤ q
def plus (p : K.G.Pt x) (q : K.G.Pt y) : K.G.Pt (x.box y) := K.left p y ⊔ K.right x q

section Panel
variable (v : V) (p : K.Icon I a) (q : K.Icon J b)
    (u : (K.L v).Pt (array I a)) (w : (K.L v).Pt (array J b))

theorem box_plate :
    K.G.box (K.plate p) (K.plate q) = K.panel (cutBox p q) := Indicators.box_plate ..

theorem left_plate : K.left (K.plate p) (array J b) = K.panel (cylR p (reg J b)) :=
  Indicators.cylR_plate ..

theorem right_plate : K.right (array I a) (K.plate q) = K.panel (cylL (reg I a) q) :=
  Indicators.cylL_plate ..

theorem plus_plate : K.plus (K.plate p) (K.plate q) = K.panel (cutCross p q) := by
  rw [plus,left_plate,right_plate,cutCross,map_sup]

theorem h_panel (z : Obj (K.S.X (reg I a ▣ reg J b))) :
    K.h (K.panel z) = ↑(K.unit ((array I a).box (array J b))) * K.S.h (ind z) := by
  refine (K.h_plate (a:=a.mul b) (I:=I.prod J) (objAct (Wire.zip ..) z)).trans ?_
  rw [ind_objAct,K.S.isHeight.h_act]

theorem read_box :
    K.read v (a:=a.mul b) (I:=I.prod J) ((K.L v).box u w) =
      Wire.zip I J a.reg b.reg ▷ᵍ (K.read v u ⊗ᵍ K.read v w) := by
  obtain ⟨r,rfl⟩ := K.single_surj v u
  obtain ⟨s,rfl⟩ := K.single_surj v w
  rw [Tiles.box_single,K.read_single,K.read_single,K.read_single]; rfl

theorem credit_panel (z : Obj (K.S.X (reg I a ▣ reg J b))) :
    K.credit v (K.panel z) ((K.L v).box u w) = K.unit ((array I a).box (array J b)) *
      charge (K.S.R v) (ind z) (K.read v u ⊗ᵍ K.read v w) := by
  refine (K.credit_plate v (a:=a.mul b) (I:=I.prod J)
    (objAct (Wire.zip ..) z) ((K.L v).box u w)).trans ?_
  rw [read_box,ind_objAct,K.S.charge_act]

end Panel

/-- Rectangle identities at a pair of finite-height points. -/
structure Product (p : K.G.Pt x) (q : K.G.Pt y) : Prop where
  hBox : K.h (K.G.box p q) = ↑(len q) * K.h p + ↑(len p) * K.h q
  hPlus : K.h (K.plus p q) + K.h (K.G.box p q) = K.h (K.left p y) + K.h (K.right x q)
  cBox (v : V) (u : (K.L v).Pt x) (w : (K.L v).Pt y) :
    K.credit v (K.G.box p q) ((K.L v).box u w) =
      len q * K.credit v p u + len p * K.credit v q w
  cPlus (v : V) (u : (K.L v).Pt x) (w : (K.L v).Pt y) :
    K.credit v (K.plus p q) ((K.L v).box u w) + K.credit v (K.G.box p q) ((K.L v).box u w) =
      K.credit v (K.left p y) ((K.L v).box u w) + K.credit v (K.right x q) ((K.L v).box u w)

theorem prod_plate (p : K.Icon I a) (q : K.Icon J b)
    (hp : K.S.h (ind p) ≠ ⊤) (hq : K.S.h (ind q) ≠ ⊤) :
    K.Product (K.plate p) (K.plate q) := by
  constructor
  · rw [box_plate,h_panel,K.S.h_cutBox K.rob hp hq,WT.mul_add,len_plate,len_plate,h_plate,h_plate]
    simp only [unit,mass_box,← mul_assoc,← WithTop.coe_mul]
    apply congrArg₂ (· + ·) <;>
      apply congrArg₂ (· * ·) _ rfl <;>
      apply congrArg <;> ring
  · rw [add_comm,box_plate,plus_plate,left_plate,right_plate,
      h_panel,h_panel,h_panel,h_panel, ← WT.mul_add, ← WT.mul_add,
      K.S.h_cutBox_add_cutCross,ind_cylR,ind_cylL,K.S.h_ten,K.S.h_ten,
      Web.o,Web.o,K.S.h_zero,K.S.h_zero,zero_add,add_zero]
  · intro v u w
    rw [box_plate,credit_panel,K.S.charge_cutBox v hp hq,len_plate,len_plate,
      credit_plate,credit_plate,unit,unit,unit,mass_box]
    ring
  · intro v u w
    rw [box_plate,plus_plate,left_plate,right_plate,
      credit_panel,credit_panel,credit_panel,credit_panel, ← mul_add, ← mul_add,
      K.S.charge_cutBox v hp hq,K.S.charge_cutCross v hp hq,
      ind_cylR,ind_cylL,K.S.charge_ten,K.S.charge_ten,len_ind,len_ind,
      Web.o,Web.o,(K.S.solar v).charge_zero_left,(K.S.solar v).charge_zero_left,len_zero,len_zero]
    congr 1
    ring

section Sums
variable {κ : Type} [Fintype κ]

theorem sum_core (a p : ι → ℝ) (b q : κ → ℝ) :
    ∑ i : ι × κ, (b i.2 * p i.1 + a i.1 * q i.2) =
      (∑ j, b j) * (∑ i, p i) + (∑ i, a i) * ∑ j, q j := by
  simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

theorem sum_height (a : ι → ℝ) (p : ι → WithTop ℝ) (b : κ → ℝ) (q : κ → WithTop ℝ)
    (hp : ∀ i, p i ≠ ⊤) (hq : ∀ j, q j ≠ ⊤) :
    ∑ i : ι × κ, (↑(b i.2) * p i.1 + ↑(a i.1) * q i.2) =
      ↑(∑ j, b j) * (∑ i, p i) + ↑(∑ i, a i) * ∑ j, q j := by
  choose p' hp' using fun i => WithTop.ne_top_iff_exists.mp (hp i)
  choose q' hq' using fun j => WithTop.ne_top_iff_exists.mp (hq j)
  simp only [← hp',← hq', ← WithTop.coe_mul, ← WithTop.coe_add, ← WithTop.coe_sum,sum_core]

end Sums

section Pack
variable (C : Chart x) (D : Chart y)
    (p : ∀ i, K.G.Pt (C.row i)) (q : ∀ j, K.G.Pt (D.row j))

theorem left_pack : K.left (K.G.pack C.cover p) y =
    K.G.pack (C.cover.box D.cover) (fun i => K.left (p i.1) (D.row i.2)) := by
  rw [left, ← K.G.pack_top D.cover,Tiles.box_pack]; rfl

theorem right_pack : K.right x (K.G.pack D.cover q) =
    K.G.pack (C.cover.box D.cover) (fun i => K.right (C.row i.1) (q i.2)) := by
  rw [right, ← K.G.pack_top C.cover,Tiles.box_pack]; rfl

theorem plus_pack : K.plus (K.G.pack C.cover p) (K.G.pack D.cover q) =
    K.G.pack (C.cover.box D.cover) (fun i => K.plus (p i.1) (q i.2)) := by
  rw [plus,K.left_pack C D,K.right_pack C D, ← Tiles.pack_sup]; rfl

theorem prod_pack (hc : C.Maximal) (hd : D.Maximal)
    (hp : ∀ i, K.h (p i) ≠ ⊤) (hq : ∀ j, K.h (q j) ≠ ⊤)
    (h : ∀ i j, K.Product (p i) (q j)) :
    K.Product (K.G.pack C.cover p) (K.G.pack D.cover q) := by
  constructor
  · rw [Tiles.box_pack,h_pack,h_pack,h_pack,Tiles.len_pack,Tiles.len_pack,
      ← sum_height (fun i => len (p i)) _ _ _ hp hq]
    exact Finset.sum_congr rfl (fun i _ => (h i.1 i.2).hBox)
  · rw [Tiles.box_pack,plus_pack,K.left_pack C D,K.right_pack C D,
      h_pack,h_pack,h_pack,h_pack, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i.1 i.2).hPlus)
  · intro v u w
    obtain ⟨u,rfl⟩ := (K.L v).pack_surjective hc u
    obtain ⟨w,rfl⟩ := (K.L v).pack_surjective hd w
    rw [Tiles.box_pack,Tiles.box_pack,credit_pack,credit_pack,credit_pack,Tiles.len_pack,
      Tiles.len_pack, ← sum_core (fun i => len (p i))]
    exact Finset.sum_congr rfl (fun i _ => (h i.1 i.2).cBox ..)
  · intro v u w
    obtain ⟨u,rfl⟩ := (K.L v).pack_surjective hc u
    obtain ⟨w,rfl⟩ := (K.L v).pack_surjective hd w
    rw [Tiles.box_pack,Tiles.box_pack,plus_pack,K.left_pack C D,K.right_pack C D,
      credit_pack,credit_pack,credit_pack,credit_pack,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i.1 i.2).cPlus ..)

end Pack

theorem prod_array {p : K.G.Pt (array I a)} {q : K.G.Pt (array J b)}
    (hp : K.h p ≠ ⊤) (hq : K.h q ≠ ⊤) : K.Product p q := by
  obtain ⟨p,rfl⟩ := K.plate.surjective p
  obtain ⟨q,rfl⟩ := K.plate.surjective q
  exact K.prod_plate p q ((K.finite_plate _).mp hp) ((K.finite_plate _).mp hq)

theorem product {p : K.G.Pt x} {q : K.G.Pt y}
    (hp : K.h p ≠ ⊤) (hq : K.h q ≠ ⊤) : K.Product p q := by
  obtain ⟨p,rfl⟩ := K.G.pack_surjective (Chart.base_maximal x) p
  obtain ⟨q,rfl⟩ := K.G.pack_surjective (Chart.base_maximal y) q
  rw [finite_pack] at hp hq
  exact K.prod_pack _ _ p q (Chart.base_maximal _) (Chart.base_maximal _) hp hq
    (fun i j => K.prod_array (hp i) (hq j))

end Kit
end OAI.NumberTheory.BSD.C02.Mosaic
