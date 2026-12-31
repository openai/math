module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Action of cost-zero operators

Shorthands for the two composition actions (without tuples of `.pay`s).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric.Op

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H I : Fabric R D} {K L : Set D} {r s d e : D}

def putL (g : G.Op H K 0) (f : F.Op G K r) : F.Op H K r :=
  (g.comp f).pay (add_zero _).le

def putR (g : G.Op H K r) (f : F.Op G K 0) : F.Op H K r :=
  (g.comp f).pay (zero_add _).le

theorem putL_map (g : G.Op H K 0) (f : F.Op G K r) (k : d+r ≤ e) :
    (g.putL f).map k = (g.diag e).comp (f.map k) :=
  g.comp_map f k (add_zero _).le

theorem putR_map (g : G.Op H K r) (f : F.Op G K 0) (k : d+r ≤ e) :
    (g.putR f).map k = (g.map k).comp (f.diag d) :=
  g.comp_map f (add_zero _).le k

theorem putR_zeroFee (g : G.Op H K 0) (f : F.Op G K 0) :
    g.putR f = g.putL f := rfl

theorem putL_diag (g : G.Op H K 0) (f : F.Op G K 0) (d) :
    (g.putL f).diag d = (g.diag d).comp (f.diag d) :=
  g.putL_map f (add_zero d).le

@[simp] theorem id_putL (f : F.Op G K r) : (id G K).putL f = f := by simp [putL,id_comp]

@[simp] theorem putR_id (f : F.Op G K r) : f.putR (id F K) = f := by simp [putR,comp_id]

theorem putL_assoc (h : H.Op I K 0) (g : G.Op H K 0) (f : F.Op G K r) :
    (h.putL g).putL f = h.putL (g.putL f) := by
  rw [putL, putL, pay_comp, comp_assoc, putL, putL, comp_pay]; rfl

theorem putR_assoc (h : H.Op I K r) (g : G.Op H K 0) (f : F.Op G K 0) :
    (h.putR g).putR f = h.putR (g.putR f) := by
  rw [putR, putR, pay_comp, comp_assoc, putR, putR, comp_pay]; rfl

theorem put_assoc (h : H.Op I K 0) (g : G.Op H K r) (f : F.Op G K 0) :
    (h.putL g).putR f = h.putL (g.putR f) := by
  rw [putR, putL, pay_comp, comp_assoc, putL, putR, comp_pay]; rfl

theorem putL_comp (h : H.Op I K 0) (g : G.Op H K s) (f : F.Op G K r) :
    h.putL (g.comp f) = (h.putL g).comp f := by
  rw [putL, putL, pay_comp, comp_assoc]; rfl

theorem comp_putR (h : H.Op I K s) (g : G.Op H K r) (f : F.Op G K 0) :
    (h.comp g).putR f = h.comp (g.putR f) := by
  rw [putR, comp_assoc, putR, comp_pay]; rfl

theorem putR_comp (h : H.Op I K s) (g : G.Op H K 0) (f : F.Op G K r) :
    (h.putR g).comp f = h.comp (g.putL f) := by
  rw [putR, putL, pay_comp, comp_assoc, comp_pay]; rfl

theorem putL_pay (g : G.Op H K 0) (f : F.Op G K r) (h : r ≤ s) :
    g.putL (f.pay h) = (g.putL f).pay h := by rw [putL, comp_pay]; rfl

theorem pay_putR (g : G.Op H K r) (f : F.Op G K 0) (h : r ≤ s) :
    (g.pay h).putR f = (g.putR f).pay h := rfl

@[simp] theorem zero_putL (f : F.Op G K r) : (0 : G.Op H K 0).putL f = 0 := by simp [putL]

@[simp] theorem putL_zero (g : G.Op H K 0) : g.putL (0 : F.Op G K r) = 0 := by simp [putL]

theorem add_putL (g g' : G.Op H K 0) (f : F.Op G K r) :
    (g+g').putL f = g.putL f + g'.putL f := rfl

theorem putL_add (g : G.Op H K 0) (f f' : F.Op G K r) :
    g.putL (f+f') = g.putL f + g.putL f' := by rw [putL, comp_add]; rfl

theorem sum_putL {α : Type*} (u : Finset α) (g : α → G.Op H K 0) (f : F.Op G K r) :
    (∑ i ∈ u, g i).putL f = ∑ i ∈ u, (g i).putL f := by
  simp only [putL, sum_comp, pay_sum]

theorem putL_sum {α : Type*} (g : G.Op H K 0) (u : Finset α) (f : α → F.Op G K r) :
    g.putL (∑ i ∈ u, f i) = ∑ i ∈ u, g.putL (f i) := by
  simp only [putL, comp_sum, pay_sum]

theorem restrict_putL (g : G.Op H K 0) (f : F.Op G K r)
    (h : H.Covers K L) (i : G.Covers K L) :
    (g.putL f).restrict h = (g.restrict h).putL (f.restrict i) := by
  rw [putL, restrict_pay, restrict_comp _ _ h i]
  rfl

theorem cut_putL (g : G.Op H K 0) (f : F.Op G K r) (h : K ⊆ L) :
    (g.putL f).cut h = (g.cut h).putL (f.cut h) :=
  restrict_putL _ _ _ _

@[simp] theorem zero_putR (f : F.Op G K 0) : (0 : G.Op H K r).putR f = 0 := by simp [putR]

@[simp] theorem putR_zero (g : G.Op H K r) : g.putR (0 : F.Op G K 0) = 0 := by simp [putR]

theorem add_putR (g g' : G.Op H K r) (f : F.Op G K 0) :
    (g+g').putR f = g.putR f + g'.putR f := rfl

theorem putR_add (g : G.Op H K r) (f f' : F.Op G K 0) :
    g.putR (f+f') = g.putR f + g.putR f' := by rw [putR, comp_add]; rfl

theorem sum_putR {α : Type*} (u : Finset α) (g : α → G.Op H K r) (f : F.Op G K 0) :
    (∑ i ∈ u, g i).putR f = ∑ i ∈ u, (g i).putR f := by
  simp only [putR, sum_comp, pay_sum]

theorem putR_sum {α : Type*} (g : G.Op H K r) (u : Finset α) (f : α → F.Op G K 0) :
    g.putR (∑ i ∈ u, f i) = ∑ i ∈ u, g.putR (f i) := by
  simp only [putR, comp_sum, pay_sum]

theorem restrict_putR (g : G.Op H K r) (f : F.Op G K 0)
    (h : H.Covers K L) (i : G.Covers K L) :
    (g.putR f).restrict h = (g.restrict h).putR (f.restrict i) := by
  rw [putR, restrict_pay, restrict_comp _ _ h i]
  rfl

theorem cut_putR (g : G.Op H K r) (f : F.Op G K 0) (h : K ⊆ L) :
    (g.putR f).cut h = (g.cut h).putR (f.cut h) :=
  restrict_putR _ _ _ _

theorem sum_diag {α : Type*} (u : Finset α) (f : α → F.Op G K 0) (d) :
    (∑ i ∈ u, f i).diag d = ∑ i ∈ u, (f i).diag d :=
  sum_map u f (add_zero d).le

end Studio.Fabric.Op
end OAI.NumberTheory.Langlands.BlochKato.TP
