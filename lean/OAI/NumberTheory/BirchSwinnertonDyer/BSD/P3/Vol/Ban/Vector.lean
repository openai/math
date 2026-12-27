module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element

/-!
# Elements for Banach objects

Optional API over `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element` (generalized elements `Elt` for pointwise
reasoning about Parts). When working with `X : Ban 𝕜 P`, this wrapper is
useful: `X.E` is defined as `Elt X.obj`, so one can go back and forth easily if
needed, and has scalar actions of 𝕜, ℝ and `P.Operator`.

* Open `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban`. Use `f.act` (linear map).
* Membership `x ∈ₑ S` (as `x : X.E`, `S : X.obj.Part`).
* `x.Bd r` means bound by `r` (nonnegative radius and ball membership).

As for `Elt`, membership behaves intuitively for finite regular logic
(sums, images, intersections; **not unions**).
-/

@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P3.Vol.Ban
open Probe Probe.Element
variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] {X Y Z : Ban 𝕜 P}

/-- Generalized elements. -/
def E (X : Ban 𝕜 P) : Type (u+1) := Elt X.obj

instance : AddCommGroup X.E := inferInstanceAs (AddCommGroup (Elt X.obj))
instance : DistribMulAction P.Operator X.E :=
  inferInstanceAs (DistribMulAction P.Operator (Elt X.obj))

instance : Module 𝕜 X.E where
  smul a x := Element.act (X.scalar a) x
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  one_smul x := by change Element.act (X.scalar 1) x = x; simp
  mul_smul a b x := by
    change Element.act (X.scalar (a*b)) x = _
    rw [X.scalar.mul, Element.act_comp]; rfl
  add_smul a b x := by
    change Element.act (X.scalar (a+b)) x = _
    rw [X.scalar.add, Element.act_add]; rfl
  zero_smul x := by change Element.act (X.scalar 0) x = _; rw [X.scalar.zero, Element.act_zero]

instance : Module ℝ X.E := Module.compHom X.E (algebraMap ℝ 𝕜)

instance : IsScalarTower ℝ 𝕜 X.E where
  smul_assoc a b x := by rw [Algebra.smul_def]; exact mul_smul _ b x

instance : SMulCommClass 𝕜 P.Operator X.E where
  smul_comm a p x := Element.act_smul (X.scalar a) p x
instance : SMulCommClass ℝ P.Operator X.E where
  smul_comm a := smul_comm (a : 𝕜)
instance : SMulCommClass P.Operator 𝕜 X.E := SMulCommClass.symm ..
instance : SMulCommClass P.Operator ℝ X.E := SMulCommClass.symm ..

@[simp] lemma op_smul (p : P.Operator) (a : 𝕜) (x : X.E) :
    p • a • x = a • p • x := smul_comm ..
@[simp] lemma op_smul_real (p : P.Operator) (a : ℝ) (x : X.E) :
    p • a • x = a • p • x := smul_comm ..

/-- The linear map on elements underlying a Banach morphism. -/
def Hom.act (f : X ⟶ Y) : X.E →ₗ[𝕜] Y.E where
  toFun x := Element.act f.hom x
  map_add' _ _ := map_add (Element.act f.hom) _ _
  map_smul' a x := by
    simpa using! act_congr (f.comm a) x

@[simp] lemma op_act (f : X ⟶ Y) (p : P.Operator) (x : X.E) :
    p • f.act x = f.act (p • x) := (Element.act_smul f.hom p x).symm

@[simp] lemma act_smul_real (f : X ⟶ Y) (a : ℝ) (x : X.E) :
    f.act (a • x) = a • f.act x := map_smul _ (a : 𝕜) x

lemma act_ext {f g : X ⟶ Y} (h : ∀ x, f.act x = g.act x) : f = g :=
  hom_ext (Element.act_ext h)

lemma act_congr {f g : X ⟶ Y} (h : f = g) (x : X.E) : f.act x = g.act x := h ▸ rfl

@[simp] lemma id_act (x : X.E) : Hom.act (𝟙 X) x = x := Element.act_id x
@[simp] lemma comp_act (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.E) :
    (f ≫ g).act x = g.act (f.act x) := Element.act_comp f.hom g.hom x

@[simp] lemma zero_act (x : X.E) : (0 : X ⟶ Y).act x = 0 := Element.act_zero x
@[simp] lemma add_act (f g : X ⟶ Y) (x : X.E) :
    (f+g).act x = f.act x + g.act x := Element.act_add ..

@[simp] lemma smul_act (a : 𝕜) (f : X ⟶ Y) (x : X.E) :
    (a • f).act x = a • f.act x := Element.act_comp f.hom _ x
@[simp] lemma smul_real_act (a : ℝ) (f : X ⟶ Y) (x : X.E) :
    (a • f).act x = a • f.act x := smul_act (a : 𝕜) f x

def actionAt (Y : Ban 𝕜 P) (x : X.E) : (X ⟶ Y) →ₗ[𝕜] Y.E where
  toFun f := f.act x
  map_add' f g := add_act f g x
  map_smul' a f := smul_act a f x

@[simp] lemma action_act (a : 𝕜) (x : X.E) : (X.action a).act x = a • x := rfl
@[simp] lemma neg_act (f : X ⟶ Y) (x : X.E) :
    (-f).act x = -f.act x := map_neg (actionAt Y x) f
@[simp] lemma sub_act (f g : X ⟶ Y) (x : X.E) :
    (f-g).act x = f.act x - g.act x := map_sub (actionAt Y x) f g
@[simp] lemma nsmul_act (n : ℕ) (f : X ⟶ Y) (x : X.E) :
    (n • f).act x = n • f.act x := map_nsmul (actionAt Y x) n f
@[simp] lemma zsmul_act (n : ℤ) (f : X ⟶ Y) (x : X.E) :
    (n • f).act x = n • f.act x := map_zsmul (actionAt Y x) n f

@[simp] lemma sum_act {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (x : X.E) :
    (∑ i ∈ s, f i).act x = ∑ i ∈ s, (f i).act x := map_sum (actionAt Y x) f s

@[simp] lemma hom_inv_act (e : X ≅ Y) (x : X.E) : e.inv.act (e.hom.act x) = x := by
  rw [← comp_act, e.hom_inv_id, id_act]
@[simp] lemma inv_hom_act (e : X ≅ Y) (y : Y.E) : e.hom.act (e.inv.act y) = y := hom_inv_act e.symm y

@[simp] lemma self_inv_act (f : X ⟶ Y) [IsIso f] (x : X.E) : (inv f).act (f.act x) = x :=
  hom_inv_act (asIso f) x
@[simp] lemma inv_self_act (f : X ⟶ Y) [IsIso f] (y : Y.E) : f.act ((inv f).act y) = y :=
  inv_hom_act (asIso f) y

/-- Membership in a Part. -/
def E.Mem (x : X.E) (S : X.obj.Part) : Prop := (show Elt X.obj from x) ∈ S

scoped infix:50 " ∈ₑ " => E.Mem

section Mem
variable {S T : X.obj.Part} {x y : X.E}

lemma le_iff_emem : S ≤ T ↔ ∀ ⦃x : X.E⦄, x ∈ₑ S → x ∈ₑ T := ele

lemma ext_emem (h : ∀ x : X.E, x ∈ₑ S ↔ x ∈ₑ T) : S = T := eext h

namespace E

lemma Mem.mono (hx : x ∈ₑ S) (h : S ≤ T) : x ∈ₑ T := emem_mono h hx
lemma Mem.op (hx : x ∈ₑ S) (p : P.Operator) : p • x ∈ₑ S := op_emem p hx
lemma Mem.image (hx : x ∈ₑ S) (f : X ⟶ Y) : f.act x ∈ₑ S.image f.hom :=
  act_mem_image f.hom hx

@[simp] lemma zero_mem (S : X.obj.Part) : (0 : X.E) ∈ₑ S := zero_emem S
@[simp] lemma mem_top (x : X.E) : x ∈ₑ ⊤ := emem_top _
@[simp] lemma mem_bot : x ∈ₑ ⊥ ↔ x = 0 := emem_bot
@[simp] lemma mem_zero : x ∈ₑ 0 ↔ x = 0 := mem_bot

@[simp] lemma mem_inf : x ∈ₑ S ⊓ T ↔ x ∈ₑ S ∧ x ∈ₑ T := emem_inf
@[simp] lemma mem_iInf {ι : Sort*} (s : ι → X.obj.Part) :
    x ∈ₑ ⨅ i, s i ↔ ∀ i, x ∈ₑ s i := emem_iInf
@[simp] lemma mem_sInf (s : Set X.obj.Part) : x ∈ₑ sInf s ↔ ∀ S ∈ s, x ∈ₑ S := emem_sInf

@[simp] lemma mem_preimage {f : X ⟶ Y} {U : Y.obj.Part} :
    x ∈ₑ U.preimage f.hom ↔ f.act x ∈ₑ U := emem_preimage

@[simp] lemma mem_image {f : X ⟶ Y} {z : Y.E} :
    z ∈ₑ S.image f.hom ↔ ∃ x : X.E, x ∈ₑ S ∧ f.act x = z := emem_image

@[simp] lemma mem_neg : x ∈ₑ -S ↔ -x ∈ₑ S := emem_neg
@[simp] lemma mem_add :
    x ∈ₑ S + T ↔ ∃ y : X.E, y ∈ₑ S ∧ ∃ z : X.E, z ∈ₑ T ∧ y + z = x := emem_add
@[simp] lemma mem_sub :
    x ∈ₑ S - T ↔ ∃ y : X.E, y ∈ₑ S ∧ ∃ z : X.E, z ∈ₑ T ∧ y - z = x := emem_sub

lemma Mem.add (hx : x ∈ₑ S) (hy : y ∈ₑ T) : x+y ∈ₑ S+T := add_emem hx hy
lemma Mem.sub (hx : x ∈ₑ S) (hy : y ∈ₑ T) : x-y ∈ₑ S-T := sub_emem hx hy
end E
end Mem

namespace E

/-- Element bound (ball membership with nonnegative radius). -/
structure Bd (x : X.E) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  mem : x ∈ₑ X.ball r

variable {x y : X.E} {r s : ℝ}

lemma bd_iff (hr : 0 ≤ r) : x.Bd r ↔ x ∈ₑ X.ball r :=
  ⟨Bd.mem, fun h => ⟨hr,h⟩⟩
lemma Mem.bd (h : x ∈ₑ X.ball r) (hr : 0 ≤ r) : x.Bd r := ⟨hr,h⟩

namespace Bd

lemma mono (h : x.Bd r) (le : r ≤ s) : x.Bd s :=
  ⟨h.nonneg.trans le,h.mem.mono (X.gauge.ball_mono le)⟩

lemma op (h : x.Bd r) (p : P.Operator) : (p • x).Bd r := ⟨h.nonneg, h.mem.op p⟩

lemma zero (hr : 0 ≤ r) : (0 : X.E).Bd r := ⟨hr, zero_mem _⟩

lemma neg (h : x.Bd r) : (-x).Bd r := by
  refine ⟨h.nonneg, ?_⟩
  rw [← mem_neg, X.gauge.neg_ball]
  exact h.mem

lemma add (hx : x.Bd r) (hy : y.Bd s) : (x+y).Bd (r+s) :=
  ⟨add_nonneg hx.nonneg hy.nonneg, (hx.mem.add hy.mem).mono (X.gauge.add_ball hx.nonneg hy.nonneg)⟩

lemma sub (hx : x.Bd r) (hy : y.Bd s) : (x-y).Bd (r+s) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

lemma smul (h : x.Bd r) (a : 𝕜) : (a • x).Bd (‖a‖ * r) :=
  ⟨mul_nonneg (norm_nonneg a) h.nonneg, mem_preimage (f := X.action a) |>.mp <|
    h.mem.mono (X.gauge.scalar_ball a r)⟩

lemma smul_real (h : x.Bd r) (a : ℝ) : (a • x).Bd (|a| * r) := by
  simpa using! h.smul (a : 𝕜)

lemma smul_nonneg (h : x.Bd r) {a : ℝ} (ha : 0 ≤ a) : (a • x).Bd (a * r) := by
  simpa only [abs_of_nonneg ha] using h.smul_real a

lemma sum {ι : Type*} {S : Finset ι} {x : ι → X.E} {r : ι → ℝ}
    (h : ∀ i ∈ S, (x i).Bd (r i)) : (∑ i ∈ S, x i).Bd (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using zero le_rfl
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma of_lt (h : ∀ s > r, x.Bd s) : x.Bd r := by
  refine ⟨le_of_forall_gt_imp_ge_of_dense (fun s hs => (h s hs).nonneg), ?_⟩
  rw [ball, ← X.gauge.rightCont r]
  simp only [mem_iInf]
  exact fun s hs => (h s hs).mem

lemma eq_zero (h : x.Bd 0) : x = 0 := by
  simpa [ball] using h.mem

end Bd

@[simp] lemma zero_bd : (0 : X.E).Bd r ↔ 0 ≤ r := ⟨Bd.nonneg, Bd.zero⟩
@[simp] lemma neg_bd : (-x).Bd r ↔ x.Bd r :=
  ⟨fun h => by simpa using h.neg, Bd.neg⟩
@[simp] lemma bd_zero : x.Bd 0 ↔ x = 0 := ⟨Bd.eq_zero, fun h => h ▸ Bd.zero le_rfl⟩

lemma smul_bd_iff {a : ℝ} (ha : 0 < a) : (a • x).Bd (a*r) ↔ x.Bd r := by
  refine ⟨fun h => ?_, fun h => h.smul_nonneg ha.le⟩
  simpa only [inv_smul_smul₀ ha.ne', inv_mul_cancel_left₀ ha.ne'] using
    h.smul_nonneg (inv_nonneg.mpr ha.le)

end E
end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
