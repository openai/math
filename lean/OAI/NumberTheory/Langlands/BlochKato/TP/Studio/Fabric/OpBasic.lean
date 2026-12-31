module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

/-!
# Slot operators

An operator at cost `r` acts on a slot from any twist `d` to any twist ≥ `d+r`.
The laws require that increasing the target or decreasing the source not
change that action. As a result all algebraic operations work at the
expected costs, even when the cost has both positive and negative parts.

See also `Op` for automatic descent to further quotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G H I : Fabric R D} {K L M : Set D} {a b c d e r s t : D}

/-- Natural slot operator, with a fee. -/
structure Op (F G : Fabric R D) (K : Set D) (r : D) where
  map {d e : D} (h : d + r ≤ e) : F.slot K d ⟶d G.slot K e
  pre {a d e : D} (h : a ≤ d) (k : d + r ≤ e) :
    (map k).comp (F.up K h) = map ((add_le_add_left h _).trans k)
  post {d e b : D} (h : d + r ≤ e) (k : e ≤ b) :
    (G.up K k).comp (map h) = map (h.trans k)

namespace Op

@[ext (iff := false)]
theorem ext {f g : Op F G K r} (h : ∀ d e h, f.map (d := d) (e := e) h = g.map h) :
    f = g := by cases f; cases g; congr; exact funext₃ h

variable (f : Op F G K r)

theorem pre_apply (h : a ≤ d) (k : d+r ≤ e) (x : F.slot K a) :
    (f.map k).f ((F.up K h).f x) = (f.map ((add_le_add_left h _).trans k)).f x :=
  congrArg (fun u => u.f x) (f.pre h k)

theorem post_apply (h : d+r ≤ e) (k : e ≤ b) (x : F.slot K d) :
    (G.up K k).f ((f.map h).f x) = (f.map (h.trans k)).f x :=
  congrArg (fun u => u.f x) (f.post h k)

theorem ext_min {f g : Op F G K r}
    (h : ∀ d, f.map (le_refl (d+r)) = g.map le_rfl) : f = g := by
  apply ext
  intro d e k
  rw [← f.post le_rfl k, ← g.post le_rfl k, h]

instance : Zero (Op F G K r) := ⟨⟨fun _ => 0, by simp, by simp⟩⟩

instance : Add (Op F G K r) :=
  ⟨fun f g => ⟨fun h => f.map h + g.map h,
    by intros; rw [Hom.add_comp, f.pre, g.pre],
    by intros; rw [Hom.comp_add, f.post, g.post]⟩⟩

instance : Neg (Op F G K r) :=
  ⟨fun f => ⟨fun h => -(f.map h),
    by intros; ext; simp [pre_apply],
    by intros; ext; simp [post_apply]⟩⟩

@[simp] theorem zero_map (h : d+r ≤ e) : (0 : Op F G K r).map h = 0 := rfl

@[simp] theorem add_map (g : Op F G K r) (h : d+r ≤ e) :
    (f+g).map h = f.map h + g.map h := rfl

@[simp] theorem neg_map (h : d+r ≤ e) : (-f).map h = -f.map h := rfl

instance : AddCommGroup (Op F G K r) where
  add_assoc _ _ _ := ext fun _ _ _ => add_assoc ..
  zero_add _ := ext fun _ _ _ => zero_add _
  add_zero _ := ext fun _ _ _ => add_zero _
  add_comm _ _ := ext fun _ _ _ => add_comm ..
  neg_add_cancel _ := ext fun _ _ _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

def mapAdd (h : d+r ≤ e) : Op F G K r →+ (F.slot K d ⟶d G.slot K e) :=
  ⟨⟨fun g => g.map h, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem mapAdd_apply (h : d+r ≤ e) : mapAdd h f = f.map h := rfl

@[simp] theorem sum_map {ι : Type*} (s : Finset ι) (xs : ι → Op F G K r) (h : d+r ≤ e) :
    (∑ i ∈ s, xs i).map h = ∑ i ∈ s, (xs i).map h :=
  map_sum (mapAdd h) xs s

@[simp] theorem sub_map (g : Op F G K r) (h : d+r ≤ e) :
    (f-g).map h = f.map h - g.map h :=
  map_sub (mapAdd h) f g

@[simp] theorem zsmul_map (n : ℤ) (h : d+r ≤ e) :
    (n • f).map h = n • f.map h :=
  map_zsmul (mapAdd h) n f

/-- Increase the fee. -/
def pay (h : r ≤ s) : Op F G K s where
  map k := f.map ((add_le_add_right h _).trans k)
  pre _ _ := f.pre ..
  post _ _ := f.post ..

@[simp] theorem pay_map (h : r ≤ s) (k : d+s ≤ e) :
    (f.pay h).map k = f.map ((add_le_add_right h _).trans k) := rfl

@[simp] theorem pay_refl : f.pay le_rfl = f := rfl

@[simp] theorem pay_pay (h : r ≤ s) (k : s ≤ t) :
    (f.pay h).pay k = f.pay (h.trans k) := rfl

def payAdd (h : r ≤ s) : Op F G K r →+ Op F G K s :=
  ⟨⟨fun g => g.pay h, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem payAdd_apply (h : r ≤ s) : payAdd h f = f.pay h := rfl
@[simp] theorem pay_zero (h : r ≤ s) : (0 : Op F G K r).pay h = 0 := rfl
@[simp] theorem pay_neg (h : r ≤ s) : (-f).pay h = -f.pay h := rfl
@[simp] theorem pay_add (g : Op F G K r) (h : r ≤ s) :
    (f+g).pay h = f.pay h + g.pay h := rfl

@[simp] theorem pay_sum {ι : Type*} (v : Finset ι) (xs : ι → Op F G K r) (h : r ≤ s) :
    (∑ i ∈ v, xs i).pay h = ∑ i ∈ v, (xs i).pay h :=
  map_sum (payAdd h) xs v

/-- Composition, right-to-left. -/
def comp (g : Op G H K s) (f : Op F G K r) : Op F H K (r+s) where
  map h := (g.map ((add_assoc ..).le.trans h)).comp (f.map le_rfl)
  pre {a d e} ha h := by
    rw [Hom.comp_assoc, f.pre, ← f.post le_rfl (add_le_add_left ha r),
      ← Hom.comp_assoc, g.pre]
  post _ _ := by rw [← Hom.comp_assoc, g.post]

theorem comp_map (g : Op G H K s) (f : Op F G K r) (h : a+r ≤ b) (k : b+s ≤ c) :
    (g.comp f).map ((add_assoc ..).symm.le.trans ((add_le_add_left h _).trans k)) =
      (g.map k).comp (f.map h) := by
  rw [← f.post le_rfl h, ← Hom.comp_assoc, g.pre]
  rfl

theorem comp_map' (g : Op G H K s) (f : Op F G K r) (h : a+(r+s) ≤ c) :
    (g.comp f).map h = (g.map ((add_assoc ..).le.trans h)).comp (f.map le_rfl) :=
  rfl


theorem comp_assoc (h : Op H I K t) (g : Op G H K s) (f : Op F G K r) :
    (h.comp g).comp f = (h.comp (g.comp f)).pay (add_assoc ..).le := by
  apply ext
  intro d e k
  have u := (add_assoc ..).le.trans k
  have v := (add_assoc ..).le.trans u
  rw [comp_map', comp_map', pay_map,
    comp_map h _ (add_assoc d r s).symm.le v, comp_map', Hom.comp_assoc]

theorem comp_pay (g : Op G H K t) (f : Op F G K r) (h : r ≤ s) :
    g.comp (f.pay h) = (g.comp f).pay (add_le_add_left h _) := by
  apply ext
  intro d e k
  rw [comp_map', pay_map, pay_map,
    comp_map g f (add_le_add_right h d) ((add_assoc ..).le.trans k)]

theorem pay_comp (g : Op G H K s) (f : Op F G K r) (h : s ≤ t) :
    (g.pay h).comp f = (g.comp f).pay (add_le_add_right h _) := rfl

theorem comp_add (g : Op G H K s) (f f' : Op F G K r) :
    g.comp (f + f') = g.comp f + g.comp f' := by
  apply ext
  intros
  simp only [comp_map', add_map, Hom.comp_add]

theorem add_comp (g g' : Op G H K s) (f : Op F G K r) :
    (g + g').comp f = g.comp f + g'.comp f := rfl

@[simp] theorem zero_comp :
    (0 : Op G H K s).comp f = 0 := by
  apply ext; intros; simp only [comp_map', zero_map, Hom.zero_comp]

@[simp] theorem comp_zero (g : Op G H K s) :
    g.comp (0 : Op F G K r) = 0 := by
  apply ext; intros; simp only [comp_map', zero_map, Hom.comp_zero]

def compAdd : Op G H K s →+ Op F G K r →+ Op F H K (r+s) where
  toFun g := ⟨⟨g.comp, g.comp_zero⟩, g.comp_add⟩
  map_zero' := AddMonoidHom.ext fun _ => zero_comp _
  map_add' _ _ := AddMonoidHom.ext fun _ => add_comp ..

@[simp] theorem compAdd_apply (g : Op G H K s) (f : Op F G K r) :
    compAdd g f = g.comp f := rfl

theorem comp_sum {ι : Type*} (g : Op G H K s) (v : Finset ι) (xs : ι → Op F G K r) :
    g.comp (∑ i ∈ v, xs i) = ∑ i ∈ v, g.comp (xs i) :=
  map_sum (compAdd g) xs v

theorem sum_comp {ι : Type*} (v : Finset ι) (xs : ι → Op G H K s) (f : Op F G K r) :
    (∑ i ∈ v, xs i).comp f = ∑ i ∈ v, (xs i).comp f :=
  map_sum (compAdd.flip f) xs v

def id (F : Fabric R D) (K : Set D) : Op F F K 0 where
  map h := F.up K ((add_zero _).symm.le.trans h)
  pre h k := Hom.ext_apply (F.up_up K h ((add_zero _).symm.le.trans k))
  post h k := Hom.ext_apply (F.up_up K ((add_zero _).symm.le.trans h) k)

@[simp] theorem id_map (h : d + 0 ≤ e) :
    (id F K).map h = F.up K ((add_zero _).symm.le.trans h) := rfl

theorem id_comp :
    (id G K).comp f = f.pay (add_zero _).symm.le := by
  apply ext
  intros
  rw [comp_map', id_map, post, pay_map]

theorem comp_id :
    f.comp (id F K) = f.pay (zero_add _).symm.le := by
  apply ext
  intros
  rw [comp_map', id_map, pre, pay_map]

def diag (f : Op F G K 0) (d : D) : F.slot K d ⟶d G.slot K d :=
  f.map (add_zero d).le

theorem ext_diag {f g : Op F G K 0} (h : ∀ d, f.diag d = g.diag d) : f = g := by
  apply ext
  intro d e k
  have k' := (add_zero _).symm.le.trans k
  rw [← f.post (add_zero _).le k', ← g.post (add_zero _).le k']
  exact congrArg _ (h d)

@[simp] theorem id_diag (d) : (id F K).diag d = (F.slot K d).id :=
  Hom.ext_apply (F.up_self K d)

instance : One (Op F F K 0) := ⟨id F K⟩
instance : Mul (Op F F K 0) := ⟨fun g f => (g.comp f).pay (add_zero _).le⟩

theorem one_eq : (1 : Op F F K 0) = id F K := rfl

theorem mul_eq (g f : Op F F K 0) :
    g * f = (g.comp f).pay (add_zero _).le := rfl

@[simp] theorem zero_diag (d) : (0 : Op F G K 0).diag d = 0 := rfl
@[simp] theorem add_diag (f g : Op F G K 0) (d) : (f+g).diag d = f.diag d + g.diag d := rfl

@[simp] theorem one_diag (d) : (1 : Op F F K 0).diag d = 1 := id_diag d

@[simp] theorem mul_diag (g f : Op F F K 0) (d) : (g*f).diag d = g.diag d * f.diag d :=
  comp_map g f (add_zero d).le (add_zero d).le

instance : Ring (Op F F K 0) where
  one_mul _ := ext_diag (by simp)
  mul_one _ := ext_diag (by simp)
  zero_mul _ := ext_diag (by simp)
  mul_zero _ := ext_diag (by simp)
  mul_assoc _ _ _ := ext_diag (by simp [mul_assoc])
  left_distrib _ _ _ := ext_diag (by simp [mul_add])
  right_distrib _ _ _ := ext_diag (by simp [add_mul])

def diagRing (d : D) : Op F F K 0 →+* DC.End (F.slot K d) where
  toFun f := f.diag d
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := one_diag d
  map_mul' _ _ := mul_diag ..

@[simp] theorem diagRing_apply (d) (f : Op F F K 0) : diagRing d f = f.diag d := rfl

end Op

namespace Carries

variable {f : F.A ⟶d G.A} (h : F.Carries G f r)

def op (h : F.Carries G f r) (K : Set D) : Op F G K r where
  map := h.map K
  pre _ _ := by ext x; obtain ⟨x,rfl⟩ := F.rf_surj _ _ x; rfl
  post _ _ := by ext x; obtain ⟨x,rfl⟩ := F.rf_surj _ _ x; rfl

@[simp] theorem op_map (k : d+r ≤ e) : (h.op K).map k = h.map K k := rfl

end Carries
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
