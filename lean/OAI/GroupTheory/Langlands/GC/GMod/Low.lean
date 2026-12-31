module

public import OAI.GroupTheory.Langlands.GC.GMod.Tail

/-!
# Low degrees in inhomogeneous coordinates

`eval0`, `eval1`, `eval2` evaluate homogeneous cochains at rows
`(1,g,g*h,...)`. Covers ordinary continuous 1-cocycles and the 2-cocycles
used in Brauer groups. No normalization of cochains is imposed.
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.GMod

variable {G : Type} [Group G] [TopologicalSpace G] (A : GMod G)

/-- Inhomogeneous coordinates (degree 0). -/
def eval0 : A.C 0 →+ A :=
  AddMonoidHom.mk' (fun x ↦ x.1 (1,())) fun _ _ ↦ rfl

/-- Inhomogeneous coordinates (degree 1). -/
def eval1 : A.C 1 →+ (G → A) :=
  AddMonoidHom.mk' (fun x g ↦ x.1 (1,g,())) fun _ _ ↦ rfl

/-- Inhomogeneous coordinates (degree 2). -/
def eval2 : A.C 2 →+ (G → G → A) :=
  AddMonoidHom.mk' (fun x g h ↦ x.1 (1,g,g*h,())) fun _ _ ↦ rfl

def eval3 : A.C 3 →+ (G → G → G → A) :=
  AddMonoidHom.mk' (fun x g h k ↦ x.1 (1,g,g*h,g*h*k,())) fun _ _ ↦ rfl

theorem eval0_inj : Function.Injective A.eval0 :=
  fun _ _ h ↦ ext_tail fun _ ↦ h

theorem eval1_inj : Function.Injective A.eval1 :=
  fun _ _ h ↦ ext_tail fun t ↦ congrFun h t.1

theorem eval2_inj : Function.Injective A.eval2 := by
  intro _ _ h
  refine ext_tail ?_
  rintro ⟨g,k,_⟩
  rw [← mul_inv_cancel_left g k]
  exact congrFun (congrFun h g) _

theorem eval3_inj : Function.Injective A.eval3 := by
  intro _ _ h
  refine ext_tail ?_
  rintro ⟨g,k,z,_⟩
  rw [← mul_inv_cancel_left k z, ← mul_inv_cancel_left g k]
  exact congrFun (congrFun (congrFun h g) _) _

theorem val0 (x : A.C 0) (a) :
    x.1 (a,()) = A.ρ a (A.eval0 x) :=
  val_from_tail x _ _

theorem val1 (x : A.C 1) (a b) :
    x.1 (a,b,()) = A.ρ a (A.eval1 x (a⁻¹*b)) :=
  val_from_tail x _ _

theorem val2 (x : A.C 2) (a b c) :
    x.1 (a,b,c,()) = A.ρ a (A.eval2 x (a⁻¹*b) (b⁻¹*c)) := by
  change _ = A.ρ a (x.1 (1,a⁻¹*b,a⁻¹*b*(b⁻¹*c),()))
  rw [mul_assoc, mul_inv_cancel_left]
  exact val_from_tail x _ _

theorem eval1_d (x) (g) :
    A.eval1 (A.cx.d 0 x) g = A.ρ g (A.eval0 x) - A.eval0 x := by
  change x.1 (g,()) - _ = _
  rw [val0]
  rfl

theorem eval2_d (x) (g h) :
    A.eval2 (A.cx.d 1 x) g h =
      A.ρ g (A.eval1 x h) - (A.eval1 x (g*h) - A.eval1 x g) := by
  change x.1 (g,g*h,()) - (A.eval1 x (g*h) - A.eval1 x g) = _
  rw [val1, inv_mul_cancel_left]

theorem eval3_d (x) (g h k) :
    A.eval3 (A.cx.d 2 x) g h k =
      A.ρ g (A.eval2 x h k) -
        (A.eval2 x (g*h) k - (A.eval2 x g (h*k) - A.eval2 x g h)) := by
  change x.1 (g,g*h,g*h*k,()) -
    (A.eval2 x (g*h) k - (x.1 (1,g,g*h*k,()) - A.eval2 x g h)) = _
  rw [val2, inv_mul_cancel_left, inv_mul_cancel_left, mul_assoc]
  rfl

def Inv (a : A) : Prop := ∀ g, A.ρ g a = a

/-- 1-cocycle condition (not including continuity). -/
def Z1 (f : G → A) : Prop := ∀ g h, f (g*h) = f g + A.ρ g (f h)

/-- 2-cocycle condition (not including continuity). -/
def Z2 (f : G → G → A) : Prop :=
  ∀ g h k, A.ρ g (f h k) = f (g*h) k - (f g (h*k) - f g h)

theorem d0_zero (x) : A.cx.d 0 x = 0 ↔ A.Inv (A.eval0 x) := by
  rw [← A.eval1_inj.eq_iff, map_zero, funext_iff]
  simp only [Pi.zero_apply, eval1_d, sub_eq_zero, Inv]

theorem d1_zero (x) : A.cx.d 1 x = 0 ↔ A.Z1 (A.eval1 x) := by
  rw [← A.eval2_inj.eq_iff, map_zero]
  unfold Z1
  refine (funext_iff.trans (forall_congr' fun g ↦ ?_))
  refine funext_iff.trans (forall_congr' fun h ↦ ?_)
  rw [Pi.zero_apply, Pi.zero_apply, eval2_d, sub_eq_zero, eq_comm, sub_eq_iff_eq_add,
    add_comm]

theorem d2_zero (x) : A.cx.d 2 x = 0 ↔ A.Z2 (A.eval2 x) := by
  rw [← A.eval3_inj.eq_iff, map_zero]
  unfold Z2
  refine funext_iff.trans (forall_congr' fun g ↦ ?_)
  refine funext_iff.trans (forall_congr' fun h ↦ ?_)
  refine funext_iff.trans (forall_congr' fun k ↦ ?_)
  rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, eval3_d, sub_eq_zero]

theorem continuous_eval1 (x : A.C 1) : Continuous (A.eval1 x) :=
  (cont_tail x).comp (continuous_id.prodMk continuous_const)

variable [IsTopologicalGroup G]

theorem continuous_eval2 (x : A.C 2) :
    Continuous (Function.uncurry (A.eval2 x)) :=
  (cont_tail x).comp (continuous_fst.prodMk
    ((continuous_fst.mul continuous_snd).prodMk continuous_const))

/-- Cochain corresponding to a coefficient element. -/
def mk0 (a : A) : A.C 0 :=
  A.ofTail (fun _ ↦ a) continuous_const

/-- Cochain corresponding to a continuous function of one group variable. -/
def mk1 (f : G → A) (hf : Continuous f) : A.C 1 :=
  A.ofTail (fun z ↦ f z.1) (hf.comp continuous_fst)

/-- Cochain corresponding to a continuous function of two group variables. -/
def mk2 (f : G → G → A) (hf : Continuous (Function.uncurry f)) : A.C 2 :=
  A.ofTail (fun z ↦ f z.1 (z.1⁻¹*z.2.1)) <|
    hf.comp (continuous_fst.prodMk (continuous_fst.inv.mul continuous_snd.fst))

@[simp] theorem eval0_mk0 (a) : A.eval0 (A.mk0 a) = a :=
  ofTail_val (A := A) (i := 0) (fun _ => a) continuous_const ()

@[simp] theorem eval1_mk1 (f hf) : A.eval1 (A.mk1 f hf) = f :=
  funext fun g ↦ ofTail_val (A := A) (i := 1) (fun t => f t.1) (hf.comp continuous_fst) (g,())

@[simp] theorem eval2_mk2 (f hf) : A.eval2 (A.mk2 f hf) = f := by
  funext g h
  change (A.mk2 f hf).1 (1,g,g*h,()) = _
  unfold mk2
  erw [ofTail_val]
  dsimp only
  rw [inv_mul_cancel_left]

@[simp] theorem d_mk0 (a) : A.cx.d 0 (A.mk0 a) = 0 ↔ A.Inv a := by
  rw [d0_zero, eval0_mk0]

@[simp] theorem d_mk1 (f hf) : A.cx.d 1 (A.mk1 f hf) = 0 ↔ A.Z1 f := by
  rw [d1_zero, eval1_mk1]

@[simp] theorem d_mk2 (f hf) : A.cx.d 2 (A.mk2 f hf) = 0 ↔ A.Z2 f := by
  rw [d2_zero, eval2_mk2]

theorem cls1_eq_zero {x} (hx : A.cx.d 1 x = 0) :
    A.cx.cls x = 0 ↔ ∃ a : A, ∀ g, A.ρ g a - a = A.eval1 x g := by
  rw [A.cx.cls_eq_zero hx, Cx.mem_boundaries_succ]

  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨A.eval0 y, fun g ↦ (A.eval1_d y g).symm⟩
  · rintro ⟨a,h⟩
    refine ⟨A.mk0 a, A.eval1_inj ?_⟩
    funext g
    rw [eval1_d, eval0_mk0, h]

theorem cls2_eq_zero {x} (hx : A.cx.d 2 x = 0) :
    A.cx.cls x = 0 ↔ ∃ f : G → A, Continuous f ∧
      ∀ g h, A.ρ g (f h) - (f (g*h) - f g) = A.eval2 x g h := by
  rw [A.cx.cls_eq_zero hx, Cx.mem_boundaries_succ]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨A.eval1 y, A.continuous_eval1 y, fun g h ↦ (A.eval2_d y g h).symm⟩
  · rintro ⟨f,hf,e⟩
    refine ⟨A.mk1 f hf, A.eval2_inj ?_⟩
    funext g h
    rw [eval2_d, eval1_mk1, e]

def invariants : AddSubgroup A where
  carrier := {a | A.Inv a}
  zero_mem' := fun _ ↦ map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  neg_mem' hx g := by rw [map_neg, hx g]

def h0To : A.H 0 →+ A :=
  Cx.mkLift A.eval0 (fun x y _ _ ↦ map_add _ x y) (fun x hx ↦ by
    rw [(A.cx.mem_boundaries_zero x).mp hx, map_zero])

omit [IsTopologicalGroup G] in
theorem h0To_cls {x} (hx : A.cx.d 0 x = 0) : A.h0To (A.cx.cls x) = A.eval0 x :=
  Cx.mkLift_cls _ _ _ hx

omit [IsTopologicalGroup G] in
theorem h0To_inv (y) : A.Inv (A.h0To y) := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls y
  rw [h0To_cls _ hx]
  exact (A.d0_zero x).mp hx

def h0Equiv : A.H 0 ≃+ A.invariants where
  toFun y := ⟨A.h0To y, A.h0To_inv y⟩
  invFun a := A.cx.cls (A.mk0 a.1)
  left_inv y := by
    change A.cx.cls (A.mk0 (A.h0To y)) = y
    obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls y
    rw [h0To_cls _ hx, A.eval0_inj (A.eval0_mk0 _)]
  right_inv a := Subtype.ext ((A.h0To_cls ((A.d_mk0 _).mpr a.2)).trans (A.eval0_mk0 _))
  map_add' _ _ := Subtype.ext (map_add A.h0To _ _)

end OAI.GroupTheory.Langlands.GC.GMod
