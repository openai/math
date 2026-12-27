module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.FabricBasic

/-!
# Scaling

A scale on X models a line bundle with chosen fiber coordinates
and local frames. It specifies the coefficients in these coordinates
of local nonvanishing sections around each point (extended as
arbitrary nonzero functions outside).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark

variable {X Y : QP ℚ}

theorem unitField_ne {I : Type} (f : (I → ℂ)ˣ) (i : I) : f.val i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (congrFun f.val_inv i)

def scaleGroup (X : QP ℚ) : Subgroup (X.space.All → (X.space.All → ℂ)ˣ) where
  carrier := {s | ∀ x, ∀ᶠ y in 𝓝 x, AlgAt ((s y)⁻¹ * s x).val y}
  one_mem' := fun _ ↦ .of_forall fun _ ↦ by simpa using AlgAt.one
  mul_mem' := by
    intro s t hs ht x
    filter_upwards [hs x,ht x] with y hy hy'
    convert hy.mul hy' using 1
    rw [←Units.val_mul, Pi.mul_apply, Pi.mul_apply, mul_inv]
    congr 1
    ac_rfl
  inv_mem' := by
    intro s hs x
    filter_upwards [hs x] with y hy
    have := hy.inv (unitField_ne _ y)
    rw [←Units.val_inv_eq_inv_val, mul_inv] at this; exact this

/-- Local frame specification, transitions regular units. -/
abbrev Scale (X : QP ℚ) : Type := scaleGroup X

namespace Scale

def frm (s : Scale X) (x : X.space.All) := s.val x

@[simp] theorem frm_mul (s t : Scale X) (x) :
    frm (s*t) x = s.frm x * t.frm x := rfl

@[simp] theorem frm_one (x : X.space.All) : frm (X := X) 1 x = 1 := rfl

@[simp] theorem frm_inv (s : Scale X) (x) : frm s⁻¹ x = (s.frm x)⁻¹ := rfl

@[simp] theorem frm_pow (s : Scale X) (n : ℕ) (x) : frm (s^n) x = s.frm x ^ n := rfl

@[simp] theorem frm_zpow (s : Scale X) (n : ℤ) (x) : frm (s^n) x = s.frm x ^ n := rfl

/-- Scalar section in the scale. -/
def Reg (s : Scale X) (f : X.space.All → ℂ) (x : X.space.All) : Prop :=
  AlgAt (((s.frm x)⁻¹).val * f) x

theorem reg_frm (s : Scale X) (x) : s.Reg (s.frm x).val x := by
  simp [Reg]
  exact AlgAt.one

namespace Reg

variable {s t : Scale X} {f g : X.space.All → ℂ} {x : X.space.All}

theorem eventually (h : s.Reg f x) : ∀ᶠ y in 𝓝 x, s.Reg f y := by
  filter_upwards [s.property x, AlgAt.eventually h] with y hy hf
  simpa only [Reg, frm, Units.val_mul,mul_assoc,Units.mul_inv_cancel_left] using hy.mul hf

theorem eventually_ne (h : s.Reg f x) (hx : f x ≠ 0) : ∀ᶠ y in 𝓝 x, f y ≠ 0 := by
  filter_upwards [AlgAt.eventually_ne h (mul_ne_zero (unitField_ne _ x) hx)] with y hy
  exact right_ne_zero_of_mul hy

theorem mul (h : s.Reg f x) (k : t.Reg g x) : Reg (s*t) (f*g) x := by
  rw [Reg, frm_mul, mul_inv, Units.val_mul,mul_mul_mul_comm]
  exact AlgAt.mul h k

theorem inv (h : s.Reg f x) (hx : f x ≠ 0) : Reg s⁻¹ f⁻¹ x := by
  rw [Reg, frm_inv, Units.val_inv_eq_inv_val, ←mul_inv]
  exact AlgAt.inv h (mul_ne_zero (unitField_ne _ x) hx)

theorem one_iff : Reg (X := X) 1 f x ↔ AlgAt f x := by simp [Reg]

theorem ratio (h : s.Reg f x) (hx : f x ≠ 0) (k : s.Reg g x) :
    AlgAt (f⁻¹ * g) x := by simpa only [inv_mul_cancel, one_iff] using (h.inv hx).mul k

theorem pow (h : s.Reg f x) (n : ℕ) : Reg (s^n) (f^n) x := by
  induction n with
  | zero => simpa [one_iff] using AlgAt.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

end Reg

def front (u : X ⟶ Y) : (Y.space.All → ℂ)ˣ →* (X.space.All → ℂ)ˣ :=
  Units.map (RingHom.pi fun x ↦ Pi.evalRingHom _ (u.hom.allApp x)).toMonoidHom

/-- Pull a scale. -/
def pull (u : X ⟶ Y) (s : Scale Y) : Scale X :=
  ⟨fun x ↦ front u (s.val (u.hom.allApp x)), fun x ↦
   ((u.hom.continuous_allApp.tendsto x).eventually (s.property _)).mono fun _ h ↦
     AlgAt.comp u.hom h⟩

end Scale

open Scale

namespace Fabric

/-- Twist validity by the scale. -/
@[instance_reducible] def twist (F : Fabric X) (s : Scale X) : Fabric X where
  fiber := F.fiber
  Valid v x := F.Valid ((s.frm x)⁻¹ • v) x
  event {v x} h := by
    filter_upwards [s.property x,F.event h] with y hy hv
    simpa only [frm, Units.smul_def, Units.val_mul, ← mul_smul, Units.mul_inv_cancel_right]
      using F.smul hy hv
  cong h e := F.cong h (e.mono fun y hy ↦ by rw [Units.smul_def,Units.smul_def,
    Pi.smul_apply',Pi.smul_apply',hy])
  zero _ := by rw [smul_zero]; exact F.zero _
  add h k := by rw [smul_add]; exact F.add h k
  smul ha h := by rw [smul_comm]; exact F.smul ha h

theorem valid_twist (F : Fabric X) (s : Scale X) (v) (x) :
    (F.twist s).Valid v x ↔ F.Valid ((s.frm x)⁻¹ • v) x := Iff.rfl

variable {F G : Fabric X} {s t : Scale X} {x : X.space.All}
  {r : X.space.All → ℂ} {v : F.Raw}

theorem scale_in (F : Fabric X) {v : F.Raw} (hr : s.Reg r x) (hv : F.Valid v x) :
    (F.twist s).Valid (r • v) x := by
  rw [valid_twist, Units.smul_def, ←mul_smul]; exact F.smul hr hv

theorem scale_out (F : Fabric X) {v : F.Raw} (hr : s.Reg r x) (hx : r x ≠ 0)
    (hv : (F.twist s).Valid v x) : F.Valid (r⁻¹ • v) x := by
  rw [valid_twist,Units.smul_def] at hv
  simpa only [←mul_smul, Units.mul_inv_cancel_right]
    using F.smul (hr.ratio hx (s.reg_frm x)) hv

theorem valid_twist_mul (F : Fabric X) (s t : Scale X) (v) (x) :
    (F.twist (s*t)).Valid v x ↔ ((F.twist s).twist t).Valid v x := by
  rw [valid_twist,frm_mul,mul_inv,valid_twist]
  change _ ↔ F.Valid ((s.frm x)⁻¹ • ((t.frm x)⁻¹ • v)) x
  rw [←mul_smul]

theorem valid_untwist (F : Fabric X) (s : Scale X) (v) (x) :
    ((F.twist s).twist s⁻¹).Valid v x ↔ F.Valid v x := by
  rw [←valid_twist_mul,mul_inv_cancel,valid_twist,frm_one,inv_one,one_smul]

theorem scale_shift (F : Fabric X) {v : F.Raw}
    (hr : t.Reg r x) (hv : (F.twist s).Valid v x) :
    (F.twist (s*t)).Valid (r • v) x :=
  (F.valid_twist_mul _ _ _ _).mpr ((F.twist s).scale_in hr hv)

theorem valid_twist_unit (F : Fabric X) {v : F.Raw}
    {a : (X.space.All → ℂ)ˣ} (ha : s.Reg a.val x) :
    (F.twist s).Valid v x ↔ F.Valid (a⁻¹ • v) x := by
  constructor
  · rw [Units.smul_def, Units.val_inv_eq_inv_val]
    exact F.scale_out ha (unitField_ne a x)
  · intro h
    have := F.scale_in ha h
    rwa [← Units.smul_def, smul_inv_smul] at this

def Hom.twist (f : F ⟶ G) (s : Scale X) : F.twist s ⟶ G.twist s where
  atPt := f.atPt
  valid' {v x} h := by
    change G.Valid ((s.frm x)⁻¹ • f.act v) x
    rw [Units.smul_def, ←map_smul]
    exact f.valid h

def twisting (s : Scale X) : Fabric X ⥤ Fabric X where
  obj F := F.twist s
  map f := f.twist s
  map_id _ := rfl
  map_comp _ _ := rfl

variable {ι : Type} [Fintype ι]

theorem GeneratesAt.twist {a : ι → F.Raw} (h : F.GeneratesAt a x)
    (hr : s.Reg r x) (hx : r x ≠ 0) :
    (F.twist s).GeneratesAt (fun i ↦ r • a i) x := by
  refine ⟨fun i ↦ F.scale_in hr (h.valid i), ?_⟩
  intro v hv
  obtain ⟨b,hb,he⟩ := h.spans (F.scale_out hr hx hv)
  refine ⟨b,hb,?_⟩
  filter_upwards [he, hr.eventually_ne hx] with y hy hy'
  simp only [Pi.smul_apply',smul_comm _ (r y),← Finset.smul_sum,hy,
    Pi.inv_apply, smul_inv_smul₀ hy']

theorem FrameAt.twist {a : ι → F.Raw} (h : F.FrameAt a x)
    (hr : s.Reg r x) (hx : r x ≠ 0) :
    (F.twist s).FrameAt (fun i ↦ r • a i) x := by
  refine ⟨h.toGeneratesAt.twist hr hx, fun b hb he ↦ h.independent b hb ?_⟩
  filter_upwards [he, hr.eventually_ne hx] with y hy hy'
  simpa only [Pi.smul_apply',smul_comm _ (r y),← Finset.smul_sum, smul_eq_zero,
    hy',false_or] using hy

theorem Co.twist (h : F.Co) (s : Scale X) : (F.twist s).Co := by
  intro x
  obtain ⟨_,i,a,ha⟩ := h x
  refine ⟨_,i,fun i ↦ (s.frm x).val • a i,?_⟩
  filter_upwards [ha, (s.reg_frm x).eventually] with y hy hy'
  exact hy.twist hy' (unitField_ne _ _)

theorem Pack.twist (h : F.Pack) (s : Scale X) : (F.twist s).Pack := by
  intro x
  obtain ⟨_,i,a,ha⟩ := h x
  refine ⟨_,i,fun i ↦ (s.frm x).val • a i,?_⟩
  filter_upwards [ha, (s.reg_frm x).eventually] with y hy hy'
  exact hy.twist hy' (unitField_ne _ _)

private theorem us_zero (a : (X.space.All → ℂ)ˣ) (v : F.Raw) (y) :
    (a • v) y = 0 ↔ v y = 0 := by
  rw [Units.smul_def, Pi.smul_apply', smul_eq_zero]
  exact or_iff_right (unitField_ne _ _)

theorem Null.twist (h : F.Null) (s : Scale X) : (F.twist s).Null := by
  intro x v hv
  exact (us_zero (F := F) _ _ _).mp (h hv)

variable {H : Fabric X} {f : F ⟶ G}

private theorem lift_twist (s : Scale X) (w : G.Raw)
    (h : ∃ v, F.Valid v x ∧ ∀ᶠ y in 𝓝 x, f.act v y = ((s.frm x)⁻¹ • w) y) :
    ∃ v, (F.twist s).Valid v x ∧ ∀ᶠ y in 𝓝 x, (f.twist s).act v y = w y := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨_,F.scale_in (s.reg_frm x) hv,?_⟩
  filter_upwards [he] with y hy
  change f.act (_ • v) y = _
  rw [map_smul,Pi.smul_apply',hy,←Pi.smul_apply',←Units.smul_def,smul_inv_smul]

theorem Thick.twist (h : Thick f) (s : Scale X) : Thick (f.twist s) :=
  fun _ w hw ↦ lift_twist (f := f) s w (h hw)

private theorem zero_twist (s : Scale X) (v : F.Raw) (x y) :
    (f.twist s).act v y = 0 ↔ f.act ((s.frm x)⁻¹ • v) y = 0 := by
  rw [Units.smul_def,map_smul,←Units.smul_def,us_zero]
  rfl

theorem Thin.twist (h : Thin f) (s : Scale X) : Thin (f.twist s) := by
  intro x v hv he
  simp_rw [zero_twist (f := f) s v x] at he
  exact (h hv he).mono fun y hy ↦ (us_zero (F := F) _ _ _).mp hy

theorem Short.twist {g : G ⟶ H} (h : Short f g) (s : Scale X) :
    Short (f.twist s) (g.twist s) where
  thin := h.thin.twist s
  thick := h.thick.twist s
  cancel {x v} hv := (zero_twist (f := f ≫ g) s v x x).mpr (h.cancel hv)
  lift {x w} hw he := lift_twist (f := f) s w (h.lift hw (he.mono fun y hy ↦ (zero_twist (f := g) s w x y).mp hy))

/-- The regular line. -/
@[instance_reducible] def plain (X : QP ℚ) : Fabric X where
  fiber _ := ℂ
  Valid := AlgAt
  event h := h.eventually
  cong h e := h.congr (e.mono fun _ h ↦ h.symm)
  zero _ := .zero
  add := AlgAt.add
  smul h k := h.mul k

theorem pack_plain : (plain X).Pack := by
  refine fun x ↦ ⟨Unit,inferInstance,fun _ _ ↦ (1:ℂ), .of_forall fun y ↦ ?_⟩
  refine ⟨⟨fun _ ↦ AlgAt.one, fun r hr ↦ ?_⟩, fun a _ he i ↦ ?_⟩
  · exact ⟨fun _ ↦ r, fun _ ↦ hr, .of_forall fun _ ↦ by
      simp only [plain, Fintype.sum_unique, smul_eq_mul, mul_one]⟩
  · cases i
    simpa [plain, smul_eq_mul] using he

end Fabric

namespace Scale

/-- The scale line. -/
@[instance_reducible] def fabric (s : Scale X) : Fabric X := (Fabric.plain X).twist s

theorem valid_fabric (s : Scale X) (r) (x) :
    s.fabric.Valid r x ↔ s.Reg r x := Iff.rfl

theorem pack (s : Scale X) : s.fabric.Pack := Fabric.pack_plain.twist s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Scale
