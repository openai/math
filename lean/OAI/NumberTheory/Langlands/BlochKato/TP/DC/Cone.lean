module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

@[expose] public section

noncomputable section

open Function

/-!
# Long exact sequence, naturality
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

theorem homog_d (X : DC R) {i j : ℤ} (h : i+1 = j) {x : X} (hx : X.p i x = x) :
    X.p j (X.d x) = X.d x := by rw [← h, ← dp, hx]

namespace Short

variable {X Y Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z}
variable (s : Short f g)
include s

theorem inj {i : ℤ} {x x' : X} (hx : X.p i x = x) (hx' : X.p i x' = x')
    (eq : f.f x = f.f x') : x = x' :=
  congrArg Subtype.val ((s.part i).inj (a₁ := ⟨x, hx⟩) (a₂ := ⟨x', hx'⟩) (Subtype.ext eq))

theorem zero {i : ℤ} {x : X} (hx : X.p i x = x) : g.f (f.f x) = 0 :=
  congrArg Subtype.val ((s.part i).zero ⟨x, hx⟩)

theorem lift {i : ℤ} {y : Y} (hy : Y.p i y = y) (h : g.f y = 0) :
    ∃ x, X.p i x = x ∧ f.f x = y := by
  obtain ⟨x, hx⟩ := ((s.part i).ex ⟨y, hy⟩).mp (Subtype.ext h)
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

theorem surj {i : ℤ} {z : Z} (hz : Z.p i z = z) :
    ∃ y, Y.p i y = y ∧ g.f y = z := by
  obtain ⟨y, hy⟩ := (s.part i).surj ⟨z, hz⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

theorem cycle {i : ℤ} {x : X} (hx : X.p i x = x) (h : Y.d (f.f x) = 0) :
    X.d x = 0 :=
  s.inj (X.homog_d rfl hx) (map_zero _) (by rw [← f.d_f, h, map_zero])

/-- Chase for exactness: if `g y` is a boundary, lift `y` via `f` modulo boundaries. -/
theorem chase {i : ℤ} {y : Y} (hy : Y.p i y = y)
    (hc : Z.d (g.f y) = 0) (h : Z.cls i (g.f y) = 0) :
    ∃ x w, X.p i x = x ∧ f.f x = y - Y.d w := by
  have hi : i - 1 + 1 = i := by omega
  obtain ⟨z, hz, dz⟩ := Z.exists_primitive _ hi (g.homog hy) hc h
  obtain ⟨w, hw, gw⟩ := s.surj hz
  obtain ⟨x, hx, fx⟩ := s.lift (i := i) (y := y - Y.d w)
    (by rw [map_sub, hy, Y.homog_d hi hw])
    (by rw [map_sub, ← g.d_f, gw, dz, sub_self])
  exact ⟨x, w, hx, fx⟩

theorem exact_H (i : ℤ) : Exact (f.H i) (g.H i) := by
  intro b
  constructor
  · obtain ⟨y, hy, dy, rfl⟩ := Y.exists_cls b
    rw [g.H_cls _ dy]
    intro h
    obtain ⟨x, w, hx, fx⟩ := s.chase hy (g.cycle dy) h
    have dx := s.cycle hx (by simp [fx, dy])
    refine ⟨X.cls i x, ?_⟩
    rw [f.H_cls _ dx, fx, Y.cls_sub _ dy (Y.dd _), cls_d, sub_zero]
  · rintro ⟨a, rfl⟩
    obtain ⟨x, hx, dx, rfl⟩ := X.exists_cls a
    rw [f.H_cls _ dx, g.H_cls _ (f.cycle dx), s.zero hx, cls_zero]

/-- Well-definedness chase. -/
theorem chase' {i j : ℤ} (hij : i+1 = j)
    {y : Y} (hy : Y.p i y = y) {x : X} (hx : X.p j x = x) (e : f.f x = Y.d y)
    (h : Z.cls i (g.f y) = 0) :
    X.cls j x = 0 := by
  obtain ⟨u, w, hu, fu⟩ := s.chase hy (by rw [g.d_f, ← e, s.zero hx]) h
  have : x = X.d u := s.inj hx (X.homog_d hij hu)
    (by rw [e, ← f.d_f, fu, map_sub, dd, sub_zero])
  rw [this, cls_d]

theorem exists_pair (i j : ℤ) (hij : i+1 = j) (a : Z.H i) :
    ∃ x y, X.p j x = x ∧ Y.p i y = y ∧ f.f x = Y.d y ∧ Z.cls i (g.f y) = a := by
  obtain ⟨z, hz, dz, rfl⟩ := Z.exists_cls a
  obtain ⟨y, hy, rfl⟩ := s.surj hz
  obtain ⟨x, hx, fx⟩ := s.lift (Y.homog_d hij hy) (by rw [← g.d_f, dz])
  exact ⟨x, y, hx, hy, fx, rfl⟩

def deltaAux (i j : ℤ) (hij : i+1 = j) (a : Z.H i) : X.H j :=
  X.cls j (s.exists_pair i j hij a).choose

theorem deltaAux_eq (i j : ℤ) (hij : i+1 = j) (a : Z.H i)
    {x : X} (hx : X.p j x = x) {y : Y} (hy : Y.p i y = y) (e : f.f x = Y.d y)
    (gy : Z.cls i (g.f y) = a) : s.deltaAux i j hij a = X.cls j x := by
  let u := (s.exists_pair i j hij a).choose
  obtain ⟨v, hu, hv, eu, gv⟩ := (s.exists_pair i j hij a).choose_spec
  change X.cls j u = _
  rw [← sub_eq_zero, ← X.cls_sub j (s.cycle hu (by rw [eu, dd])) (s.cycle hx (by rw [e, dd]))]
  apply s.chase' hij (y := v - y) (by rw [map_sub, hv, hy]) (by rw [map_sub, hu, hx])
    (by rw [map_sub, eu, e, map_sub])
  rw [map_sub, Z.cls_sub, gv, gy, sub_self]
  · rw [g.d_f, ← eu, s.zero hu]
  · rw [g.d_f, ← e, s.zero hx]

/-- Connecting map. -/
def δ (i j : ℤ) (hij : i+1 = j) : Z.H i →ₗ[R] X.H j where
  toFun := s.deltaAux i j hij
  map_add' a b := by
    obtain ⟨x, y, hx, hy, e, gy⟩ := s.exists_pair i j hij a
    obtain ⟨u, v, hu, hv, eu, gv⟩ := s.exists_pair i j hij b
    rw [s.deltaAux_eq i j hij a hx hy e gy, s.deltaAux_eq i j hij b hu hv eu gv,
      ← X.cls_add _ (s.cycle hx (by rw [e, dd])) (s.cycle hu (by rw [eu, dd]))]
    apply s.deltaAux_eq (y := y + v)
    · rw [map_add, hx, hu]
    · rw [map_add, hy, hv]
    · rw [map_add, map_add, e, eu]
    rw [map_add, Z.cls_add, gy, gv]
    · rw [g.d_f, ← e, s.zero hx]
    · rw [g.d_f, ← eu, s.zero hu]
  map_smul' c a := by
    obtain ⟨x, y, hx, hy, e, gy⟩ := s.exists_pair i j hij a
    rw [RingHom.id_apply, s.deltaAux_eq i j hij a hx hy e gy,
      ← X.cls_smul _ _ (s.cycle hx (by rw [e, dd]))]
    apply s.deltaAux_eq (y := c • y)
    · rw [map_smul, hx]
    · rw [map_smul, hy]
    · rw [map_smul, map_smul, e]
    · rw [map_smul, Z.cls_smul, gy]
      rw [g.d_f, ← e, s.zero hx]

theorem δ_cls (i j : ℤ) (hij : i+1 = j)
    {x : X} (hx : X.p j x = x) {y : Y} (hy : Y.p i y = y) (e : f.f x = Y.d y) :
    s.δ i j hij (Z.cls i (g.f y)) = X.cls j x :=
  s.deltaAux_eq i j hij _ hx hy e rfl

/-- Compute without checking homogeneity provided the cochains on each side are cycles. -/
theorem δ_cls' (i j : ℤ) (hij : i+1 = j)
    {x : X} (hx : X.d x = 0) {y : Y} (hy : Z.d (g.f y) = 0) (e : f.f x = Y.d y) :
    s.δ i j hij (Z.cls i (g.f y)) = X.cls j x := by
  rw [← Z.cls_p _ hy, ← X.cls_p _ hx, g.p_f]
  apply s.δ_cls _ _ _ (X.pp_self _ _) (Y.pp_self _ _)
  rw [← f.p_f, Y.dp, e, hij]

theorem exact_H_δ (i j : ℤ) (hij : i+1 = j) : Exact (g.H i) (s.δ i j hij) := by
  intro b
  constructor
  · obtain ⟨x, y, hx, hy, e, rfl⟩ := s.exists_pair i j hij b
    rw [s.δ_cls i j hij hx hy e]
    intro h
    obtain ⟨u, hu, du⟩ := X.exists_primitive i hij hx (s.cycle hx (by rw [e, dd])) h
    refine ⟨Y.cls i (y - f.f u), ?_⟩
    rw [g.H_cls, map_sub, s.zero hu, sub_zero]
    rw [map_sub, f.d_f, du, e, sub_self]
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy, dy, rfl⟩ := Y.exists_cls a
    rw [g.H_cls _ dy, s.δ_cls i j hij (map_zero _) hy (by rw [map_zero, dy]), cls_zero]

theorem exact_δ_H (i j : ℤ) (hij : i+1 = j) : Exact (s.δ i j hij) (f.H j) := by
  intro b
  constructor
  · obtain ⟨x, hx, dx, rfl⟩ := X.exists_cls b
    rw [f.H_cls _ dx]
    intro h
    obtain ⟨y, hy, dy⟩ := Y.exists_primitive i hij (f.homog hx) (f.cycle dx) h
    exact ⟨_, s.δ_cls i j hij hx hy dy.symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨x, y, hx, hy, e, rfl⟩ := s.exists_pair i j hij a
    rw [s.δ_cls i j hij hx hy e, f.H_cls _ (s.cycle hx (by rw [e, dd])), e, cls_d]

theorem δ_naturality {X' Y' Z' : DC R} {f' : X' ⟶d Y'} {g' : Y' ⟶d Z'}
    (s' : Short f' g') (u : X ⟶d X') (v : Y ⟶d Y') (w : Z ⟶d Z')
    (hu : ∀ x, f'.f (u.f x) = v.f (f.f x))
    (hw : ∀ y, g'.f (v.f y) = w.f (g.f y))
    (i j : ℤ) (hij : i+1 = j) (a : Z.H i) :
    s'.δ i j hij (w.H i a) = u.H j (s.δ i j hij a) := by
  obtain ⟨x, y, hx, hy, e, rfl⟩ := s.exists_pair i j hij a
  rw [s.δ_cls i j hij hx hy e, u.H_cls _ (s.cycle hx (by rw [e, dd])),
    w.H_cls _ (by rw [g.d_f, ← e, s.zero hx]), ← hw]
  exact s'.δ_cls i j hij (u.homog hx) (v.homog hy) (by rw [hu, e, v.d_f])

end Short

theorem square_H {X Y X' Y' : DC R}
    {f : X ⟶d Y} {f' : X' ⟶d Y'} {u : X ⟶d X'} {v : Y ⟶d Y'}
    (h : ∀ x, f'.f (u.f x) = v.f (f.f x)) (i : ℤ) (a : X.H i) :
    f'.H i (u.H i a) = v.H i (f.H i a) := by
  obtain ⟨x, -, dx, rfl⟩ := X.exists_cls a
  rw [u.H_cls _ dx, f.H_cls _ dx, f'.H_cls _ (u.cycle dx), v.H_cls _ (f.cycle dx), h]

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Alternating signs
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

/-- Parity sign, integer scalar. -/
def alt (i : ℤ) : ℤ := if i % 2 = 0 then 1 else -1

@[simp] theorem alt_zero : alt 0 = 1 := rfl
@[simp] theorem alt_one : alt 1 = -1 := rfl

theorem alt_add (i j : ℤ) : alt (i+j) = alt i * alt j := by
  unfold alt
  split_ifs <;> omega

@[simp] theorem alt_neg (i : ℤ) : alt (-i) = alt i := by unfold alt; split_ifs <;> omega

theorem alt_sub (i j : ℤ) : alt (i-j) = alt i * alt j := by rw [sub_eq_add_neg, alt_add, alt_neg]

@[simp] theorem alt_add_one (i : ℤ) : alt (i+1) = -alt i := by rw [alt_add]; simp
@[simp] theorem alt_sub_one (i : ℤ) : alt (i-1) = -alt i := by rw [alt_sub]; simp
@[simp] theorem alt_mul_self (i : ℤ) : alt i * alt i = 1 := by unfold alt; split <;> rfl

theorem alt_natCast (n : ℕ) : alt n = (-1)^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, pow_succ]

variable {A : Type*} [AddCommGroup A]

@[simp] theorem alt_alt (i : ℤ) (x : A) : alt i • alt i • x = x := by
  rw [← mul_smul, alt_mul_self, one_smul]

@[simp] theorem alt_eq_zero (i : ℤ) (x : A) : alt i • x = 0 ↔ x = 0 := by
  constructor
  · intro h; rw [← alt_alt i x, h, smul_zero]
  · rintro rfl; exact smul_zero _

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Shift complexes
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

def shiftData (X : DC R) (n : ℤ) : DCData X.ob where
  d := alt n • X.d
  p i := X.p (i+n)
  dd x := by simp
  pp i j x := by rw [X.pp]; simp
  dp i x := by simp only [LinearMap.smul_apply, X.dp, map_zsmul]; rw [add_right_comm i n 1]

/-- Shift by n: a class of old degree i+n now has degree i. -/
abbrev shift (X : DC R) (n : ℤ) : DC R :=
  ⟨X.ob, shiftData X n⟩

@[simp] theorem shift_p (X : DC R) (n i : ℤ) : (X.shift n).p i = X.p (i+n) := rfl

@[simp] theorem shift_d (X : DC R) (n : ℤ) (x : X) : (X.shift n).d x = alt n • X.d x := rfl

theorem shift_cycle (X : DC R) (n : ℤ) (x : X) : (X.shift n).d x = 0 ↔ X.d x = 0 :=
  alt_eq_zero _ _

variable {X Y : DC R}

def Hom.shift (f : X ⟶d Y) (n : ℤ) : X.shift n ⟶d Y.shift n :=
  ⟨f.f, by simp, by simp⟩

@[simp] theorem Hom.shift_f (f : X ⟶d Y) (n : ℤ) : (f.shift n).f = f.f := rfl

def shiftCycles (X : DC R) (n i j : ℤ) (h : i+n = j) :
    (X.shift n).cycles i ≃ₗ[R] X.cycles j :=
  let e (x : X) : x ∈ (X.shift n).cycles i ↔ x ∈ X.cycles j := by simp [h]
  { toFun := fun x ↦ ⟨x, (e _).mp x.2⟩
    invFun := fun x ↦ ⟨x, (e _).mpr x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Identify cohomology of the shifted complex. -/
def shiftH (X : DC R) (n i j : ℤ) (h : i+n = j) :
    (X.shift n).H i ≃ₗ[R] X.H j :=
  Submodule.Quotient.equiv ((X.shift n).boundaries i) (X.boundaries j)
    (X.shiftCycles n i j h) (by
      ext x
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨y, ⟨w, hw⟩, rfl⟩
        exact ⟨alt n • w, (map_zsmul _ _ _).trans hw⟩
      · rintro ⟨w, hw⟩
        refine ⟨(X.shiftCycles n i j h).symm x, ⟨alt n • w, ?_⟩, rfl⟩
        change (X.shift n).d (alt n • w) = x
        rw [shift_d, map_zsmul, alt_alt]
        exact hw)

@[simp] theorem shiftH_mkH (X : DC R) (n i j : ℤ) (h : i+n = j)
    (x : (X.shift n).cycles i) :
    X.shiftH n i j h ((X.shift n).mkH i x) = X.mkH j (X.shiftCycles n i j h x) := rfl

@[simp] theorem shiftH_cls (X : DC R) (n i j : ℤ) (h : i+n = j) (x : X) :
    X.shiftH n i j h ((X.shift n).cls i x) = X.cls j x := by
  subst j
  by_cases hx : X.d x = 0
  · rw [cls_of _ _ ((X.shift_cycle n x).mpr hx), shiftH_mkH, X.cls_of _ hx]
    rfl
  · simp [cls, hx]

@[simp] theorem shiftH_symm_cls (X : DC R) (n i j : ℤ) (h : i+n = j) (x : X) :
    (X.shiftH n i j h).symm (X.cls j x) = (X.shift n).cls i x :=
  (X.shiftH n i j h).injective (by simp)

theorem shiftH_nat (f : X ⟶d Y) (n i j : ℤ) (h : i+n = j) (a : (X.shift n).H i) :
    Y.shiftH n i j h ((f.shift n).H i a) = f.H j (X.shiftH n i j h a) := by
  obtain ⟨x, rfl⟩ := (X.shift n).mkH_surjective i a; rfl

theorem shift_van (X : DC R) (n i : ℤ) : (X.shift n).Van i ↔ X.Van (i+n) :=
  (X.shiftH n i _ rfl).toEquiv.subsingleton_congr

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Cone and its cohomology
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

variable {X Y X' Y' : DC R}
namespace Hom

def coneData (f : X ⟶d Y) : DCData (X.ob.prod Y.ob) where
  d := {
    toFun := fun z ↦ (-X.d z.1, f.f z.1 + Y.d z.2)
    map_add' := by intros; ext <;> simp [add_comm, add_left_comm, add_assoc]
    map_smul' := by intros; ext <;> simp [smul_add]
  }
  p i := (X.p (i+1)).prodMap (Y.p i)
  dd := by intro z; ext <;> simp
  pp := by intro i j z; split_ifs with h <;> ext <;> simp [pp, h]
  dp := by intro i z; ext <;> simp [dp]

/-- Cone: `X[1] × Y` with differential `(-d x, f x + d y)`. -/
abbrev cone (f : X ⟶d Y) : DC R :=
  ⟨X.ob.prod Y.ob, coneData f⟩

@[simp] theorem cone_d (f : X ⟶d Y) (z : f.cone) :
    f.cone.d z = (-X.d z.1, f.f z.1 + Y.d z.2) := rfl

@[simp] theorem cone_p (f : X ⟶d Y) (i : ℤ) (z : f.cone) :
    f.cone.p i z = (X.p (i+1) z.1, Y.p i z.2) := rfl

def coneIn (f : X ⟶d Y) : Y ⟶d f.cone :=
  ⟨.inr _ _ _, by simp, by simp⟩

@[simp] theorem coneIn_f (f : X ⟶d Y) (y : Y) : f.coneIn.f y = (0, y) := rfl

def coneOut (f : X ⟶d Y) : f.cone ⟶d X.shift 1 :=
  ⟨.fst _ _ _, by simp, by simp⟩

@[simp] theorem coneOut_f (f : X ⟶d Y) (z : f.cone) : f.coneOut.f z = z.1 := rfl

theorem cone_short (f : X ⟶d Y) : Short f.coneIn f.coneOut :=
  .ofSES {
    inj := by intro y y' e; exact congrArg Prod.snd e
    ex := by
      rintro ⟨x, y⟩
      constructor
      · rintro (rfl : x = _); exact ⟨y, rfl⟩
      · rintro ⟨y', h⟩; exact (congrArg Prod.fst h).symm
    surj := fun x ↦ ⟨(x, 0), rfl⟩
  }

def coneMap (f : X ⟶d Y) (f' : X' ⟶d Y') (u : X ⟶d X') (v : Y ⟶d Y')
    (h : ∀ x, f'.f (u.f x) = v.f (f.f x)) : f.cone ⟶d f'.cone :=
  ⟨u.f.prodMap v.f, by simp [h], by simp⟩

@[simp] theorem coneMap_f (f : X ⟶d Y) (f' : X' ⟶d Y') (u v h) (z : f.cone) :
    (f.coneMap f' u v h).f z = (u.f z.1, v.f z.2) := rfl

theorem cone_δ (f : X ⟶d Y) (i j : ℤ) (h : i+1 = j) (a : (X.shift 1).H i) :
    f.cone_short.δ i j h a = f.H j (X.shiftH 1 i j h a) := by
  obtain ⟨x, -, dx, rfl⟩ := (X.shift 1).exists_cls a
  have hx := (X.shift_cycle _ _).mp dx
  rw [shiftH_cls, f.H_cls _ hx]
  exact f.cone_short.δ_cls' i j h (y := (x, 0)) (f.cycle hx) dx (by simp [hx])

def coneBd (f : X ⟶d Y) (i j : ℤ) (h : i+1 = j) :
    f.cone.H i →ₗ[R] X.H j :=
  (X.shiftH 1 i j h).toLinearMap.comp (f.coneOut.H i)

theorem coneBd_cls (f : X ⟶d Y) (i j : ℤ) (h : i+1 = j) {z : f.cone} (hz : f.cone.d z = 0) :
    f.coneBd i j h (f.cone.cls i z) = X.cls j z.1 := by
  simp [coneBd, f.coneOut.H_cls _ hz]

theorem exact_coneIn (f : X ⟶d Y) (j : ℤ) : Exact (f.H j) (f.coneIn.H j) := by
  intro y
  let i := j-1
  have h : i+1 = j := sub_add_cancel _ _
  rw [f.cone_short.exact_δ_H _ _ h]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (f.cone_δ i j h x).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (X.shiftH _ _ _ h).surjective x
    exact ⟨_, f.cone_δ i j h x⟩

theorem exact_coneBd (f : X ⟶d Y) (i j : ℤ) (h : i+1 = j) :
    Exact (f.coneIn.H i) (f.coneBd i j h) := by
  intro y
  rw [← f.cone_short.exact_H]
  simp [coneBd]

theorem exact_coneH (f : X ⟶d Y) (i j : ℤ) (h : i+1 = j) :
    Exact (f.coneBd i j h) (f.H j) := by
  intro x
  obtain ⟨x, rfl⟩ := (X.shiftH _ _ _ h).surjective x
  rw [← cone_δ, f.cone_short.exact_H_δ]
  simp [coneBd, Set.mem_range]

theorem cone_van_iff (f : X ⟶d Y) (i j : ℤ) (h : i+1 = j) :
    f.cone.Van i ↔ Surjective (f.H i) ∧ Injective (f.H j) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hv
    refine ⟨fun y ↦ (f.exact_coneIn i y).mp (hv.elim ..), ?_⟩
    intro x hx
    obtain ⟨z, rfl⟩ := (f.exact_coneH i j h x).mp hx
    rw [hv.elim z 0, map_zero]
  · rintro ⟨hs, hi⟩
    suffices ∀ z : f.cone.H i, z = 0 from ⟨fun a b ↦ (this a).trans (this b).symm⟩
    intro z
    obtain ⟨y, rfl⟩ := (f.exact_coneBd i j h z).mp
      (hi _ ((f.exact_coneH i j h).apply_apply_eq_zero z))
    exact (f.exact_coneIn i y).mpr (hs y)

theorem quasi_iff (f : X ⟶d Y) : f.Quasi ↔ ∀ i, f.cone.Van i := by
  constructor
  · exact fun h i ↦ (f.cone_van_iff i _ rfl).mpr ⟨(h _).2, (h _).1⟩
  · intro h i
    exact ⟨((f.cone_van_iff (i-1) i (by omega)).mp (h _)).2,
      ((f.cone_van_iff i _ rfl).mp (h _)).1⟩

end Hom

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Complexes concentrated in a single degree
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

def singleData (i : ℤ) (A : Ob R) : DCData A where
  d := 0
  p j := if j = i then .id else 0
  dd _ := rfl
  pp j k x := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · simp [hk]
      · simp [hk, Ne.symm hk]
    · simp [hj]
  dp _ _ := by simp

/-- Complex concentrated in degree i. -/
abbrev single (i : ℤ) (A : Ob R) : DC R :=
  ⟨A, singleData i A⟩

@[simp] theorem single_d (i : ℤ) (A : Ob R) (x : A) : (single i A).d x = 0 := rfl

@[simp] theorem single_p (i : ℤ) (A : Ob R) (j : ℤ) (x : A) :
    (single i A).p j x = if j = i then x else (0 : A) := by
  by_cases h : j = i <;> simp [single, p, singleData, h]

def singleMap (i : ℤ) (A B : Ob R) (u : A →ₗ[R] B) : single i A ⟶d single i B :=
  ⟨u, by simp, by intro j x; by_cases h : j = i <;> simp [h]⟩

@[simp] theorem singleMap_f (i : ℤ) (A B : Ob R) (u : A →ₗ[R] B) :
    (singleMap i A B u).f = u := rfl

theorem single_van (i : ℤ) (A : Ob R) (j : ℤ) (h : j ≠ i) : (single i A).Van j :=
  van_of _ _ (by simp [h])

/-- Canonical identification. -/
def singleEquiv (i : ℤ) (A : Ob R) : A ≃ₗ[R] (single i A).H i :=
  let f : A →ₗ[R] (single i A).H i := {
    toFun := (single i A).cls i
    map_add' := fun _ _ ↦ cls_add _ _ rfl rfl
    map_smul' := fun _ _ ↦ cls_smul _ _ _ rfl
  }
  LinearEquiv.ofBijective f ⟨by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨_, h⟩ := ((single i A).cls_eq_zero (x := a) (by simp) rfl).mp ha
    exact h.symm, by
    intro y; obtain ⟨x, -, -, rfl⟩ := (single i A).exists_cls y; exact ⟨x, rfl⟩⟩

theorem singleEquiv_apply (i : ℤ) (A : Ob R) (x : A) :
    singleEquiv i A x = (single i A).cls i x := rfl

@[simp] theorem singleEquiv_symm_cls (i : ℤ) (A : Ob R) (x : A) :
    (singleEquiv i A).symm ((single i A).cls i x) = x :=
  (singleEquiv i A).symm_apply_apply x

@[simp] theorem H_singleEquiv (i : ℤ) (A B : Ob R) (u : A →ₗ[R] B) (x : A) :
    (singleMap i A B u).H i (singleEquiv i A x) = singleEquiv i B (u x) :=
  Hom.H_cls (singleMap i A B u) i rfl

def fromSingle (i : ℤ) (A : Ob R) (X : DC R) (u : A →ₗ[R] X)
    (hp : ∀ x, X.p i (u x) = u x) (hd : ∀ x, X.d (u x) = 0) :
    single i A ⟶d X :=
  ⟨u, by simp [hd], by
    intro j x
    rw [single_p]
    split_ifs with h
    · subst j; exact hp x
    rw [map_zero, ← hp x, X.pp, ite_eq_right h]⟩

@[simp] theorem fromSingle_f (i : ℤ) (A : Ob R) (X : DC R) (u : A →ₗ[R] X)
    (hp hd) : (fromSingle i A X u hp hd).f = u := rfl

def toSingle (X : DC R) (i : ℤ) (A : Ob R) (u : X →ₗ[R] A)
    (hp : ∀ x, u (X.p i x) = u x) (hd : ∀ x, u (X.d x) = 0) :
    X ⟶d single i A :=
  ⟨u, by simp [hd], by
    intro j x
    rw [single_p]
    split_ifs with h
    · subst j; exact (hp x).symm
    rw [← hp, X.pp, ite_eq_right (Ne.symm h), map_zero]⟩

@[simp] theorem toSingle_f (X : DC R) (i : ℤ) (A : Ob R) (u : X →ₗ[R] A)
    (hp hd) : (toSingle X i A u hp hd).f = u := rfl

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
