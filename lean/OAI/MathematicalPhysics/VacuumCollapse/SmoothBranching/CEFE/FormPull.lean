module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Split
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-! Exterior differentiation and pullback in CEFE conventions. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

open scoped PolyFamily

set_option autoImplicit false

/-!
# Calculus of concrete forms

A small Leibniz library in CEFE's conventions, also some lemmas for
breaking identities into component calculations.
-/

@[expose] public section
noncomputable section
open Filter
open scoped FastInstances FastInstances.Normed ContDiff Topology
namespace FormCalc

variable {A B C D : Type}

section
variable [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] {b : A → B → C}

lemma lft (h : IsBilinearMap ℝ b) (y : B) : IsLinearMap ℝ (fun x => b x y) :=
  ⟨fun _ _ => h.add_left .., fun _ _ => h.smul_left ..⟩

lemma rgt (h : IsBilinearMap ℝ b) (x : A) : IsLinearMap ℝ (b x) :=
  ⟨fun _ _ => h.add_right .., fun _ _ => h.smul_right ..⟩

lemma lft_comp (h : IsBilinearMap ℝ b) [AddCommGroup D] [Module ℝ D]
    (y : B) {f : D → A} (hf : IsLinearMap ℝ f) : IsLinearMap ℝ (fun x => b (f x) y) :=
  ((lft h y).mk'.comp hf.mk').isLinear

lemma rgt_comp (h : IsBilinearMap ℝ b) [AddCommGroup D] [Module ℝ D]
    (x : A) {f : D → B} (hf : IsLinearMap ℝ f) : IsLinearMap ℝ (fun y => b x (f y)) :=
  ((rgt h x).mk'.comp hf.mk').isLinear

local macro "lift_bil " h:ident : tactic =>
  `(tactic| (poly_fam <;> (intros; first | apply lft_comp $h | apply rgt_comp $h) <;> poly_fam))

lemma bil11 (h : IsBilinearMap ℝ b) : IsBilinearMap ℝ (w11 b) := by lift_bil h
lemma bil12 (h : IsBilinearMap ℝ b) : IsBilinearMap ℝ (w12 b) := by lift_bil h

lemma bil01 (h : IsBilinearMap ℝ b) :
    IsBilinearMap ℝ (fun x (y : Frm B) i => b x (y i)) := by lift_bil h

lemma bil02 (h : IsBilinearMap ℝ b) :
    IsBilinearMap ℝ (fun x y => map₂ (b x) y) := by lift_bil h
end

/-! ## Face lemmas -/

/-- Ordered pairs (01,02,03) or (23,31,12). -/
inductive Face
  | m (i : Fin 3)
  | s (i : Fin 3)

def Face.fst : Face → Fin 4
  | .m _ => 0
  | .s i => row3 2 3 1 i

def Face.snd : Face → Fin 4
  | .m i => i.succ
  | .s i => row3 3 1 2 i

def Face.opp : Face → Face
  | .m i => .s i
  | .s i => .m i

def face (r : Two A) : Face → A
  | .m i => r.1 i
  | .s i => r.2 i

def faces [Add A] (f : Face → A) := sum3 fun i => f (.m i) + f (.s i)

lemma face_two (r : Fin 4 → Fin 4 → A) (i : Face) :
    face (two r) i = r i.fst i.snd := by
  cases i <;> rename_i j <;> fin_cases j <;> rfl

lemma face_map (f : A → B) (r : Two A) (i : Face) :
    face (map₂ f r) i = f (face r i) := by cases i <;> rfl

lemma faces22 [Add C] (b : A → B → C) (x : Two A) (y : Two B) :
    w22 b x y = faces fun i => b (face x i) (face y i.opp) := rfl

section
variable [AddCommGroup A]
lemma faces_swap (f : Face → A) : faces f = faces (fun i => f i.opp) := by
  unfold faces; apply congrArg; funext; exact add_comm ..

lemma faces_add (f g : Face → A) : faces f + faces g = faces fun i => f i + g i := by
  simp only [faces, sum3]; abel

lemma faces_sub (f g : Face → A) : faces f - faces g = faces fun i => f i - g i := by
  simp only [faces, sum3]; abel

lemma faces_congr {f g : Face → A} (h : ∀ i, f i = g i) : faces f = faces g := by rw [funext h]

lemma faces_congr_sym {f g : Face → A} (h : ∀ i, f i + f i.opp = g i + g i.opp) :
    faces f = faces g :=
  congrArg sum3 (funext fun i => h (.m i))
end

lemma faces_map [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {b : A → B} (h : IsLinearMap ℝ b) (f : Face → A) :
    b (faces f) = faces fun i => b (f i) := by
  simp only [faces, sum3, h.map_add]

lemma face_get [AddCommGroup A] (y : Two A) (i : Face) :
    y.get i.fst i.snd = face y i := by cases i <;> rename_i j <;> fin_cases j <;> rfl

/-- Explicit cyclic expansion using the positively stored pairs. -/
lemma faces_cyc [AddCommGroup A] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → A)
    (hf : ∀ i j k l, f i j k l = -f i j l k) :
    d₃ (fun i => cyc (f i)) =
      faces fun i =>
        f i.fst i.snd i.opp.fst i.opp.snd - f i.snd i.fst i.opp.fst i.opp.snd := by
  change
    f 0 1 2 3 + f 0 2 3 1 + f 0 3 1 2 +
    (f 1 0 3 2 + f 1 3 2 0 + f 1 2 0 3) +
    (f 2 0 1 3 + f 2 1 3 0 + f 2 3 0 1) +
    (f 3 0 2 1 + f 3 2 1 0 + f 3 1 0 2) = _
  rw [hf 1 0, hf 1 3, hf 2 0, hf 2 1, hf 3 0, hf 3 2]
  simp only [faces, sum3]
  abel!

lemma tri_congr {f g : Fin 4 → Fin 4 → Fin 4 → A} (h : ∀ i j k, f i j k = g i j k) :
    tri f = tri g := congrArg tri (by funext; apply h)

lemma tri_map (b : A → B) (f : Fin 4 → Fin 4 → Fin 4 → A) :
    (fun i => b (tri f i)) = tri (fun i j k => b (f i j k)) := by
  funext i; fin_cases i <;> rfl

lemma tri_add [Add A] (f g : Fin 4 → Fin 4 → Fin 4 → A) :
    tri f + tri g = tri (fun i j k => f i j k + g i j k) := by
  funext i; fin_cases i <;> rfl

lemma tri_sub [Sub A] (f g : Fin 4 → Fin 4 → Fin 4 → A) :
    tri f - tri g = tri (fun i j k => f i j k - g i j k) := by
  funext i; fin_cases i <;> rfl

lemma tri_zero [Zero A] : tri (fun _ _ _ => 0) = (0 : Tri A) := by
  funext i; fin_cases i <;> rfl

section
variable [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C]

lemma tri_lin {b : A → B} (h : IsLinearMap ℝ b) (f : Fin 4 → Fin 4 → Fin 4 → A) :
    (fun i => b (cyc f i)) = cyc (fun i j k => b (f i j k)) := by
  unfold cyc; rw [tri_map]; simp only [h.map_add]

lemma faces13 {b : A → B → C} (h : IsBilinearMap ℝ b)
    (a : Frm A) (f : Fin 4 → Fin 4 → Fin 4 → B)
    (hf : ∀ i j k, f i j k = - f i k j) :
    w13 b a (cyc f) =
      faces fun i =>
        b (a i.fst) (f i.snd i.opp.fst i.opp.snd) -
        b (a i.snd) (f i.fst i.opp.fst i.opp.snd) := by
  have he : w13 b a (cyc f) =
      d₃ (fun i => cyc (fun j k l => b (a i) (f j k l))) :=
    congrArg sum4 (funext fun i => congrFun (tri_lin (rgt h (a i)) f) i)
  rw [he]
  exact faces_cyc (fun i j k l => b (a i) (f j k l)) (by
    intro i j k l; rw [hf, (rgt h _).map_neg])

variable {E : Type} [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]

lemma faces112 (b : A → B → C) (c : D → E → B)
    (hb : IsBilinearMap ℝ b) (hc : IsBilinearMap ℝ c)
    (x : Frm A) (y : Frm D) (m : Two E) :
    w13 b x (w12 c y m) =
      faces fun i =>
        b (x i.fst) (c (y i.snd) (face m i.opp)) -
        b (x i.snd) (c (y i.fst) (face m i.opp)) := by
  rw [w12, faces13 hb]
  · simp only [face_get]
  · intro i j k; rw [Two.get_flip, (rgt hc _).map_neg]

lemma get_d₁ (p : Frm (Frm A)) (i j) : (d₁ p).get i j = p i j - p j i :=
  get_two (by intros; rw [neg_sub]) ..

omit [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] in
lemma get_w11 (b : A → B → C) (x : Frm A) (y : Frm B) (i j) :
    (w11 b x y).get i j = b (x i) (y j) - b (x j) (y i) :=
  get_two (by intros; rw [neg_sub]) ..

lemma get_map {b : A → B} (hb : IsLinearMap ℝ b) (x : Two A) (i j) :
    (map₂ b x).get i j = b (x.get i j) := by
  have he : map₂ b x = two (fun i j => b (x.get i j)) := by
    refine Prod.ext (funext ?_) (funext ?_) <;> intro k <;> fin_cases k <;> rfl
  rw [he, get_two]
  intro i j; rw [Two.get_flip, hb.map_neg]
end

/-! ## Exterior derivatives at points -/

section
variable [NormedAddCommGroup A] [NormedSpace ℝ A]

def alt₀ : Frm A →ₗ[ℝ] Frm A := LinearMap.id
def alt₁ : Frm (Frm A) →ₗ[ℝ] Two A := IsLinearMap.mk' d₁ (by poly_fam)
def alt₂ : Frm (Two A) →ₗ[ℝ] Tri A := IsLinearMap.mk' d₂ (by poly_fam)
def alt₃ : Frm (Tri A) →ₗ[ℝ] A := IsLinearMap.mk' d₃ (by poly_fam)

lemma alt₀_eq (x : Frm A) : alt₀ x = x := rfl
lemma alt₁_eq (x : Frm (Frm A)) : alt₁ x = d₁ x := rfl
lemma alt₂_eq (x : Frm (Two A)) : alt₂ x = d₂ x := rfl
lemma alt₃_eq (x : Frm (Tri A)) : alt₃ x = d₃ x := rfl
end

variable {z : V 4}
variable [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

structure HasD (alt : Frm A →ₗ[ℝ] B) (f : V 4 → A) (z : V 4) (df : B) : Prop where
  diff : DifferentiableAt ℝ f z
  val : alt (parts f z) = df

namespace HasD

section
open SmoothBranching.Extensions
variable {alt : Frm A →ₗ[ℝ] B} {f g : V 4 → A} {df dg : B}

lemma add (h : HasD alt f z df) (k : HasD alt g z dg) :
    HasD alt (fun x => f x + g x) z (df + dg) := by
  refine ⟨h.diff.add k.diff, ?_⟩
  rw [← h.val, ← k.val, ← map_add]
  exact congrArg alt (funext fun _ => pd_add h.diff k.diff)

lemma sub (h : HasD alt f z df) (k : HasD alt g z dg) :
    HasD alt (fun x => f x - g x) z (df - dg) := by
  refine ⟨h.diff.sub k.diff, ?_⟩
  rw [← h.val, ← k.val, ← map_sub]
  exact congrArg alt (funext fun _ => pd_sub h.diff k.diff)

lemma smul (h : HasD alt f z df) (c : ℝ) :
    HasD alt (fun x => c • f x) z (c • df) := by
  refine ⟨h.diff.const_smul c, ?_⟩
  rw [← h.val, ← map_smul]
  exact congrArg alt (funext fun _ => pd_const_smul (f := f) c)

lemma congr (h : HasD alt f z df) (e : f =ᶠ[𝓝 z] g) : HasD alt g z df :=
  ⟨h.diff.congr_of_eventuallyEq e.symm, (congrArg alt (funext fun _ => e.symm.pd_eq)).trans h.val⟩

lemma val_eq (h : HasD alt f z df) (e : df = dg) : HasD alt f z dg :=
  e ▸ h
end

lemma parts₀ {f : V 4 → A} (h : DifferentiableAt ℝ f z) :
    HasD alt₀ f z (parts f z) := ⟨h, rfl⟩

/-- Obtaining an exterior derivative after a linear map. -/
lemma linear [FiniteDimensional ℝ A]
    {f : V 4 → A} (h : DifferentiableAt ℝ f z) (alt : Frm B →ₗ[ℝ] C)
    {b : A → B} (hb : IsLinearMap ℝ b) :
    HasD alt (fun x => b (f x)) z (alt (fun i => b (parts f z i))) := by
  let L := hb.mk'.toContinuousLinearMap
  exact ⟨L.differentiableAt.comp z h, congrArg alt (funext fun _ => pd_clm_comp L h)⟩

variable [FiniteDimensional ℝ A]

lemma map1 {f : V 4 → Frm A} {df} (h : HasD alt₁ f z df)
    {b : A → B} (hb : IsLinearMap ℝ b) :
    HasD alt₁ (fun x i => b (f x i)) z (map₂ b df) := by
  have hl : IsLinearMap ℝ (fun a : Frm A => fun i => b (a i)) :=
    ⟨fun _ _ => funext fun _ => hb.map_add ..,
     fun _ _ => funext fun _ => hb.map_smul ..⟩
  apply (linear h.diff alt₁ hl).val_eq
  rw [← h.val]
  refine Two.ext fun i j => ?_
  rw [get_map hb]
  simp only [alt₁_eq]
  rw [get_d₁, get_d₁, hb.map_sub]

lemma map2 {f : V 4 → Two A} {df} (h : HasD alt₂ f z df)
    {b : A → B} (hb : IsLinearMap ℝ b) :
    HasD alt₂ (fun x => map₂ b (f x)) z (fun i => b (df i)) := by
  have hl : IsLinearMap ℝ (map₂ b) := by
    constructor
    · intros; exact Prod.ext (funext fun _ => hb.map_add ..) (funext fun _ => hb.map_add ..)
    · intros; exact Prod.ext (funext fun _ => hb.map_smul ..) (funext fun _ => hb.map_smul ..)
  apply (linear h.diff alt₂ hl).val_eq
  rw [← h.val]
  simp only [alt₂_eq]
  unfold d₂
  rw [tri_lin hb]
  simp only [get_map hb]

variable [FiniteDimensional ℝ B]

lemma bilinear {f : V 4 → A} {g : V 4 → B}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (alt : Frm C →ₗ[ℝ] D) {b : A → B → C} (hb : IsBilinearMap ℝ b) :
    HasD alt (fun x => b (f x) (g x)) z
      (alt (fun i => b (parts f z i) (g z)) + alt (fun i => b (f z) (parts g z i))) := by
  let L := (LinearMap.toContinuousLinearMap.toLinearMap.comp hb.toLinearMap).toContinuousLinearMap
  rw [← map_add]
  exact ⟨(L.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).differentiableAt,
    congrArg alt (funext fun _ => pd_bilinear L hf hg)⟩

variable {b : A → B → C}

lemma wedge01 {f : V 4 → A} {g : V 4 → Frm B} {df dg}
    (hf : HasD alt₀ f z df) (hg : HasD alt₁ g z dg)
    (hb : IsBilinearMap ℝ b) :
    HasD alt₁ (fun x i => b (f x) (g x i)) z
      (w11 b df (g z) + map₂ (b (f z)) dg) := by
  apply (bilinear hf.diff hg.diff alt₁ (bil01 hb)).val_eq
  exact congrArg₂ (· + ·) (congrArg (fun p => w11 b p (g z)) hf.val)
    (by
      rw [← hg.val]
      simp only [alt₁_eq]
      refine Two.ext fun i j => ?_
      rw [get_map (rgt hb _), get_d₁, get_d₁, (rgt hb _).map_sub])

lemma wedge02 {f : V 4 → A} {g : V 4 → Two B} {df dg}
    (hf : HasD alt₀ f z df) (hg : HasD alt₂ g z dg)
    (hb : IsBilinearMap ℝ b) :
    HasD alt₂ (fun x => map₂ (b (f x)) (g x)) z
      (w12 b df (g z) + fun i => b (f z) (dg i)) := by
  apply (bilinear hf.diff hg.diff alt₂ (bil02 hb)).val_eq
  rw [← hf.val, ← hg.val]
  simp only [alt₀_eq, alt₂_eq, d₂, w12, get_map (rgt hb _)]
  rw [tri_lin (rgt hb _)]

lemma wedge03 {f : V 4 → A} {g : V 4 → Tri B} {df dg}
    (hf : HasD alt₀ f z df) (hg : HasD alt₃ g z dg)
    (hb : IsBilinearMap ℝ b) :
    HasD alt₃ (fun x i => b (f x) (g x i)) z
      (w13 b df (g z) + b (f z) dg) := by
  apply (bilinear hf.diff hg.diff alt₃ (bil01 hb)).val_eq
  rw [← hf.val, ← hg.val]
  simp only [alt₀_eq, alt₃_eq, d₃, w13, sum4, (rgt hb _).map_add]

lemma wedge11 {f : V 4 → Frm A} {g : V 4 → Frm B} {df dg}
    (hf : HasD alt₁ f z df) (hg : HasD alt₁ g z dg)
    (hb : IsBilinearMap ℝ b) :
    HasD alt₂ (fun x => w11 b (f x) (g x)) z
      (w21 b df (g z) - w12 b (f z) dg) := by
  apply (bilinear hf.diff hg.diff alt₂ (bil11 hb)).val_eq
  rw [← hf.val, ← hg.val]
  simp only [alt₁_eq, alt₂_eq, d₂, w21, w12, cyc, tri_add, tri_sub]
  apply tri_congr; intros
  simp only [get_w11, get_d₁, (lft hb _).map_sub, (rgt hb _).map_sub]
  abel

lemma wedge12 {f : V 4 → Frm A} {g : V 4 → Two B} {df dg}
    (hf : HasD alt₁ f z df) (hg : HasD alt₂ g z dg)
    (hb : IsBilinearMap ℝ b) :
    HasD alt₃ (fun x => w12 b (f x) (g x)) z
      (w22 b df (g z) - w13 b (f z) dg) := by
  apply (bilinear hf.diff hg.diff alt₃ (bil12 hb)).val_eq
  rw [← hf.val, ← hg.val]
  simp only [alt₁_eq, alt₂_eq, alt₃_eq, w12, d₂]
  rw [faces_cyc, faces_cyc, faces22, faces13 hb, faces_add, faces_sub]
  · apply faces_congr
    intro i
    rw [face_get, d₁, face_two, (lft hb _).map_sub]
    abel
  · intros; exact Two.get_flip ..
  · intros; rw [Two.get_flip, (rgt hb _).map_neg]
  · intros; rw [Two.get_flip, (rgt hb _).map_neg]

lemma square {f : V 4 → Frm A} {df} (hf : HasD alt₁ f z df)
    {b : A → A → C} (hb : IsBilinearMap ℝ b) (hs : ∀ x y, b x y = -b y x) :
    HasD alt₂ (fun z => two (fun i j => b (f z i) (f z j))) z (-w12 b (f z) df) := by
  let q (z) := two (fun i j => b (f z i) (f z j))
  have hd (x) : w11 b (f x) (f x) = (2:ℝ) • q x := by
    have h (a c) : b a c - b c a = b a c + b a c := by rw [hs c, sub_neg_eq_add]
    rw [two_smul]
    exact Prod.ext (funext fun _ => h ..) (funext (by intro i; fin_cases i <;> exact h ..))
  have he : w21 b df (f z) = -w12 b (f z) df := by
    rw [← add_eq_zero_iff_eq_neg, w21, w12, ← tri_zero, cyc, cyc, tri_add]
    refine tri_congr fun i j k => ?_
    rw [hs _ (f z i), hs _ (f z j), hs _ (f z k)]
    abel
  have h := (hf.wedge11 hf hb).smul (2:ℝ)⁻¹
  rw [he, sub_eq_add_neg, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero] at h
  exact h.congr (Eventually.of_forall fun x => by dsimp only; rw [hd, inv_smul_smul₀ two_ne_zero])

/-! ## d² -/

omit [FiniteDimensional ℝ A] in
lemma sym {f : V 4 → A} (hf : ContDiffAt ℝ 2 f z) (i j) :
    parts (parts f) z i j = parts (parts f) z j i := by
  have h := (cd_parts (k := 1) hf).differentiableAt one_ne_zero
  have e (i j) : parts (parts f) z i j = pd i (pd j f) z :=
    (pd_clm_comp (i := i) (ContinuousLinearMap.proj j) h).symm
  rw [e, e, pd_comm hf]

omit [FiniteDimensional ℝ A] in
lemma dd0 {f : V 4 → A} (hf : ContDiffAt ℝ 2 f z) :
    HasD alt₁ (parts f) z 0 := by
  refine ⟨(cd_parts (k := 1) hf).differentiableAt one_ne_zero, ?_⟩
  let p := parts (parts f) z
  have h (i j) : p i j - p j i = 0 := sub_eq_zero.mpr (sym hf i j)
  exact Prod.ext (funext fun _ => h ..) (funext (by intro i; fin_cases i <;> exact h ..))

lemma dd1 {f : V 4 → Frm A} (hf : ContDiffAt ℝ 2 f z) :
    HasD alt₂ (fun x => d₁ (parts f x)) z 0 := by
  have h := (cd_parts (k := 1) hf).differentiableAt one_ne_zero
  apply (linear h alt₂ (plin% d₁)).val_eq
  rw [alt₂_eq, d₂, cyc, ← tri_zero]
  refine tri_congr fun i j k => ?_
  rw [get_d₁, get_d₁, get_d₁, sym hf i j, sym hf j k, sym hf k i]
  abel

lemma dd2 {f : V 4 → Two A} (hf : ContDiffAt ℝ 2 f z) :
    HasD alt₃ (fun x => d₂ (parts f x)) z 0 := by
  have h := (cd_parts (k := 1) hf).differentiableAt one_ne_zero
  apply (linear h alt₃ (plin% d₂)).val_eq
  simp only [alt₃_eq, d₂]
  rw [faces_cyc]
  · have e : faces (fun _ => (0:A)) = 0 := by simp [faces, sum3]
    rw [← e]
    apply faces_congr
    intro i; rw [sym hf, sub_self]
  · intros; exact Two.get_flip ..

end HasD

end FormCalc

end
end

/-!
# Naturality and associativity of form products

Concrete array realization. Includes rank-one induction and product
rules on rank-one forms (`rank1` for one- or three-forms, `rank2`
for two-forms).
-/

@[expose] public section
noncomputable section

variable {A B C : Type}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
  {b : A → B → C}

namespace FormCalc

lemma bil13 (h : IsBilinearMap ℝ b) : IsBilinearMap ℝ (w13 b) := by
  poly_fam <;> (intros; first | apply lft_comp h | apply rgt_comp h) <;> poly_fam

lemma bil22 (h : IsBilinearMap ℝ b) : IsBilinearMap ℝ (w22 b) := by
  poly_fam <;> (intros; first | apply lft_comp h | apply rgt_comp h) <;> poly_fam

/-! ## Rank-one forms -/

def rank1 (f : Frm ℝ) (x : A) : Frm A := fun i => f i • x

def rank2 (f : Two ℝ) (x : A) : Two A := map₂ (fun t => t • x) f

lemma get_rank2 (f : Two ℝ) (x : A) (i j) :
    (rank2 f x).get i j = f.get i j • x :=
  get_map (plin% (fun t : ℝ => t • x)) ..

lemma rank1_ind {P : Frm A → Prop}
    (atom : ∀ f x, P (rank1 f x)) (add : ∀ x y, P x → P y → P (x+y))
    (a : Frm A) : P a := by
  let g (i : Fin 4) := rank1 (fun j => if j = i then 1 else 0) (a i)
  have h : a = sum4 g := by
    funext j
    simp [sum4_eq, g, rank1]
  rw [h]
  exact add _ _ (add _ _ (add _ _ (atom ..) (atom ..)) (atom ..)) (atom ..)

lemma rank2_ind {P : Two A → Prop}
    (atom : ∀ f x, P (rank2 f x)) (add : ∀ x y, P x → P y → P (x+y))
    (a : Two A) : P a := by
  let δ (i j : Fin 3) : ℝ := if j = i then 1 else 0
  let g (i) := rank2 (δ i, 0) (a.1 i) + rank2 (0, δ i) (a.2 i)
  have h : a = sum3 g := by
    refine Prod.ext (funext ?_) (funext ?_) <;>
      simp [Prod.fst_sum, Prod.snd_sum, sum3_eq, g, rank2, map₂, δ]
  rw [h]
  have p (i) : P (g i) := add _ _ (atom ..) (atom ..)
  exact add _ _ (add _ _ (p _) (p _)) (p _)

section
variable (P : Mat 4 4)

lemma push_rank1 (f : Frm ℝ) (x : A) :
    push P (rank1 f x) = rank1 (push P f) x := by
  funext i
  simp only [rank1, push, sum4, smul_eq_mul, add_smul, mul_smul]

lemma pull₁_rank1 (f : Frm ℝ) (x : A) :
    pull₁ P (rank1 f x) = rank1 (pull₁ P f) x := push_rank1 _ _ _

lemma pull₃_rank1 (f : Tri ℝ) (x : A) :
    pull₃ P (rank1 f x) = rank1 (pull₃ P f) x := push_rank1 _ _ _

lemma pull₂_rank2 (f : Two ℝ) (x : A) :
    pull₂ P (rank2 f x) = rank2 (pull₂ P f) x := by
  refine Two.ext fun i j => ?_
  simp only [pull₂_get, sum4_eq, get_rank2, smul_eq_mul, Finset.sum_smul, mul_smul]
end

section
variable (h : IsBilinearMap ℝ b)
include h

lemma w11_rank (f g : Frm ℝ) (x : A) (y : B) :
    w11 b (rank1 f x) (rank1 g y) =
      rank2 (w11 (·*·) f g) (b x y) := by
  refine Two.ext fun i j => ?_
  simp only [get_rank2, get_w11, rank1, h.smul_left, h.smul_right, sub_smul, mul_smul]

lemma w12_rank (f : Frm ℝ) (g : Two ℝ) (x : A) (y : B) :
    w12 b (rank1 f x) (rank2 g y) =
      rank1 (w12 (·*·) f g) (b x y) := by
  simp only [w12, rank1, cyc, get_rank2, h.smul_left, h.smul_right]
  unfold rank1
  rw [tri_map (fun t : ℝ => t • b x y)]
  simp only [add_smul, mul_smul]

lemma w13_rank (f g : Frm ℝ) (x : A) (y : B) :
    w13 b (rank1 f x) (rank1 g y) =
      w13 (·*·) f g • b x y := by
  simp only [w13, sum4, rank1, h.smul_left, h.smul_right, add_smul, mul_smul]

lemma w22_rank (f g : Two ℝ) (x : A) (y : B) :
    w22 b (rank2 f x) (rank2 g y) =
      w22 (·*·) f g • b x y := by
  simp only [w22, sum3, rank2, map₂, h.smul_left, h.smul_right, add_smul, mul_smul]

end

/-! ## Naturality -/

section
open scoped VRing
variable (P : Mat 4 4)

private lemma det_explicit :
    P.det = sum4 fun i => P 0 i * adj P i 0 := by
  have h := congrArg (fun m => m 0 0) (Matrix.mul_adjugate P)
  simpa [Matrix.mul_apply, sum4_eq, adj_eq] using h.symm

private lemma scalar11 (f g : Frm ℝ) :
    w11 (·*·) (pull₁ P f) (pull₁ P g) = pull₂ P (w11 (·*·) f g) := by vring

private lemma scalar12 (f : Frm ℝ) (g : Two ℝ) :
    w12 (·*·) (pull₁ P f) (pull₂ P g) = pull₃ P (w12 (·*·) f g) := by
  rw [pull₃, adj_eq]
  vring

private lemma scalar13 (f g : Frm ℝ) :
    w13 (·*·) (pull₁ P f) (pull₃ P g) = P.det * w13 (·*·) f g := by
  have h (u : Frm ℝ) : w13 (·*·) (pull₁ P f) u = w13 (·*·) f (push P u) := by vring
  rw [h, pull₃, ← push_mul, Matrix.mul_adjugate, push_smul, push_one]
  exact (plin% (w13 (·*·) f)).map_smul _ _

private lemma scalar22 (f g : Two ℝ) :
    w22 (·*·) (pull₂ P f) (pull₂ P g) = P.det * w22 (·*·) f g := by
  rw [det_explicit]
  vring

end
private lemma lift_rank
    {X Y I J : Type} {rx : I → X → A} {ry : J → Y → B}
    (ix : ∀ {P : A → Prop}, (∀ i x, P (rx i x)) → (∀ v w, P v → P w → P (v+w)) → ∀ a, P a)
    (iy : ∀ {P : B → Prop}, (∀ j y, P (ry j y)) → (∀ v w, P v → P w → P (v+w)) → ∀ a, P a)
    {p : A → A} {q : B → B} {r : C → C}
    (h : IsBilinearMap ℝ b) (hp : IsLinearMap ℝ p) (hq : IsLinearMap ℝ q) (hr : IsLinearMap ℝ r)
    (hxy : ∀ i x j y, b (p (rx i x)) (q (ry j y)) = r (b (rx i x) (ry j y))) :
    ∀ x y, b (p x) (q y) = r (b x y) := by
  refine ix (fun i x => iy (hxy i x) ?_) ?_
  · intro v w hv hw; rw [hq.map_add, h.add_right, h.add_right, hr.map_add, hv, hw]
  · intro v w hv hw y; rw [hp.map_add, h.add_left, h.add_left, hr.map_add, hv, hw]

end FormCalc
open FormCalc

section
variable (P : Mat 4 4) (h : IsBilinearMap ℝ b)
include h

lemma w11_pull :
    ∀ x y, w11 b (pull₁ P x) (pull₁ P y) = pull₂ P (w11 b x y) := by
  refine lift_rank rank1_ind rank1_ind (bil11 h) (by poly_fam) (by poly_fam) (by poly_fam) ?_
  intros
  rw [pull₁_rank1, pull₁_rank1, w11_rank h, scalar11, w11_rank h, pull₂_rank2]

lemma w12_pull :
    ∀ x y, w12 b (pull₁ P x) (pull₂ P y) = pull₃ P (w12 b x y) := by
  refine lift_rank rank1_ind rank2_ind (bil12 h) (by poly_fam) (by poly_fam) (by poly_fam) ?_
  intros
  rw [pull₁_rank1, pull₂_rank2, w12_rank h, scalar12, w12_rank h, pull₃_rank1]

lemma w13_pull :
    ∀ x y, w13 b (pull₁ P x) (pull₃ P y) = P.det • w13 b x y := by
  refine lift_rank rank1_ind rank1_ind (bil13 h) (by poly_fam) (by poly_fam) (by poly_fam) ?_
  intros
  rw [pull₁_rank1, pull₃_rank1, w13_rank h, scalar13, w13_rank h, mul_smul]

lemma w22_pull :
    ∀ x y, w22 b (pull₂ P x) (pull₂ P y) = P.det • w22 b x y := by
  refine lift_rank rank2_ind rank2_ind (bil22 h) (by poly_fam) (by poly_fam) (by poly_fam) ?_
  intros
  rw [pull₂_rank2, pull₂_rank2, w22_rank h, scalar22, w22_rank h, mul_smul]

end

/-! ## Reassociation -/

variable {D E F : Type}
  [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

omit [AddCommGroup B] [Module ℝ B] in
lemma w12_rotate {f : A → D → F} {g : B → C → D} {h : C → E → F} {k : A → B → E}
    (hf : IsBilinearMap ℝ f) (hh : IsBilinearMap ℝ h)
    (rel : ∀ a p c, f a (g p c) = h c (k a p)) (x : Frm A) (y : Frm B) (z : Frm C) :
    w12 f x (w11 g y z) = w12 h z (w11 k x y) := by
  simp only [w12, get_w11, (rgt hf _).map_sub, (rgt hh _).map_sub, rel, cyc]
  apply tri_congr
  intros
  abel

lemma w22_assoc {f : D → C → F} {g : A → B → D} {h : A → E → F} {k : B → C → E}
    (hf : IsBilinearMap ℝ f) (hh : IsBilinearMap ℝ h) (hk : IsBilinearMap ℝ k)
    (rel : ∀ a p c, f (g a p) c = h a (k p c)) (x : Frm A) (y : Frm B) (z : Two C) :
    w22 f (w11 g x y) z = w13 h x (w12 k y z) := by
  rw [faces22, faces112 _ _ hh hk]
  simp only [w11, face_two, (lft hf _).map_sub, rel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
