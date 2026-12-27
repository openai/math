module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections

/-!
Čech units cocycles in lands. Lightweight definitions;
`InkPic` uses geometry to show this presentation computes the Picard group.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon.Land

variable {X Y Z V W X' Y' : Land} {f : X ⟶ Y} {g : X' ⟶ Y'}

def Arrow.resUnit (a : X ⟶ Y) : Y.Secˣ →* X.Secˣ :=
  Units.map a.res.toMonoidHom

@[simp] lemma coe_resUnit (a : X ⟶ Y) (u : Y.Secˣ) :
    (a.resUnit u : X.Sec) = a.res u := rfl

@[simp] lemma id_resUnit (u : X.Secˣ) : (𝟙 X : X ⟶ X).resUnit u = u :=
  Units.ext (id_res_apply _)

@[simp] lemma comp_resUnit (a : X ⟶ Y) (b : Y ⟶ Z) (u : Z.Secˣ) :
    (a ≫ b).resUnit u = a.resUnit (b.resUnit u) :=
  Units.ext (comp_res_apply ..)

/-- Single-arrow étale cover. -/
structure EtCov (f : X ⟶ Y) : Prop where
  et : Et f
  surj : Function.Surjective f

lemma EtCov.comp (h : EtCov f) {v : Y ⟶ Z} (k : EtCov v) : EtCov (f ≫ v) :=
  ⟨h.et.comp k.et, k.surj.comp h.surj⟩

lemma EtCov.bc (h : EtCov f) {a : X' ⟶ X} {b : Y' ⟶ Y} (hp : PB a g f b) :
    EtCov g := by
  refine ⟨h.et.bc hp, fun y => ?_⟩
  obtain ⟨x, hx⟩ := h.surj (b y)
  obtain ⟨z, -, hz⟩ := hp.exists_pt x y hx
  exact ⟨z, hz⟩

/-- Čech units cocycle. Convention: `app a b` corresponds to frame(a)/frame(b). -/
structure Ink (f : X ⟶ Y) where
  app {V : Land} (a b : V ⟶ X) (h : a ≫ f = b ≫ f) : V.Secˣ
  naturality {V W : Land} (i : W ⟶ V) (a b : V ⟶ X) (h : a ≫ f = b ≫ f) :
    i.resUnit (app a b h) = app (i ≫ a) (i ≫ b) (by rw [Category.assoc, Category.assoc, h])
  cocycle {V : Land} (a b c : V ⟶ X) (h : a ≫ f = b ≫ f) (k : b ≫ f = c ≫ f) :
    app a b h * app b c k = app a c (h.trans k)

namespace Ink

@[ext] lemma ext {p q : Ink f}
    (h : ∀ {V : Land} (a b : V ⟶ X) (e : a ≫ f = b ≫ f), p.app a b e = q.app a b e) :
    p = q := by
  cases p; cases q
  congr; funext; apply h

instance : Zero (Ink f) :=
  ⟨⟨fun _ _ _ => 1, fun _ _ _ _ => map_one _, fun _ _ _ _ _ => one_mul _⟩⟩

instance : Add (Ink f) :=
  ⟨fun p q => {
    app a b h := p.app a b h * q.app a b h
    naturality _ _ _ _ := by rw [map_mul, naturality, naturality]
    cocycle _ _ _ _ _ := by rw [mul_mul_mul_comm, cocycle, cocycle] }⟩

instance : Neg (Ink f) :=
  ⟨fun p => {
    app a b h := (p.app a b h)⁻¹
    naturality _ _ _ _ := by rw [map_inv, naturality]
    cocycle _ _ _ _ _ := by rw [← mul_inv, cocycle] }⟩

instance : AddCommGroup (Ink f) where
  zero_add p := ext fun a b h => one_mul (p.app a b h)
  add_zero p := ext fun a b h => mul_one (p.app a b h)
  add_assoc p q r := ext fun a b h => mul_assoc (p.app a b h) (q.app a b h) (r.app a b h)
  add_comm p q := ext fun a b h => mul_comm (p.app a b h) (q.app a b h)
  neg_add_cancel p := ext fun a b h => inv_mul_cancel (p.app a b h)
  nsmul := nsmulRec
  zsmul := zsmulRec

variable (p q : Ink f) (a b : V ⟶ X) (h : a ≫ f = b ≫ f)

@[simp] lemma app_self : p.app a a rfl = 1 :=
  mul_right_cancel ((p.cocycle a a a rfl rfl).trans (one_mul _).symm)

@[simp] lemma zero_app : (0 : Ink f).app a b h = 1 := rfl
@[simp] lemma add_app : (p + q).app a b h = p.app a b h * q.app a b h := rfl
@[simp] lemma neg_app : (-p).app a b h = (p.app a b h)⁻¹ := rfl

@[simp] lemma sub_app : (p - q).app a b h = p.app a b h / q.app a b h := by
  rw [sub_eq_add_neg, add_app, neg_app, div_eq_mul_inv]

@[simp] lemma nsmul_app (n : ℕ) : (n • p).app a b h = (p.app a b h) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_app, ih, pow_succ]

/-- Coboundary. -/
def δ (f : X ⟶ Y) (u : X.Secˣ) : Ink f where
  app a b _ := a.resUnit u / b.resUnit u
  naturality _ _ _ _ := by rw [map_div, comp_resUnit, comp_resUnit]
  cocycle _ _ _ _ _ := div_mul_div_cancel ..

@[simp] lemma δ_app (u : X.Secˣ) :
    (δ f u).app a b h = a.resUnit u / b.resUnit u := rfl

lemma restrict_w {i : X' ⟶ X} {j : Y' ⟶ Y} (e : i ≫ f = g ≫ j)
    {a b : V ⟶ X'} (h : a ≫ g = b ≫ g) :
    (a ≫ i) ≫ f = (b ≫ i) ≫ f := by
  rw [Category.assoc, Category.assoc, e, ← Category.assoc, h, Category.assoc]

/-- Restrict along a square. -/
def restrict (i : X' ⟶ X) (j : Y' ⟶ Y) (e : i ≫ f = g ≫ j) : Ink f →+ Ink g where
  toFun p := {
    app a b h := p.app (a ≫ i) (b ≫ i) (restrict_w e h)
    naturality _ _ _ _ := p.naturality ..
    cocycle _ _ _ _ _ := p.cocycle .. }
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma restrict_app (i : X' ⟶ X) (j : Y' ⟶ Y) (e : i ≫ f = g ≫ j)
    (a b : V ⟶ X') (h : a ≫ g = b ≫ g) :
    (restrict i j e p).app a b h = p.app (a ≫ i) (b ≫ i) (restrict_w e h) := rfl

lemma restrict_δ (i : X' ⟶ X) (j : Y' ⟶ Y) (e : i ≫ f = g ≫ j) (u : X.Secˣ) :
    restrict i j e (δ f u) = δ g (i.resUnit u) :=
  ext fun _ _ _ => by simp

/-! ### Universal property

Any additive group enjoying this presentation is uniquely identified upon matching
cocycle classes (by passing to common refinements).
-/

structure Presentation (Y : Land) (H : Type*) [AddCommGroup H] where
  val {X : Land} {f : X ⟶ Y} : EtCov f → (Ink f →+ H)
  refine {X X' : Land} {f : X ⟶ Y} {g : X' ⟶ Y} (hf : EtCov f) (hg : EtCov g)
    (i : X' ⟶ X) (e : i ≫ f = g) (p : Ink f) :
    val hg (restrict i (𝟙 Y) (show i ≫ f = g ≫ 𝟙 Y from e) p) = val hf p
  exact {X : Land} {f : X ⟶ Y} (hf : EtCov f) (p : Ink f) :
    val hf p = 0 ↔ ∃ u, δ f u = p
  surj (a : H) : ∃ (X : Land) (f : X ⟶ Y) (hf : EtCov f) (p : Ink f), val hf p = a

namespace Presentation
variable {H K : Type*} [AddCommGroup H] [AddCommGroup K]
variable {P : Presentation Y H} {Q : Presentation Y K} {x y : H} {s t : K}

def Joint (P : Presentation Y H) (Q : Presentation Y K) (x : H) (s : K) : Prop :=
  ∃ (X : Land) (f : X ⟶ Y) (hf : EtCov f) (p : Ink f), P.val hf p = x ∧ Q.val hf p = s

lemma Joint.flip (h : P.Joint Q x s) : Q.Joint P s x :=
  let ⟨_, _, hf, p, hx, hs⟩ := h; ⟨_, _, hf, p, hs, hx⟩

lemma Joint.sub (h : P.Joint Q x s) (k : P.Joint Q y t) : P.Joint Q (x - y) (s - t) := by
  obtain ⟨X, f, hf, p, rfl, rfl⟩ := h
  obtain ⟨Z, v, hv, q, rfl, rfl⟩ := k
  obtain ⟨W, i, j, hp⟩ := hf.et.ft.pb v
  refine ⟨W, j ≫ v, (hf.bc hp).comp hv,
    restrict i (𝟙 Y) hp.w p - restrict j (𝟙 Y) rfl q, ?_, ?_⟩
  · rw [map_sub, P.refine hf _ _ hp.w, P.refine hv _ j rfl]
  · rw [map_sub, Q.refine hf _ _ hp.w, Q.refine hv _ j rfl]

lemma Joint.unique (h : P.Joint Q x s) (k : P.Joint Q x t) : s = t := by
  obtain ⟨_, _, hf, p, hx, hs⟩ := h.sub k
  rw [← sub_eq_zero, ← hs, Q.exact, ← P.exact hf, hx, sub_self]

variable (P Q)

lemma exists_joint (x : H) : ∃ s, P.Joint Q x s :=
  let ⟨_, _, hf, p, hx⟩ := P.surj x; ⟨_, _, _, hf, p, hx, rfl⟩

lemma compare : ∃ e : H ≃+ K, ∀ {X : Land} {f : X ⟶ Y} (hf : EtCov f) (p : Ink f),
    e (P.val hf p) = Q.val hf p := by
  choose u hu using P.exists_joint Q
  choose v hv using Q.exists_joint P
  exact ⟨{
    toFun := u
    invFun := v
    left_inv := fun x => (hv _).unique (hu x).flip
    right_inv := fun x => (hu _).unique (hv x).flip
    map_add' := fun x y => by
      rw [← sub_eq_iff_eq_add]
      apply Joint.unique _ (hu x)
      simpa using (hu (x+y)).sub (hu y) },
    fun hf p => (hu _).unique ⟨_, _, hf, p, rfl, rfl⟩⟩

end Presentation
end Ink
end BSD.Moon.Land

end OAI.NumberTheory.BirchSwinnertonDyer
