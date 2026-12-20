module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Anchors
public import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.Render
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.RenderAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.API

/-!
# Relating a carpet to anchor cuts

For the expression studio. Used when the abstract cuts of the carpet
are a restricted system of cuts on expressions. Also, given a carpet
realization we obtain such a view (which is exact).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet
open Sheet Coh OAI.NumberTheory.BSD.RADCOM.Log OAI.NumberTheory.HeckeWeil.AR
variable {I : Type 1} {W V : Coh}

/-- Map from carpet cuts to anchor cuts, preserving degrees on regular
cuts. -/
structure View (P : Carpet (studio I)) (A : W.Anchors I) where
  cut {x : Expr I} : P.Cut x → W.G.Cut
  le {x} (u : P.Cut x) : cut u ≤ A.top x
  top (x) : cut (⊤ : P.Cut x) = A.top x
  bot (x) : cut (⊥ : P.Cut x) = ⊥
  inf {x} (u v : P.Cut x) : cut (u ⊓ v) = cut u ⊓ cut v
  sup {x} (u v : P.Cut x) : cut (u ⊔ v) = cut u ⊔ cut v
  map {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) (u) : cut (P.map f u) = (A.arr f).map (cut u)
  comap {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) (u) : cut (P.comap f u) = (A.arr f).comap (cut u)
  right {x} (u : P.Cut x) (y) : cut (P.right u y) = cut u * A.top y
  len_cut {x} (u : P.Cut x) : len (cut u) = len u
  reg {x} {u : P.Cut x} : P.Reg u → W.Reg (A.bun x) (cut u)
  deg {x} {u : P.Cut x} : P.Reg u → W.deg (A.bun x) (cut u) = P.deg u

/-- Map other direction. -/
structure Paint (P : Carpet (studio I)) (A : W.Anchors I) where
  cut (x : Expr I) : W.G.Cut → P.Cut x
  top (x) : cut x (A.top x) = ⊤
  bot (x) : cut x ⊥ = ⊥
  inf {x U V} : U ≤ A.top x → V ≤ A.top x →
    cut x (U ⊓ V) = cut x U ⊓ cut x V
  sup {x U V} : U ≤ A.top x → V ≤ A.top x →
    cut x (U ⊔ V) = cut x U ⊔ cut x V
  map {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) {U} : U ≤ A.top x →
    cut y ((A.arr f).map U) = P.map f (cut x U)
  comap {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) {U} : U ≤ A.top y →
    cut x ((A.arr f).comap U) = P.comap f (cut y U)
  right {x U} (y) : U ≤ A.top x → cut (x * y) (U * A.top y) = P.right (cut x U) y
  len_cut {x U} : U ≤ A.top x → len (cut x U) = len U
  reg {x U} : W.Reg (A.bun x) U → P.Reg (cut x U)
  deg {x U} : W.Reg (A.bun x) U → P.deg (cut x U) = W.deg (A.bun x) U

variable {P : Carpet (studio I)} {A : W.Anchors I} {B : V.Anchors I}

def Paint.comparison (p : P.Paint A) (v : P.View B) : Comparison A B where
  cut x U := v.cut (p.cut x U)
  le _ := v.le _
  top x := by rw [p.top, v.top]
  bot x := by rw [p.bot, v.bot]
  inf h k := by rw [p.inf h k, v.inf]
  sup h k := by rw [p.sup h k, v.sup]
  map f _ h := by rw [p.map _ h, v.map]
  comap f _ h := by rw [p.comap _ h, v.comap]
  right y h := by rw [p.right y h, v.right]
  len_cut h := by rw [v.len_cut, p.len_cut h]
  reg h := v.reg (p.reg h)
  deg h := by rw [v.deg (p.reg h), p.deg h]

namespace View

def push (v : P.View A) (c : Comparison A B) : P.View B where
  cut {x} u := c.cut x (v.cut u)
  le u := c.le (v.le u)
  top x := by rw [v.top, c.top]
  bot x := by rw [v.bot, c.bot]
  inf u w := by rw [v.inf, c.inf (v.le u) (v.le w)]
  sup u w := by rw [v.sup, c.sup (v.le u) (v.le w)]
  map f u := by rw [v.map, c.map _ (v.le u)]
  comap f u := by rw [v.comap, c.comap _ (v.le u)]
  right u y := by rw [v.right, c.right _ (v.le u)]
  len_cut u := by rw [c.len_cut (v.le u), v.len_cut]
  reg h := c.reg (v.reg h)
  deg h := by rw [c.deg (v.reg h), v.deg h]

variable (v : P.View A) {x y : Expr I}

lemma gap_cut (u w : P.Cut x) : gap (v.cut u) (v.cut w) = gap u w := by
  rw [gap_eq, ← v.inf, v.len_cut, v.len_cut, ← gap_eq]

lemma dist_cut (u w : P.Cut x) : dist (v.cut u) (v.cut w) = dist u w := by
  rw [Cut.dist_eq, dist_eq_d1]; simp [d1,v.gap_cut]

lemma injective : Function.Injective (v.cut (x := x)) := by
  intro u w h
  rwa [← dist_eq_zero, ← v.dist_cut, dist_eq_zero]

lemma cut_le_cut (u w : P.Cut x) : v.cut u ≤ v.cut w ↔ u ≤ w := by
  rw [← sup_eq_right, ← v.sup, v.injective.eq_iff, sup_eq_right]

lemma left [W.Strict] (x) (u : P.Cut y) : v.cut (P.left x u) = A.top x * v.cut u := by
  have eq : A.arr ((studio I).braid y x) = (A.host y).swap (A.host x) := by
    simp [A.arr_eq, A.host_eq]
  rw [Carpet.left, v.map, v.right, eq, Ob.map_swap_mul (v.le _) le_rfl]

lemma box [W.Strict] (u : P.Cut x) (w : P.Cut y) :
    v.cut (P.box u w) = v.cut u * v.cut w := by
  rw [Carpet.box, v.inf, v.right, v.left, Cut.exchange (v.le _) (v.le _)]

section
variable [W.Strict]

lemma graph (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    v.cut (P.graph f) = (A.arr f).graph := by
  rw [Carpet.graph, v.map, v.top, Arr.graph, Arr.im, A.arr_eq, A.arr_eq, Anchors.top, A.host_eq]
  simp

lemma plus (u : P.Cut x) (w : P.Cut y) :
    v.cut (P.plus u w) = (A.host x).box (A.host y) (v.cut u) (v.cut w) := by
  rw [Carpet.plus, Carpet.block, v.sup, v.map, v.map, A.arr_eq, A.arr_eq]
  simp [A.host_eq, Ob.box]

end

include v in
lemma rk (x) : P.rk x = W.r (A.bun x) := by
  rw [Carpet.rk, ← v.len_cut, v.top]
  rfl

include v in
lemma total (x) : P.total x = W.d (A.bun x) := by
  have h : P.Reg (⊤ : P.Cut x) := (P.full x).top
  rw [Carpet.total, ← v.deg h, v.top, Anchors.top, Anchors.host, W.deg_full]

def back (x : Expr I) : W.G.Cut → P.Cut x := Function.invFun v.cut

lemma back_cut (u : P.Cut x) : v.back x (v.cut u) = u :=
  Function.leftInverse_invFun v.injective u

structure Exact : Prop where
  surj {x : Expr I} {U} : U ≤ A.top x → ∃ u : P.Cut x, v.cut u = U
  reg {x : Expr I} (u : P.Cut x) : W.Reg (A.bun x) (v.cut u) → P.Reg u

namespace Exact

variable {v}

lemma cut_back (h : v.Exact) {U} (hu : U ≤ A.top x) : v.cut (v.back x U) = U := by
  obtain ⟨u,rfl⟩ := h.surj hu
  rw [v.back_cut]

lemma reg_back (h : v.Exact) {U} (hu : W.Reg (A.bun x) U) : P.Reg (v.back x U) :=
  h.reg _ (by rw [h.cut_back hu.le]; exact hu)

def paint (h : v.Exact) : P.Paint A where
  cut := v.back
  top x := by rw [← v.top x, v.back_cut]
  bot x := by rw [← v.bot x, v.back_cut]
  inf hu hw := by
    obtain ⟨u,rfl⟩ := h.surj hu
    obtain ⟨w,rfl⟩ := h.surj hw
    rw [← v.inf, v.back_cut, v.back_cut, v.back_cut]
  sup hu hw := by
    obtain ⟨u,rfl⟩ := h.surj hu
    obtain ⟨w,rfl⟩ := h.surj hw
    rw [← v.sup, v.back_cut, v.back_cut, v.back_cut]
  map f _ hu := by
    obtain ⟨u,rfl⟩ := h.surj hu
    rw [← v.map, v.back_cut, v.back_cut]
  comap f _ hu := by
    obtain ⟨u,rfl⟩ := h.surj hu
    rw [← v.comap, v.back_cut, v.back_cut]
  right y hu := by
    obtain ⟨u,rfl⟩ := h.surj hu
    rw [← v.right, v.back_cut, v.back_cut]
  len_cut hu := by rw [← v.len_cut, h.cut_back hu]
  reg := h.reg_back
  deg hu := by rw [← v.deg (h.reg_back hu), h.cut_back hu.le]

end Exact
end View

namespace Realization
variable (R : P.Realization W)

def anchors : W.Anchors I where
  val := R.colors
  ok := R.bundle_colors

lemma anchors_bun (x : Expr I) : R.anchors.bun x = R.bun (R.mark x) := (R.bun_mark x).symm
lemma anchors_host (x : Expr I) : R.anchors.host x = R.ob (R.mark x) := by
  rw [Anchors.host, R.anchors_bun, R.eta]
lemma anchors_top (x : Expr I) : R.anchors.top x = (R.ob (R.mark x)).full := by
  rw [Anchors.top, R.anchors_host]

variable [W.Strict]

lemma anchors_arr {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    R.anchors.arr f = R.arr (R.mark x) (R.mark y) f := by
  have e : R.anchors.fiber = R.hosts := funext fun i => R.eta_colors i
  rw [R.anchors.arr_eq, R.arr_mark, e]

def view : P.View R.anchors where
  cut {x} := R.cut (R.mark x)
  le u := by rw [R.anchors_top]; exact R.cut_le ..
  top x := by rw [R.anchors_top, R.cut_top]
  bot x := by exact R.cut_bot _
  inf u w := by exact R.cut_inf _ u w
  sup u w := by exact R.cut_sup _ u w
  map f u := by rw [R.anchors_arr, R.cut_map (R.mark _)]
  comap f u := by rw [R.anchors_arr, R.cut_comap _ (R.mark _)]
  right u y := by rw [R.anchors_top, R.mark_mul, R.cut_right]
  len_cut u := R.len_cut _ u
  reg h := by rw [R.anchors_bun, R.reg]; exact h
  deg h := by rw [R.anchors_bun, R.deg _ h]

lemma view_exact : R.view.Exact where
  surj h := by exact R.cut_surj _ ((R.anchors_top _) ▸ h)
  reg u h := by
    rw [← R.reg (R.mark _), ← R.anchors_bun]
    exact h

end Realization
end OAI.NumberTheory.BSD.RADCOM.Carpet
