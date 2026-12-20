module
public import OAI.NumberTheory.BSD.C05.Grid.Calls.Knot
public import OAI.NumberTheory.BSD.C05.Grid.Calls.Window
public import OAI.NumberTheory.BSD.C05.Var.Term
public import OAI.NumberTheory.BSD.C05.Grid.Calls.Scalar
public import OAI.NumberTheory.BSD.C05.Grid.Calls.Index
public import OAI.NumberTheory.BSD.C05.Var.Border.Curve
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.RankCircuits.Cash.Field
import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C05.Calls
open Term

variable {C : Stage} [C.Tensor] {M : MarkAlg} {W : Ground M C}
variable {X Y : Bundle W}

/-- A matrix kernel. -/
def MK (s : Scope) (K : X.Cut) : Prop :=
  ∃ (Y : Bundle W) (f : X.Map Y),
    Arrow s f ∧ ∀ w : World, w.Valid s → K w = (f w).ker

theorem MK.good {s : Scope} {K : X.Cut} (h : MK s K) : X.Good s := by
  obtain ⟨_, _, hf, _⟩ := h
  exact hf.src

/-- A pencil at three worlds. -/
structure Sweep (M : MarkAlg) where
  site : Site
  face : DFace site.ax
  U : DWidth site.ax
  V : DWidth site.ax
  T : DWidth site.ax
  a : FLbl M site.ax
  b : FLbl M site.ax
  pencil : a.Pencil b
  a₀ : U + a.deg = V
  b₀ : U + b.deg = V
  a₁ : V + a.deg = T
  b₁ : V + b.deg = T

namespace Sweep

variable (S : Sweep M) {s : Scope}

@[implicit_reducible] def x : Vtx S.site.ax := vx S.face S.U
@[implicit_reducible] def y : Vtx S.site.ax := vx S.face S.V
@[implicit_reducible] def z : Vtx S.site.ax := vx S.face S.T

@[implicit_reducible] def w₀ : World := ⟨S.site, S.x⟩
@[implicit_reducible] def w₁ : World := ⟨S.site, S.y⟩
@[implicit_reducible] def w₂ : World := ⟨S.site, S.z⟩

theorem leftA : Edge S.x S.a S.y := ⟨le_rfl, S.a₀⟩
theorem leftB : Edge S.x S.b S.y := ⟨le_rfl, S.b₀⟩
theorem rightA : Edge S.y S.a S.z := ⟨le_rfl, S.a₁⟩
theorem rightB : Edge S.y S.b S.z := ⟨le_rfl, S.b₁⟩

abbrev Valid (s : Scope) : Prop := S.site.OK s S.face

def f (X : Bundle W) : X.obj S.w₀ ⟶ₒ X.obj S.w₁ ×ₒ X.obj S.w₁ :=
  (X.act S.site S.x S.y S.a).prod (X.act S.site S.x S.y S.b)

def g (X : Bundle W) : X.obj S.w₁ ×ₒ X.obj S.w₁ ⟶ₒ X.obj S.w₂ :=
  X.act S.site S.y S.z S.b ∘ₒ fst .. - X.act S.site S.y S.z S.a ∘ₒ snd ..

@[implicit_reducible] def win (X : Bundle W) : Window C :=
  ⟨X.obj S.w₁, X.obj S.w₂, S.g X⟩

def pair (A : X.Cut) : (S.win X).Pair := (A S.w₁, A S.w₂)

def Closed (B : X.Cut) : Prop := (S.win X).Closed (S.pair B)

theorem pair_mono {A B : X.Cut} (h : A ≤ B) : S.pair A ≤ S.pair B :=
  ⟨h _, h _⟩

def e (B A : X.Cut) : ℝ := (S.win X).e (S.pair B) (S.pair A)

def h0 (B A : X.Cut) : ℝ := (S.win X).h0 (S.pair B) (S.pair A)

def h1 (B A : X.Cut) : ℝ := (S.win X).h1 (S.pair B) (S.pair A)

theorem e_bot (B : X.Cut) :
    S.e B ⊥ = 2 * len (B S.w₁) - len (B S.w₂) :=
  (S.win X).e_bot (S.pair B)

theorem e_of_le {A B : X.Cut} (h : A ≤ B) :
    S.e B A = S.e B ⊥ - S.e A ⊥ :=
  Window.e_of_le (show S.pair A ≤ S.pair B from ⟨h _, h _⟩)

theorem e_le {U B A : X.Cut} (ha : S.Closed A) (hu : S.Closed U) (h : U ≤ B) :
    S.e U A ≤ S.h0 B A := Window.e_bound ha hu (S.pair_mono h)

section Naturality
variable {p : X.Map Y}

private theorem app (h : S.Valid s) (hp : Arrow s p)
    {x y : Vtx S.site.ax} {a : FLbl M S.site.ax}
    (hx : x.face.val = S.face) (hy : y.face.val = S.face)
    (e : Edge x a y) (u : X.obj ⟨S.site,x⟩) :
    p ⟨S.site,y⟩ (X.act S.site x y a u) =
      Y.act S.site x y a (p ⟨S.site,x⟩ u) :=
  DFunLike.congr_fun (hp.act _ (hx.symm ▸ h) (hy.symm ▸ h) e) u

theorem nat_f (h : S.Valid s) (hp : Arrow s p) :
    (p S.w₁).prodMap (p S.w₁) ∘ₒ S.f X = S.f Y ∘ₒ p S.w₀ :=
  Hom.ext fun u => Prod.ext
    (S.app h hp rfl rfl S.leftA u) (S.app h hp rfl rfl S.leftB u)

theorem nat_g (h : S.Valid s) (hp : Arrow s p) :
    p S.w₂ ∘ₒ S.g X = S.g Y ∘ₒ (p S.w₁).prodMap (p S.w₁) :=
  Hom.ext fun u => (map_sub (p S.w₂) ..).trans (congrArg₂ (· - ·)
    (S.app h hp rfl rfl S.rightB u.1) (S.app h hp rfl rfl S.rightA u.2))

def winMap (h : S.Valid s) (hp : Arrow s p) : (S.win X).Map (S.win Y) :=
  ⟨p S.w₁, p S.w₂, S.nat_g h hp⟩

end Naturality

theorem closed_pp (h : S.Valid s) {K : X.Cut} (hk : PP s K) :
    S.Closed K := by
  obtain ⟨Y, Z, p, q, hp, hq, e⟩ := hk
  change (S.g X).map ((K S.w₁).prod (K S.w₁)) ≤ K S.w₂
  rw [e S.w₁ h, e S.w₂ h]
  apply Hom.map_le.mpr
  rintro ⟨x,y⟩ hxy
  rw [Cut.mem_prod, Hom.mem_comap, Hom.mem_comap, Hom.mem_range, Hom.mem_range] at hxy
  rw [Hom.mem_comap, Hom.mem_range]
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hxy
  exact ⟨S.g Y (a,b),
    (DFunLike.congr_fun (S.nat_g h hq) (a,b)).trans
      ((congrArg (S.g Z) (Prod.ext ha hb)).trans
        (DFunLike.congr_fun (S.nat_g h hp) (x,y)).symm)⟩

end Sweep

/-- The pencil test is left exact on valid triples for bundles. -/
def Clean (W : Ground M C) : Prop :=
  ∀ (S : Sweep M) {s : Scope} {X : Bundle W},
    S.Valid s → X.Good s → (S.f X).LExact (S.g X)

namespace Sweep
variable (S : Sweep M) (c : Clean W) {s : Scope}
include c

@[implicit_reducible] def row (h : S.Valid s) (hx : X.Good s) : Row C where
  X := X.obj S.w₀
  Y := X.obj S.w₁ ×ₒ X.obj S.w₁
  Z := X.obj S.w₂
  f := S.f X
  g := S.g X
  zero := by
    apply Hom.ext
    intro u
    have hy : (S.f X) u ∈ (S.f X).range := Hom.mem_range.mpr ⟨u,rfl⟩
    rw [(c S h hx).2] at hy
    exact hy

def vert (h : S.Valid s) {p : X.Map Y} (hp : Arrow s p) :
    (S.row c h hp.src).Vert (S.row c h hp.tgt) where
  x := p S.w₀
  y := (p S.w₁).prodMap (p S.w₁)
  z := p S.w₂
  left := S.nat_f h hp
  right := S.nat_g h hp

variable {K : X.Cut}

theorem marked (h : S.Valid s) (hk : MK s K) :
    Marked (S.row c h hk.good)
      (K S.w₀) ((K S.w₁).prod (K S.w₁)) (K S.w₂) := by
  obtain ⟨Y, p, hp, eq⟩ := hk
  refine Marked.ker (S.vert c h hp) (c S h hp.src) (c S h hp.tgt)
    (eq S.w₀ h) ?_ (eq S.w₂ h)
  rw [eq S.w₁ h]
  ext ⟨x,y⟩
  rw [Cut.mem_prod, Hom.mem_ker, Hom.mem_ker, Hom.mem_ker]
  exact ⟨fun hh => Prod.ext hh.1 hh.2, fun hh =>
    ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩⟩

theorem closed_mk (h : S.Valid s) (hk : MK s K) : S.Closed K :=
  (S.marked c h hk).right

theorem h0_bot (h : S.Valid s) (hk : MK s K) :
    S.h0 K ⊥ = len (K S.w₀) := by
  refine ((S.win X).h0_bot (S.pair K)).trans ?_
  change 2 * len (K S.w₁) -
    len ((S.row c h hk.good).g.map ((K S.w₁).prod (K S.w₁))) = _
  rw [(S.marked c h hk).len_image, Cut.len_prod, two_mul, sub_sub_cancel]

theorem h1_bot (h : S.Valid s) (hk : MK s K) :
    S.h1 K ⊥ = len (K S.w₀) - (2 * len (K S.w₁) - len (K S.w₂)) := by
  rw [← S.h0_bot c h hk, ← S.e_bot, e, Window.e_eq]
  exact (sub_sub_cancel ..).symm

end Sweep

end OAI.NumberTheory.BSD.C05.Calls
end

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Calls
open Filter

variable {ι : Bool → Type}
open Plot (curve)

/-- A curve-length formula.
Here `s` is the effective width (includes probe shift), `c` the cross column.
We insert the face factor `r`. -/
structure Side (ι : Bool → Type) where
  f : DWidth ι → ℝ
  A : DWidth ι
  b : Bool
  c : ι b → ℝ
  s : ℝ
  r : ℝ
  r_pos : 0 < r

namespace Side

variable (S : Side ι)

/-- Length with width increment T. -/
def orig (T : ℝ) : ℝ := S.r * curve S.f S.A S.b S.c (S.s + T)

/-- Length with width increment T, after spectator (p,h),
at spectator offset a > −1. -/
def update (p : ι S.b → ℝ) (h a T : ℝ) : ℝ :=
  let u := a/(1+a)
  S.r * ((1+a) * curve S.f (S.A + DWidth.single S.b (u • Herm.outer p)) S.b
    (S.c + (u*h) • p) (S.s + T + u*h^2))

def mass (t : ℝ) : ℝ :=
  S.r * S.f (S.A + t • DWidth.single S.b (Herm.outer S.c))

theorem mass_mono [∀ b, Finite (ι b)] (hm : Monotone S.f) : Monotone S.mass := by
  intro x y hxy
  apply mul_le_mul_of_nonneg_left (hm _) S.r_pos.le
  rw [add_le_add_iff_left, ← sub_nonneg, ← sub_smul, ← DWidth.single_smul]
  apply DWidth.single_nonneg
  rw [Herm.nonneg_iff, Herm.mat_smul, Herm.mat_outer]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (sub_nonneg.mpr hxy)

theorem mass_continuous (hc : Continuous S.f) : Continuous S.mass :=
  continuous_const.mul (hc.comp (continuous_const.add (continuous_id.smul continuous_const)))

theorem orig_zero_of_nonpos (hs : S.s ≤ 0) : S.orig 0 = 0 := by
  simp [orig, curve, not_lt.mpr hs]

theorem orig_zero_of_pos (hs : 0 < S.s) : S.orig 0 = S.s * S.mass (-1/S.s) := by
  rw [orig, curve, add_zero, ite_eq_left hs, DWidth.single_smul, mass,
    neg_div, one_div, neg_smul, ← sub_eq_add_neg]
  exact mul_left_comm ..

private theorem update_spec (a T : ℝ) :
    S.update S.c S.s a T = spec S.mass S.s a T := by
  let u := a/(1+a)
  let k := u*S.s
  let d := T + (S.s + u*S.s^2)
  simp only [update,spec,curve]
  rw [show S.s + T + u*S.s^2 = d by cash only]
  split
  · rw [show S.c + k • S.c = (1+k) • S.c by rw [add_smul, one_smul],
      Herm.outer_smul]
    simp only [mass, DWidth.single_smul]
    rw [← smul_assoc, smul_eq_mul,
      mul_comm d⁻¹, ← div_eq_mul_inv, add_sub_assoc, ← sub_smul,
      mul_left_comm S.r, mul_left_comm S.r]
  · simp

private theorem update_zero (h a T : ℝ) :
    S.update 0 h a T = (1+a)*S.orig (T + a/(1+a)*h^2) := by
  simp only [update, orig, Herm.outer_zero, smul_zero, DWidth.single_zero, add_zero]
  rw [add_assoc, mul_left_comm]

theorem monomial [∀ b, Finite (ι b)]
    (hs : 0 < S.s) (hm : Monotone S.f) (hc : Continuous S.f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (w a : ℝ), 0 < m ∧ 0 < w ∧ -1 < a-w ∧ a + m*w = 0 ∧
      ∀ᶠ T : ℝ in atTop,
        let g := S.update S.c S.s
        let L := fun x => ((m : ℝ)+1)*g a x - m*g (a-w) x
        S.orig 0 ≤ 2 * L T - L (2*T) + ε := by
  simp only [S.orig_zero_of_pos hs, S.update_spec]
  exact monomial_estimate (S.mass_mono hm) (S.mass_continuous hc) hs ε hε

theorem cheap {r χ : ℝ} (ht : Tail S.orig r χ) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℝ, ∀ᶠ T : ℝ in atTop,
      let g := S.update 0 h
      2 * (g 1 0 - (2*g 1 T - g 1 (2*T))) +
        2 * (g 2 T - (2*g 1 T - S.orig T)) ≤ ε := by
  simp only [S.update_zero, show (1:ℝ)+1=2 by cash only, show (1:ℝ)+2=3 by cash only]
  exact ht.cheap ε hε

end Side

/-!
## Sweeping sequences

The length argument uses a fixed sweeping sequence (`Film`) throughout.
`Scenes` is the analytic input: normalised lengths for a matrix kernel,
also after spectator stabilizations, admit formulae as above.
-/

open Term ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
open scoped Topology

/-- A spectator direction with two labels. -/
structure Ray (s : Scope) where
  x : DWall (idx s)
  y : DWall (idx s)
  alt : x.Alt y

@[implicit_reducible] def Ray.shift {s : Scope} (r : Ray s) (a : ℝ) : Warp :=
  shiftWidth (a • r.x.cost)

structure Film (M : MarkAlg) where
  sweep : Index → Sweep M
  valid (s : Scope) : ∀ᶠ i in (u : Filter Index), (sweep i).Valid s
  t : Index → ℝ
  grow : Tendsto t (u : Filter Index) atTop

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {X : Bundle W}

/-- Error charged on using spectator `r` for a kernel K. -/
def fee (S : Sweep M) (K : X.Cut) {s : Scope} (r : Ray s) : ℝ :=
  let L := K.pull (r.shift 1)
  2 * (len (L S.w₀) - (2 * len (L S.w₁) - len (L S.w₂))) +
    2 * (len ((K.pull (r.shift 2)) S.w₁) -
      (2 * len (L S.w₁) - len (K S.w₁)))

namespace Film

variable (F : Film M)

def Reads (K : X.Cut) (g : ℝ → ℝ) : Prop :=
  ∀ᶠ i in (u : Filter Index),
    len (K (F.sweep i).w₀) = g 0 ∧
    len (K (F.sweep i).w₁) = g (F.t i) ∧
    len (K (F.sweep i).w₂) = g (2*F.t i)

structure Scenes (s : Scope) (K : X.Cut) (S : Side ι) : Prop where
  continuous : Continuous S.f
  mono : Monotone S.f
  tail : ∃ r χ, Tail S.orig r χ
  read : F.Reads K S.orig
  extend (p : ι S.b → ℝ) (h : ℝ) :
    ∃ (s' : Scope) (r : Ray s'), s ≤ s' ∧ ∀ a : ℝ, -1 < a →
      F.Reads (K.pull (r.shift a)) (S.update p h a)

/-- Analytic hypothesis on matrix kernels. -/
def HasScenes (W : Ground M C) : Prop :=
  ∀ {s} {X : Bundle W} {K : X.Cut}, MK s K →
    ∃ (ι : Bool → Type) (_ : ∀ b, Finite (ι b)) (S : Side ι), F.Scenes s K S

/-- Vanishing realization gap: some competitor's Euler is an asymptotic
upper bound up to any prescribed positive error. -/
def Sharp (B A : X.Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (s : Scope) (U : X.Cut),
    PP s U ∧ A ≤ U ∧ U ≤ B ∧
    ∀ᶠ i in (u : Filter Index), (F.sweep i).h0 B A - (F.sweep i).e U A ≤ ε

variable {F} {s : Scope} {K : X.Cut} {S : Side ι}

theorem Scenes.fee_le (h : F.Scenes s K S) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s' : Scope) (r : Ray s'), s ≤ s' ∧
      ∀ᶠ i in (u : Filter Index), fee (F.sweep i) K r ≤ ε := by
  obtain ⟨_,_,ht⟩ := h.tail
  obtain ⟨y,hy⟩ := S.cheap ht ε hε
  obtain ⟨s',r,hle,hr⟩ := h.extend 0 y
  refine ⟨s',r,hle,?_⟩
  filter_upwards [F.grow.eventually hy, h.read, hr 1 (by cash), hr 2 (by cash)] with i h₀ h₁ h₂ h₃
  simp only [fee, h₂.1, h₂.2.1, h₂.2.2, h₁.2.1, h₃.2.1]
  exact h₀

/-- Sharpness for K assuming PP monomial competitors. -/
theorem Scenes.sharp [∀ b, Finite (ι b)] (h : F.Scenes s K S) (c : Clean W)
    (hk : MK s K) (hbot : PP s (⊥ : X.Cut))
    (monomial :
      ∀ {s' : Scope} (r : Ray s'), s ≤ s' →
      ∀ (m : ℕ) (w a : ℝ), 0 < w → a + m*w = 0 →
      ∃ P : X.Cut, PP s' P ∧ P ≤ K ∧ ∀ v : World, v.Valid s' →
        len (P v) = (m+1 : ℝ)*len ((K.pull (r.shift a)) v) -
          m*len ((K.pull (r.shift (a-w))) v)) :
    F.Sharp K ⊥ := by
  intro ε hε
  rcases le_or_gt S.s 0 with hs|hs
  · refine ⟨s,⊥,hbot,le_rfl,bot_le,?_⟩
    filter_upwards [F.valid s,h.read] with i hi hr
    rw [(F.sweep i).h0_bot c hi hk, hr.1, S.orig_zero_of_nonpos hs,
      (F.sweep i).e_of_le le_rfl, sub_self, sub_self]
    exact hε.le
  obtain ⟨m,w,a,_,hw,ha,e,hg⟩ := S.monomial hs h.mono h.continuous ε hε
  obtain ⟨s',r,hle,hr⟩ := h.extend S.c S.s
  obtain ⟨P,hp,hpk,hP⟩ := monomial r hle m w a hw e
  refine ⟨s',P,hp,bot_le,hpk,?_⟩
  filter_upwards [F.valid s,F.valid s',h.read,hr a (by cash only [ha,hw]),
    hr (a-w) ha,F.grow.eventually hg] with i hi hi' hk₀ ha₁ ha₂ hT
  rw [(F.sweep i).h0_bot c hi hk, (F.sweep i).e_bot,
    hP (F.sweep i).w₁ hi', hP (F.sweep i).w₂ hi', hk₀.1, ha₁.2.1, ha₁.2.2, ha₂.2.1, ha₂.2.2]
  exact (sub_le_iff_le_add').mpr hT

end Film

end OAI.NumberTheory.BSD.C05.Calls
end

/-!
## Transfer along a matrix-kernel resolution

Presentation of a PP interval as coker between two matrix kernels.
Pencil on a spectator Ray gives new matrix kernel V on the Koszul
space (see Knot). Transfer inequality along two simultaneous pencils.

Here algebra on bundles; PP closure supplied later.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C05.Calls
open Term

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {E : Bundle W} {B A : E.Cut} {s : Scope}

structure Resolution (E : Bundle W) where
  X : Bundle W
  Y : Bundle W
  K : X.Cut
  L : Y.Cut
  p : X.Map E
  φ : Y.Map X

structure Resolution.Good (D : Resolution E) (s : Scope) (B A : E.Cut) : Prop where
  k : MK s D.K
  l : MK s D.L
  p : Arrow s D.p
  phi : Arrow s D.φ
  eq (w : World) : w.Valid s → B w = (D.p w).map (D.K w)
  rel (w : World) : w.Valid s →
    D.K w ⊓ (D.p w).comap (A w) = (D.φ w).map (D.L w)

namespace Ray

variable (r : Ray s)

@[implicit_reducible] def atOne (X : Bundle W) := X.pull (r.shift 1)

@[implicit_reducible] def sq (X : Bundle W) := (r.atOne X).prod (r.atOne X)

@[implicit_reducible] def atTwo (X : Bundle W) := X.pull (r.shift 2)

def sqCut (K : E.Cut) : (r.sq E).Cut :=
  (K.pull (r.shift 1)).prod (K.pull (r.shift 1))

def sqMap {X : Bundle W} (p : X.Map E) : (r.sq X).Map (r.sq E) :=
  (p.pull (r.shift 1)).prodMap (p.pull (r.shift 1))

abbrev a := r.x.single 1

abbrev b := r.y.single 1

def f (X : Bundle W) : X.Map (r.sq X) :=
  (X.slide Warp.id (r.shift 1) r.a).prod (X.slide Warp.id (r.shift 1) r.b)

def g (X : Bundle W) : (r.sq X).Map (r.atTwo X) :=
  (X.slide (r.shift 1) (r.shift 2) r.b).comp (Bundle.fst _ _) -
  (X.slide (r.shift 1) (r.shift 2) r.a).comp (Bundle.snd _ _)

def lab (M : MarkAlg) (σ : Site) (p : DWallPos (idx s)) : FLbl M σ.ax :=
  .ofWalls (σ.walls p)

structure Fits (M : MarkAlg) (σ : Site) : Prop where
  pencil : (lab M σ r.a).Pencil (lab M σ r.b)
  a₀ : (lab M σ r.a).deg = σ.width ((1 : ℝ) • r.x.cost)
  b₀ : (lab M σ r.b).deg = σ.width ((1 : ℝ) • r.x.cost)
  add : σ.width ((1 : ℝ) • r.x.cost) + σ.width ((1 : ℝ) • r.x.cost) = σ.width ((2 : ℝ) • r.x.cost)

def Straight (M : MarkAlg) : Prop := ∀ σ : Site, σ.On s → r.Fits M σ

variable {r}

@[implicit_reducible] def sweep (w : World) (h : r.Fits M w.site) : Sweep M where
  site := w.site
  face := w.v.face.val
  U := w.v.width
  V := w.v.width + w.site.width ((1 : ℝ) • r.x.cost)
  T := w.v.width + w.site.width ((2 : ℝ) • r.x.cost)
  a := lab M w.site r.a
  b := lab M w.site r.b
  pencil := h.pencil
  a₀ := by rw [h.a₀]
  b₀ := by rw [h.b₀]
  a₁ := by rw [h.a₀, add_assoc, h.add]
  b₁ := by rw [h.b₀, add_assoc, h.add]

end Ray

namespace Resolution

variable (D : Resolution E) (r : Ray s)

@[implicit_reducible] def Z : Bundle W :=
  (r.sq D.X).prod (r.atTwo D.Y)

def i : D.X.Map (D.Z r) :=
  (r.f D.X).prod 0

def j : (r.sq D.Y).Map (D.Z r) :=
  (r.sqMap D.φ).prod (r.g D.Y)

def eqn : (D.Z r).Map (r.atTwo D.X) :=
  (r.g D.X).comp (Bundle.fst _ _) -
    (D.φ.pull (r.shift 2)).comp (Bundle.snd _ _)

def V : (D.Z r).Cut :=
  (r.sqCut D.K).prod (D.L.pull (r.shift 2)) ⊓ (D.eqn r).ker

def J : (D.Z r).Cut := (D.j r).map (r.sqCut D.L)

def Q (B A : E.Cut) (P : (D.Z r).Cut) : E.Cut :=
  (D.p.map (D.K ⊓ (D.i r).comap (P ⊔ D.J r)) ⊓ B) ⊔ A

namespace Good
variable {D r}

theorem Q_eq (h : D.Good s B A) (P : (D.Z r).Cut) {w : World} (hw : w.Valid s) :
    D.Q r B A P w =
      (D.p w).map (D.K w ⊓ (D.i r w).comap (P w ⊔ D.J r w)) ⊔ A w := by
  apply congrArg (· ⊔ A w)
  apply inf_eq_left.mpr
  rw [h.eq w hw]
  exact (D.p w).map_mono inf_le_left

section Knot

variable (h : D.Good s B A) (c : Clean W) (hr : r.Straight M)
variable {w : World} (hw : w.Valid s)

@[implicit_reducible] def knot : Knot C :=
  let S := r.sweep w (hr _ hw.on)
  {
    K := S.row c hw h.k.good
    L := S.row c hw h.l.good
    kx := D.K w
    ky := r.sqCut D.K w
    kz := D.K S.w₂
    lx := D.L w
    ly := r.sqCut D.L w
    lz := D.L.pull (r.shift 2) w
    φ := S.vert c hw h.phi }

theorem knot_good : (h.knot c hr hw).Good := by
  let S := r.sweep w (hr _ hw.on)
  refine ⟨S.marked c hw h.k, S.marked c hw h.l, ?_⟩
  have a : (D.φ S.w₁).map (D.L S.w₁) ≤ D.K S.w₁ := by
    rw [← h.rel S.w₁ hw]
    exact inf_le_left
  exact Hom.map_le.mpr fun _ hy => ⟨(Hom.map_le.mp a) hy.1, (Hom.map_le.mp a) hy.2⟩

include h c hr hw

theorem V_apply : D.V r w = (h.knot c hr hw).V := rfl

theorem i_le : (D.i r w).map (D.K w) ≤ D.V r w := by
  rw [h.V_apply c hr hw]
  exact (h.knot_good c hr hw).i_le

theorem J_le : D.J r w ≤ D.V r w := by
  rw [h.V_apply c hr hw]
  exact (h.knot_good c hr hw).J_le

theorem denom : D.K w ⊓ (D.p w).comap (A w) =
    D.K w ⊓ (D.i r w).comap (D.J r w) := by
  have e : (D.i r w).comap (D.J r w) = (D.φ w).map (D.L w) :=
    (h.knot_good c hr hw).denom
  rw [e, ← h.rel w hw, ← inf_assoc, inf_idem]

theorem gap_le :
    gap (D.V r w) ((D.i r w).map (D.K w) ⊔ D.J r w) ≤
      len ((D.L.pull (r.shift 2)) w) - (len (r.sqCut D.L w) - len (D.L w)) := by
  rw [h.V_apply c hr hw]
  exact (h.knot_good c hr hw).gap_le

end Knot

end Good

/-- Arrow data needed for transfer. -/
structure Works : Prop where
  straight : r.Straight M
  sq : MK s (r.sqCut D.L)
  v : MK s (D.V r)
  i : Arrow s (D.i r)
  j : Arrow s (D.j r)

variable {D r}

private theorem fee_bound (S : Sweep M)
    (h : D.Good s B A) (k : D.Works r) (c : Clean W) (hw : S.Valid s) :
    S.h1 (r.sqCut D.L) ⊥ + 2 *
        gap (D.V r S.w₁) ((D.i r S.w₁).map (D.K S.w₁) ⊔ D.J r S.w₁) ≤
      fee S D.L r := by
  rw [S.h1_bot c hw k.sq]
  have sq (w : World) :
      len (r.sqCut D.L w) = 2 * len ((D.L.pull (r.shift 1)) w) := by
    rw [two_mul]
    exact Cut.len_prod ..
  have le := h.gap_le c k.straight (w := S.w₁) hw
  simp only [sq, fee] at le ⊢
  cash only [le]

theorem Good.transfer
    (h : D.Good s B A) (k : D.Works r) (c : Clean W)
    (S : Sweep M) (hw : S.Valid s)
    {P : (D.Z r).Cut} (hp : S.Closed P) (hpv : P ≤ D.V r) :
    S.h0 B A - S.e (D.Q r B A P) A ≤
      S.h0 (D.V r) ⊥ - S.e P ⊥ + fee S D.L r := by
  refine le_trans (Window.transfer (S.winMap hw k.i) (S.winMap hw k.j)
    (S.winMap hw h.p)
    (S.closed_mk c hw h.k) (S.closed_mk c hw k.sq)
    (S.closed_mk c hw k.v) hp (S.pair_mono hpv)
    ⟨h.i_le c k.straight hw, h.i_le c k.straight hw⟩
    (J := S.pair (D.J r)) ⟨h.J_le c k.straight hw, h.J_le c k.straight hw⟩
    rfl (Prod.ext (h.eq _ hw) (h.eq _ hw))
    (Prod.ext (h.denom c k.straight hw) (h.denom c k.straight hw))
    (Prod.ext (h.Q_eq P hw) (h.Q_eq P hw))) ?_
  rw [add_assoc]
  exact add_le_add le_rfl (fee_bound S h k c hw)

end Resolution

namespace Film
open Filter
open scoped Topology

variable {F : Film M}

/-- Euler limit on a term from the affine tail. -/
theorem Reads.euler {g : ℝ → ℝ} {r χ : ℝ} (h : F.Reads A g) (ht : Tail g r χ) :
    Tendsto (fun i => (F.sweep i).e A ⊥) (u : Filter Index) (𝓝 χ) := by
  apply (ht.euler.comp F.grow).congr'
  filter_upwards [h] with i hi
  rw [(F.sweep i).e_bot, hi.2.1, hi.2.2]
  rfl

/-- Sharpness yields the vanishing error needed to compute the call.

Here `R` indexes represented cuts (i.e. cuts PP at some scope),
`f` the objective on each intermediate cut and `b` the common face factor.
-/
theorem tendsto_call
    {R : Type*} [Preorder R] (val : R → E.Cut)
    (le : ∀ {x y}, x ≤ y ↔ val x ≤ val y)
    (range : ∀ U : E.Cut, (∃ x, val x = U) ↔ ∃ s, PP s U)
    {x y : R} (h : F.Sharp (val y) (val x)) {b : ℝ} (hb : 0 < b) (f : R → ℝ)
    (ht : ∀ z, x ≤ z → Tendsto (fun i => (F.sweep i).e (val z) (val x))
      (u : Filter Index) (𝓝 (b * f z))) :
    Tendsto (fun i => (F.sweep i).h0 (val y) (val x)) (u : Filter Index)
      (𝓝 (b * sSup (f '' Set.Icc x y))) := by
  let g := fun i => (F.sweep i).h0 (val y) (val x)

  suffices t : Tendsto (fun i => g i / b) (u : Filter Index) (𝓝 (sSup (f '' Set.Icc x y))) by
    simpa only [mul_div_cancel₀ _ hb.ne'] using t.const_mul b
  apply squeeze
  · rintro _ ⟨z, ⟨hx,hy⟩, rfl⟩ ε hε
    obtain ⟨s, hs⟩ := (range _).mp ⟨x,rfl⟩
    obtain ⟨t, ht'⟩ := (range _).mp ⟨z,rfl⟩
    have ε' := sub_lt_self (b * f z) (mul_pos hb hε)
    filter_upwards [F.valid s, F.valid t, (ht z hx).eventually (lt_mem_nhds ε')] with i hs' ht'' hi
    have hi' := (F.sweep i).e_le ((F.sweep i).closed_pp hs' hs)
      ((F.sweep i).closed_pp ht'' ht') (le.mp hy)
    cash only [hb, hi, hi']
  · intro ε hε
    have pos : 0 < b * ε / 2 := half_pos (mul_pos hb hε)
    obtain ⟨s, U, hU, hx, hy, hug⟩ := h _ pos
    obtain ⟨z, rfl⟩ := (range _).mpr ⟨s,hU⟩
    refine ⟨_, ⟨z, ⟨le.mpr hx, le.mpr hy⟩, rfl⟩, ?_⟩
    filter_upwards [hug, (ht z (le.mpr hx)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ pos))] with i hi hi'
    cash only [hi,hi',hb]

end Film
end OAI.NumberTheory.BSD.C05.Calls
