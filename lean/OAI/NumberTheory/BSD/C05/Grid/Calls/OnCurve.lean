module

public import OAI.NumberTheory.BSD.C05.Grid.Calls.Scalar
public import OAI.NumberTheory.BSD.C05.Grid.Raise.CallData
import OAI.NumberTheory.BSD.C05.Grid.Diag.Lift
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
# Test calculations on a single curve

Shared between calls and the abelian argument.

* `OnCurve` records formulas for volumes on points and on a single curve:
  after dividing out the b-factor, the lengths are a fixed r at points,
  and some profile φ of tangent width on the curve.
* Compute tests' Euler characteristics via these formulas.
* In the flat case (`φ x = max x 0 * r`), the Euler characteristic is
  zero at nonnegative starting width. Moreover if all such tests are left
  exact then so are the tests at negative widths (shift up monically).

Here we abstract out the geometric laws of faces for the calculation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Calls

variable {ι : Bool → Type} [∀ b, Finite (ι b)] {b : Bool}

/-- Scalar width in direction u. -/
def sw (u : ι b → ℝ) (T : DWidth ι) : ℝ := (T b).quad u

section
variable (u : ι b → ℝ)

theorem sw_add (T S : DWidth ι) : sw u (T+S) = sw u T + sw u S := Herm.quad_add ..

theorem sw_smul (r : ℝ) (T : DWidth ι) : sw u (r • T) = r * sw u T := Herm.quad_smul ..

theorem sw_nonneg {T : DWidth ι} (h : 0 ≤ T) : 0 ≤ sw u T :=
  Herm.quad_nonneg (h b) u

end

def flat (r : ℝ) (x : ℝ) := max x 0 * r

theorem flat_nonneg (r : ℝ) {x : ℝ} (h : 0 ≤ x) : flat r x = x * r := by
  rw [flat, max_eq_left h]

theorem flat_nonpos (r : ℝ) {x : ℝ} (h : x ≤ 0) : flat r x = 0 := by
  rw [flat, max_eq_right h, zero_mul]

structure CurveGeo (ι : Bool → Type) [∀ b, Finite (ι b)] : Prop where
  b_pos (f : DFace ι) : 0 < f.b
  cap_point {f : DFace ι} (hf : f.Point) (W) : f.cap W = f.b
  cap_dir {f : DFace ι} {b u} (hf : f.Direction b u) (W) :
    f.cap W = f.b * max (sw u W) 0
  cut {f g : DFace ι} {w t b u} (hf : f.Direction b u) (cut : f.Cuts g w t) :
    g.b = f.b * sw u (t • w.cost)
  free {f : DFace ι} (hf : f.Curve) : ∃ w, f.Free w

namespace CurveGeo

variable {f g : DFace ι} {w : DWall ι} {u : ι b → ℝ}

theorem point {t} (hf : f.Curve) (cut : f.Cuts g w t) : g.Point :=
  Nat.add_right_cancel (cut.dim.trans hf)

variable (G : CurveGeo ι)
include G

theorem sw_pos {t} (hf : f.Direction b u) (cut : f.Cuts g w t) :
    0 < sw u (t • w.cost) :=
  pos_of_mul_pos_right ((G.b_pos g).trans_eq (G.cut hf cut)) (G.b_pos f).le

theorem thickness (hf : f.Direction b u) (hw : f.Free w) {x : ℝ} (hx : 0 < x) :
    ∃ t : ℝ, 0 < t ∧ sw u (t • w.cost) = x := by
  have p : 0 < sw u w.cost := by
    simpa only [one_smul] using G.sw_pos hf (hw.cuts zero_lt_one)
  exact ⟨_, div_pos hx p, by rw [sw_smul, div_mul_cancel₀ _ p.ne']⟩

theorem cut_to (hf : f.Direction b u) {x : ℝ} (hx : 0 < x) :
    ∃ w t g, f.Cuts g w t ∧ sw u (t • w.cost) = x := by
  obtain ⟨w,hw⟩ := G.free hf.curve
  obtain ⟨t,ht,e⟩ := G.thickness hf hw hx
  exact ⟨_,_,_,hw.cuts ht,e⟩

end CurveGeo

open ShaFiniteness ShaFiniteness.Stage

variable {M : MarkAlg} {C : Stage} {ok : DFace ι → Prop}

def AtPoints (X : Diagram M ι ok C) (r : ℝ) : Prop :=
  ∀ (f : {f // ok f}), f.val.Point → ∀ W, (X.cell f W).vol = f.val.b * r

structure OnCurve (X : Diagram M ι ok C) (f : {f // ok f}) (u : ι b → ℝ)
    (r : ℝ) (φ : ℝ → ℝ) : Prop where
  dir : f.val.Direction b u
  atPoints : AtPoints X r
  vol (W) : (X.cell f W).vol = f.val.b * φ (sw u W)

variable {X : Diagram M ι ok C} {f : {f // ok f}} {u : ι b → ℝ}

variable {r : ℝ} {φ : ℝ → ℝ}

theorem AtPoints.euler (h : AtPoints X r) (τ : PTest M ι ok) (hf : τ.base.val.Point) :
    (τ.row X).euler = 0 := by
  cases τ with
  | pencil f =>
    simp only [PTest.row, TestRow.euler, Obj.vol_prod, h f hf]
    abel
  | cut _ _ _ _ cut =>
    exact False.elim (Nat.succ_ne_zero _ (cut.dim.trans hf))

namespace OnCurve

def factor (u : ι b → ℝ) (r : ℝ) (φ : ℝ → ℝ)
    (τ : PTest M ι ok) (x : ℝ) : ℝ :=
  match τ with
  | .pencil _ a b .. =>
    let s := sw u a.deg
    let t := sw u b.deg
    φ x - (φ (x+s) + φ (x+t)) + φ (x+s+t)
  | .cut _ _ w t .. =>
    let s := sw u (t • w.cost)
    φ x - φ (x+s) + s*r

private theorem factor_shift (τ : PTest M ι ok) (W : DWidth ι) :
    factor u r φ (τ.shift W) = factor u r φ τ := by
  cases τ <;> rfl

theorem euler (G : CurveGeo ι) (h : OnCurve X f u r φ)
    (τ : PTest M ι ok) (hf : τ.base = f) :
    (τ.row X).euler = f.val.b * factor u r φ τ (sw u τ.width) := by
  cases τ with
  | pencil g _ _ _ _ _ _ _ h₁ h₂ h₃ =>
    have : g = f := hf
    subst g
    simp only [PTest.row, TestRow.euler, Obj.vol_prod, h.vol, factor, PTest.width]
    rw [← h₃, ← h₁, ← h₂]
    simp only [sw_add]
    cash only
  | cut g g' _ _ cut _ _ e =>
    have : g = f := hf
    subst g
    simp only [PTest.row, TestRow.euler, h.vol, factor, PTest.width,
      h.atPoints g' (CurveGeo.point h.dir.curve cut)]
    rw [G.cut h.dir cut, ← e, sw_add]
    cash only

theorem inactive (G : CurveGeo ι) (h : OnCurve X f u r φ)
    (p : Brush M ι) (hp : sw u p.P = 0) (W : DWidth ι) :
    ((p.test f W).row X).euler = 0 := by
  rw [h.euler G _ rfl]
  simp only [factor, Brush.test, p.deg_a, p.deg_b, hp, add_zero]
  cash only

open Filter Topology

private theorem factor_tail {χ} (ht : Tail φ r χ) (τ : PTest M ι ok) :
    Tendsto (factor u r φ τ) atTop (𝓝 0) := by
  cases τ with
  | pencil => exact ht.pencil _ _
  | cut => exact ht.cut _

theorem tendsto_euler {J : Type*} {l : Filter J} {X : J → Diagram M ι ok C}
    (G : CurveGeo ι) (h : ∀ j, OnCurve (X j) f u r φ)
    {χ} (ht : Tail φ r χ) (τ : PTest M ι ok) (hf : τ.base = f)
    {T : J → DWidth ι} (hT : Tendsto (fun j => sw u (T j)) l atTop) :
    Tendsto (fun j => ((τ.shift (T j)).row (X j)).euler) l (𝓝 0) := by
  have t := ((factor_tail (u := u) ht τ).comp
    (tendsto_atTop_add_const_left _ (sw u τ.width) hT)).const_mul f.val.b
  rw [mul_zero] at t
  apply t.congr
  intro j
  rw [(h j).euler G _ ((τ.base_shift _).trans hf),
    PTest.width_shift, sw_add, factor_shift]
  rfl

section Flat
variable (h : OnCurve X f u r (flat r))
include h

theorem vol_zero {W} (hw : sw u W ≤ 0) : (X.cell f W).vol = 0 := by
  rw [h.vol, flat_nonpos _ hw, mul_zero]

theorem euler_zero (G : CurveGeo ι) (τ : PTest M ι ok)
    (hf : τ.base = f) (hn : 0 ≤ sw u τ.width) :
    (τ.row X).euler = 0 := by
  rw [h.euler G _ hf]
  apply mul_eq_zero_of_right
  generalize he : sw u τ.width = x
  rw [he] at hn
  cases τ with
  | pencil _ a b hp =>
    have ha := add_nonneg hn (sw_nonneg u hp.deg_nonneg_left)
    have hb := sw_nonneg u hp.deg_nonneg_right
    simp only [factor]
    rw [flat_nonneg _ hn, flat_nonneg _ ha,
      flat_nonneg _ (add_nonneg hn hb), flat_nonneg _ (add_nonneg ha hb)]
    cash only
  | cut g _ _ _ cut =>
    have : g = f := hf
    subst g
    simp only [factor]
    rw [flat_nonneg _ hn, flat_nonneg _ (add_nonneg hn (G.sw_pos h.dir cut).le)]
    cash only

variable [C.Strict]
variable (hl : ∀ τ : PTest M ι ok, τ.base = f → 0 ≤ sw u τ.width → (τ.row X).Lex)
include hl

private theorem shift_mono
    {g : {g // ok g}} {w t} (cut : f.val.Cuts g.val w t)
    (V : DWidth ι) :
    Function.Injective ((X.selfShiftMap (.wall w t)).app ⟨f,V⟩) := by
  rcases le_total 0 (sw u V) with e|e
  · let τ := PTest.cut (M := M) f g w t cut V (V + (FLbl.wall w t (M := M)).deg)
      (by rw [FLbl.deg_wall _ cut.pos.le])
    exact (hl τ rfl e).1
  · apply Obj.Hom.rk_eq_src.mp
    apply Obj.Hom.rk_le_src _ |>.antisymm
    change (X.cell f V).vol ≤ _
    rw [h.vol_zero e]
    exact Obj.Hom.rk_nonneg _

/-- In the flat case, left exactness extends from tests at nonnegative
width to all tests. -/
theorem extend_lex (G : CurveGeo ι)
    (points : ∀ g : DFace ι, g.Point → ok g)
    {k : C.Scalars Kalg} (hx : X.Rels k)
    (τ : PTest M ι ok) (hf : τ.base = f) :
    (τ.row X).Lex := by
  rcases le_or_gt 0 (sw u τ.width) with hn|hn
  · exact hl τ hf hn
  obtain ⟨w,t,g,cut,e⟩ := G.cut_to h.dir (neg_pos.mpr hn)
  let g' : {g // ok g} := ⟨g, points _ (CurveGeo.point h.dir.curve cut)⟩
  let a : FLbl M ι := .wall w t
  have hshift : (τ.shift a.deg).base = f := (τ.base_shift _).trans hf
  have hs : sw u (τ.shift a.deg).width = 0 := by
    rw [τ.width_shift, sw_add, FLbl.deg_wall _ cut.pos.le, e, add_neg_cancel]
  apply (τ.vertical (X.selfShiftMap a)).reflect_lex_zero (τ.valid hx)
  · rw [PTest.row_shift]; exact hl _ hshift hs.ge
  · rw [PTest.row_X, hf]; exact h.vol_zero hn.le
  · rw [PTest.row_shift, PTest.row_X, hshift]; exact h.vol_zero hs.le
  · apply τ.vertical_y_injective
    rw [hf]
    exact h.shift_mono hl (g := g') cut

end Flat
end OnCurve
end OAI.NumberTheory.BSD.C05.Calls
end

/-!
## Criterion for call data

To check the hypotheses of raising, it suffices to:

* control defects by Euler of a watch diagram (with length profiles);
* give the length formulas for points and zero-probe curves;
* compute actual kernel limits for nonzero-probe curves.

Everything about exactness now follows from the above test calculations.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Calls
open ShaFiniteness ShaFiniteness.Stage

variable {C : Stage} {k : C.Scalars Kalg} {M : MarkAlg}
variable {ι : Bool → Type} {ok : DFace ι → Prop}

section
variable [∀ b, Finite (ι b)] {X Y : Diagram M ι ok C}

/-- Y controls test defects of X. -/
structure Control (k : C.Scalars Kalg) (X Y : Diagram M ι ok C) : Prop where
  rels : X.Rels k
  le (τ : PTest M ι ok) : (τ.row X).ldefect ≤ (τ.row Y).euler

theorem Control.nonneg (c : Control k X Y) (τ : PTest M ι ok) : 0 ≤ (τ.row X).ldefect :=
  (τ.valid c.rels).ldefect_nonneg

theorem Control.lex [C.Strict] (c : Control k X Y) {τ : PTest M ι ok}
    (h : (τ.row Y).euler = 0) :
    (τ.row X).Lex :=
  (τ.valid c.rels).ldefect_eq_zero.mp <| ((c.le τ).trans_eq h).antisymm (c.nonneg τ)

end

open Filter Topology HeckeWeil.AR
open scoped Matrix

variable {J : Type*} {κ : Bool → Type}
variable [∀ b, Fintype (ι b)]

/-- Length formulas on points and zero-probe curves. -/
structure PartialLengths (X : J → FDiag M ι C) (Z : DCols κ ι) (r : ℝ) : Prop where
  point (j) : AtPoints (X j) r
  curve (j) (f) {b u} (hf : (f.val : DFace ι).Direction b u)
      (hz : Z b *ᵥ u = 0) (W) :
    ((X j).cell f W).vol = f.val.b * flat r (sw u W)

/-- In addition length profiles on curves, with affine tails. -/
structure FullLengths (X : J → FDiag M ι C) (Z : DCols κ ι) (r : ℝ) : Prop extends
    PartialLengths X Z r where
  profiles (f) {b u} (hf : (f.val : DFace ι).Direction b u) :
    ∃ φ χ, Tail φ r χ ∧
      ∀ j W, ((X j).cell f W).vol = f.val.b * φ (sw u W)

variable {X Y : J → FDiag M ι C} {Z : DCols κ ι} {r r' : ℝ}
variable {b : Bool} {u : ι b → ℝ} {f : {_f : DFace ι // True}}

private theorem PartialLengths.onCurve (h : PartialLengths X Z r)
    (hf : f.val.Direction b u) (hz : Z b *ᵥ u = 0) (j : J) :
    OnCurve (X j) f u r (flat r) :=
  ⟨hf, h.point j, h.curve j f hf hz⟩

private theorem FullLengths.onCurve (h : FullLengths X Z r)
    (hf : f.val.Direction b u) :
    ∃ φ χ, Tail φ r χ ∧ ∀ j, OnCurve (X j) f u r φ := by
  obtain ⟨φ,χ,ht,hv⟩ := h.profiles f hf
  exact ⟨φ,χ,ht,fun j => ⟨hf, h.point j, hv j⟩⟩

private theorem ker_length (R : TestRow C) (h : R.Lex) :
    len R.g.ker = R.X.vol := by
  rw [← h.2]
  exact Obj.Hom.rk_of_injective h.1

variable [C.Strict] (G : CurveGeo ι)
variable (c : ∀ j, Control k (X j) (Y j))
variable (x : PartialLengths X Z r) (y : FullLengths Y Z r')
include G c x y

private theorem flat_lex (hf : f.val.Direction b u) (hz : Z b *ᵥ u = 0)
    (j : J) (τ : PTest M ι (fun _ => True)) (eq : τ.base = f) :
    (τ.row (X j)).Lex := by
  apply (x.onCurve hf hz j).extend_lex _ G (fun _ _ => trivial) (c j).rels τ eq
  intro τ e hn
  exact (c j).lex ((y.toPartialLengths.onCurve hf hz j).euler_zero G τ e hn)

theorem callData {l : Filter J} {H : ∀ b, (κ b → ℝ) → ℝ → ℝ}
    (zero : ∀ b, H b 0 = flat r)
    (curve : ∀ f {b u}, f.val.Direction b u → Z b *ᵥ u ≠ 0 →
      ∀ W (p : J → Brush M ι), Tendsto (fun j => sw u (p j).P) l atTop →
        Tendsto (fun j => len (((p j).test f W).row (X j)).g.ker)
          l (𝓝 (f.val.b * H b (Z b *ᵥ u) (sw u W)))) :
    Rep.CallData k X l r Z H where
  rels j := (c j).rels
  point j := x.point j
  inactive_point j _ _ hf _ := (c j).lex ((y.point j).euler _ hf)
  inactive j p f _ _ hf hp W := by
    obtain ⟨_,_,_,h⟩ := y.onCurve hf
    exact (c j).lex ((h j).inactive G p hp W)
  ldefect_point τ hf T := tendsto_const_nhds.congr fun j =>
    ((c j).lex ((y.point j).euler _ (by rw [PTest.base_shift]; exact hf))).ldefect_eq.symm
  ldefect τ _ _ hf T h := by
    rcases h with hz|ht
    · exact tendsto_const_nhds.congr fun j =>
        (flat_lex G c x y hf hz j _ (τ.base_shift _)).ldefect_eq.symm
    · obtain ⟨_,_,tail,a⟩ := y.onCurve hf
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (OnCurve.tendsto_euler G a tail τ rfl ht)
        (fun j => (c j).nonneg _) (fun j => (c j).le _)
  curve f b u hf W p h := by
    by_cases hz : Z b *ᵥ u = 0
    · rw [hz, zero]
      apply tendsto_const_nhds.congr
      intro j
      rw [ker_length _ (flat_lex G c x y hf hz j _ rfl)]
      exact (x.curve j f hf hz W).symm
    · exact curve f hf hz W p (h.resolve_left hz)

end OAI.NumberTheory.BSD.C05.Calls
