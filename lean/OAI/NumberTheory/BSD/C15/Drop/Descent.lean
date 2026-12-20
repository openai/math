module

public import OAI.NumberTheory.BSD.C15.Drop.RampLat
public import OAI.NumberTheory.BSD.C03.Form.Twist
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.C03.Slope.Twist
import OAI.NumberTheory.BSD.C03.Slope.BundleGrid
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.C03.Tiles.Twist
import OAI.NumberTheory.BSD.C15.Drop.TensorTest
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.C03.Form.TwistMaps
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.AC

namespace OAI.NumberTheory.BSD.Mixed

variable {A : AC} [A.Tensor] {B D B' D' : A.Bundle}

private theorem descent [A.Tilted]
    {f : (B ⊗ᵦ D).fiber ⟶ₒ (B' ⊗ᵦ D').fiber}
    {L : A.Form A.G.unit}
    (hf : (B ⊗ᵦ D).form.Integral (L.twist (B' ⊗ᵦ D').form) f)
    {X : B'.Cut} {Y : D'.Cut} (h : ¬f.range ≤ X.cross Y)
    {s t : ℝ} (hx : B'.strict s ≤ X) (hy : D'.strict t ≤ Y)
    {d : ℝ} (hd : D.SlopesGE d)
    {a : ℝ} (ha : s+t-d + L.mass ≤ a) :
    ∃ Z : B.Cut, Z ≠ ⊤ ∧ B.strict a ≤ Z ∧
      ∀ U, f.map (U ⊗ₛ ⊤) ≤ X.cross Y → U ≤ Z := by
  let P := f.comap (X.cross Y)
  let Z := ⨆ U, ⨆ (_ : (B.rect D).left U ≤ P), U
  have hz {U} (hu : (B.rect D).left U ≤ P) : U ≤ Z :=
    le_iSup₂_of_le _ hu le_rfl
  refine ⟨Z, ?_, hz ?_, fun U hU => hz ((f.gc _ _).mp hU)⟩
  · intro e
    have hl : (B.rect D).left Z ≤ P := by
      simp only [Z, Rect.left_iSup]
      exact iSup_le (fun U => iSup_le fun hu => hu)
    rw [e, map_top] at hl
    exact h ((Hom.map_top f).ge.trans ((f.gc _ _).mpr hl))
  refine ((B.hn D).swap.right_le_strict hd.weak a).trans ((f.gc _ _).mp ?_)
  have hf' : (B ⊗ᵦ D).Integral (L.tw (B' ⊗ᵦ D')) f := by
    rw [← Bundle.form_integral, L.form_tw]
    exact hf
  refine (hf'.map_strict_le (d + a)).trans ?_
  rw [L.strict_tw]
  have hab : s+t ≤ d+a - L.mass := by cash only [ha]
  exact ((B' ⊗ᵦ D').antitone_strict hab).trans
    (((B'.hn D').cross_strict s t).trans ((B'.rect D').cross_mono hx hy))

variable [A.Ambient] (v : A.Place) {R : ℝ}
  {w u w' u' : ℚ} {x : ℝ → B.Cut} {y : ℝ → D.Cut}
  {x' : ℝ → B'.Cut} {y' : ℝ → D'.Cut}

private theorem form_tensor
    (hR : 0 < R) (hx : IsRamp w x) (hy : IsRamp u y) :
    ((rampLat v R B x).bundle ⊗ᵦ (rampLat v R D y).bundle).form =
      (v.flag (B ⊗ᵦ D) ((B.rect D).tensor (rampFlag R x) (rampFlag R y))).form := by
  rw [v.flag_tensor' (hx.valid v hR) (hy.valid v hR), Bundle.tens_form,
    BarePlace.Lat.bundle_form, BarePlace.Lat.bundle_form, rampLat_eq, rampLat_eq]
  rfl

omit [A.Ambient] in
private theorem mass_shift_le (hn : v.n = 1)
    (hR : 0 < R) {L : A.Form A.G.unit} {C : ℝ} {e : ℚ}
    (hL : L.mass ≤ C * e) (s t d : ℝ) :
    R*s + R*t - R*d + (v.shift (-(R*e)) L).mass ≤
      R*(s+t-d-(1-C/R)*e) := by
  rw [v.mass_shift, hn, TensorVol.vol_unit]
  cash only [hL,hR]

public theorem drop_via_ramps
    (hn : v.n = 1) (hR : 0 < R)
    (hx : IsRamp w x) (hy : IsRamp u y) (hx' : IsRamp w' x') (hy' : IsRamp u' y')
    {s t d C : ℝ} {X : B'.Cut} {Y : D'.Cut}
    (hX : (rampLat v R B' x').bundle.strict (R*s) ≤ X)
    (hY : (rampLat v R D' y').bundle.strict (R*t) ≤ Y)
    (hd : (rampLat v R D y).bundle.SlopesGE (R*d))
    {e : ℚ} {f : (B ⊗ᵦ D).fiber ⟶ₒ (B' ⊗ᵦ D').fiber}
    {L : A.Form A.G.unit} (hL : L.mass ≤ C * e)
    (hf : (B ⊗ᵦ D).form.Integral (L.twist (B' ⊗ᵦ D').form) f)
    (test : ∀ i j r s : ℚ, 0 ≤ i → i < w → 0 ≤ j → j < u → 0 < r → 0 < s → r+s < i+j+e →
      f.map (x i ⊗ₛ y j) ≤ (x' r).cross (y' s))
    (h : ¬f.range ≤ X.cross Y) :
    ∃ Z : B.Cut, Z ≠ ⊤ ∧
      (rampLat v R B x).bundle.strict (R*(s+t-d-(1-C/R)*e)) ≤ Z ∧
      ∀ U, f.map (U ⊗ₛ ⊤) ≤ X.cross Y → U ≤ Z := by
  refine descent (B := (rampLat v R B x).bundle) (D := (rampLat v R D y).bundle)
    (B' := (rampLat v R B' x').bundle) (D' := (rampLat v R D' y').bundle)
    ?_ h hX hY hd (mass_shift_le v hn hR hL s t d)
  rw [form_tensor v hR hx hy, form_tensor v hR hx' hy']
  exact v.integral_flag_shift
    (v.validFlag_tensor (hx.valid v hR) (hy.valid v hR))
    (v.validFlag_tensor (hx'.valid v hR) (hy'.valid v hR)) hf
    (hx.test hy hx' hy' _ _ hR e f.gc test)

end OAI.NumberTheory.BSD.Mixed
