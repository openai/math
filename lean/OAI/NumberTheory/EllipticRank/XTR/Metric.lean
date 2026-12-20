module
public import OAI.NumberTheory.EllipticRank.XTR.Whole
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Flags.Curvature

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally Arena
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

theorem Frame.Code.d_sq {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y) :
    X.d Y ^ 2 = Scale.sum (fun i => (x.res i - y.res i)^2 * F.mass i) := by
  rw [Flag.d_sq_pair, x.pair x,y.pair y,x.pair y]
  focus_sum
  intro; ring

namespace Flag

variable (X Y Z W : V.Flag)

theorem d_triangle : X.d Z ≤ X.d Y + Y.d Z := Pt.d_triangle ..
theorem d_nonneg : 0 ≤ X.d Y := Pt.d_nonneg ..
theorem d_comm : X.d Y = Y.d X := Pt.d_comm ..
@[simp] theorem d_self : X.d X = 0 := Pt.d_self ..

theorem pair_diff_cs :
    X.pair Z + Y.pair W - X.pair W - Y.pair Z ≤ X.d Y * Z.d W := by
  simpa only [pair_finePt] using X.finePt.pair_diff_cs Y.finePt Z.finePt W.finePt

theorem d_add : (X+Z).d (Y+W) ≤ X.d Y + Z.d W := by
  simp only [d,finePt_add]; exact Pt.d_add ..

theorem d_scale (a : ℝˢ) (m : G.Mod a) :
    (X.scale a m).d (Y.scale a m) = max (G.res a) 0 * X.d Y := by
  simp only [d,finePt_scale,Pt.d_smul]

theorem d_shift (a : ℝˢ) (m : G.Mod a) :
    (X.shift a m).d (Y.shift a m) = X.d Y := by
  simp only [d,finePt_shift,Pt.d_shift_shift]

def mid : V.Flag := (X+Y).scale (1/2)
@[legal] theorem legal_mid : Legal (@mid G κ C) := by unfold mid; legal

theorem mid_comm : X.mid Y = Y.mid X := by rw [mid,mid,X.plus_comm]

theorem finePt_mid :
    (X.mid Y).finePt = X.finePt.seg Y.finePt (1/2) := by
  rw [mid, scale_add, finePt_add, finePt_scale, finePt_scale,
    Pt.seg_eq _ _ (by norm_num) (by norm_num),
    show G.res (1/2) = 1/2 by rtrop only, show (1:G.R)-1/2 = 1/2 by ring]

theorem d_mid_sq :
    (X.mid Y).d Z ^ 2 ≤ (X.d Z ^ 2 + Y.d Z ^ 2)/2 - X.d Y ^ 2/4 := by
  simp only [d,finePt_mid]
  exact le_trans (Pt.d_seg_sq _ _ _ (by norm_num) (by norm_num)) (by apply le_of_eq; ring)

theorem d_mid_diag_sq :
    (X.mid Y).d (Z.mid W) ^ 2 ≤ (X.d Z ^ 2 + Y.d W ^ 2)/2 := by
  simp only [d,finePt_mid]
  exact le_trans (Pt.d_seg_diag_sq _ _ _ _ (by norm_num) (by norm_num))
    (by apply le_of_eq; ring)

theorem mid_pair :
    (X.pair Z + Y.pair Z)/2 ≤ (X.mid Y).pair Z := by
  rw [mid,scale_pair,show G.res (1/2) = 1/2 by rtrop only,max_eq_left (by norm_num)]
  linarith only [X.pair_superadd Y Z]

/-- Gap for a quadrilateral with cyclic order X Y Z W.
The comparison numerically charged during padding. -/
def quadGap :=
  X.d Y^2 + Y.d Z^2 + Z.d W^2 + W.d X^2 - X.d Z^2 - Y.d W^2
@[legal] theorem legal_quadGap : Legal (@quadGap G κ C) := by unfold quadGap; legal

private lemma d_mid_aux {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c d e f u v t : K)
    (h : t ≤ (u + v)/2 - f/4) (k : u ≤ (a+b)/2-e/4) (m : v ≤ (d+c)/2-e/4) :
    t ≤ (a+b+c+d-e-f)/4 := by linarith

theorem d_mid_quad :
    (X.mid Z).d (Y.mid W)^2 ≤ X.quadGap Y Z W / 4 := by
  have h := Y.d_mid_sq W (X.mid Z)
  have k := X.d_mid_sq Z W
  have m := X.d_mid_sq Z Y
  unfold quadGap
  rw [d_comm (Y.mid W), d_comm Y (X.mid Z), d_comm W (X.mid Z)] at h
  rw [d_comm X W] at k
  rw [d_comm Z Y] at m
  exact d_mid_aux _ _ _ _ _ _ _ _ _ h m k

theorem quadGap_nonneg : 0 ≤ X.quadGap Y Z W :=
  by linarith only [X.d_mid_quad Y Z W,sq_nonneg ((X.mid Z).d (Y.mid W))]

end Flag
namespace Frame.Code
variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

def zfloor : F.Code X.zfloor := x.rescore _ _ _ _
@[simp] theorem val_zfloor (i) : x.zfloor.val i = (hfloor (x.val i) : ℝˢ) := rfl

theorem d_sq_bound (b : ℝˢ) (m : G.Mod b)
    (h : ∀ i, |x.val i - y.val i| ≤ b) :
    X.d Y ^ 2 ≤ G.res b ^ 2 * V.dim := by
  rw [x.d_sq y,← F.sum_mass]
  focus_sum
  intro i
  apply mul_le_mul_of_nonneg_right _ (F.mass_nonneg i)
  rw [res_eq,res_eq]
  have p : |G.res (x.val i) - G.res (y.val i)| ≤ G.res b := by
    rtrop only [h i, x.mod i, y.mod i, m]
  exact sq_le_sq.mpr (p.trans (le_abs_self _))

end Frame.Code

theorem Flag.zfloor_bound (X : V.Flag) :
    X.zfloor.d X ^ 2 ≤ V.dim := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  have h (i) : |x.zfloor.val i - x.val i| ≤ 1 := by
    rw [x.val_zfloor]
    generalize x.val i = t; standardize
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le t,Int.lt_floor_add_one t]
  simpa using x.zfloor.d_sq_bound x 1 G.mod_one h

end OAI.NumberTheory.RankCircuits.HX.Obj
