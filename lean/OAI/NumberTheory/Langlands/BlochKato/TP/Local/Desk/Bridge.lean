module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Braid

/-! # Homogeneity tariffs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk) (g : Latch)

/-- Prior of weighted total degree at least a given bound (relative
to the current rectangle's lower corner). -/
def uphill : RShape D :=
  (Shape.unary D.B (D.bot g.x)).triangle
    (Shape.unary D.B ((g.n:ℝ)⁻¹ • D.bot g.y))

/-- Unweighted upper total order prior (for a line). -/
def downhill (x y : Q) : RShape D :=
  (Shape.unary D.B (D.top x)).triangle
    (Shape.unary D.B (D.top y))

/-- Fee per x width when tracking the x-graph. -/
def roll := D.top g.x + (g.n:ℝ)⁻¹ • D.top g.y

theorem top_le_roll : D.top g.x ≤ D.roll g :=
  le_add_of_nonneg_right (smul_nonneg (inv_nonneg.mpr g.np.le) (D.top_nonneg _))

theorem roll_full : (g.n:ℝ) • D.roll g = D.full g := by
  rw [roll,smul_add,smul_inv_smul₀ g.np.ne']; rfl

theorem roll_tail :
    D.dress g.i g.tail ≤ (g.n:ℝ) • D.roll g - (g.n:ℝ) • D.top g.x := by
  rw [roll_full,full,add_sub_cancel_left]
  exact D.dress_tail g

namespace Can

theorem atom {x : Q} {s : ℝ} (hs : 0 < s) :
    Can (.unary D.B (s⁻¹ • D.bot x)) x.1 (X x.2) (D.top x) s := by
  have h : 0 ≤ s⁻¹ • D.bot x := smul_nonneg (inv_nonneg.mpr hs.le) (D.bot_nonneg _)
  refine Tariff.can (Shape.unary_regular D.closed h)
    (Tariff.unary h hs.le (integral_X _) fun r hr => ?_)
  rw [smul_inv_smul₀ hs.ne', ← D.sh_eq]
  exact (D.T_X x.1 x.2 hr).ok

theorem uphill_x : Can (D.uphill g) g.i (X g.xId) (D.top g.x) 1 := by
  unfold uphill
  have hx := Shape.unary_regular D.closed (D.bot_nonneg g.x)
  have hy := Shape.unary_regular D.closed
    (smul_nonneg (inv_nonneg.mpr g.np.le) (D.bot_nonneg g.y))
  rw [← add_zero (1:ℝ)]
  exact triangle hx hy zero_le_one le_rfl
    (by simpa using atom D (x := g.x) zero_lt_one)
    ((marked hy _ _).mono hy (D.sh_le g.x))

theorem uphill_y : Can (D.uphill g) g.i (X g.yId) (D.top g.y) g.n := by
  have hx := Shape.unary_regular D.closed (D.bot_nonneg g.x)
  have hy := Shape.unary_regular D.closed
    (smul_nonneg (inv_nonneg.mpr g.np.le) (D.bot_nonneg g.y))
  simp only [uphill]
  have h := triangle hx hy (t := 0) le_rfl g.np.le
    ((marked hx g.i g.yId).mono hx (D.sh_le g.y)) (atom D (x := g.y) g.np)
  simpa only [zero_add] using h

variable {D g} {F : RShape D} (hf : F.Regular)

include hf in
/-- Braid on a homogeneous graph with the uphill prior allows x at
the standard charge, earning also one total lower frequency. -/
theorem uphill_bridge (hu : (D.uphill g).Regular)
    (hb : (braid g.x F ((D.uphill g).change Prod.fst)).Regular)
    (hc : g.c = 0) (hp : Can F g.i g.needle.f (D.full g) g.n) :
    Can (braid g.x F ((D.uphill g).change Prod.fst)) g.i (X g.xId) (D.roll g) (1,1) := by
  have hy := (uphill_y D g).mono hu (D.full_y g)
  have hz : Can (D.uphill g) g.i g.tail (D.full g) g.n := tail g hu hy (.inl hc)
  have hx : Can (D.uphill g) g.i g.needle.f (D.full g) g.n := by
    have hx := ((uphill_x D g).pow hu g.n).mono hu (D.full_x g)
    rw [smul_eq_mul,mul_one] at hx
    exact hx.sub hu hz
  apply braid_X (p := g.needle) hf (hu.change Shape.rate_fst) hb
    zero_le_one (D.roll_tail g)
  · simpa only [Latch.needle_n,Latch.needle_i,roll_full] using hp
  · rw [Latch.needle_n,mul_one,roll_full]
    exact change hu Shape.rate_fst ⟨g.np.le,g.np.le⟩ hx
  · rw [Latch.needle_n,mul_one,roll_full]
    exact change hu Shape.rate_fst ⟨g.np.le,le_rfl⟩ hz

variable (D) (i : ℕ) (x y : ℕ)

theorem downhill_x :
    Can (D.downhill (i,x) (i,y)) i (X x) (D.top (i,x) + D.top (i,y)) 1 := by
  have hx := Shape.unary_regular D.closed (D.top_nonneg (i,x))
  have hy := Shape.unary_regular D.closed (D.top_nonneg (i,y))
  rw [← zero_add (1:ℝ)]
  apply triangle hx hy le_rfl zero_le_one
  · exact (marked hx i x).mono hx ((D.sh_le _).trans
      (le_add_of_nonneg_right (D.top_nonneg _)))
  · apply low (D.top_nonneg _) zero_le_one (integral_X _)
    rw [D.dress_X,one_smul,add_sub_cancel_right]

theorem downhill_y :
    Can (D.downhill (i,x) (i,y)) i (X y) (D.top (i,x) + D.top (i,y)) 1 := by
  have hx := Shape.unary_regular D.closed (D.top_nonneg (i,x))
  have hy := Shape.unary_regular D.closed (D.top_nonneg (i,y))
  rw [← add_zero (1:ℝ)]
  apply triangle hx hy zero_le_one le_rfl
  · apply low (D.top_nonneg _) zero_le_one (integral_X _)
    rw [D.dress_X,one_smul,add_sub_cancel_left]
  · exact (marked hy i y).mono hy ((D.sh_le _).trans
      (le_add_of_nonneg_left (D.top_nonneg _)))

theorem downhill_one :
    Can (D.downhill (i,x) (i,y)) i 1 (D.top (i,x) + D.top (i,y)) 2 := by
  have hx := Shape.unary_regular D.closed (D.top_nonneg (i,x))
  have hy := Shape.unary_regular D.closed (D.top_nonneg (i,y))
  have hd : D.dress i 1 = 0 := by simpa using D.dress_C i 1
  rw [show (2:ℝ) = 1+1 by norm_num]
  apply triangle hx hy zero_le_one zero_le_one
  · apply low (D.top_nonneg _) zero_le_one integral_one
    rw [hd,one_smul,add_sub_cancel_left]
    exact D.top_nonneg _
  · apply low (D.top_nonneg _) zero_le_one integral_one
    rw [hd,one_smul,add_sub_cancel_right]
    exact D.top_nonneg _

end Can

variable {D}

/-- Extra tests for crossing two line projections:
input is splittable at the second line jointly with total upper.
Parameter (r,s). Triangle tests G(t) versus downhill(r+s−t). -/
def mirror (T G : RShape D) : TwinShape D :=
  (G.change Prod.snd).joint (T.change (fun p => p.1 + p.2))

variable {F T G : RShape D} {i : ℕ} {f : Film} {c : D.U}
variable (ht : T.Regular) (hg : G.Regular)

include ht hg

namespace Can

theorem viaMirror {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht' : 0 ≤ t)
    (h : Can G i f c s) (k : Can T i f c (r+t)) :
    Can (mirror T G) i f c (r,s+t) :=
  joint (hg.change Shape.rate_snd) (ht.change (Shape.rate_fst.plus Shape.rate_snd))
    hs ht' (change hg Shape.rate_snd ⟨hr,hs⟩ h)
      (change ht (Shape.rate_fst.plus Shape.rate_snd) ⟨hr,ht'⟩ k)

end Can

omit ht hg

/-- Line polynomial with scalar integral center. -/
def stroke (x y : ℕ) (a : Intpt) : Film := X x - (X y + C (a:K))

theorem line_eq (i : ℕ) {x y : ℕ} (hxy : x ≠ y) (a : Intpt) :
    (Latch.line i hxy a).needle.f = stroke x y a := by
  simp [stroke,Latch.line,Needle.f,Latch.tail,Latch.x]

variable (hf : F.Regular)
include hf hg

namespace Can

/-- Crossed tariffs. -/
theorem cross {x y : ℕ} {a b : Intpt} (ht : (D.downhill (i,x) (i,y)).Regular)
    (he : (mirror (D.downhill (i,x) (i,y)) G).Regular)
    (hb : (braid (i,x) F (mirror (D.downhill (i,x) (i,y)) G)).Regular)
    (h : Can F i (stroke x y a) (D.top (i,x) + D.top (i,y)) 1)
    (k : Can G i (stroke x y b) (D.top (i,x) + D.top (i,y)) 1) :
    Can (braid (i,x) F (mirror (D.downhill (i,x) (i,y)) G)) i 1
        (D.top (i,x)+D.top (i,y)) (1,1) ∧
    Can (braid (i,x) F (mirror (D.downhill (i,x) (i,y)) G)) i (X x)
        (D.top (i,x)+D.top (i,y)) (1,1) := by
  let T := D.downhill (i,x) (i,y)
  let E := mirror T G
  let c := D.top (i,x)+D.top (i,y)
  let B := braid (i,x) F E
  have hx := downhill_x D i x y
  have hy := downhill_y D i x y
  have ho := downhill_one D i x y
  have hc : 0 ≤ c := add_nonneg (D.top_nonneg _) (D.top_nonneg _)
  have hc' : c - (1:ℝ) • D.top (i,x) = D.top (i,y) := by simp [c]
  have he1 : Can E i 1 c (1,1) := by
    have h2 : Can T i 1 c (1+1) := by simpa only [one_add_one_eq_two] using ho
    simpa only [zero_add] using viaMirror ht hg zero_le_one le_rfl zero_le_one
      ((one hg i).mono hg hc) h2
  have hey : Can E i (X y) c (1,0) := by
    have h1 := (marked hg i y).mono hg
      (show D.sh (i,y) ≤ c from (D.sh_le _).trans (le_add_of_nonneg_left (D.top_nonneg _)))
    simpa only [zero_add] using viaMirror ht hg (r:=1) zero_le_one le_rfl le_rfl h1
      (by simpa only [add_zero] using hy)
  have ht' : Can T i (stroke x y b) c 1 := by
    have hone := ho.weaken ht le_rfl (by norm_num : (1:ℝ) ≤ 2)
    have hbc : Can T i (C (b:K)) c 1 := by simpa using hone.mul_scalar ht b.prop
    exact hx.sub ht (hy.add ht hbc)
  have heb : Can E i (stroke x y b) c (1,1) := by
    simpa only [add_zero] using viaMirror ht hg (r:=1) zero_le_one zero_le_one le_rfl k
      (by simpa only [add_zero] using ht')
  have hea : Can E i (stroke x y a) c (1,1) := by
    rw [show stroke x y a = stroke x y b + C ((b:K)-(a:K))*1 by
      unfold stroke; rw [map_sub]; ring]
    exact heb.add he (he1.mul_scalar he (IsIntegral.sub b.prop a.prop))
  have hda : D.dress i (stroke x y a) ≤ c := by
    unfold stroke
    rw [sub_eq_add_neg]
    apply (D.dress_add ..).trans
    rw [D.dress_neg,D.dress_X]
    refine sup_le (le_add_of_nonneg_right (D.top_nonneg _)) ((D.dress_add ..).trans ?_)
    rw [D.dress_C,D.dress_X]
    exact sup_le (le_add_of_nonneg_left (D.top_nonneg _)) hc
  have hb1 : Can B i 1 c (1,1) :=
    braid_low hf he zero_le_one zero_le_one integral_one
      (by rw [hc', ← map_one (C (σ := ℕ) (R := K)),D.dress_C]; exact D.top_nonneg _)
      (he1.weaken he le_rfl ⟨le_rfl,zero_le_one⟩)
  have hby : Can B i (X y) c (1,1) :=
    braid_low hf he zero_le_one zero_le_one (integral_X _) (by rw [hc',D.dress_X]) hey
  obtain ⟨_,_,h'⟩ := h.get
  have hba : Can B i (stroke x y a) c (1,1) :=
    braid_high hf he _ zero_le_one zero_le_one h'.int hda h hea
  refine ⟨hb1,?_⟩
  rw [show X x = stroke x y a + (X y + C (a:K)*1) by unfold stroke; ring]
  exact hba.add hb (hby.add hb (hb1.mul_scalar hb a.prop))

end Can
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
