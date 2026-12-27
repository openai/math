module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatchTransfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rotation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Coeff


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active

open P2 P3 SharedCat Log Probe _root_.CategoryTheory CategoryTheory Limits
open SliceR Mask.Test

variable {C : Context} {W : WX C} {i : W.α}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  (a : Active t W i)


open scoped SharedCat.Cut

variable {x y : Word W} {d e : W.T}

abbrev Weights (W : WX C) := Ctrl W.b.u ℝ

section

variable (j : W.I)

abbrev north (r : Cut (Weights W)) := (Gate.arch j r).cuts W.dial

abbrev liftArch : Weights W →+o W.T :=
  W.dial.plain.comp ((Twist.unaryHom j).comp ((atlas W.P).ray false))

lemma match_arch (h : Match t W i d e) (r : Cut (Weights W)) :
    ∃ u, Corner t W i (north j u) (north j r) d e := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / t.band.slope.lo)
  let u := n • r
  refine ⟨u,Corners.single h ?_⟩
  change Match _ _ _ (d - liftArch j u) (e - liftArch j r)
  let L := (W.dial.eval i).comp (liftArch j)
  have R : 0 ≤ (L r).twist := (map_nonneg L r.prop).1
  constructor <;> simp only [LegTwist.eval_sub]
  · exact show (d.eval i).leg - 0 = 0 by rw [sub_zero,h.src]
  · exact show (e.eval i).leg - 0 = 0 by rw [sub_zero,h.tgt]
  · rw [LegTwist.twist_sub, LegTwist.twist_sub]
    refine h.match_twist.lower ?_ ?_
    · exact (map_nonneg L u.prop).1
    change (L r).twist ≤ _ • (L u).twist
    have um : L u = n • L r := map_nsmul L _ _
    rw [um,LegTwist.twist_nsmul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, mul_comm]
    exact le_smul_of_one_le_left R ((div_lt_iff₀ t.band.slope.pos).mp hn).le

include a in
lemma tap_arch (fe : Full y e) :
    ∃ r, IsSplitMono (tap i U y (north j r) e) := by
  obtain ⟨B,h⟩ := (W.flex_ord (.clear _) (a.valid y)).eventual.lower e
  obtain ⟨z,hz,bz⟩ := exists_ge_ge (0 : Weights W) (B j)
  let r : Cut (Weights W) := ⟨z,hz⟩
  let p := (atlas W.P).cut false r
  let q := LegTwist.pinCut (S := W.S) (L := W.L) j p
  have low : IsZero ((Γ (W.station.X y)).obj (e - q)) := by
    apply Γ_zero_of_ge (h (Twist.unary (S := W.S) j p.val).pole {j} _) (by simp)
    rintro k (rfl : k = j)
    simpa [Twist.unary,p] using bz
  have clearReg : QSlot.Reg (W.station.X y) q := W.reg_pin (.clear _) (a.valid y) j p
  have : Mono ((Γmap (QSlot.π _ [q])).app e) := clearReg.mono_sections low
  have pm : IsPMat (rays W) (W.station.slot y [q]) :=
    (W.station.gate (k := .arch j r) (Gate.wf_arch ..) (a.valid y)).scan.pm
  have : IsSplitMono ((Γmap (QSlot.π _ [q])).app e) := pm.splitMono fe _
  exact ⟨r,inferInstanceAs (IsSplitMono ((Filter W U i).map ((Γmap (QSlot.π _ [q])).app e)))⟩

end

include a in
private lemma poly (F : W.α → ℝ) : Bound.Poly W.b.u F := by
  have := a.one
  rw [show F = fun _ => F i by funext j; exact congrArg _ (Subsingleton.elim j i)]
  exact Bound.Poly.const ..

abbrev letter (l : Letter) (j : W.I) (c : ℝ) : Word W := fun _ => .ins l j c

abbrev rowB (l : Letter) (j : W.I) (c : ℝ) (r : Cut (Weights W)) (x : Word W)
    (k : W.α) : WOp (letter l j c k * x k) (.base l.ι * x k) :=
  (WAtom.bettiOut (.ins l j c) j (r.atIndex k)).op.right _

section

variable (l : Letter) (j : W.I) (c : ℝ) (r : Cut (Weights W))
include a

lemma works_row (x : Word W) :
    W.station.Works (.arch j r) 0 (rowB l j c r x) :=
  (Station.Ports.bettiOut l j (fun _ => c) r (a.valid (letter l j c))
    (fun _ => a.poly _)).right (a.valid x)

lemma split_row (x : Word W) :
    IsSplitMono (W.station.eval0 (north j r) (rowB l j c r x)) := by
  have h := (Station.Ports.bettiIn (S := W.station) l j (fun _ => c) r
    (a.valid (letter l j c)) (fun _ => a.poly _)).right (a.valid x)
  refine ⟨⟨⟨_,(a.works_row l j c r x).eval0_inv h ?_⟩⟩⟩
  intro k p z _
  rw [WOp.mat_right,rowB,WOp.mat_right, ← Matrix.mul_kronecker_mul]
  erw [WOp.mat_atom,WOp.mat_atom,WAtom.bettiIn_out,mul_one,Matrix.one_kronecker_one]

end

open Rigid

abbrev constW (W : WX C) (w : Wrd W.I) : Word W := fun _ => w

/-- A pair of words has some calibrated pairing. -/
def Score (x y : Wrd W.I) : Prop :=
  ∃ m : Paired t W i (constW W x) (constW W y), a.Heard m

variable {a} (pulse : a.Pulse)

include pulse in
lemma via_betti {l : Letter} (j : W.I) {c c' : ℝ} (h : l.Matched t.band.slope c c')
    (s : Duet W.I)
    (tail : WW.Matched t.band.slope s.src s.tgt)
    (base : a.Score (.base l.ι * s.src) (.base l.ι * s.tgt)) :
    a.Score (.ins l j c * s.src) (.ins l j c' * s.tgt) := by
  refine ⟨WW.Matched.mul (.ins h) tail, heard_high _ _ ?_⟩
  intro d e m _ fe
  obtain ⟨bm,known⟩ := base
  obtain ⟨r,spl⟩ := a.tap_arch j fe
  obtain ⟨u,corn⟩ := match_arch j m r
  refine (receipt pulse _ known
    (a.works_row l j c u (constW W s.src))
    (a.works_row l j c' r (constW W s.tgt))
    .pin (fun _ _ => HEq.rfl) corn).split ?_
  have := a.split_row l j c' r (constW W s.tgt)
  have v : IsSplitMono ((mount i U e).map
      (W.station.eval0 (north j r) (rowB l j c' r (constW W s.tgt)))) := inferInstance
  exact instIsSplitMonoComp (hf := v) (hg := spl)

open Station
open scoped Kronecker

section

variable {s t' : BSD.Shape}

abbrev row (j : s) : Matrix BSD.Shape.one s ℤ :=
  Matrix.of fun _ k => if j = k then 1 else 0

abbrev col (j : s) := (row j).transpose

lemma row_id (s : BSD.Shape) : ∑ j : s, col j * row j = (1 : Matrix s s ℤ) := by
  ext u v
  simp [Matrix.sum_apply,Matrix.mul_apply,row,col,Matrix.one_apply]
  simp only [eq_comm]

variable (W)

abbrev bx (x : Wrd W.I) (s : BSD.Shape) := constW W (.base s * x)
abbrev mx (x : Wrd W.I) (F : Matrix t' s ℤ) : ∀ i, Matrix ((bx W x t') i).ι ((bx W x s) i).ι ℤ :=
  fun _ => F ⊗ₖ (1 : Matrix x.ι x.ι ℤ)

variable {W} (a)

include a

lemma mx_works (x : Wrd W.I) (F : Matrix t' s ℤ) :
    W.station.WorksCoeff (bx W x s) (bx W x t') (mx W x F) := by
  have h : W.station.WorksCoeff (constW W (.base s)) (constW W (.base t')) (fun _ => F) := by
    refine Basic.uniform (a.valid _) (a.valid _) _ (fun _ => WW.Uniform.base ..) ?_
    obtain ⟨k,hk⟩ := (Set.finite_range (fun z : t' × s => |F z.1 z.2|)).bddAbove
    exact ⟨k,fun _ u v => hk ⟨(u,v),rfl⟩⟩
  exact h.kron (WorksCoeff.one (a.valid (constW W x)))

lemma mx_rows (s : BSD.Shape) (x : Wrd W.I) :
    ∑ j : s, W.station.ofMatrix _ _ (mx W x (row j)) ≫
      W.station.ofMatrix _ _ (mx W x (col j)) = 𝟙 _ := by
  have hx := a.valid (bx W x s)
  let B (j : s) := fun i => mx W x (col j) i * mx W x (row j) i
  have e : ∑ j, B j = 1 := by
    funext i
    rw [Finset.sum_apply]
    let I : Matrix x.ι x.ι ℤ := 1
    change ∑ j : s, (col j ⊗ₖ I) * (row j ⊗ₖ I) = 1
    dsimp only [I]
    simp only [← Matrix.mul_kronecker_mul,one_mul]
    rw [← Matrix.one_kronecker_one, ← row_id s]
    ext u v
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  calc
    _ = ∑ j, W.station.ofMatrix _ _ (B j) := Finset.sum_congr rfl fun j _ =>
      ((a.mx_works x _).ofMatrix_mul (a.mx_works x _)).symm
    _ = W.station.ofMatrix _ _ (∑ j, B j) := by
      simpa only [one_smul] using (WorksCoeff.ofMatrix_linear hx hx Finset.univ (fun _ => 1) B
        (fun j _ => (a.mx_works x _).mul (a.mx_works x _))).symm
    _ = _ := by rw [e,WorksCoeff.ofMatrix_one hx]

end

include pulse

lemma via_base (s : Duet W.I) (known : a.Score s.src s.tgt) (b : BSD.Shape) :
    a.Score (.base b * s.src) (.base b * s.tgt) := by
  obtain ⟨m,heard⟩ := known
  have m1 : Paired t W i (bx W s.src .one) (bx W s.tgt .one) := .mul .one m
  have short : a.Heard m1 := via_weave pulse m1 heard
    (fun _ => .lUnit _) (fun _ => .lUnit _) (fun _ => HEq.rfl)
  have mb : Paired t W i (bx W s.src b) (bx W s.tgt b) := .mul (.base _) m
  exact ⟨mb,via_rows pulse mb short
    (fun j => a.mx_works s.src (row j)) (fun j => a.mx_works s.tgt (row j))
    (fun _ _ _ => HEq.rfl) _ (a.mx_rows b s.tgt)⟩

lemma mul_any (z : Duet W.I) (h : z.Matches t.band.slope) (s : Duet W.I)
    (known : a.Score s.src s.tgt) :
    a.Score (z.src * s.src) (z.tgt * s.tgt) := by
  induction z using WW.ind generalizing s with
  | base b => exact via_base pulse s known b
  | atom l v =>
    exact via_betti pulse v.1 ((WW.all_atom ..).mp h) s known.choose
      (via_base pulse s known l.ι)
  | mul z w ih jh =>
    obtain ⟨hz,hw⟩ := (WW.all_mul ..).mp h
    obtain ⟨m,heard⟩ := ih hz (w * s) (jh hw s known)
    refine ⟨WW.Matched.mul h.matched known.choose,via_weave pulse _ heard
      (fun _ => .assoc (Duet.src z) (Duet.src w) s.src)
      (fun _ => .assoc (Duet.tgt z) (Duet.tgt w) s.tgt) (fun _ => HEq.rfl)⟩

lemma any (z : Duet W.I) (h : z.Matches t.band.slope) :
    a.Score z.src z.tgt := by
  obtain ⟨m,heard⟩ := mul_any pulse z h 1 ⟨_,a.heard_one⟩
  exact ⟨h.matched,via_weave pulse _ heard
    (fun _ => (WW.Weave.rUnit z.src).symm)
    (fun _ => (WW.Weave.rUnit z.tgt).symm) (fun _ => HEq.rfl)⟩

public theorem Pulse.heard (m : Paired t W i x y) : a.Heard m := by
  have := a.one
  obtain ⟨z,h,hx,hy⟩ := Duet.exists_of_matched m
  have X : x = constW W z.src := funext fun j => (Subsingleton.elim i j) ▸ hx.symm
  have Y : y = constW W z.tgt := funext fun j => (Subsingleton.elim i j) ▸ hy.symm
  subst x y
  exact (any pulse z h).choose_spec

public theorem Pulse.tuned : ∃ w, a.TunedFlow w :=
  ⟨⟨fun m => (pulse.heard m).choose⟩,by intro x y m; exact (pulse.heard m).choose_spec⟩

public theorem Pulse.motion : ∃ m : Flow t W i, m.Coherent ∧ m.Normal := by
  obtain ⟨m,h⟩ := pulse.tuned
  exact ⟨m,h.coherent pulse,h.normal⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active
