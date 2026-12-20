module
public import OAI.NumberTheory.EllipticRank.Oscillator.Body.Pair
public import OAI.NumberTheory.EllipticRank.Oscillator.Body.Poles
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}
variable {B C D : Obj.{0}}

variable {I : Obj.{0}} {a b c : Vec I}

theorem InBox.minus (h : InBox a) : InBox (minus a) := by
  standardize with h; intro i; simpa using h i

theorem bulb_inBox (s : IPred I) : InBox (bulb s) := by
  have h : 1 ≤ U := by trop
  standardize with h; intro; beta_reduce; split <;> simp <;> linarith

@[internal] def wickMix (a b : Vec I) : Vec I := ★(fun i => (a i + b i)/2)
theorem InBox.wickMix (h : InBox a) (k : InBox b) : InBox (wickMix a b) := by
  standardize with h k; intro i
  rw [abs_le]; constructor <;>
    linarith [abs_le.mp (h i),abs_le.mp (k i)]

namespace Wick

variable [f : HFinite I] {g : Gourd E V}
variable {X : Source E ⟶ᵢ I ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
variable (w : Wick g X Y)

include w in
theorem small_type : topS.Small I := by
  have : 0 ≤ (hcard I : ℝˢ) := by standardize; positivity
  constructor <;> first | assumption | trop [w.small]

include w in
open HMeasure in
theorem sum_mod (ha : InBox a) (hb : InBox b) :
    topS.Mod (W * hsum fun i => a i * b i * hH (coord X i)) := by
  have := w.small_type
  apply Scale.Mod.mul (by trop)
  exact heval_mod _ (by legal) (fun i _ => by trop [ha i,hb i,hH_mod (coord X i)])

theorem pairing {t s : ℝˢ} (ha : InBox a) (hb : InBox b) (hc : InBox c)
    (mt : topS.Mod t) (ms : topS.Mod s) (e : ∀ i, c i = t*a i + s*b i)
    {x : Vec I} (hx : InBox x) :
    (w.run c).pair (w.run x) =
      topS.res t * (w.run a).pair (w.run x) + topS.res s * (w.run b).pair (w.run x) := by
  rw [w.pair hc hx,w.pair ha hx,w.pair hb hx,← Scale.res_mul mt (w.sum_mod ha hx),
    ← Scale.res_mul ms (w.sum_mod hb hx),
    ← Scale.res_add (mt.mul (w.sum_mod ha hx)) (ms.mul (w.sum_mod hb hx))]
  congr 1
  standardize with f e
  simp only [FMeasure.eval_count,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [e]; ring

private theorem solve (u v z : V.Pt) (r s : topS.R) (p : 0 ≤ r) (q : 0 ≤ s)
    (hu : z.pair u = r * u.pair u + s * v.pair u)
    (hv : z.pair v = r * u.pair v + s * v.pair v)
    (hz : z.pair z = r * u.pair z + s * v.pair z) :
    z = r • u + s • v := by
  rw [← d_eq_zero,← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  have h := pair_superadd (r•u) (s•v) z
  rw [smul_pair,smul_pair,max_eq_left p,max_eq_left q,pair_comm (r•u+s•v)] at h
  rw [pair_comm u z,pair_comm v z,hu,hv,pair_comm v u,pair_self u,pair_self v] at hz h
  rw [d_sq,← pair_self,hz,Arena.Pt.norm_add_sq,Arena.Pt.norm_smul,Arena.Pt.norm_smul,
    smul_pair,pair_smul,max_eq_left p,max_eq_left q]
  linarith only [h]

theorem combine {t s : ℝˢ} (ha : InBox a) (hb : InBox b) (hc : InBox c)
    (e : ∀ i, c i = t*a i + s*b i)
    (mt : topS.Mod t := by trop) (ms : topS.Mod s := by trop)
    (p : 0 ≤ t := by trop) (q : 0 ≤ s := by trop) :
    w.run c = topS.res t • w.run a + topS.res s • w.run b :=
  solve _ _ _ _ _ (by rtrop) (by rtrop) (w.pairing ha hb hc mt ms e ha)
    (w.pairing ha hb hc mt ms e hb) (w.pairing ha hb hc mt ms e hc)

theorem add (ha : InBox a) (hb : InBox b) (hc : InBox c) (e : ∀ i, c i = a i + b i) :
    w.run c = w.run a + w.run b := by
  simpa using w.combine (t := 1) (s := 1) ha hb hc (by simpa using e)

theorem zero (e : ∀ i, a i = 0) : w.run a = 0 := by
  have h : InBox a := fun i => by rw [e]; trop
  simpa using w.combine (t := 0) (s := 0) h h h (by simp [e])

theorem mix (ha : InBox a) (hb : InBox b) :
    w.run (wickMix a b) = (w.run a).seg (w.run b) (1/2) := by
  rw [w.combine (t:=1/2) (s:=1/2) ha hb (ha.wickMix hb) (by standardize; intro i; ring)]
  rw [seg_eq _ _ (by norm_num) (by norm_num)]
  congr 2 <;> rtrop

theorem antipode (ha : InBox a) : Poles (w.run a) (w.run (minus a)) := by
  let c := Ramp.bulb (IPred.emptyP (I:=I))
  have e (i) : c i = 0 := by standardize; simp
  exact (w.add ha ha.minus (bulb_inBox IPred.emptyP) (fun i => by rw [e]; standardize; simp)).symm.trans
    (w.zero e)

theorem self_split (ha : InBox a) (hb : InBox b) :
    Split (w.run a) (w.run (minus a)) (w.run b) := by
  refine ⟨w.antipode ha,?_⟩
  rw [pair_comm _ (w.run a),pair_comm _ (w.run (minus a)),
    w.pairing (t:=-1) (s:=0) ha ha ha.minus (by trop) (by trop) (by standardize; simp) hb]
  rw [Scale.res_zero,Scale.res_neg,Scale.res_one]
  ring
