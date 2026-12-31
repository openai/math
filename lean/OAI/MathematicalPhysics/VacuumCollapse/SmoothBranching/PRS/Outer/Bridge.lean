module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer.Aligned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.StartBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# The two full strips

Aligned data give a bridge in the sense of Sphere.Caps. The seam
path in each sleeve gives the boundary of the strip; we invert
its time globally and check the early geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set Sphere DeckStat
open Sphere.Caps hiding Pair
open scoped ContDiff Topology FastInstances

namespace Sleeve
open scoped DecArith

variable (W : Sleeve)

def inv := Function.invFun W.cut.s

def strip : Strip := ⟨W.p, -4, W.cut.y ∘ W.inv⟩

namespace Good

variable {W} {n : ℕ} {g : Radial} {m : ℝ} (h : W.Good n g m)
include h

lemma mono : StrictMono W.cut.s := strictMono_of_deriv_pos h.slope

lemma top : Tendsto W.cut.s atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [h.late, eventually_ge_atTop (a + Real.log (g.R m))] with _ u v
  rwa [u.1,le_sub_iff_add_le]

lemma onto : Function.Surjective W.cut.s := h.cd_s.continuous.surjective h.top h.bot

lemma inv (t) : W.inv (W.cut.s t) = t :=
  Function.leftInverse_invFun h.mono.injective t

lemma edge (t) : W.strip.edge (W.cut.s t) = W.cut.y t :=
  congrArg _ (h.inv t)

lemma cd_edge (hn : n ≠ 0) : ContDiff ℝ n W.strip.edge := by
  apply h.cd_y.comp
  apply contDiff_iff_contDiffAt.2
  intro s
  obtain ⟨t,rfl⟩ := h.onto s
  obtain ⟨f,c,_,r⟩ := exists_inverse h.cd_s.contDiffAt hn (h.slope t).ne'
  apply c.congr_of_eventuallyEq
  filter_upwards [r] with y e
  exact (congrArg W.inv e).symm.trans (h.inv _)

lemma bounded : ∃ B, ∀ s, W.strip.edge s < B := by
  obtain ⟨_,e⟩ := h.early
  obtain ⟨a,l⟩ := eventually_atBot.mp e
  obtain ⟨b,u⟩ := eventually_atTop.mp h.late
  obtain ⟨C,j⟩ := isCompact_Icc (a := a) (b := b) |>.bddAbove_image h.cd_y.continuous.continuousOn
  refine ⟨max 0 (max m C) + 1, fun s => ?_⟩
  obtain ⟨t,rfl⟩ := h.onto s
  rw [h.edge]
  apply lt_add_of_le_of_pos _ zero_lt_one
  rcases le_total t a with lt|lt
  · exact le_sup_of_le_left ((l t lt).1.2.trans (by norm_num))
  apply le_sup_of_le_right
  rcases le_total t b with gt|gt
  · exact le_sup_of_le_right (j ⟨t,⟨lt,gt⟩,rfl⟩)
  · rw [(u t gt).2.1]
    exact le_max_left ..

lemma edge_sign (hn : n ≠ 0) (t) :
    deriv W.strip.edge (W.cut.s t) < W.p.q (W.cut.s t,W.strip.edge (W.cut.s t)) := by
  have n0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have e : W.strip.edge ∘ W.cut.s = W.cut.y := funext h.edge
  have dy : deriv W.cut.y t = deriv W.strip.edge (W.cut.s t) * deriv W.cut.s t := by
    rw [← e,deriv_comp t ((h.cd_edge hn).differentiable n0 _) (h.cd_s.differentiable n0 _)]
  have p := h.lapse t
  rw [Cut.d,dy,mul_pos_iff_of_pos_left (h.slope t),sub_pos,
    mul_comm (deriv W.cut.s t),
    mul_lt_mul_iff_of_pos_right (h.slope t)] at p
  rw [h.edge]
  exact p

end Good

variable {W}

namespace Near
open scoped RealArith

variable {s y Z M : ℝ} (h : W.Near Z s y)
include h

lemma low (l : y ≤ -2.5) : W.p.q (s,y) ≤ -0.1 := by
  darith [l, sq_nonneg (y+2.5),abs_le.mp h.q]

lemma high (l : -1.5 ≤ y) (u : y ≤ -0.9) : 0.1 ≤ W.p.q (s,y) := by
  darith [l,u,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u),abs_le.mp h.q]

lemma expansion (u : y ≤ -1.5) : W.p.k (s,y) ≤ -0.1 := by
  darith [u,abs_le.mp h.k]

lemma gas {v} (hv : W.p.gas ((s,y),v) ≠ 0) : y ∈ Icc (-2.5) (-1.5) := by
  have e := not_lt.mp (fun n => hv ((h.dark n).self_of_nhds v))
  constructor <;> darith [abs_le.mp e]

lemma bounds (l : -4 ≤ y) (u : y ≤ -0.9) (m : 10 ≤ M) (z : Z ≤ M) :
    |W.p.q (s,y)| ≤ M ∧ |W.p.k (s,y)| ≤ M ∧ |Pulse.dy W.p.k (s,y)| ≤ M ∧
    W.p.R (s,y) ∈ Icc M⁻¹ M ∧ W.p.l (s,y) ∈ Icc M⁻¹ M ∧
    W.p.P (s,y) ∈ Icc M⁻¹ M ∧ W.p.Support M (s,y) := by
  have n : y < 0 := by darith [u]
  have mi : M⁻¹ ≤ 1/10 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) m
  have a : 1/y ≤ -(1/4) := by rw [div_le_iff_of_neg n]; rarith [l]
  have b : -2 ≤ 1/y := by rw [le_div_iff_of_neg n]; darith [u]
  refine ⟨abs_le.mpr ?_, abs_le.mpr ?_, h.dy_k.trans z, ?_, ?_, ?_,
    fun v hv => Ioo_subset_Ioo_right z (h.support v hv)⟩
  · constructor <;>
      darith [m,l,n,sq_nonneg y,mul_nonneg (sub_nonneg.mpr l) (neg_nonneg.mpr n.le),
        abs_le.mp h.q]
  · constructor <;> darith [l,u,m,abs_le.mp h.k]
  · constructor <;> darith [l,u,m,mi,abs_le.mp h.R]
  · constructor <;> darith [a,b,m,mi,abs_le.mp h.l]
  · constructor <;> darith [l,u,m,mi,abs_le.mp h.P]

end Near

namespace Good

variable {n : ℕ} {g : Radial} {m : ℝ} (h : W.Good n g m)
include h

lemma core' (s y : ℝ) (l : y ≤ -4) : W.p.Same Pulse.flat (s,y) (s,y) := by
  obtain ⟨t,rfl⟩ := h.onto s
  exact h.core _ _ l

lemma early' : ∀ᶠ S in atBot, ∃ M, W.strip.Early S (-2.5) (-1.5) 0.1 M := by
  obtain ⟨Z,e⟩ := h.early
  obtain ⟨a,l⟩ := eventually_atBot.mp e
  filter_upwards [eventually_le_atBot (W.cut.s a)] with S la
  have j {s} (ls : s ≤ S) : W.strip.edge s ∈ Icc (-1.1) (-0.9) ∧
      ∀ y ∈ Icc (-4) (W.strip.edge s), W.Near Z s y := by
    obtain ⟨t,rfl⟩ := h.onto s
    rw [h.edge]
    exact l t (h.mono.le_iff_le.mp (ls.trans la))
  refine ⟨max 10 Z,{
    left_lt := by change (-4 : ℝ) < _; norm_num
    gap := by norm_num
    buffer := ⟨-1.1,by norm_num,fun _ ls => (j ls).1.1⟩
    rate := by norm_num
    big := (show (0:ℝ) < 10 by norm_num).trans_le (le_max_left ..)
    expansion := ?_
    low_sign := ?_
    high_sign := ?_
    gas := fun ls hy => ((j ls).2 _ hy).gas
    bounds := fun ls hy => ((j ls).2 _ hy).bounds hy.1 (hy.2.trans (j ls).1.2)
      (le_max_left ..) (le_max_right ..)
    endpoint := ?_ }⟩
  · intro s y ls hy
    exact ((j ls).2 y ⟨by darith [hy.1], by darith [hy.2,(j ls).1.1]⟩).expansion hy.2
  · intro s y ls hy
    exact ((j ls).2 y ⟨hy.1, by darith [hy.2,(j ls).1.1]⟩).low hy.2
  · intro s y ls hy
    exact ((j ls).2 y ⟨by darith [hy.1],hy.2⟩).high hy.1 (hy.2.trans (j ls).1.2)
  · obtain ⟨⟨l',_⟩,e'⟩ := j le_rfl
    exact (e' _ ⟨by darith [l'],le_rfl⟩).dark
      (lt_of_lt_of_le (by darith [l']) (le_abs_self _))

lemma good (hn : n ≠ 0) : ∀ᶠ S in atBot, W.strip.Good n 0 S := by
  filter_upwards [h.early'] with S e
  refine ⟨h.cd_edge hn,h.bounded,?_,?_,?_,fun _ => rfl,fun _ => h.core',?_,_,_,_,e⟩
  · intro s
    obtain ⟨t,rfl⟩ := h.onto s
    rw [h.edge]; exact h.width t
  · intro s
    change W.p.q (s,-4) < _
    rw [(h.core' _ _ le_rfl).q_eq]; norm_num [Pulse.flat]
  · intro s
    obtain ⟨t,rfl⟩ := h.onto s
    exact h.edge_sign hn t
  · rintro ⟨s,y⟩ j
    obtain ⟨t,rfl⟩ := h.onto s
    have u : y ≤ W.strip.edge (W.cut.s t) := j.1
    rw [h.edge] at u
    exact h.solves t y u

lemma inward (t) : W.cut.Inward W.p n t :=
  ⟨h.cd_s.contDiffAt,h.cd_y.contDiffAt,h.slope t,h.lapse t⟩

lemma exact_region : ∀ᶠ s in atTop, ∀ y ≤ m,
    W.strip.covers 0 (s,y) ∧ W.p.Agree g.pulse (s,y) := by
  obtain ⟨a,e⟩ := eventually_atTop.mp h.late
  filter_upwards [eventually_ge_atTop (W.cut.s a)] with s hs
  obtain ⟨t,rfl⟩ := h.onto s
  obtain ⟨_,y',j⟩ := e t (h.mono.le_iff_le.mp hs)
  intro y l
  exact ⟨⟨l.trans_eq (y'.symm.trans (h.edge t).symm),by simp⟩,j y l⟩

end Good
end Sleeve

def flipSide : Side → Bool
| .past => false
| .future => true

def offset (p : Pair) (i) := Real.log ((p.rad i).R (p.m i))

def marks (p : Pair) : Marks where
  profile i := p.rad (flipSide i)
  window i := Iic (p.m (flipSide i))
  u := p.m false
  v := p.m true
  w := offset p true - offset p false

def bridge (M : Bool → Sleeve) : Bridge where
  W i := (M (flipSide i)).strip
  cut i := (M (flipSide i)).cut

namespace Aligned

variable {n : ℕ} {p : Pair} {M : Bool → Sleeve} (h : Aligned n p M)
include h

omit h in
private lemma zz (i) : sides 0 (0:ℝ) i = 0 := by cases i <;> rfl

lemma runs (hn : n ≠ 0) : (bridge M).Runs n 0 where
  strip i := by rw [zz]; exact (h.good (flipSide i)).good hn
  meets t := by
    have f := h.pair false t
    refine Cut.meet ((h.good false).inward t) ((h.good true).inward t)
      (.of_forall fun _ => (h.pair false _).lapse) f.gain f.area f.expansion ?_ f.gas
    dsimp only [bridge, flipSide, Sleeve.strip]
    rw [f.lapse,mul_comm (deriv _ _)]
    exact (h.pair true t).expansion.symm
  covers i t := by
    rw [zz]
    exact ⟨((h.good (flipSide i)).edge t).ge,by simp⟩
  tendsto i := (h.good (flipSide i)).bot
  edge i := .of_forall fun t => ((h.good (flipSide i)).edge t).symm

lemma launch : ∃ S, (bridge M).Launch 0 (marks p) S (offset p false) := by
  obtain ⟨a,l⟩ := eventually_atTop.mp ((h.good false).late.and (h.good true).late)
  obtain ⟨b,e⟩ := eventually_atTop.mp
    (eventually_all.mpr fun i : Bool => (h.good i).exact_region)
  refine ⟨max b (a - offset p false), ?_, ?_⟩
  · intro s hs
    obtain ⟨⟨l₀,y₀,_⟩,l₁,y₁,_⟩ := l _ (sub_le_iff_le_add.mp ((le_max_right ..).trans hs))
    exact ⟨Prod.ext (l₀.trans (add_sub_cancel_right ..)) y₀,
      Prod.ext (l₁.trans (by unfold marks offset; dsimp; ring)) y₁⟩
  · intro i s y hs hy
    rw [zz]
    exact e s ((le_max_left ..).trans hs) (flipSide i) y hy

end Aligned

lemma Moves.route {n : ℕ} {p : Pair} (h : Moves n p) (hn : n ≠ 0) :
    ∃ (w : Bridge) (S c : ℝ), w.Runs n 0 ∧ w.Launch 0 (marks p) S c := by
  obtain ⟨M,j⟩ := h
  obtain ⟨S,l⟩ := j.launch
  exact ⟨bridge M,S,_,j.runs hn,l⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer
