module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Flow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Tactic.DeriveFintype

/-!
# Uniqueness for regular radial solutions

A maximum argument suffices on compact domains: to force uniqueness,
give a Lyapunov function φ which has an inward direction of strict
decrease at points of disagreement. Require this both for radial
directions and for signed transport directions (for disagreement of
the gas there).

* `Unique.across` for joining along a transverse section (local).
* `Unique.rectangle` for comparing Scri evolutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Unique

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

open scoped RealArith

variable {p p' : Pulse} {Z ν : ℝ} {S : Set (ℝ × ℝ)} {t : ℝ × ℝ}

public structure Here (p : Pulse) (ν Z : ℝ) (t : ℝ × ℝ) : Prop where
  reg : p.Regular 1 t
  along : p.Along ν t
  supp : p.Support Z t

structure Tube (p p' : Pulse) (ν Z : ℝ) (S : Set (ℝ × ℝ)) : Prop where
  compact : IsCompact S
  nonneg : 0 ≤ Z
  left {t : ℝ × ℝ} : t ∈ S → Here p ν Z t
  right {t : ℝ × ℝ} : t ∈ S → Here p' ν Z t

set_option backward.isDefEq.respectTransparency.types false in
inductive Label
| q | k | R | l | P | gas
deriving Fintype

def Label.read : Label → Pulse → Gas
  | q, p => fun x => p.q x.1
  | k, p => fun x => p.k x.1
  | R, p => fun x => p.R x.1
  | l, p => fun x => p.l x.1
  | P, p => fun x => p.P x.1
  | gas, p => p.gas

def Label.diff (i : Label) (p p' : Pulse) : Gas := i.read p - i.read p'

def Close (p p' : Pulse) (t : ℝ × ℝ) (d : ℝ) : Prop :=
  ∀ (i : Label) u, |i.diff p p' (t,u)| ≤ d

lemma same (h : Close p p' t 0) : p.Same p' t t :=
  let e i u := sub_eq_zero.mp (abs_nonpos_iff.mp (h i u))
  ⟨e .q 0, e .k 0, e .R 0, e .l 0, e .P 0, e .gas⟩

variable {x : Phase}

lemma Here.cd (h : Here p ν Z x.1) (i : Label) : ContDiffAt ℝ 1 (i.read p) x := by
  have c {f : Data} (hf : ContDiffAt ℝ (1 : ℕ) f x.1) :
      ContDiffAt ℝ 1 (fun w : Phase => f w.1) x := hf.comp x contDiffAt_fst
  cases i
  · exact c h.reg.cd_q
  · exact c h.reg.cd_k
  · exact c h.reg.cd_R
  · exact c h.reg.cd_l
  · exact c h.reg.cd_P
  · exact h.reg.cd_gas _

def wind (p : Pulse) : Pot := ⟨p.q, p.k, fun _ => 0⟩

def Label.dir : Label → Pulse → Phase → Phase
  | gas => fun p => (wind p).field
  | _ => fun _ _ => ((0,1),0)

lemma Here.carry (h : Here p ν Z x.1) : (wind p).Carries ν p.gas x :=
  ⟨(h.cd .gas).differentiableAt one_ne_zero, h.along.transport _⟩

/-! ## Differential inequality -/

namespace Tube
variable (h : Tube p p' ν Z S)

def domain (_ : Tube p p' ν Z S) : Set Phase := S ×ˢ Icc 0 Z

lemma comp : IsCompact h.domain := h.compact.prod isCompact_Icc

def Cost (f : Gas) (C : ℝ) : Prop :=
  ∀ x ∈ h.domain, ∀ d, Close p p' x.1 d → |f x| ≤ C*d

def OK (f : Gas) : Prop := ∃ C, h.Cost f C

structure Couple (a b : Gas) : Prop where
  left : ContinuousOn a h.domain
  right : ContinuousOn b h.domain
  ok : h.OK (a - b)

section
variable {h} {a b c d : Gas}

lemma OK.add (ha : h.OK a) (hb : h.OK b) : h.OK (a + b) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  exact ⟨A+B, fun x hx d hd => (abs_add_le ..).trans
    ((add_le_add (ha x hx d hd) (hb x hx d hd)).trans_eq (add_mul ..).symm)⟩

lemma OK.neg (ha : h.OK a) : h.OK (-a) := by
  obtain ⟨A,ha⟩ := ha
  exact ⟨A,fun x hx d hd => (abs_neg ..).trans_le (ha x hx d hd)⟩

lemma OK.mul (ha : h.OK a) (hb : ContinuousOn b h.domain) : h.OK (a * b) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := h.comp.exists_bound_of_continuousOn hb
  exact ⟨A*B,fun x hx d hd => (abs_mul ..).trans_le
    ((mul_le_mul (ha x hx d hd) (hb x hx) (abs_nonneg _) ((abs_nonneg _).trans
      (ha x hx d hd))).trans_eq (mul_right_comm ..))⟩

lemma OK.congr (ha : h.OK a) (e : ∀ x ∈ h.domain, b x = a x) : h.OK b := by
  obtain ⟨A,ha⟩ := ha
  exact ⟨A,fun x hx d hd => by rw [e x hx]; exact ha x hx d hd⟩

lemma Couple.add (ha : h.Couple a b) (hc : h.Couple c d) : h.Couple (a+c) (b+d) :=
  ⟨ha.left.add hc.left, ha.right.add hc.right,
    by rw [add_sub_add_comm]; exact ha.ok.add hc.ok⟩

lemma Couple.neg (ha : h.Couple a b) : h.Couple (-a) (-b) :=
  ⟨ha.left.neg, ha.right.neg, by simpa [sub_eq_add_neg,add_comm] using ha.ok.neg⟩

lemma Couple.sub (ha : h.Couple a b) (hc : h.Couple c d) : h.Couple (a-c) (b-d) := by
  simpa [sub_eq_add_neg] using ha.add hc.neg

lemma Couple.mul (ha : h.Couple a b) (hc : h.Couple c d) : h.Couple (a*c) (b*d) :=
  ⟨ha.left.mul hc.left, ha.right.mul hc.right,
    by rw [show a*c-b*d=(a-b)*c+(c-d)*b by ring]
       exact (ha.ok.mul hc.left).add (hc.ok.mul ha.right)⟩

end

lemma const (k : ℝ) : h.Couple (fun _ => k) (fun _ => k) :=
  ⟨continuousOn_const,continuousOn_const,0,by simp [Cost]⟩

lemma read (i : Label) : h.Couple (i.read p) (i.read p') :=
  ⟨fun _ hx => ((h.left hx.1).cd i).continuousAt.continuousWithinAt,
    fun _ hx => ((h.right hx.1).cd i).continuousAt.continuousWithinAt,
    1,fun _ _ _ hd => (hd i _).trans_eq (one_mul _).symm⟩

include h

lemma density {r : Pulse} (hr : ∀ t ∈ S, Here r ν Z t) :
    ∀ᶠ C in atTop, ∀ t ∈ S, Density (fun u => r.gas (t,u)) Z C := by
  obtain ⟨K,hk⟩ := h.comp.exists_bound_of_continuousOn (f := r.gas)
    (fun _ hx => ((hr _ hx.1).reg.cd_gas _).continuousAt.continuousWithinAt)
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 0] with C hC h0 t ht
  have k := hr t ht
  refine ⟨continuous_iff_continuousAt.mpr (fun u => ((k.reg.cd_gas u).continuousAt).comp
    (continuousAt_const.prodMk continuousAt_id)), k.supp, fun u => ?_⟩
  by_cases e : r.gas (t,u) = 0
  · simpa [e]
  exact (hk _ ⟨ht,Ioo_subset_Icc_self (k.supp _ e)⟩).trans hC

lemma mu (n : ℕ) : h.Couple (fun x => p.μ n x.1) (fun x => p'.μ n x.1) := by
  refine ⟨fun _ hx => (((h.left hx.1).reg.cd_μ n).continuousAt.comp
      continuousAt_fst).continuousWithinAt,
    fun _ hx => (((h.right hx.1).reg.cd_μ n).continuousAt.comp
      continuousAt_fst).continuousWithinAt, ?_⟩
  obtain ⟨C,hc,hc'⟩ := ((h.density fun _ => h.left).and (h.density fun _ => h.right)).exists
  exact ⟨_, fun x hx _ hd => (hc x.1 hx.1).lip (hc' _ hx.1) h.nonneg (hd .gas) n⟩

lemma residual : h.OK ((wind p).residual ν p'.gas) := by
  obtain ⟨C₀,hc⟩ := h.comp.exists_bound_of_continuousOn (f := fderiv ℝ p'.gas)
    (fun _ hx => (((h.right hx.1).cd .gas).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  obtain ⟨C,hg,hZ,hC⟩ := ((h.density fun _ => h.right).and
    ((eventually_ge_atTop Z).and (eventually_ge_atTop C₀))).exists
  exact ⟨_, fun x hx _ hd => (h.right hx.1).carry.residual_le (v := wind p)
    (hd .q _) (hd .k _) ((abs_of_nonneg hx.2.1).trans_le (hx.2.2.trans hZ))
    ((hg x.1 hx.1).bound x.2) ((hc _ hx).trans hC)⟩

end Tube

def rhs (p : Pulse) (ν : ℝ) (i : Label) (x : Phase) : ℝ :=
  let t := x.1
  match i with
  | .q => -p.k t
  | .k => -2 + 3 * p.A t + 3 * p.C t
  | .R => -p.l t * p.R t
  | .l => p.l t ^ 2 - p.D t
  | .P => (1 - 2 * p.A t - p.C t) * 2⁻¹
  | .gas => (ν + 2*p.k t) * p.gas x

lemma Here.rate (h : Here p ν Z x.1) (i : Label) :
    fderiv ℝ (i.read p) x (i.dir p x) = rhs p ν i x := by
  have d {f : Data} (hf : ContDiffAt ℝ (1 : ℕ) f x.1) :
      fderiv ℝ (fun w : Phase => f w.1) x ((0,1),0) = Pulse.dy f x.1 :=
    DFunLike.congr_fun (((hf.differentiableAt (by decide)).hasFDerivAt.comp x
      (hasFDerivAt_fst (p := x))).fderiv) _
  cases i
  · exact (d h.reg.cd_q).trans h.along.dy_q
  · exact (d h.reg.cd_k).trans h.along.dy_k
  · exact (d h.reg.cd_R).trans h.along.dy_R
  · exact (d h.reg.cd_l).trans h.along.dy_l
  · exact (d h.reg.cd_P).trans (h.along.dy_P.trans (div_eq_mul_inv ..))
  · exact h.along.transport _

namespace Tube
variable (h : Tube p p' ν Z S)

lemma rhs_ok (i : Label) : h.OK (rhs p ν i - rhs p' ν i) := by
  have k := h.read .k
  have l := h.read .l
  have r := h.read .R
  have a := ((h.const 2).mul l).mul (h.read .P)
  have c := (r.mul r).mul (h.mu 1)
  cases i <;> unfold rhs <;> dsimp only <;> try simp only [Pulse.D, Pulse.C, sq]
  · exact k.neg.ok
  · exact (((h.const (-2)).add ((h.const 3).mul a)).add ((h.const 3).mul c)).ok
  · exact (l.neg.mul r).ok
  · exact ((l.mul l).sub ((r.mul r).mul (h.mu 0))).ok
  · exact ((((h.const 1).sub ((h.const 2).mul a)).sub c).mul (h.const 2⁻¹)).ok
  · exact (((h.const ν).add ((h.const 2).mul k)).mul (h.read .gas)).ok

def rate (p p' : Pulse) (i : Label) (x : Phase) : ℝ :=
  fderiv ℝ (i.read p) x (i.dir p x) - fderiv ℝ (i.read p') x (i.dir p x)

lemma bound (i : Label) : h.OK (rate p p' i) := by
  by_cases hi : i = .gas
  · subst i
    refine (((h.read .gas).ok.mul
      ((h.const ν).add ((h.const 2).mul (h.read .k))).left).add h.residual.neg).congr ?_
    intro x hx
    unfold rate
    rw [(h.left hx.1).rate]
    simp only [rhs, Label.read, Label.dir, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.neg_apply, Pot.residual, wind]
    rarith
  refine (h.rhs_ok i).congr fun x hx => ?_
  unfold rate
  rw [(h.left hx.1).rate, show i.dir p x = i.dir p' x by cases i <;> trivial,
    (h.right hx.1).rate]
  rfl

end Tube

/-! ## Maximum principle -/

def Inward (S : Set (ℝ × ℝ)) (φ : Data) (c : ℝ) (t v : ℝ × ℝ) : Prop :=
  ∃ a : ℝ, |a| ≤ 1 ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    let u := t + r • (a • v)
    u ∈ S ∧ φ u ≤ φ t - c*r

lemma right {f : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0) (ha : a < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), f r < f 0 + b*r := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (gt_mem_nhds ha),
    self_mem_nhdsWithin] with r h hr
  have : f r - f 0 < r*b := (inv_mul_lt_iff₀ (show 0 < r from hr)).mp (by simpa using h)
  rarith [this]

lemma increase_pos {f : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0) (ha : -a < b*f 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), f 0 < Real.exp (b*r)*f r := by
  have d := ((((hasDerivAt_id' 0).const_mul b).exp).mul hf).neg
  have := right d (b := 0) (by simp; rarith [ha])
  simpa using this

lemma increase {f : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0) (ha : |a| < b*|f 0|) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |f 0| < Real.exp (b*r)*|f r| := by
  rcases le_total 0 (f 0) with h|h
  · rw [abs_of_nonneg h] at ha ⊢
    filter_upwards [increase_pos hf ((neg_le_abs a).trans_lt ha)] with r hr
    exact hr.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)
  · rw [abs_of_nonpos h] at ha ⊢
    filter_upwards [increase_pos hf.neg (by simpa using (le_abs_self a).trans_lt ha)] with r hr
    exact hr.trans_le (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.exp_pos _).le)

lemma line {f : Phase → ℝ} (hf : DifferentiableAt ℝ f x) (v : Phase) (a : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • (a • v))) (a*fderiv ℝ f x v) 0 := by
  have d := ((hasDerivAt_id' (0 : ℝ)).smul_const (a • v)).const_add x
  have : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • (a • v)) := by simpa using hf.hasFDerivAt
  exact (this.comp_hasDerivAt 0 d).congr_deriv (by simp)

structure Guide (p p' : Pulse) (S : Set (ℝ × ℝ)) (φ : Data) (c : ℝ) : Prop where
  cont : ContinuousOn φ S
  pos : 0 < c
  radial {t : ℝ × ℝ} : t ∈ S → ¬p.Same p' t t → Inward S φ c t (0,1)
  gas {x : Phase} : x.1 ∈ S → p.gas x ≠ p'.gas x → Inward S φ c x.1 (1,p.q x.1+x.2/2)

namespace Tube
variable (h : Tube p p' ν Z S) {φ : Data} {c : ℝ}
include h

lemma max (hw : ContinuousOn φ S) (hp : ∀ t, 0 < φ t) (ht : t ∈ S) :
    ∃ (i : Label) (x : Phase), x ∈ h.domain ∧
      ∀ (j : Label) (y : Phase), y.1 ∈ S → φ y.1 * |j.diff p p' y| ≤ φ x.1 * |i.diff p p' x| := by
  let f (i : Label) (x : Phase) := φ x.1 * |i.diff p p' x|
  have mem {t} (ht : t ∈ S) : (t,0) ∈ h.domain := ⟨ht,le_rfl,h.nonneg⟩
  have cont i : ContinuousOn (f i) h.domain :=
    (hw.comp continuous_fst.continuousOn (fun _ hx => hx.1)).mul
      ((h.read i).left.sub (h.read i).right).abs
  choose z hz hm using fun i => h.comp.exists_isMaxOn ⟨_,mem ht⟩ (cont i)
  have : Nonempty Label := ⟨.gas⟩
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => f i (z i))
  refine ⟨i,z i,hz i, fun j y hy => le_trans ?_ (hi j)⟩
  by_cases hj : j = .gas
  · subst j
    by_cases e : p.gas y = p'.gas y
    · simp only [Label.diff, Label.read, Pi.sub_apply, e, sub_self, abs_zero, mul_zero]
      exact mul_nonneg (hp _).le (abs_nonneg _)
    apply hm .gas
    refine ⟨hy,Ioo_subset_Icc_self ?_⟩
    by_cases g : p.gas y = 0
    · exact (h.right hy).supp _ (fun q => e (g.trans q.symm))
    exact (h.left hy).supp _ g
  refine le_trans ?_ (hm j (mem hy))
  cases j <;> trivial

lemma unique (g : Guide p p' S φ c) (ht : t ∈ S) : p.Same p' t t := by
  choose C hC using (fun i => h.bound i)
  obtain ⟨L,hL,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr
    fun i => eventually_gt_atTop (C i/c))).exists
  let w t := Real.exp (-L*φ t)
  have hp t : 0 < w t := Real.exp_pos _
  obtain ⟨i,x,hx,m⟩ := h.max (φ := w) (continuousOn_const.mul g.cont).rexp hp ht
  by_cases e : i.diff p p' x = 0
  · refine same (fun j u => (mul_le_mul_iff_right₀ (hp t)).mp ?_)
    simpa [e] using m j (t,u) ht

  let v := i.dir p x
  have step : Inward S φ c x.1 v.1 := by
    have ne := sub_ne_zero.mp e
    cases i
    case gas => exact g.gas hx.1 ne
    all_goals refine g.radial hx.1 (fun a => ne ?_)
    · exact a.q_eq
    · exact a.k_eq
    · exact a.R_eq
    · exact a.l_eq
    · exact a.P_eq
  obtain ⟨a,ha,step⟩ := step
  let y (r : ℝ) := x + r • (a • v)
  have d := (line (((h.left hx.1).cd i).differentiableAt one_ne_zero) v a).sub
    (line (((h.right hx.1).cd i).differentiableAt one_ne_zero) v a)
  rw [← mul_sub] at d
  change HasDerivAt (fun r => i.diff p p' (y r)) (a*rate p p' i x) 0 at d
  have close : Close p p' x.1 |i.diff p p' x| :=
    fun j u => (mul_le_mul_iff_right₀ (hp x.1)).mp (m j (x.1,u) hx.1)
  have z : y 0 = x := by simp [y]
  have bound : |a*rate p p' i x| < L*c * |i.diff p p' (y 0)| := by
    rw [z,abs_mul]
    refine lt_of_le_of_lt ((mul_le_of_le_one_left (abs_nonneg _) ha).trans
      (hC i x hx _ close)) ?_
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ g.pos).mp (hs i)) (abs_pos.mpr e)
  obtain ⟨r,⟨hr,hdr⟩,hi⟩ := (step.and (increase d bound)).exists
  rw [z] at hi
  exfalso
  apply not_lt_of_ge (m i (y r) hr)
  refine (mul_lt_mul_of_pos_left hi (hp _)).trans_le ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold w
  rw [← Real.exp_add, Real.exp_le_exp]
  change φ (y r).1 ≤ _ at hdr
  rarith [mul_le_mul_of_nonneg_left hdr hL.le]

end Tube

/-! ## Transverse section -/

lemma basin (ψ : Data) (hc : Continuous ψ) (hz : ψ t = 0)
    (hp : ∀ x, ψ x ≤ 0 → x = t) (U : Set (ℝ × ℝ)) (hU : U ∈ 𝓝 t) :
    ∃ S ∈ 𝓝 t, IsCompact S ∧ S ⊆ U ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ψ y ≤ ψ x → y ∈ S := by
  obtain ⟨K,hk,hi,hs⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hU)
  replace hs := hs.trans interior_subset
  have hn := mem_interior_iff_mem_nhds.mp hi
  have : ∃ r > 0, ∀ x ∈ K \ interior K, r ≤ ψ x := by
    rcases (K \ interior K).eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨x,hx,m⟩ := (hk.diff isOpen_interior).exists_isMinOn h hc.continuousOn
    exact ⟨ψ x,lt_of_not_ge fun e => hx.2 ((hp x e).symm ▸ mem_interior_iff_mem_nhds.mpr hn),
      fun _ h => m h⟩
  obtain ⟨r,hr,b⟩ := this
  refine ⟨K ∩ {x | ψ x ≤ r/2},
    inter_mem hn (hc.continuousAt (ge_mem_nhds (by rw [hz]; positivity))),
    hk.inter_right (isClosed_le hc continuous_const), inter_subset_left.trans hs, fun x hx => ?_⟩
  have : x ∈ interior K := by
    by_contra h
    have le : ψ x ≤ r/2 := hx.2
    rarith [le,b x ⟨hx.1,h⟩,hr]
  filter_upwards [mem_interior_iff_mem_nhds.mp this] with y hy hy'
  exact ⟨hy,hy'.trans hx.2⟩

lemma descent (f : ℝ → ℝ) {b c : ℝ} (hd : HasDerivAt f b 0) (h : f 0 ≠ 0) (hc : c < |b|) :
    ∃ a : ℝ, |a| ≤ 1 ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), |f (r*a)| ≤ |f 0| - c*r := by
  have pos {f : ℝ → ℝ} {b} (hd : HasDerivAt f b 0) (h : 0 < f 0) (hc : c < |b|) :
      ∃ a : ℝ, |a| ≤ 1 ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), |f (r*a)| ≤ |f 0| - c*r := by
    obtain ⟨a,ha,hb⟩ : ∃ a : ℝ, |a| ≤ 1 ∧ b*a < -c := by
      rcases lt_abs.mp hc with p|n
      · exact ⟨-1,by simp,by rarith [p]⟩
      · exact ⟨1,by simp,by rarith [n]⟩
    have d : HasDerivAt (fun r => f (r*a)) (b*a) 0 :=
      HasDerivAt.comp 0 (by simpa) ((hasDerivAt_id' _).mul_const a |>.congr_deriv (one_mul a))
    refine ⟨a,ha,?_⟩
    filter_upwards [right d hb, d.continuousAt.continuousWithinAt.eventually
      (lt_mem_nhds (by simpa using h))] with r hr hr'
    rw [abs_of_pos hr', abs_of_pos h]
    simpa [sub_eq_add_neg] using hr.le
  rcases h.lt_or_gt with n|p
  · simpa using pos hd.neg (neg_pos.mpr n) (by simpa)
  · exact pos hd p hc

/-- If the data agree on the section and the populated directions are
transverse, then the solutions agree locally. -/
public lemma across (b : ℝ → ℝ) (hb : Differentiable ℝ b)
    (ht : t.2 = b t.1) (hZ : 0 ≤ Z) {d : ℝ} (hd : 0 < d)
    (hyp : ∀ᶠ y in 𝓝 t, Here p ν Z y ∧ Here p' ν Z y ∧
      (y.2 = b y.1 → p.Same p' y y) ∧
      ∀ u, p.gas (y,u) ≠ p'.gas (y,u) → d ≤ |p.q y + u/2 - deriv b y.1|) :
    p.Agree p' t := by
  let z (x : ℝ × ℝ) := x.2 - b x.1
  let φ x := |z x|
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hd zero_lt_one)
  have cont : Continuous φ := (continuous_snd.sub (hb.continuous.comp continuous_fst)).abs
  obtain ⟨S,hS,hk,h,bas⟩ := basin (t := t) (fun x => φ x + c*|x.1-t.1|)
    (cont.add (continuous_const.mul (continuous_fst.sub continuous_const).abs)) (by simp [φ,z,ht])
    (fun x hx => by
      change |x.2-b x.1| + c * |x.1-t.1| ≤ 0 at hx
      obtain ⟨a,e⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (mul_nonneg hc.le
        (abs_nonneg _))).mp (hx.antisymm (by positivity))
      have eq := sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc.ne'))
      exact Prod.ext eq ((sub_eq_zero.mp (abs_eq_zero.mp a)).trans (by rw [eq, ← ht]))) _ hyp
  have step {x} (hx : x ∈ S) (hne : ¬p.Same p' x x) {v : ℝ × ℝ}
      (hv : |v.1| ≤ 1) (gap : c < |v.2 - deriv b x.1 * v.1|) : Inward S φ c x v := by
    have d (t p : ℝ) : HasDerivAt (fun r : ℝ => t + r * p) p 0 :=
      (((hasDerivAt_id' (0:ℝ)).mul_const p).const_add t).congr_deriv (one_mul _)
    have d' := (d x.2 v.2).sub ((hb _).hasDerivAt.comp _ (d x.1 v.1))
    simp only [zero_mul,add_zero] at d'
    have nz : z x ≠ 0 := fun e => hne ((h hx).2.2.1 (sub_eq_zero.mp e))
    obtain ⟨a,ha,hs⟩ := descent (fun r => z (x+r • v)) d' (by simpa) gap
    have tend : Tendsto (fun r : ℝ => x + r • a • v) (𝓝[>] 0) (𝓝 x) := by
      have c : Continuous (fun r : ℝ => x + r • a • v) :=
        continuous_const.add (continuous_id'.smul continuous_const)
      simpa using c.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
    refine ⟨a,ha,?_⟩
    filter_upwards [hs,tend.eventually (bas x hx),self_mem_nhdsWithin] with r s k hr
    let y := x + r • a • v
    have e : φ y ≤ φ x - c*r := by simpa [mul_smul] using s
    refine ⟨k ?_,e⟩
    have l : |y.1-x.1| ≤ r := by
      change |x.1+r*(a*v.1)-x.1| ≤ r
      rw [add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos (show 0 < r from hr)]
      exact mul_le_of_le_one_right (le_of_lt hr)
        ((mul_le_of_le_one_right (abs_nonneg _) hv).trans ha)
    change φ y + c * |y.1-t.1| ≤ _
    rarith [e,mul_le_mul_of_nonneg_left
      ((abs_sub_le y.1 x.1 t.1).trans (add_le_add_left l _)) hc.le]
  have tube : Tube p p' ν Z S := ⟨hk,hZ, fun hx => (h hx).1, fun hx => (h hx).2.1⟩
  have guide : Guide p p' S φ c := by
    refine ⟨cont.continuousOn,hc, fun hx ne => step hx ne (by simp) ?_,
      fun hx ne => step hx (fun e => ne (e.gas_eq _)) (by simp) ?_⟩
    · simpa using (lt_min_iff.mp hc').2
    · simpa using (lt_min_iff.mp hc').1.trans_le ((h hx).2.2.2 _ ne)
  exact (eventually_mem_set.mpr hS).mono fun _ => tube.unique guide

/-! ## Rectangle -/

/-- Data agree along y=0 of a rectangle, and the gases agree on
the final slice and the two extreme radial sides. -/
public lemma rectangle {a b L : ℝ} (hZ : 0 ≤ Z)
    (hp : ∀ t : ℝ × ℝ, t.1 ∈ Icc a b → |t.2| ≤ L →
      Here p ν Z t ∧ Here p' ν Z t ∧
      (t.2 = 0 → p.Same p' t t) ∧
      (t.1 = b ∨ |t.2| = L → ∀ u, p.gas (t,u) = p'.gas (t,u)))
    (hs : t.1 ∈ Icc a b) (hy : |t.2| ≤ L) : p.Same p' t t := by
  let S := Icc a b ×ˢ Icc (-L) L
  have h {t} (ht : t ∈ S) := hp _ ht.1 (abs_le.mpr ht.2)
  have tube : Tube p p' ν Z S :=
    ⟨isCompact_Icc.prod isCompact_Icc,hZ, fun ht => (h ht).1, fun ht => (h ht).2.1⟩
  obtain ⟨M,hM⟩ := tube.comp.exists_bound_of_continuousOn
    ((tube.read .q).left.add (continuousOn_snd.div_const 2))
  let φ (t : ℝ × ℝ) := |t.2| - (M+1)*t.1
  refine tube.unique (φ := φ) (c := 1/2)
    ⟨(continuous_snd.abs.sub (continuous_const.mul continuous_fst)).continuousOn,
      by norm_num, ?_, ?_⟩ ⟨hs, abs_le.mp hy⟩
  · rintro ⟨s,y⟩ ht ne
    have nz : y ≠ 0 := fun e => ne ((h ht).2.2.1 e)
    obtain ⟨w,hw,hf⟩ := descent (fun r => y+r) ((hasDerivAt_id' _).const_add _)
      (by simpa) (c := 1/2) (by norm_num)
    refine ⟨w,hw,?_⟩
    filter_upwards [hf,self_mem_nhdsWithin] with r hr pos
    change 0 < r at pos
    have hl : |y| ≤ L := abs_le.mpr ht.2
    rw [show (s,y) + r • w • (0,1) = (s,y+r*w) by ext <;> simp]
    rw [add_zero] at hr
    refine ⟨⟨ht.1,abs_le.mp (show |y+r*w| ≤ L by rarith [hr,pos,hl])⟩,?_⟩
    dsimp only [φ]
    rarith [hr]
  · rintro ⟨⟨s,y⟩,u⟩ ht ne
    have last := (h ht).2.2.2
    have bs : s < b := ht.1.2.lt_of_ne (fun e => ne (last (.inl e) u))
    have yl : |y| < L := (abs_le.mpr ht.2).lt_of_ne (fun e => ne (last (.inr e) u))
    let v := p.q (s,y)+u/2
    have hv : |v| ≤ M := by
      refine hM ((s,y),u) ⟨ht,Ioo_subset_Icc_self ?_⟩
      by_cases g : p.gas ((s,y),u) = 0
      · exact (tube.right ht).supp _ (fun q => ne (g.trans q.symm))
      exact (tube.left ht).supp _ g
    refine ⟨1, by simp, ?_⟩
    have cont : Continuous (fun r => |y+r*v|) :=
      (continuous_const.add (continuous_id'.mul continuous_const)).abs
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr bs),
      cont.continuousWithinAt.eventually (gt_mem_nhds (by simpa using yl))] with r hr hr'
    dsimp only
    rw [one_smul, show (s,y) + r • (1,v) = (s+r,y+r*v) by ext <;> simp]
    have sr : s+r ∈ Icc a b :=
      ⟨ht.1.1.trans (le_add_of_nonneg_right hr.1.le), by rarith [hr.2]⟩
    refine ⟨⟨sr,abs_le.mp hr'.le⟩,?_⟩
    dsimp only [φ]
    have e := abs_add_le y (r*v)
    rw [abs_mul,abs_of_pos hr.1] at e
    rarith [e,mul_le_mul_of_nonneg_left hv hr.1.le,hr.1]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Unique
