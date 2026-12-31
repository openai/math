module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub.Norms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DProduction

/-!
# Torus energy, operator division, LP commutation

For the vacuum solve blocks. We want an estimate of a tensor
field on a time slice in terms of spacetime Sobolev H^0 of the
field and H^(-1) of its wave. We reduce this to wave estimates
one order higher by applying negative order Fourier multipliers
(and estimating commutations).

We will transfer to the actual frozen-frame reduced Einstein operator
via a principal symbol division; we also factor the Lorenz constraint
operator at top order. We use vector Fourier series and the torus
symbolic calculus; this file includes compatibility with physical-side
differentiation, multiplication and LP multipliers.
Finally we prove the cylinder estimates in `TraceAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open SmoothBranching.Extensions
open scoped Ultra.Grow

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

open Cyl Micro

open Gauge MeasureTheory _root_.Matrix Rig.Spaces EAlg
open scoped _root_.ContDiff

variable {n m k l : ℕ}
local notation "X" => V 4

abbrev CV (n : ℕ) := Fin n → ℂ
abbrev CM (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def cm : Mat m n →L[ℝ] CM m n :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap
def cv : V n →L[ℝ] CV n := .piMap fun _ => Complex.ofRealCLM
def rv : CV n →L[ℝ] V n := .piMap fun _ => Complex.reCLM

@[simp] theorem rv_cv (v : V n) : rv (cv v) = v := rfl
theorem cm_mv (a : Mat m n) (v : V n) : cm a *ᵥ cv v = cv (a *ᵥ v) :=
  funext fun _ => (Complex.ofRealHom.map_mulVec ..).symm

theorem cm_mul (a : Mat m n) (b : Mat n k) : cm (a*b) = cm a * cm b :=
  Matrix.map_mul (L := a) (M := b) (f := Complex.ofRealHom)

theorem cm_one : cm (1 : Mat n n) = 1 :=
  map_one Complex.ofRealHom.mapMatrix

/-! ## Intertwining analysis -/

abbrev Seq (n : ℕ) := FSeq 4 (Fin n)
abbrev Op (m n : ℕ) := FOp 4 (Fin n) (Fin m)

structure Reads (k : ℕ) (u : Hy (X → CV n)) (f : Hy (Seq n)) : Prop where
  per : Ev (TPer u)
  cd : Ev (ContDiff ℝ k u)
  eq : Ev (vanalyze u = f)

def ReadsR (k : ℕ) (u : Hy (X → V n)) (f : Hy (Seq n)) : Prop :=
  Reads k (cv ∘ u) f

variable {f g : Hy (Seq n)}
namespace Reads
variable {u v : Hy (X → CV n)}

theorem cont (h : Reads k u f) : Ev (Continuous u) :=
  h.cd.mono ContDiff.continuous

theorem congr (h : Reads k u f) (e : Ev (u = v)) (d : Ev (f = g)) :
    Reads k v g :=
  ⟨(h.per.and e).mono fun p => p.2 ▸ p.1, (h.cd.and e).mono fun p => p.2 ▸ p.1,
    by filter_upwards [h.eq, e, d] with i h e d; rw [← e, h, d]⟩

theorem change (h : Reads k u f) (e : ∀ [UIdx], u = v) (d : ∀ [UIdx], f = g) :
    Reads k v g := h.congr (.of_forall e) (.of_forall d)

theorem down (h : Reads k u f) (hl : l ≤ k) : Reads l u f :=
  ⟨h.per, h.cd.mono fun h => h.of_le (by exact_mod_cast hl), h.eq⟩

theorem uniq (h : Reads k u f) (h' : Reads l v g) (e : Ev (f = g)) : Ev (u = v) := by
  filter_upwards [h.per,h.cont,h.eq,h'.per,h'.cont,h'.eq,e] with i pu cu eu pv cv ev e
  exact eq_of_vanalyze pu cu pv cv (by rw [eu, ev, e])

theorem zero : Reads k 0 (0 : Hy (Seq n)) :=
  ⟨.of_forall (fun _ _ => rfl), .of_forall contDiff_const, .of_forall (map_zero _)⟩

theorem add (h : Reads k u f) (h' : Reads k v g) : Reads k (u+v) (f+g) :=
  ⟨(h.per.and h'.per).mono fun p => p.1.add p.2,
    (h.cd.and h'.cd).mono fun p => p.1.add p.2,
    (h.eq.and h'.eq).mono fun p => by rw [map_add, p.1, p.2]⟩

theorem neg (h : Reads k u f) : Reads k (-u) (-f) :=
  ⟨h.per.mono (fun p => p.map (-·)), h.cd.mono ContDiff.neg,
    h.eq.mono fun p => by rw [map_neg,p]⟩

theorem sub (h : Reads k u f) (h' : Reads k v g) : Reads k (u-v) (f-g) := by
  simp only [sub_eq_add_neg]; exact h.add h'.neg

theorem sum {I : Type} {u : Hy (I → X → CV n)} {f : Hy (I → Seq n)}
    (h : ∀ i, Reads k (u i) (f i)) {s : Finset I} :
    Reads k (∑ i ∈ s, u i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n) (k := k))
  | insert a _ ha ih => simpa [ha] using (h a).add ih

protected theorem pd (h : Reads (k+1) u f) (i : Ix) :
    Reads k (pd i u) (vdiffOp i f) := by
  refine ⟨h.per.mono (fun p => p.pd i), h.cd.mono fun p => p.pd i (by simp), ?_⟩
  filter_upwards [h.per, (h.down (show 1 ≤ k+1 by omega)).cd, h.eq] with _ hp hc he
  rw [← he]
  exact vanalyze_pd hp hc i

end Reads

namespace ReadsR

variable {u v : Hy (X → V n)}

theorem reads (h : ReadsR k u f) : Reads k (cv ∘ u) f := h
theorem per (h : ReadsR k u f) : Ev (TPer u) := h.reads.per.mono fun p => p.map rv
theorem cd (h : ReadsR k u f) : Ev (ContDiff ℝ k u) :=
  h.reads.cd.mono fun p => rv.contDiff.comp p

theorem down (h : ReadsR k u f) (hl : l ≤ k) : ReadsR l u f := h.reads.down hl

theorem change (h : ReadsR k u f) (e : ∀ [UIdx], u = v) (d : ∀ [UIdx], f = g) :
    ReadsR k v g :=
  h.reads.change (by intro; rw [e]) d

theorem sub (h : ReadsR k u f) (h' : ReadsR k v g) : ReadsR k (u-v) (f-g) :=
  (h.reads.sub h'.reads).change (funext fun _ => (map_sub cv ..).symm) rfl

theorem sum {I : Type} {u : Hy (I → X → V n)} {f : Hy (I → Seq n)}
    (h : ∀ i, ReadsR k (u i) (f i)) {s : Finset I} :
    ReadsR k (∑ i ∈ s, u i) (∑ i ∈ s, f i) :=
  (Reads.sum (s := s) (fun i => (h i).reads)).change
    (by intro; funext x; simp [Finset.sum_apply]) rfl

protected theorem pd (h : ReadsR (k+1) u f) (i : Ix) :
    ReadsR k (pd i u) (vdiffOp i f) :=
  (h.reads.pd i).congr
    ((h.down (show 1 ≤ k+1 by omega)).cd.mono fun c => funext fun x =>
      pd_clm_comp _ (c.differentiable (by decide) x)) (.of_forall rfl)

end ReadsR

def vanR (u : X → V n) : Seq n := vanalyze (cv ∘ u)

theorem readsR {u : Hy (X → V n)} (hp : Ev (TPer u)) (hc : Ev (ContDiff ℝ k u)) :
    ReadsR k u (vanR u) :=
  ⟨hp.mono (fun h => h.map cv), hc.mono (cv.contDiff.comp ·), .of_forall rfl⟩

def mop (a : X → Mat m n) : Op m n := vmulOp (cm ∘ a)

theorem Posh.mop {a : Hy (X → Mat m n)} (h : Posh a) :
    Leading sharp 0 (Dub.mop a) (fun z => cm (a z.1)) :=
  have hp := h.comp cm.contDiff
  .position hp.per hp.jet

theorem ReadsR.mulVec {u : Hy (X → V n)} {a : Hy (X → Mat m n)}
    (h : ReadsR k u f) (ha : Posh a) :
    ReadsR k (fun x => a x *ᵥ u x) (mop a f) := by
  constructor
  · refine (ha.per.and h.per).mono fun p x k => ?_
    simp only [Function.comp_apply, p.1 x k, p.2 x k]
  · exact ((ha.cd k).and h.cd).mono fun p => cv.contDiff.comp (p.1.matrix_mulVec p.2)
  · filter_upwards [ha.cd k,h.reads.cont,h.reads.eq] with i ca cu e
    rw [← e, mop, vmulOp_vanalyze
      (matLp (cm.continuous.comp ca.continuous) _) (memLp_tvol cu _)]
    exact congrArg _ (funext fun x => (cm_mv ..).symm)

def sop (a : X → ℝ) : Op n n := vmulOp fun x => a x • (1 : CM n n)

theorem Posh.sop {a : Hy (X → ℝ)} (h : Posh a) :
    Leading sharp 0 (Dub.sop (n := n) a) (fun z => a z.1 • 1) :=
  have hp := h.comp (contDiff_id.smul (contDiff_const (c := (1 : CM n n))))
  .position hp.per hp.jet

theorem Reads.mul {u : Hy (X → CV n)} {a : Hy (X → ℝ)}
    (h : Reads k u f) (ha : Posh a) :
    Reads k (fun x => a x • u x) (sop a f) := by
  refine ⟨(ha.per.and h.per).mono (fun p x k => by simp only [p.1 x k, p.2 x k]),
    ((ha.cd k).and h.cd).mono (fun p => p.1.smul p.2), ?_⟩
  filter_upwards [ha.cd k,h.cont,h.eq] with i ca cu e
  rw [← e, sop, vmulOp_vanalyze _ (memLp_tvol cu _)]
  · simp only [smul_mulVec, one_mulVec]
  · exact matLp (ca.continuous.smul continuous_const) _

theorem ReadsR.mul {u : Hy (X → V n)} {a : Hy (X → ℝ)}
    (h : ReadsR k u f) (ha : Posh a) :
    ReadsR k (fun x => a x • u x) (sop a f) :=
  (h.reads.mul ha).change (funext fun _ => (map_smul cv ..).symm) rfl

variable {t t' : ℝ} {A : Hy ℝ}
section
variable [Freq]

abbrev Cost (t : ℝ) (f : Hy (Seq n)) (A : Hy ℝ) :=
  OBall subpow (vsob t) f A

theorem Reads.norm {u : Hy (X → CV n)} (h : Reads k u f) :
    (u ≲g[subpow, hTor t] A) ↔ Cost t f A :=
  ⟨fun hu => hu.tor_vanalyze.congr h.eq,
    fun hc => (hc.congr (h.eq.mono Eq.symm)).tor_vanalyze h.per h.cont⟩

theorem ReadsR.norm {u : Hy (X → V n)} (h : ReadsR k u f) :
    (u ≲g[subpow, hTor t] A) ↔ Cost t f A :=
  ⟨fun hu => h.reads.norm.mp (hu.tor_clm cv),
    fun hc => (h.reads.norm.mpr hc).tor_clm rv⟩

theorem Cost.map [QTAPI] [Later] {P : Hy (Op m n)} {a : ℝ}
    (h : Cost t f A) (hP : StdOp sharp a P) (ht : t'+a ≤ t) :
    Cost t' (P f) A :=
  (((hP.mono_budget sharp_le).ord.bd_le ht)).ap₁ h

end

/-! ## Principals -/

def dop (i : Ix) : Op n n := sop ρ ∘ₗ vdiffOp i

/- A defeq shield for two compound operators. -/

opaque veil {α : Type} (x : α) : {y : α // y = x} := ⟨x,rfl⟩

theorem unveil {α : Type} (x : α) : (veil x).val = x := (veil x).property

def reduced (p : Scene) : Op 10 10 :=
  (veil (∑ i, ∑ j, mop (topL p i j) ∘ₗ dop i ∘ₗ dop j)).val

def lor (p : Scene) : Op 4 10 :=
  ∑ i, mop (topH p i) ∘ₗ dop i

abbrev Symbol (m n : ℕ) := MSym 4 (Fin n) (Fin m)

def rsym (p : Scene) : Symbol 10 10 := fun z =>
  (ρ z.1)^2 • cm (Wave.sym (p z.1).1 (p z.1).2 z.2)

def lsym (p : Scene) : Symbol 4 10 := fun z =>
  (Complex.I * ρ z.1) • cm (lorenz (p z.1).1 z.2)

variable {p : Hy Scene} {u : Hy Tensor} {w : Hy (Seq 10)}

protected theorem ReadsR.dρ {u : Hy (X → V n)}
    (h : ReadsR (k+1) u f) (i : Ix) : ReadsR k (dρ i u) (dop i f) :=
  (h.pd i).mul ρ_posh

protected theorem ReadsR.model (h : ReadsR (k+2) u w) (hp : Framed p) :
    ReadsR k (model p u) (reduced p w) := by
  simp only [model, reduced, unveil, LinearMap.sum_apply, LinearMap.comp_apply]
  exact .sum fun i => .sum fun j => ((h.dρ j).dρ i).mulVec (hp.topL i j)

protected theorem ReadsR.ometer (h : ReadsR (k+1) u w) (hp : Framed p) :
    ReadsR k (ometer p u) (lor p w) := by
  simp only [ometer, lor, LinearMap.sum_apply, LinearMap.comp_apply]
  exact .sum fun i => (h.dρ i).mulVec (hp.topH i)

section
variable [QTAPI]

theorem dop_lead (i : Ix) :
    Leading sharp 1 (dop (n := n) i) (fun z => (Complex.I * ρ z.1 * z.2 i) • 1) := by
  refine ((ρ_posh.sop.comp (.diff i)).cong_order (zero_add _)).congr_sym (.of_forall ?_)
  intro; funext z
  rw [← Complex.coe_smul, Matrix.smul_mul, one_mul, smul_smul]
  congr 1
  ring

theorem lor_lead (hp : Framed p) : Leading sharp 1 (lor p) (lsym p) := by
  refine (Leading.sum fun i _ => (((hp.topH i).mop).comp (dop_lead i)).cong_order
    (zero_add _)).congr_sym (.of_forall ?_)
  intro; funext z
  simp only [Finset.sum_apply, Matrix.mul_smul, Matrix.mul_one]
  rw [lsym, ← sum_lorenz _ z.2, map_sum, Finset.smul_sum]
  simp only [map_smul, mul_smul, Complex.coe_smul, topH]

theorem reduced_lead (hp : Framed p) : Leading sharp 2 (reduced p) (rsym p) := by
  simp only [reduced, unveil]
  refine (Leading.sum fun i _ => Leading.sum fun j _ => ((hp.topL i j).mop.comp
    ((dop_lead i).comp (dop_lead j))).cong_order (by norm_num)).congr_sym (.of_forall ?_)
  intro; funext z
  simp only [Finset.sum_apply, Matrix.mul_smul, mul_one,
    topL, map_neg, rsym, Wave.sym, map_sum, Finset.smul_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  simp only [smul_smul, smul_neg, ← neg_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  linear_combination -((ρ z.1 : ℂ)^2 * z.2 j * z.2 i) * Complex.I_sq

end

def met (p : Scene) : X → Mat 4 4 := fun x => EAlg.mat (p x).1

def invFrame (a : Frame) : Mat 4 4 := (EAlg.mat a.1)⁻¹

theorem invFrame_cd (a : Frame) (ha : a ∈ domain) :
    ContDiffAt ℝ ∞ invFrame a := by
  have hm : ContDiff ℝ ∞ (fun a : Frame => EAlg.mat a.1) :=
    EAlg.mat.contDiff.comp contDiff_fst
  exact hm.contDiffAt.matrix_inv (Wave.GoodPair.regular ha)

theorem invMet (p : Scene) : (met p)⁻¹ = fun x => invFrame (p x) := by
  funext x; rw [Pi.inv_apply, met, invFrame]

theorem Framed.inv (h : Framed p) : Posh (met p)⁻¹ := by
  simp only [invMet]
  exact h.toPosh.via h.halo invFrame_cd

variable {a : Hy (X → Mat 4 4)}

def entry (a : X → Mat 4 4) (i j : Ix) := fun x => a x i j

theorem Posh.entry (h : Posh a) (i j : Ix) : Posh (Dub.entry a i j) :=
  h.comp (contDiff_matrix.mp contDiff_id i j)

def square (a : X → Mat 4 4) : Op 10 10 :=
  (veil (-∑ i, ∑ j, (sop (entry (pd i a) i j) ∘ₗ vdiffOp j +
    sop (entry a i j) ∘ₗ vdiffOp i ∘ₗ vdiffOp j))).val

def qsym (p : Scene) : Symbol 10 10 := fun z =>
  quadChar (p z.1).1 z.2 • 1

variable {v : Hy (X → CV 10)}

theorem Reads.square (h : Reads (k+2) v w) (ha : Posh a) :
    Reads k (wave a v) (Dub.square a w) := by
  refine (Reads.sum (s := Finset.univ) fun i => Reads.sum (s := Finset.univ) fun j =>
    (((h.pd j).down (by omega)).mul ((ha.pd i).entry i j)).add
    (((h.pd j).pd i).mul (ha.entry i j))).neg.change ?_ ?_
  · intro; funext x
    simp [wave, entry]
  · intro
    simp [Dub.square, unveil, LinearMap.sum_apply]

theorem square_lead [QTAPI] (hp : Framed p) :
    Leading sharp 2 (square (met p)⁻¹) (qsym p) := by
  simp only [square, unveil]
  have ha := hp.inv
  refine (Leading.sum fun i _ => Leading.sum fun j _ =>
    (Leading.of_lower ((((ha.pd i).entry i j).sop.comp
      (.diff j)).std.cong_order (by norm_num))).add
    (((ha.entry i j).sop.comp ((Leading.diff i).comp (.diff j))).cong_order
      (by norm_num))).neg.congr_sym (.of_forall ?_)
  intro; funext z
  simp only [zero_add, Pi.neg_apply, Finset.sum_apply, qsym, quadChar, mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_smul, mul_one, entry, Pi.inv_apply, met]
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  simp only [smul_smul, ← neg_smul, Complex.ofReal_mul]
  congr 1
  linear_combination -( ( (EAlg.mat (p z.1).1)⁻¹ i j : ℂ) * z.2 i * z.2 j) * Complex.I_sq

/-! ## Uniform frame compactness -/

theorem halo_compact {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {s : Set E} {a : Hy (X → E)} (hs : IsOpen s)
    (h : ∀ x : Hy X, Halo k s (a x)) :
    ∃ K : Hy (Set E), Std k K ∧ Ev (IsCompact K ∧ K ⊆ s ∧ ∀ x, a x ∈ K) := by
  obtain ⟨φ, hc, hs'⟩ : ∃ φ : E → ℝ, Continuous φ ∧ ∀ y, y ∈ s ↔ 0 < φ y := by
    by_cases he : sᶜ.Nonempty
    · exact ⟨_, Metric.continuous_infDist_pt sᶜ, fun y =>
        Set.notMem_compl_iff.symm.trans (hs.isClosed_compl.notMem_iff_infDist_pos he)⟩
    · exact ⟨fun _ => 1, continuous_const, fun _ =>
        iff_of_true (by by_contra e; exact he ⟨_,e⟩) one_pos⟩
  have bound (x : Hy X) : ‖a x‖ + ‖(φ (a x))⁻¹‖ ≲[Budget.level k] 1 :=
    (h x).bound.add ((h x).map
      (fun y hy => hc.continuousAt.inv₀ ((hs' y).mp hy).ne')
      (Set.mapsTo_univ ..)).bound
  obtain ⟨C, ⟨R, hR, hCR⟩, hp, hb⟩ := (Budget.level k).uniform
    (fun _ => True) (fun x => ‖a x‖ + ‖(φ (a x))⁻¹‖) (fun _ => 1) (fun x _ => bound x)
  refine ⟨_, hR.map (fun r => Metric.closedBall (0 : E) r ∩ {y | r⁻¹ ≤ φ y}), ?_⟩
  filter_upwards [hp,hCR,hb, show Ev (∀ x, a x ∈ s) from ev_forall.mpr fun x => (h x).mem hs]
    with i hp hCR hb hm
  rw [abs_of_pos hp] at hCR
  have hr := hp.trans_le hCR
  refine ⟨(isCompact_closedBall ..).inter_right (isClosed_le continuous_const hc),
    fun y hy => (hs' y).mpr (lt_of_lt_of_le (inv_pos.mpr hr) hy.2), fun x => ?_⟩
  have hy := (hs' _).mp (hm x)
  specialize hb x trivial
  rw [Real.norm_of_nonneg (inv_pos.mpr hy).le, abs_one, mul_one] at hb
  have hb := ((le_abs_self _).trans hb).trans hCR
  exact ⟨mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_right (by positivity)).trans hb),
    (inv_le_comm₀ hr hy).mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans hb)⟩

theorem Framed.compact (h : Framed p) :
    ∃ K : Hy (Set (Mat 4 4)), Std 2 K ∧
      Ev (IsCompact K ∧ (∀ G ∈ K, Sliced G) ∧ ∀ x, met p x ∈ K) := by
  obtain ⟨K,hK,c⟩ := halo_compact open_domain h.halo
  refine ⟨_, hK.map (Set.image fun e => EAlg.mat e.1), c.mono fun b =>
    ⟨b.1.image (EAlg.mat.continuous.comp continuous_fst), ?_,
      fun x => ⟨p x,b.2.2 x,rfl⟩⟩⟩
  rintro _ ⟨e,he,rfl⟩
  exact (show Wave.GoodPair .. from b.2.1 he).sliced

/-! ## Energy trace -/

theorem Reads.fit {u : Hy (X → CV n)} (h : Reads k u f) (ht : t ≤ k) :
    Ev (Fits (vsob t) f) := by
  filter_upwards [h.per,h.cd,h.eq] with _ hp hc he
  exact he ▸ fits_vanalyze_sob hp hc ht

theorem reads_vsynth (h : Ev (Fits (vsob t) f)) (ht : k+2 < t) :
    Reads k (vsynth f) f :=
  ⟨.of_forall (tper_vsynth _), h.mono fun p => p.contDiff_vsynth (by norm_num; exact ht),
    h.mono fun p => vanalyze_vsynth' (p.summable_vsob (by norm_num; linarith))⟩

section
variable [Freq]

theorem l_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Hy (X → E)} (h : f ≲g[subpow, hTor 0] A) : f ≲g[subpow, L2 tvol] A :=
  l_otor (by simpa only [hTor,sob_zero] using h)

variable [Later] [QTAPI] [WaveEnergyAPI]

theorem energy_pd (hp : Framed p) (hv : Reads 2 v w) (h : Cost 1 w A)
    (hq : Cost 0 (square (met p)⁻¹ w) A) (i : Ix) (s : Hy ℝ) :
    OTor subpow (n := 3) (fun x => pd i v (tx s x)) A := by
  have grad1 (i : Ix) := (hv.pd i).norm.mpr
    (h.map (.diff i) (show (0:ℝ)+1≤1 by norm_num))
  have hg : grad v ≲g[subpow, hTor 0] A := by
    refine (vt.sum (t := Finset.univ) fun i _ => (grad1 i).tor_clm
      (.single ℝ (fun _ => CV 10) i)).congr (.of_forall ?_)
    intro; funext x i
    simp [grad, Pi.single_apply]
  obtain ⟨K,hK,c⟩ := hp.compact
  have ha := hp.inv
  have hw := (hv.square ha).norm.mpr hq
  have e := WaveEnergyAPI.trace sharp_le hK c ha.per (ha.cd 1)
    (fun j x => ((ha.pd j).jet x).val.mono sharp_le) hv.per hv.cd (l_zero hg) (l_zero hw) s
  refine otor_l ((hv.pd i).per.mono (fun p => slicePer p s))
    ((hv.pd i).cont.mono (fun c => c.comp ((txCLE _).continuous.comp
      (continuous_const.prodMk continuous_id)))) ((e.trans ?_).ldom ?_)
  · ugrow []
  · intro
    exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm (grad v _) i))

end

/-- Bessel potential and its partial derivatives. -/
def soft : Op 10 10 := weightOp (vsob (-2))

def primitive (i : Ix) : Op 10 10 := vdiffOp i ∘ₗ soft

theorem soft_sub (w : Seq 10) :
    soft w - ∑ i, vdiffOp i (primitive i w) = w := by
  funext k
  have ht (i : Ix) : vdiffOp i (primitive i w) k =
      - (freq k.1 i : ℂ)^2 * soft w k := by
    simp only [primitive, LinearMap.comp_apply, vdiffOp_apply]
    linear_combination ((freq k.1 i : ℂ)^2 * soft w k) * Complex.I_sq
  simp only [Pi.sub_apply, Finset.sum_apply, ht, ← Finset.sum_mul, Finset.sum_neg_distrib,
    neg_mul, sub_neg_eq_add, ← one_add_mul]
  rw [soft, weightOp_apply, vsob_apply, sob_apply, Real.rpow_neg (brk_nonneg _), Real.rpow_two]
  have hb : (brk (freq k.1) : ℂ)^2 = 1 + ∑ i, (freq k.1 i : ℂ)^2 := by
    exact_mod_cast brk_sq (freq k.1)
  rw [← hb]
  push_cast
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ (by exact_mod_cast (brk_pos (freq k.1)).ne'))]

theorem primitive_lead [QTAPI] (i : Ix) :
    Leading sharp (-1) (primitive i)
      (fun z => ((Complex.I * z.2 i) * ↑(brk z.2 ^ (-2 : ℝ))) • 1) := by
  refine (((Leading.diff i).comp (.weight (-2))).cong_order (by norm_num)).congr_sym (.of_forall ?_)
  intro; funext z
  rw [Matrix.smul_mul, one_mul, ← Complex.coe_smul, smul_smul]

section
variable [Freq] [Later] [QTAPI] [WaveEnergyAPI]

theorem energy_trace (hp : Framed p) (hv : Reads 4 v w)
    (h : Cost 0 w A) (hq : Cost (-1) (square (met p)⁻¹ w) A) (s : Hy ℝ) :
    OTor subpow (n := 3) (fun x => v (tx s x)) A := by
  have hs : StdOp sharp (-2) soft := .weight (-2)
  have fit : Ev (Fits (vsob 6) (soft w)) := by
    filter_upwards [(hs.ord.bd 6).maps, hv.fit (t := 6+ -2) (by norm_num)]
      with i m h using m.ap h
  have r : Reads 3 (vsynth (soft w)) (soft w) := reads_vsynth fit (by norm_num)
  have hsli := tor_trace (s := 2) (by norm_num) r.cd (r.norm.mpr (h.map hs (by norm_num))) s
  have d (i : Ix) : OTor subpow (n := 3)
      (fun x => pd i (pd i (vsynth (soft w))) (tx s x)) A := by
    have hi := primitive_lead i
    have comm := (square_lead hp).std.comm_scalar hi hi
    have rp : Reads 2 (pd i (vsynth (soft w))) (primitive i w) :=
      (r.pd i).change rfl (by intro; rw [primitive, LinearMap.comp_apply])
    refine energy_pd hp rp (h.map hi.std (by norm_num)) ?_ i s
    refine ((h.map comm (by norm_num)).add (hq.map hi.std (by norm_num))).congr
      (.of_forall ?_)
    intro
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, sub_add_cancel]
  have e := ((r.down (show 1 ≤ 3 by decide)).sub
    (Reads.sum (s := Finset.univ) fun i => (r.pd i).pd i)).uniq hv
    (.of_forall (by intro; simpa only [primitive, LinearMap.comp_apply] using soft_sub w))
  refine (hsli.sub (OTor.sum (S := Finset.univ) fun i _ => d i)).congr (e.mono fun h => ?_)
  funext x
  simpa [Finset.sum_apply] using congrFun h (tx s x)

end

/-! ## Division

On the nonzero cotangent bundle the residue of the reduced
operator factors the wave symbol. Subtracting another contraction
that does the same modulo gauge isolates Lorenz. -/

attribute [local instance] Wave.makePolarBase

open Wave (PolarBase)
open Render.Gravity (gaugeSymbol)

def quotient (g : Ten ℝ) (b : Block) (ζ : X) : Mat 4 10 :=
  let c := gaugeSymbol b ζ
  (c * symGauge ζ)⁻¹ * c *
    (Wave.res g b ζ - (dewitt g)⁻¹ * (TT.proj ζ c)ᵀ)

theorem quotient_mul {g : Ten ℝ} {b : Block} (h : Wave.GoodPair g b)
    {ζ : X} (ne : ζ ≠ 0) :
    quotient g b ζ * Wave.sym g b ζ = lorenz g ζ := by
  have hc := PolarBase.transverse h.pos ne
  unfold quotient; dsimp only
  rw [Matrix.mul_assoc, Matrix.sub_mul, h.res_sym ne, PolarBase.sym_tt,
    Matrix.mul_assoc (dewitt g)⁻¹, TT.proj_symbol h.regular hc,
    inv_dewitt_einSymbol h.regular, sub_sub_cancel, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (gaugeSymbol b ζ), Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc),
    Matrix.one_mul]

theorem quotient_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {g : E → Ten ℝ} {b : E → Block} {ζ : E → X}
    (hg : ContDiffAt ℝ ∞ g x) (hb : ContDiffAt ℝ ∞ b x) (hz : ContDiffAt ℝ ∞ ζ x)
    (h : Wave.GoodPair (g x) (b x)) (ne : ζ x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => quotient (g y) (b y) (ζ y)) x := by
  have hc := PolarBase.transverse h.pos ne
  have hD := (dewitt_cd hg h.regular).matrix_inv (dewitt_det h.regular)
  have C : ContDiffAt ℝ ∞ (fun y => gaugeSymbol (b y) (ζ y)) x :=
    (PolarBase.cd_gauge.of_le le_top).contDiffAt.comp x (hb.prodMk hz)
  exact ((((C.matrix_mul (symGauge_cd hz)).matrix_inv hc).matrix_mul C)).matrix_mul
    ((Wave.res_cd hg hb hz h ne).sub (hD.matrix_mul (TT.proj_cd hz C hc).matrix_transpose))

/-- Compactified frequency. -/
def unitFreq (ξ : X) := (brk ξ)⁻¹ • ξ

theorem undo_freq (ξ : X) : brk ξ • unitFreq ξ = ξ :=
  smul_inv_smul₀ (brk_pos ξ).ne' _

theorem unitFreq_sym : Symb sharp 1 0 0 (fun z : PS 4 => unitFreq z.2) := by
  simp only [unitFreq, ← Real.rpow_neg_one]
  exact ((SymOn.brk_power le_rfl (-1)).smul (.frequency le_rfl)).cong_order (by norm_num)

def fade (ζ : X) := Real.smoothTransition (4 * brk ζ ^ 2 - 5)

theorem fade_cd : ContDiff ℝ ∞ fade :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_brk.pow 2)).sub contDiff_const)

theorem fade_one (ξ : X) (h : 2 ≤ brk ξ) :
    fade (unitFreq ξ) = 1 ∧ unitFreq ξ ≠ 0 := by
  constructor
  · apply Real.smoothTransition.one_of_one_le
    have eq := brk_sq ξ
    simp only [brk_sq, unitFreq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [show (∑ i, ξ i ^ 2) = brk ξ ^ 2 - 1 by linarith]
    have := brk_pos ξ
    field_simp
    nlinarith
  · refine smul_ne_zero (inv_ne_zero (brk_pos _).ne') ?_
    rintro rfl
    norm_num [brk_zero] at h

abbrev Chart := Frame × ℝ × X

def view (p : Scene) (z : PS 4) : Chart := (p z.1, ρ z.1, unitFreq z.2)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Posh.sym {u : Hy (X → E)} (h : Posh u) :
    Symb sharp 1 0 0 (fun z : PS 4 => u z.1) :=
  .position le_rfl (fun _ => h.per) (fun x j _ => h.jet x j)

def faded (F : Chart → E) (z : Chart) : E := fade z.2.2 • F z

theorem faded_sym (hp : Framed p) {F : Chart → E}
    (hc : ∀ z, z.1 ∈ domain → 0 < z.2.1 → z.2.2 ≠ 0 → ContDiffAt ℝ ∞ F z) :
    Symb sharp 1 0 0 (fun z => faded F (view p z)) := by
  have hv : Symb sharp 1 0 0 (view p) :=
    hp.toPosh.sym.prodMk (ρ_posh.sym.prodMk unitFreq_sym)
  refine hv.post fun z _ j _ => ?_
  have hu : Halo 2 Set.univ (unitFreq z.2) :=
    .univ_of_norm (by simpa using unitFreq_sym.val z)
  simp only [Real.rpow_zero]
  refine (((hp.halo z.1).prod ((ρ_halo z.1).prod hu)).allJetAt ?_) j
  intro y hy
  by_cases ne : y.2.2 ≠ 0
  · exact (fade_cd.comp contDiff_snd.snd).contDiffAt.smul (hc y hy.1 hy.2.1 ne)
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    push Not at ne
    have hbr : Continuous (fun y : Chart => brk y.2.2) :=
      continuous_brk.comp continuous_snd.snd
    filter_upwards [hbr.continuousAt (gt_mem_nhds (show brk y.2.2 < 11/10 by
      rw [ne, brk_zero]; norm_num))] with x hx
    change brk x.2.2 < 11/10 at hx
    simp [faded, fade, Real.smoothTransition.zero_of_nonpos
      (show 4 * brk x.2.2 ^ 2 - 5 ≤ 0 by nlinarith [brk_pos x.2.2])]

end

def extractor (z : Chart) : CM 10 10 :=
  (z.2.1 ^ 2)⁻¹ • cm (Wave.res z.1.1 z.1.2 z.2.2)

def sensor (z : Chart) : CM 4 10 :=
  Complex.I • z.2.1⁻¹ • cm (quotient z.1.1 z.1.2 z.2.2)

def S (p : Scene) : Symbol 10 10 := fun z => faded extractor (view p z)

def T (p : Scene) : Symbol 4 10 := fun z =>
  (brk z.2)⁻¹ • faded sensor (view p z)

theorem S_sym (hp : Framed p) : Symb sharp 1 0 0 (S p) :=
  faded_sym hp fun _ h r ne =>
    ((contDiffAt_snd.fst.pow 2).inv (pow_ne_zero _ r.ne')).smul
      (cm.contDiff.contDiffAt.comp _ (Wave.res_cd contDiffAt_fst.fst contDiffAt_fst.snd
        contDiffAt_snd.snd h ne))

theorem T_sym (hp : Framed p) : Symb sharp 1 0 (-1) (T p) := by
  unfold T
  simp only [← Real.rpow_neg_one]
  refine ((SymOn.brk_power le_rfl (-1)).smul (faded_sym hp ?_)).cong_order (add_zero _)
  exact fun _ h r ne => ContDiffAt.const_smul Complex.I ((contDiffAt_snd.fst.inv r.ne').smul
    (cm.contDiff.contDiffAt.comp _ (quotient_cd contDiffAt_fst.fst contDiffAt_fst.snd
      contDiffAt_snd.snd h ne)))

theorem S_factor (p : Scene) (z : PS 4) (hp : p z.1 ∈ domain) (h : 2 ≤ brk z.2) :
    S p z * rsym p z = qsym p z := by
  have hr : ρ z.1 ≠ 0 := by linarith [ρ_lb z.1]
  have hx (g : Ten ℝ) (b : Block) :
      Wave.sym g b z.2 = brk z.2 ^ 2 • Wave.sym g b (unitFreq z.2) := by
    rw [← Wave.sym_smul, undo_freq]
  obtain ⟨e,ne⟩ := fade_one _ h
  simp only [S, rsym, qsym, faded, view, e, one_smul, extractor]
  rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ (pow_ne_zero _ hr), hx, map_smul,
    Matrix.mul_smul, ← cm_mul, Wave.GoodPair.res_sym hp ne, map_smul, cm_one,
    smul_smul, ← Wave.quadChar_smul, undo_freq]

theorem T_factor (p : Scene) (z : PS 4) (hp : p z.1 ∈ domain) (h : 2 ≤ brk z.2) :
    T p z * rsym p z = lsym p z := by
  have hr : ρ z.1 ≠ 0 := by linarith [ρ_lb z.1]
  have hx (g : Ten ℝ) (b : Block) :
      Wave.sym g b z.2 = brk z.2 ^ 2 • Wave.sym g b (unitFreq z.2) := by
    rw [← Wave.sym_smul, undo_freq]
  obtain ⟨e,ne⟩ := fade_one _ h
  simp only [T, rsym, lsym, faded, view, e, one_smul, sensor]
  rw [smul_comm (brk z.2)⁻¹ Complex.I, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, pow_two (ρ _), mul_smul, inv_smul_smul₀ hr, hx, map_smul, Matrix.mul_smul,
    ← cm_mul, quotient_mul hp ne, smul_comm (brk z.2)⁻¹ (ρ z.1),
    pow_two, mul_smul, inv_smul_smul₀ (brk_pos _).ne', ← map_smul, ← lorenz_smul, undo_freq,
    mul_smul, Complex.coe_smul]

section
variable [Freq] [Later] [QTAPI]

/-- Transferring a cost through a symbol division at high frequencies. -/
theorem divide (hp : Framed p)
    {L : Hy (Op m 10)} {a b : Hy (Symbol m 10)} {r r' t₁ t₂ : ℝ}
    (hL : Leading sharp r L a) (hb : Symb sharp 1 0 r' b) (hr : r' + 2 = r)
    (hf : Ev (∀ z : PS 4, 2 ≤ brk z.2 → b z * rsym p z = a z))
    (h : Cost t₁ w A) (hg : Cost t₂ (reduced p w) A)
    (e₁ : t+(r-1) ≤ t₁) (e₂ : t+r' ≤ t₂) :
    Cost t (L w) A := by
  have hq := Leading.qt_left hb
  have lower := hL.sub ((hq.comp (reduced_lead hp)).cong_order hr)
  have he (z : Hy (PS 4)) (hz : 1 ≺[sharp] brk z.2) :
      Ev (a z - b z * rsym p z = 0) := by
    have h₂ : 2 ≺ brk z.2 := by ugrow [hz.strict]
    filter_upwards [hf,h₂.lt] with i hf h₂
    rw [abs_of_pos (brk_pos _), abs_of_pos (by norm_num : (0:ℝ)<2)] at h₂
    exact sub_eq_zero.mpr (hf z h₂.le).symm
  refine ((h.map (lower.cancel_zero he) e₁).add (hg.map hq.std e₂)).congr (.of_forall ?_)
  intro
  rw [LinearMap.sub_apply, LinearMap.comp_apply, sub_add_cancel]

theorem model_lorenz (hp : Framed p) (hc : Ev (ContDiff ℝ 2 u))
    (h : u ≲g[subpow, hTor t] A)
    (hg : model p u ≲g[subpow, hTor (t-1)] A) :
    ometer p u ≲g[subpow, hTor t] A := by
  have r := readsR (k := 2) h.tor_per hc
  refine (r.ometer hp).norm.mpr (divide hp (lor_lead hp) (T_sym hp) (by norm_num)
    (hp.mem.mono fun e z => T_factor _ _ (e _)) (r.norm.mp h)
    ((r.model hp).norm.mp hg) (by linarith) (by linarith))

theorem model_trace [WaveEnergyAPI] (hp : Framed p) (hc : Ev (ContDiff ℝ 4 u))
    (h : u ≲g[subpow, hTor 0] A)
    (hg : model p u ≲g[subpow, hTor (-1)] A)
    (s : Hy ℝ) : OTor subpow (n := 3) (fun x => u (tx s x)) A := by
  have r := readsR (k := 4) h.tor_per hc
  have hu := r.norm.mp h
  have tr := energy_trace hp r.reads hu
    (divide hp (square_lead hp) (S_sym hp) (by norm_num)
      (hp.mem.mono fun e z => S_factor _ _ (e _)) hu
      ((r.model hp).norm.mp hg) (by norm_num) (by norm_num)) s
  exact GBound.tor_clm tr rv

end

/-! ## Commutation with frequency blocks

The commutator with an LP block gains one order as usual by
scalar principal. We will also need frequency savings on
high blocks when the input has extra derivatives. To keep the
commutator itself simple, we write the block as a square;
the root multiplier can supply all requested savings, so we
can afford to commute once in either factor.
-/

theorem vanR_band {q : ℝ} (hq : 0 < q) (u : X → V n) :
    vanR (tLP q u) = lpBand q (vanR u) := by
  funext i
  exact congrFun ((sends_tLP hq u).ray (.proj i.2)) i.1

variable {q : Hy ℝ}

theorem ReadsR.band (hq : Ev (0 < q)) (h : ReadsR k u w) (l : ℕ) :
    ReadsR l (tLP q u) (lpBand q w) := by
  refine (readsR (.of_forall (per_tLP _ _))
    (hq.mono fun pos => (contDiff_tLP pos u).of_le (WithTop.coe_le_coe.mpr le_top))).reads.congr
    (.of_forall rfl) ?_
  filter_upwards [hq,h.reads.eq] with _ pos e
  rw [vanR_band pos, ← e]; rfl

def block (q : ℝ) : Op 10 10 :=
  diagOp fun i => lpBandRoot q (freq i.1)

theorem block_sq (q : ℝ) (w : Seq 10) : block q (block q w) = lpBand q w := by
  funext i
  simp only [block, diagOp_apply, lpBand_apply, lpBandSym, sq, Complex.ofReal_mul, mul_assoc]

theorem block_lead (hq : Ev (1 ≤ q)) :
    Leading sharp 0 (block q) (fun z => (lpBandRoot q z.2 : ℂ) • 1) :=
  .diag (q := fun ξ => lpBandRoot q ξ)
    ((symb_lpBandRoot (.of_le (.of_forall zero_le_one) hq)).map Complex.ofRealCLM)

variable [Freq] [Later] [QTAPI]

theorem Cost.block (hq : Ev (1 ≤ q)) (h : Cost t w A) {s : ℝ} (hst : t'-t=s) :
    Cost t' (Dub.block q w) (q^s * A) := by
  refine (h.map (block_lead hq).std (show t+0≤t by simp)).dom_mul fun i => ?_
  by_cases hz : Ev (Dub.block q w i = 0)
  · exact .of_abs_le (hz.mono fun h => by rw [h]; simp)
  have hfee : Ev (brk (freq i.1)^s ≤ fee s * q^s) := by
    filter_upwards [ev_not.mpr hz, hq] with _ hz hq
    rw [Dub.block, diagOp_apply] at hz
    obtain ⟨h₁,h₂⟩ := lpBandSym_brk hq (show lpBandSym q (freq i.1) ≠ 0 by
      rw [lpBandSym]; exact pow_ne_zero _ (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hz)))
    exact fee_bound (by positivity) h₁ (.inl h₂)
  have hg : brk (freq i.1)^s ≲ₛ q^s :=
    .trans (.of_le ((brk_pow_pos _ s).mono le_of_lt) hfee) (subpow.of_bound (.const_mul _ .rfl))
  rw [show t' = s + t by linarith]
  simp only [vsob_apply, sob_apply, Real.rpow_add (brk_pos _), mul_assoc]
  exact hg.mul .rfl

theorem lp_comm {P : Hy (Op 10 10)} (hp : StdOp sharp 2 P) (hq : Ev (1 ≤ q))
    {a : ℝ} (h : Cost (t+1+a) w A) :
    Cost t (P (lpBand q w) - lpBand q (P w)) (q^(-a) * A) := by
  have comm := hp.comm_scalar (block_lead hq) (block_lead hq)
  refine (((h.block (t' := t+1) hq (by linarith)).map comm (by linarith)).add
    ((h.map (t' := t+a) comm (by linarith)).block hq (by linarith))).congr (.of_forall ?_)
  intro
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, block_sq, sub_add_sub_cancel]

theorem model_comm (hp : Framed p) (hq : Ev (1 ≤ q)) (hc : Ev (ContDiff ℝ 2 u))
    {a : ℝ} (h : u ≲g[subpow, hTor (t+1+a)] A) :
    model p (tLP q u) - tLP q (model p u) ≲g[subpow, hTor t] q^(-a) * A := by
  have pos := hq.mono fun h => zero_lt_one.trans_le h
  have r := readsR (k := 2) h.tor_per hc
  exact (((r.band pos 2).model hp).sub ((r.model hp).band pos 0)).norm.mpr
    (lp_comm (reduced_lead hp).std hq (r.norm.mp h))

end

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

open Cyl Micro

open Gauge Rig.Spaces
open scoped ContDiff

local notation "N" => Freq.N

variable [Freq] {d : Hy Core} {v : Hy Tensor} {A q : Hy ℝ} {t : ℝ}

/-! ## Cylinder trace estimates

Transfer the energy, constraint division and commutator estimates to the actual
equation via mismatch. The energy estimate at scale q gives a slice bound scaling
like H^0 (assuming equation controlled like one derivative). This is a half-power
better than the crude trace estimate. -/

variable [Later] [DilationAPI] [TorBoxAPI]

theorem cost_model (hd : Background d)
    (hr : Ev (IsCd 2 v)) (h : v ≲g[subpow, hLoc (t+1)] A)
    (hg : lhs d v ≲g[subpow, hLoc t] A) (j : Hy ℤ) :
    model (frame d j) (spot j v) ≲g[subpow, hTor t] A :=
  (vt.sub (hg.loc_spot j) (mismatch hd h hr j)).congr
    (.of_forall (sub_sub_cancel ..))

variable [QTAPI]

theorem cost_harmonic (hd : Background d)
    (hr : Ev (IsCd 2 v)) (h : v ≲g[subpow, hLoc t] A)
    (hg : lhs d v ≲g[subpow, hLoc (t-1)] A) :
    harmonic d v ≲g[subpow, hLoc t] A := by
  refine .loc_of_spot (.of_forall (puncture_at_zero _)) fun j => ?_
  have c := model_lorenz (framed hd j) (hr.mono fun h => h.contDiff_spot (by decide) j)
    (h.loc_spot j) (cost_model hd hr (by rwa [sub_add_cancel]) hg j)
  exact (vt.add (mismatchH hd h (hr.mono fun h => h.of_le (by decide)) j) c).congr
    (.of_forall (sub_add_cancel ..))

theorem energy [WaveEnergyAPI] (hd : Background d)
    (hr : Ev (IsCd 4 v)) (h : v ≲g[subpow, hLoc 0] A)
    (hg : lhs d v ≲g[subpow, hLoc (-1)] A) :
    v ≲g[subpow, sliceG] A := by
  exact gbound_sliceG.mpr fun j => model_trace (framed hd j)
    (hr.mono fun h => h.contDiff_spot (by decide) j) (h.loc_spot j)
    (cost_model hd (hr.mono fun h => h.of_le (by decide)) (by rwa [neg_add_cancel]) hg j)

theorem comm (hd : Background d) (hq : Ev (1 ≤ q))
    (hr : Ev (IsCd 2 v)) {a : ℝ} (h : v ≲g[subpow, hLoc (t+1+a)] A) :
    lhs d (cLP q v) - cLP q (lhs d v) ≲g[subpow, hLoc t] q^(-a)*A := by
  have hw : ∀ j : Hy ℤ, tLP q (spot j v) ≲g[subpow, hTor (t+1)] q^(-a)*A := fun j => by
    simpa only [sub_add_cancel_left] using tor_band hq (h.loc_spot j) (t+1)
  refine (hLoc_evValid.add (mismatch_put (w := fun j => tLP q (spot j v))
    hd hw ?_) (loc_put
    (g := fun j => model (frame d j) (tLP q (spot j v)) - tLP q (spot j (lhs d v)))
    (fun j => ?_))).congr ?_
  · exact hq.mono fun h _ => (contDiff_tLP (by positivity) _).of_le (by decide)
  · have b := tor_band hq (mismatch (t := t+a) hd
      (by rw [add_right_comm]; exact h) hr j) t
    rw [sub_add_cancel_left] at b
    exact (vt.sub (model_comm (framed hd j) hq
      (hr.mono fun h => h.contDiff_spot (by decide) j) (h.loc_spot j)) b).congr
      (.of_forall (by intro; rw [map_sub, sub_sub_sub_cancel_right]))
  · exact .of_forall (by
      intro; rw [← Pi.sub_def, map_sub, sub_add_sub_cancel, cLP_def, cLP_def])

theorem commutator (hd : Background d) (hq : Ev (1 ≤ q))
    (hr : Ev (IsCd 2 v)) (h : v ≲g[subpow, hLoc (sExp+1)] A) :
    lhs d (cLP q v) - cLP q (lhs d v) ≲g[subpow, sliceG] A := by
  refine loc_trace (s := sExp) (by norm_num [sExp]) ?_ ?_
  · have hr := reg_cd (lhs_cd (k := 3) hd sharp_le ((loc_band hq h 8).loc_cd (by norm_num)))
    filter_upwards [hr, hq] with _ hr hq
    exact hr.sub ((isCd_cLP (by positivity) _).of_le (by decide))
  · simpa only [neg_zero, Real.rpow_zero, one_mul] using
      comm (t := sExp) (a := 0) hd hq hr (by rwa [add_zero] : v ≲g[subpow,_] A)

omit [Later] [DilationAPI] [TorBoxAPI] [QTAPI] in
theorem Nslice (h : CNice subpow N A v) : v ≲g[subpow, sliceG] A :=
  slice_cd (cd_zero Freq.huge.pos (h.scC (Freq.huge.one_lt.mono le_of_lt) 0))

theorem harmonic_est [PacketAPI] [BridgeAPI] (hd : Background d) (hp : CPacket N v)
    (h : CNice subpow N N⁻¹ v) (hg : CNice subpow N 1 (lhs d v)) (s : ℝ) :
    harmonic d v ≲g[subpow, hLoc s] N^(s-1) := by
  have c : CStamp True N v N⁻¹ := ⟨Freq.scale, Freq.tame.inv, hp.bundle, h.val⟩
  have cp := (c.lhs hd).bundle.packet trivial Freq.high
  refine cost_harmonic hd (h.cd (Freq.huge.pos.mono ne_of_gt) 2)
    ((loc_spectral Freq.scale Freq.tame.inv (Nslice h) hp.low (.inr hp)).trans ?_)
    ((loc_spectral Freq.scale .one (Nslice hg) cp.low (.inr cp)).trans ?_)
  · fgrow [freq_hints]
  · fgrow []

/-! ## Clean upgrade

The clean cost controls H^{t+1} and the equation in H^t with cost N^{t-s}
for s ≤ t ≤ i. So we gain the slot tests for free: equation slice by
H^s embedding after commutation, and slice by energy (even after applying
blocks). Further, a block at q has slice ≤ q^(-1-t) N^{t-s}. With t=m+s
this gives the C^m estimate via spatial Bernstein. Sum over blocks,
stopping at N³ and estimating the tail crudely (with room if m ≤ i−5).
We work at unit cost here for compatibility with the currency of packet
estimates. -/

theorem lhs_slice (hd : Background d) (hq : Ev (1 ≤ q))
    (hr : Ev (IsCd 2 v))
    (h : v ≲g[subpow, hLoc (sExp+1)] A) (hg : lhs d v ≲g[subpow, hLoc sExp] A) :
    lhs d (cLP q v) ≲g[subpow, sliceG] A := by
  refine (vs.add (commutator hd hq hr h) ?_).congr (.of_forall (sub_add_cancel ..))
  refine loc_trace (s := sExp) (by norm_num [sExp])
    (hq.mono fun h => (isCd_cLP (by positivity) _).of_le (by decide)) ?_
  simpa only [sub_self, Real.rpow_zero, one_mul] using loc_band hq hg sExp

variable [WaveEnergyAPI]

theorem band_slice (hd : Background d) (hq : Ev (1 ≤ q))
    (hr : Ev (IsCd 2 v))
    (h : v ≲g[subpow, hLoc (t+1)] A) (hg : lhs d v ≲g[subpow, hLoc t] A) :
    cLP q v ≲g[subpow, sliceG] q^(-1-t)*A := by
  refine energy hd (hq.mono fun h => (isCd_cLP (by positivity) _).of_le (by decide)) ?_ ?_
  · rw [show -1-t=0-(t+1) by ring]
    exact loc_band hq h _
  · refine (hLoc_evValid.add ?_ (loc_band hq hg (-1))).congr (.of_forall (sub_add_cancel ..))
    rw [show -1-t= -(t+1) by ring]
    exact comm hd hq hr (by rwa [neg_add_cancel, zero_add])

variable {i : ℕ} (hi : 100 ≤ i)
include hi

omit [WaveEnergyAPI] [QTAPI] [TorBoxAPI] [DilationAPI] [Later] in
theorem rough (h : v ≲g[subpow, metricG N i] A) :
    v ≲g[poly, cdGauge 2] A := by
  refine ((((gbound_metricG Freq.huge.pos).mp h).2.loc_cd ?_).mono subpow_le_poly).trans ?_
  · linarith only [show (100:ℝ) ≤ i by exact_mod_cast hi]
  · simpa only [one_mul] using
      (Freq.tame.rpow_posBase Freq.huge.pos (i-sExp)).1.mul (.refl A)

theorem clips_slot (hd : Background d) (h : Clean d i v A) (B : Hy ℝ) :
    (fun j => clip B j v) ≲g[subpow, slotsG N d] A := by
  refine gbound_slotsG.mpr fun j hj => ?_
  by_cases hq : Ev (dyFreq j ≤ B)
  · refine GBound.congr ?_ (hq.mono fun h => by rw [clip, ite_eq_left h])
    have hr := reg_cd (rough hi h.metric)
    have hv := ((gbound_metricG Freq.huge.pos).mp h.metric).1
    have hg := ((gbound_twoG Freq.huge.pos).mp h.eqn).1
    have hs := dy_scale hj
    refine (gbound_slotG hs.pos).mpr ⟨band_slice hd (dy_lb j) hr hv hg,
      (lhs_slice hd (dy_lb j) hr hv hg).trans ?_⟩
    dgrow [hs.lower, hs.pos]
  · exact slotG_evValid.zero.congr ((ev_not.mpr hq).mono fun h => by rw [clip, ite_eq_right h]; rfl)

section
variable {m : ℕ} (hm : m ≤ i-5)
include hm

theorem slice_m (hd : Background d) (hq : Ev (1 ≤ q)) (h : Clean d i v A) :
    cLP q v ≲g[subpow, sliceG] q^(-1-(m+sExp)) * (N^m * A) := by
  have h₁ : sExp ≤ m+sExp := le_add_of_nonneg_left (by positivity)
  have h₂ : m+sExp ≤ i :=
    le_trans (add_le_add (le_refl _) (by norm_num [sExp] : sExp ≤ 1)) (by
      exact_mod_cast show m+1 ≤ i by omega)
  refine band_slice hd hq (reg_cd (rough hi h.metric)) ?_ ?_
  · simpa only [add_sub_add_right_eq_sub, add_sub_cancel_right, Real.rpow_natCast] using
      gbound_twoG_at Freq.huge.pos h.metric (.of_forall (add_le_add_left h₁ 1))
        (.of_forall (add_le_add_left h₂ 1))
  · simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      gbound_twoG_at Freq.huge.pos h.eqn (.of_forall h₁) (.of_forall h₂)

theorem cd_m [PacketAPI] [BridgeAPI] (hd : Background d)
    (hq : Ev (1 ≤ q)) (hs : Scale q) (h : Clean d i v 1) :
    cLP q v ≲g[subpow, cdGauge m] N^m * 1 := by
  have hn := nice_slice hs
    ((hs.tame.rpow_posBase hs.pos _).mul ((Freq.tame.pow m).mul Tame.one))
    (slice_m hi hm hd hq h) (band_bundle hs (cd_down (rough hi h.metric) (by decide))).low
  refine ((gbound_scC hs.pos).mp (hn.scC hq m) m le_rfl).trans ?_
  refine Budget.Bound.of_le ?_ ?_
  · filter_upwards [hs.pos, Freq.huge.pos] with _ h₁ h₂; positivity
  · filter_upwards [hq, Freq.huge.pos] with _ hq hN
    have hp := lt_of_lt_of_le zero_lt_one hq
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_natCast q, ← Real.rpow_add hp, ← Real.rpow_add hp]
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hq (by unfold sExp; linarith))

end

variable [PacketAPI] [BridgeAPI]

theorem peaks_unit (hd : Background d) (h : Clean d i v 1) :
    v ≲g[subpow, scC N (i-5)] 1 := by
  refine (gbound_scC Freq.huge.pos).mpr fun m hm => ?_
  refine (cd_evValid.add ?_ (sum_few cd_evValid blocks_card
    (v := fun j => cLP (dyFreq j) v)
    (fun j hj => cd_m hi hm hd (dy_lb j) (dy_scale hj) h))).congr
    (.of_forall (sub_add_cancel ..))
  have hmi : (m:ℝ)+5 ≤ i := by exact_mod_cast show m+5 ≤ i by omega
  have hN := Freq.huge.one_lt.mono le_of_lt
  refine ((loc_high (hN.mono fun h => one_le_pow₀ h) (hN.mono prefix_blocks)
    ((gbound_metricG Freq.huge.pos).mp h.metric).2
    (by linarith only [hmi] : (m:ℝ)+3 ≤ _)).loc_cd (by linarith)).trans ?_
  refine .of_le (Freq.huge.pos.mono fun h => by positivity) (hN.mono fun h => ?_)
  rw [mul_one, mul_one, ← Real.rpow_natCast N, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity), ← Real.rpow_natCast N]
  exact Real.rpow_le_rpow_of_exponent_le h (by unfold sExp; linarith only [hmi])

theorem peaks (hd : Background d) (h : Clean d i v A) :
    v ≲g[subpow, scC N (i-5)] A := by
  have vp : EvValid ((plusG N i).pull (lhs d : Tensor → Tensor)) :=
    .of_forall (twoG_valid.pull (lhs_add d) (lhs_smul d))
  have h₀ : v ≲g[subpow, (metricG N i).both ((plusG N i).pull (lhs d))] A :=
    (twoG_evValid.both_iff vp).mpr ⟨h.metric, h.eqn⟩
  suffices v ≲g[subpow, scC N (i-5)] 1*A by simpa only [one_mul]
  refine ((both_evValid twoG_evValid vp).op_of_unit (f := id)
    scC_evValid (.of_forall fun _ _ _ => rfl) ?_).apply h₀
  exact fun _ hx => peaks_unit hi hd
    ⟨.of_ball (hx.mono fun h => h.1), .of_ball (hx.mono fun h => h.2)⟩

omit hi [Freq] [Later] in
theorem traceAPI : TraceAPI where
  upgrade hc hd hi h := ⟨peaks hi (hc.bg hd) h, clips_slot hi (hc.bg hd) h⟩
  commutator hc hd h :=
    commutator (hc.bg hd) (dy_lb _) (h.mono fun ⟨_,hx⟩ => (CdBall.isCd hx).of_le (by decide))
  harmonic_est hc hd := harmonic_est (hc.bg hd)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Dub.traceAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub
