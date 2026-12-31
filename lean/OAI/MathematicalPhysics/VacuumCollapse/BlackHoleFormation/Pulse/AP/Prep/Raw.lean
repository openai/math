module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Moll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.RayBorel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveMask

/-! # Raw lifts (before spin projection)

Extend the left jets off the face. For a thick bottom, just blend
with the bottom datum in a narrow strip.

For the characteristic bottom, correct at the bottom. Mixed compatibility
ensures the jet of the discrepancy is flat at the corner, so we can do
this without disturbing the left jets.

Jet extension is by Taylor polynomials in finite regularity and via Borel's
lemma in the smooth case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

noncomputable section

open Mask.Extensions SmoothBranching

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Helpers -/

section

variable {D E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : D → E} {x : D} {k n : ℕ}

public lemma Flat.smul {t : D → ℝ} (h : Flat k f x) (ht : CD k t x) :
    Flat k (fun p => t p • f p) x :=
  ((EqJet.refl ht).smul h).congr_right (.of_forall fun _ => (smul_zero _).symm)

private lemma Flat.add (h : Flat k f x) (hg : Flat k g x) :
    Flat k (fun p => f p + g p) x :=
  (EqJet.add h hg).congr_right (.of_forall fun _ => (add_zero _).symm)

private lemma Coord.poly_flat (c : Coord D) {a : ℝ} {u : ℕ → D → E}
    (h : ∀ i < n, Flat k (u i) (c.put a x)) :
    Flat k (c.poly a n u) x := by
  induction n with
  | zero => exact Flat.zero
  | succ n ih =>
    have e : Flat k (fun p => u n (c.put a p)) x :=
      (h n (Nat.lt_succ_self _)).comp (.refl (c.cd_put_const a))
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).add
      (e.smul ((cd_mon n).comp_contDiffAt _ (c.cd_diff a)))

/-- Mixing two functions with the same directional jet preserves that jet. -/
public lemma dn_mix {t : D → ℝ} {v : D}
    (ht : CD k t x) (hf : CD k f x) (hg : CD k g x)
    (he : ∀ i ≤ k, dn v i f x = dn v i g x) :
    CD k (fun p => t p • f p + (1 - t p) • g p) x ∧
    dn v k (fun p => t p • f p + (1 - t p) • g p) x = dn v k g x := by
  refine ⟨(ht.smul hf).add ((contDiffAt_const.sub ht).smul hg), ?_⟩
  let m (z : (ℝ × E) × E) := z.1.1 • z.2 + (1 - z.1.1) • z.1.2
  have c : ContDiff ℝ k m :=
    (contDiff_fst.fst.smul contDiff_snd).add
      ((contDiff_const.sub contDiff_fst.fst).smul contDiff_fst.snd)
  have d : CD k (fun p => (t p, g p)) x := ht.prodMk hg
  calc
    _ = dn v k (fun p => m ((t p, g p), g p)) x :=
      dn_post (d.prodMk hf) (d.prodMk hg) c.contDiffAt (by
        intro i hi
        rw [dn_prod _ (d.lower hi) (hf.lower hi),
          dn_prod _ (d.lower hi) (hg.lower hi), he i hi])
    _ = _ := by simp only [m, ← add_smul, add_sub_cancel, one_smul]

end

variable {B : Box} {r : ℝ} {T : Test Problem} {P : Problem}
  {p : Pt} {n k : ℕ} {Y : Pt → State}

section

/-! Smooth cutoffs in slightly extended intervals. -/

variable {a b : ℝ}

private structure Fits (a b r : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  one {x} : x ∈ Icc a b → ∀ᶠ y in 𝓝 x, χ y = 1
  zero {x} : x ∉ Ioo (a - r) (b + r) → ∀ᶠ y in 𝓝 x, χ y = 0

private lemma interval_cutoff (a b : ℝ) (hr : 0 < r) : ∃ χ, Fits a b r χ := by
  have hd : Disjoint (Icc a b) (Ioo (a - r) (b + r))ᶜ :=
    disjoint_compl_right_iff.mpr
      (Icc_subset_Ioo (sub_lt_self _ hr) (lt_add_of_pos_right _ hr))
  obtain ⟨χ, h, -, one, zero⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    isClosed_Icc isOpen_Ioo.isClosed_compl hd
  rw [eventually_nhdsSet_iff_forall] at one zero
  exact ⟨χ, h, one _, zero _⟩

private def cut (a b r : ℝ) : ℝ → ℝ :=
  if hr : 0 < r then (interval_cutoff a b hr).choose else 0

private lemma fits (hr : 0 < r) : Fits a b r (cut a b r) := by
  rw [cut, dite_eq_left hr]
  exact (interval_cutoff a b hr).choose_spec

private lemma cut_cd {t : Pt → ℝ} (hr : 0 < r) (ht : CD k t p) :
    CD k (fun q => cut a b r (t q)) p :=
  ((fits hr).smooth.of_le (castBelow k)).comp_contDiffAt p ht

private lemma Test.At.germ {f g : Problem → Pt → State}
    (h : T.At k f p) (he : ∀ᶠ q in 𝓝 p, ∀ P, f P q = g P q) : T.At k g p := by
  have u : Tendsto Prod.snd (𝓝 (T.y, p)) (𝓝 p) := continuousAt_snd
  exact h.tc.congr (((u.comp tendsto_snd).eventually he).mono fun _ h => h _)
    ((u.eventually he).mono fun _ h => h _)

private lemma Test.At.cut {t : Pt → ℝ} {f : Problem → Pt → State}
    (hr : 0 < r) (ht : CD k t p)
    (hf : t p ∈ Ioo (a - r) (b + r) → T.At k f p) :
    T.At k (fun P q => cut a b r (t q) • f P q) p := by
  by_cases hp : t p ∈ Ioo (a - r) (b + r)
  · exact (fixed (cut_cd hr ht)).smul (hf hp)
  · refine (const (c := (0 : State))).germ ?_
    filter_upwards [ht.continuousAt.eventually ((fits hr).zero hp)] with q hq P
    rw [hq, zero_smul]

end

/-! ## First step: lift the left jets -/

private structure First (B : Box) (P : Problem) (n : ℕ) (Y : Pt → State) : Prop where
  cd {p : Pt} : p.u ≠ 0 → CD (n+n+2) Y p
  jet : ∀ i ≤ n, EqOn (dn dv i Y) (leftJet B P i) B.axis

private def leftCoeff (B : Box) (r : ℝ) (P : Problem) (i : ℕ) (p : Pt) :=
  cut (baseW B) (topW B) r p.w • leftJet B P i (cv.put B.lo p)

private lemma leftCoeff_eq (hr : 0 < r) (hp : p ∈ B.axis) :
    leftCoeff B r P k p = leftJet B P k p := by
  rw [leftCoeff, ((fits hr).one (axis_w hp)).self_of_nhds, one_smul, cv.put_eq hp.2]

private lemma Band.leftCoeff_at (d : Band B r T n) (hk : k ≤ n) (hp : p.u ≠ 0) :
    T.At (n+n+2) (fun P => leftCoeff B r P k) p := by
  refine Test.At.cut (t := Pt.w) d.pos contDiffAt_fst.snd fun hw =>
    (d.leftJet_at hk ?_).pre (cv.cd_put_const _)
  rw [cv_put]
  exact ⟨rfl, Ioo_subset_Icc_self hw, hp⟩

private def leftPoly (B : Box) (r : ℝ) (n : ℕ) (P : Problem) :=
  cv.poly B.lo (n+1) (leftCoeff B r P)

private lemma Band.leftPoly_at (d : Band B r T n) (hp : p.u ≠ 0) :
    T.At (n+n+2) (leftPoly B r n) p :=
  cv.poly_at (fun _ hi => d.leftCoeff_at (Nat.lt_succ_iff.mp hi) (by rw [cv_put]; exact hp))

private lemma Data.first (d : Data B r P n) : First B P n (leftPoly B r n P) where
  cd hp := (d.leftPoly_at hp).cd
  jet i hi p hp := by
    rw [leftPoly, ← cv_v, cv.poly_dn hp.2, ite_eq_left (Nat.lt_succ_iff.mpr hi),
      leftCoeff_eq d.pos hp]
    exact fun _ hj => (d.leftCoeff_at (Nat.lt_succ_iff.mp hj) hp.1.2.2).cd.lower (by omega)

/-! ## Second step for a thick bottom: blend -/

section

private def offset (B : Box) (p : Pt) := p.w - B.bot p.v

private lemma offset_cd (h : Frame B r) (hp : p ∈ strip B r) :
    CD k (offset B) p :=
  contDiffAt_fst.snd.sub (((h.geom p.v hp.1).of_le (castBelow k)).comp p
    (f := Pt.v) contDiffAt_fst.fst)

private lemma tube (hp : p ∈ strip B r) (hw : offset B p ∈ Ioo (0 - r) (0 + r)) :
    p ∈ (B.baseBox.fatten r).set := by
  refine ⟨hp.1, ?_, hp.2⟩
  change p.w ∈ Icc (B.bot p.v - r) (B.bot p.v + r)
  rw [offset, zero_add, zero_sub] at hw
  constructor
  · rw [sub_eq_add_neg]
    exact (lt_sub_iff_add_lt'.mp hw.1).le
  · exact (sub_lt_iff_lt_add'.mp hw.2).le

private def blend (B : Box) (r : ℝ) (P : Problem) (Y : Pt → State) (p : Pt) :=
  let t := cut 0 0 r (offset B p)
  t • P.bot p + (1 - t) • Y p

private lemma blend_at (d : Band B r T n) (hp : p ∈ strip B r) :
    T.At (n+n+2) (fun P => blend B r P (leftPoly B r n P)) p :=
  let e := offset_cd (k := n+n+2) d.toFrame hp
  Test.At.add
    (.cut d.pos e fun hw => (d.bot p (tube hp hw)).lower (le_price n))
    (Test.At.smul (.fixed (contDiffAt_const.sub (cut_cd d.pos e))) (d.leftPoly_at hp.2))

private lemma First.blended (h : First B P n Y) (d : Data B r P n) (hb : B.bot ≠ 0) :
    Lift B P n (blend B r P Y) where
  bottom he := (hb he).elim
  thick _ p hp := by
    have hc := (offset_cd (k := 0) d.toFrame (d.strip_mem hp.1)).continuousAt
    have hw : offset B p ∈ Icc 0 0 := by
      rw [offset, hp.2, sub_self]; exact ⟨le_rfl, le_rfl⟩
    filter_upwards [hc.eventually ((fits d.pos).one hw)] with q hq
    dsimp only [blend]
    rw [hq, one_smul, sub_self, zero_smul, add_zero]
  left i hi p hp := by
    have hs := d.strip_mem hp.1
    have ho := offset_cd (k := i) d.toFrame hs
    refine Eq.trans ?_ (h.jet i hi hp)
    by_cases hw : offset B p ∈ Ioo (0 - r) (0 + r)
    · -- In the tube, both inputs have the desired jets.
      have lt : p.w - baseW B < r := by
        rw [offset, hp.2, zero_add] at hw; exact hw.2
      have le : i ≤ n+n+2 := by omega
      exact (dn_mix (cut_cd d.pos ho) ((d.bot_cd (tube hs hw)).lower (le.trans (le_price n)))
        ((h.cd hs.2).lower le) fun j hj => (d.thick_match hb hp lt j (hj.trans hi)).trans
          (h.jet j (hj.trans hi) hp).symm).2
    · -- Else the blend is locally just Y.
      refine dn_congr_pt _ _ ?_
      filter_upwards [ho.continuousAt.eventually ((fits d.pos).zero hw)] with q hq
      dsimp only [blend]
      rw [hq, zero_smul, sub_zero, one_smul, zero_add]

end

/-! ## Second step when both faces are characteristic -/

/-- Bottom jet discrepancy. Cut and extended constantly in the normal
direction; this will be flat on `v = lo` up to the target order (at nonzero spinors). -/
private def delta (B : Box) (r : ℝ) (P : Problem) (Y : Pt → State) (i : ℕ) (p : Pt) :=
  cut B.lo B.hi r p.v • (bottomJet B P i (cw.put 0 p) - dn dw i Y (cw.put 0 p))

private lemma delta_germ (hr : 0 < r) (hp : p.v ∈ Icc B.lo B.hi) :
    ∀ᶠ q in 𝓝 p, delta B r P Y k q = bottomJet B P k (cw.put 0 q) - dn dw k Y (cw.put 0 q) := by
  filter_upwards [continuousAt_fst.fst.eventually ((fits hr).one hp)] with q hq
  rw [delta, hq, one_smul]

private lemma delta_at {y : Problem → Pt → State}
    (d : Band B r T n) (hb : B.bot = 0) (hk : k ≤ n) (hp : p.u ≠ 0)
    (hy : ∀ q : Pt, q.u ≠ 0 → T.At (n+n+2) y q) :
    T.At (n+1) (fun P => delta B r P (y P) k) p := by
  refine Test.At.cut (t := Pt.v) d.pos contDiffAt_fst.fst fun hv => ?_
  have hq : cw.put 0 p ∈ scriPad B r := by
    rw [cw_put]; exact ⟨rfl, Ioo_subset_Icc_self hv, hp⟩
  exact (((d.bottomJet_at hb hk hq).lower (by omega)).sub
    ((hy _ hq.2.2).dn dw (by omega))).pre (cw.cd_put_const _)

namespace First

variable (h : First B P n Y) (d : Data B r P n) (hb : B.bot = 0)
include h d hb

private lemma cd_delta (hk : k ≤ n) (hp : p.u ≠ 0) :
    CD (n+1) (delta B r P Y k) p :=
  (delta_at d.toBand hb hk hp fun _ hq => .fixed (h.cd hq)).cd

private lemma dn_delta {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hp : p.u ≠ 0) (hv : p.v = B.lo) :
    dn dv i (delta B r P Y j) p = 0 := by
  have q : cw.put 0 p ∈ B.corner := by
    rw [cw_put, hv, ← baseW_zero hb]
    exact d.pad_corner ⟨rfl, d.w_mem, hp⟩ rfl
  have hc := h.cd q.1.1.2.2
  have c : CD i (bottomJet B P j) (cw.put 0 p) :=
    (d.bottomJet_cd hb hj (d.pad_scri hb q.2)).lower (by omega)
  have c' : CD i (dn dw j Y) (cw.put 0 p) := hc.dn _ (by omega)
  have mem : p.v ∈ Icc B.lo B.hi := by rw [hv]; exact left_mem_Icc.mpr d.box.time.le
  rw [dn_congr_pt _ _ (delta_germ d.pos mem),
    cw.dn_put dv (c.sub c'), cw.tan_eq (show cw.get dv = 0 from rfl),
    dn_sub dv c c', ← d.mixed hb q hi hj,
    dn_comm dv dw (hc.lower (by omega)), sub_eq_zero]
  exact (det_axis d.box).dn_eq
    (fun _ hq => (d.leftJet_cd hi (d.pad_axis hq)).lower (by omega))
    (fun _ hq => (h.cd hq.1.2.2).dn _ (by omega))
    (h.jet i hi).symm rfl q.1

private lemma flat_delta (hk : k ≤ n) (hp : p.u ≠ 0) (hv : p.v = B.lo) :
    Flat n (delta B r P Y k) p :=
  let lt := lt_add_one p.w
  (det_axisPart B.lo lt angles_open).flat
    (fun _ hq => (h.cd_delta d hb hk hq.2.2).pred)
    (fun _ hi _ hq => h.dn_delta d hb hi hk hq.2.2 hq.1)
    ⟨hv, left_mem_Icc.mpr lt.le, hp⟩

private lemma correct {C : Pt → State}
    (cc : ∀ p : Pt, p.u ≠ 0 → CD n C p)
    (cl : ∀ p ∈ B.axis, Flat n C p)
    (cb : ∀ i ≤ n, EqOn (dn dw i C) (delta B r P Y i) B.base) :
    Lift B P n (fun q => Y q + C q) where
  thick hb' := (hb' hb).elim
  left i hi p hp := by
    change dn dv i _ p = leftJet B P i p
    have hu := hp.1.2.2
    rw [dn_add _ ((h.cd hu).lower (by omega)) ((cc p hu).lower hi),
      (cl p hp).dn_zero _ hi, add_zero, h.jet i hi hp]
  bottom _ i hi p hp := by
    change dn dw i _ p = bottomJet B P i p
    have hu := hp.1.2.2
    rw [dn_add _ ((h.cd hu).lower (by omega)) ((cc p hu).lower hi), cb i hi hp,
      (delta_germ d.pos hp.1.1).self_of_nhds, cw.put_eq (base_zero hb hp), add_sub_cancel]

end First

private def corr (B : Box) (r : ℝ) (n : ℕ) (P : Problem) :=
  cw.poly 0 (n+1) (delta B r P (leftPoly B r n P))

private lemma corr_at (d : Band B r T n) (hb : B.bot = 0) (hp : p.u ≠ 0) :
    T.At (n+1) (corr B r n) p :=
  cw.poly_at (fun _ hi => delta_at d hb (Nat.lt_succ_iff.mp hi)
    (by rw [cw_put]; exact hp) (fun _ hq => d.leftPoly_at hq))

private lemma corrected (d : Data B r P n) (hb : B.bot = 0) :
    Lift B P n (fun p => leftPoly B r n P p + corr B r n P p) := by
  refine d.first.correct d hb (fun _ hp => (corr_at d.toBand hb hp).cd.pred) ?_ ?_
  · intro p hp
    apply cw.poly_flat
    rw [cw_put]
    exact fun _ hi => d.first.flat_delta d hb (Nat.lt_succ_iff.mp hi) hp.1.2.2 hp.2
  · intro i hi p hp
    rw [corr, ← cw_v, cw.poly_dn (base_zero hb hp), ite_eq_left (Nat.lt_succ_iff.mpr hi)]
    exact fun _ hj => (d.first.cd_delta d hb (Nat.lt_succ_iff.mp hj) hp.1.2.2).pred.lower hi

/-! ## Finite raw lift -/

open Classical in
/-- Raw lift to order n. -/
public def raw (B : Box) (r : ℝ) (n : ℕ) : Problem → Pt → State :=
  if B.bot = 0 then fun P p => leftPoly B r n P p + corr B r n P p
  else fun P => blend B r P (leftPoly B r n P)

public lemma Band.raw_at (d : Band B r T n) (hs : p ∈ strip B r) :
    T.At (n+1) (raw B r n) p := by
  rw [raw]
  have le : n+1 ≤ n+n+2 := by omega
  split
  next hb => exact ((d.leftPoly_at hs.2).lower le).add (corr_at d hb hs.2)
  next => exact (blend_at d hs).lower le

public lemma Data.raw_lift (d : Data B r P n) : Lift B P n (raw B r n P) := by
  rw [raw]
  split
  · exact corrected d ‹_›
  · exact d.first.blended d ‹_›

/-! ## Borel extension on open sets -/

section

variable {D E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dn_iter (f : ℝ → E) (n : ℕ) :
    dn (1 : ℝ) n f = iteratedDeriv n f := by
  induction n with
  | zero => rw [dn_zero, iteratedDeriv_zero]
  | succ n ih => rw [dn_succ', ih, iteratedDeriv_succ]; rfl

private lemma dn_line {f : D → E} {x : D} (hf : CD n f x) (v : D) :
    dn v n f x = iteratedDeriv n (fun t : ℝ => f (x + t • v)) 0 := by
  let L (t : ℝ) := x + t • v
  have h (t : ℝ) : HasDerivAt L v t :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add x
  have e : L 0 = x := by unfold L; rw [zero_smul, add_zero]
  have c : CD n f (L 0) := by rwa [e]
  have ht := dn_pre (v := 1) c
    (Eventually.of_forall fun t => ⟨(h t).differentiableAt, (h t).deriv⟩)
  rw [dn_iter, e] at ht
  exact ht.symm

/-- The directional jet only depends on values along the line. -/
public lemma dn_line_congr {f g : D → E} {x v : D} (hf : CD n f x) (hg : CD n g x)
    (he : ∀ t : ℝ, f (x + t • v) = g (x + t • v)) :
    dn v n f x = dn v n g x := by
  rw [dn_line hf, dn_line hg, funext he]

variable [FiniteDimensional ℝ D] [CompleteSpace E] {O : Set D} {u : ℕ → D → E}

private lemma local_borel (ho : IsOpen O)
    (hu : ∀ j x, x ∈ O → ContDiffAt ℝ ∞ (u j) x) :
    ∃ g : D × ℝ → E,
      (∀ z, z.1 ∈ O → ContDiffAt ℝ ∞ g z) ∧
      (∀ x ∈ O, ∀ j, iteratedDeriv j (fun t => g (x, t)) 0 = u j x) ∧
      (∀ x, (∀ j, u j x = 0) → ∀ t, g (x, t) = 0) := by
  -- Make the coefficients global at the cost of adding another
  -- parameter, then substitute the reciprocal of a defining function.
  obtain ⟨ρ, hρ, dρ, -⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  have e (x) : ρ x ≠ 0 ↔ x ∈ O := Set.ext_iff.mp hρ x
  have c : Continuous (fun z : D × ℝ => ρ z.1) := dρ.continuous.comp continuous_fst
  have hd : Disjoint {z : D × ℝ | z.2 * ρ z.1 = 1} {z | ρ z.1 = 0} :=
    disjoint_left.mpr fun _ h k => (mul_ne_zero_iff.mp (h.symm ▸ one_ne_zero)).2 k
  obtain ⟨χ, dχ, -, one, zero⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (isClosed_eq (continuous_snd.mul c) continuous_const)
    (isClosed_eq c continuous_const) hd
  rw [eventually_nhdsSet_iff_forall] at one zero
  let f (j : ℕ) (z : D × ℝ) := χ z • u j z.1
  have df (j) : ContDiff ℝ ∞ (f j) := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    rcases eq_or_ne (ρ z.1) 0 with h | h
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [zero z h] with y hy
      unfold f; rw [hy, zero_smul]
    · exact dχ.contDiffAt.smul ((hu j _ ((e _).mp h)).comp z (f := Prod.fst) contDiffAt_fst)
  obtain ⟨g, dg, hg, zg⟩ := Play.borel_axis df
  refine ⟨fun z => g ((z.1, (ρ z.1)⁻¹), z.2),
    fun z hz => ?_, fun x hx j => ?_, fun x hz t => ?_⟩
  · exact dg.comp_contDiffAt _ ((contDiffAt_fst.prodMk
      ((dρ.comp contDiff_fst).contDiffAt.inv ((e _).mpr hz))).prodMk contDiffAt_snd)
  · refine (hg (x, (ρ x)⁻¹) j).trans ?_
    unfold f
    rw [(one _ (inv_mul_cancel₀ ((e _).mpr hx))).self_of_nhds, one_smul]
  · refine (zg (x, (ρ x)⁻¹) _ 0 ?_ t).symm
    intro j
    change 0 = _ • u j x
    rw [hz, smul_zero]

/-- Smooth realization with the common zero set lifted to zero. -/
private lemma Coord.borel (c : Coord D) (a : ℝ) (ho : IsOpen O)
    (hu : ∀ j x, x ∈ O → ContDiffAt ℝ ∞ (u j) x) :
    ∃ f : D → E,
      (∀ x, c.put a x ∈ O → ContDiffAt ℝ ∞ f x) ∧
      (∀ x ∈ O, c.get x = a → ∀ j, dn c.v j f x = u j x) ∧
      (∀ x, (∀ j, u j (c.put a x) = 0) → f x = 0) := by
  obtain ⟨g, dg, hg, zg⟩ := local_borel ho hu
  let f (x : D) := g (c.put a x, c.get x - a)
  have cp : ContDiff ℝ ∞ (c.put a) := c.tan.contDiff.add contDiff_const
  have df (x) (hx : c.put a x ∈ O) : ContDiffAt ℝ ∞ f x :=
    (dg (c.put a x, c.get x - a) hx).comp x
      (cp.prodMk (c.get.contDiff.sub contDiff_const)).contDiffAt
  refine ⟨f, df, fun x hx ha j => ?_, fun x hz => zg _ hz _⟩
  have mem : c.put a x ∈ O := by rwa [c.put_eq ha]
  have e : (fun t : ℝ => f (x + t • c.v)) = fun t => g (x, t) := by
    funext t
    unfold f
    rw [map_add, map_smul, c.unit, smul_eq_mul, mul_one, ha, add_sub_cancel_left]
    rw [put, map_add, map_smul, tan_v, smul_zero, add_zero]
    change g (c.put a x, t) = _
    rw [c.put_eq ha]
  rw [dn_line ((df x mem).of_le (castBelow j)), e, hg x hx]

end

/-! ## Smooth raw lift (both faces characteristic)

For the second step, prescribe zero jets on the negative half of the
bottom hyperplane (`v < lo`). Corner flatness ensures the coefficients
stay smooth. This forces the correction to be zero on that side, thus
flat to all orders across the left face. -/

private lemma open_angles : IsOpen {p : Pt | p.u ≠ 0} :=
  isOpen_ne_fun continuous_snd continuous_const

private lemma smooth_first (d : ∀ n, Data B r P n) :
    ∃ Y, SmoothField Y ∧ ∀ n, First B P n Y := by
  have c (i) : SmoothField (leftCoeff B r P i) :=
    fun _ hp => contDiffAt_infty.mpr fun n =>
      ((d (i+n)).leftCoeff_at (Nat.le_add_right ..) hp).cd.lower (by omega)
  obtain ⟨Y, cy, jet, -⟩ := cv.borel B.lo open_angles c
  have sy : SmoothField Y := fun p hp => cy p (by rw [cv_put]; exact hp)
  exact ⟨Y, sy, fun n =>
    { cd := fun hp => (sy _ hp).of_le (castBelow _)
      jet := fun i _ p hp => (jet p hp.1.2.2 hp.2 i).trans (leftCoeff_eq (d n).pos hp) }⟩

public theorem raw_smooth (d : ∀ n, Data B r P n) (hb : B.bot = 0) :
    ∃ f, SmoothField f ∧ ∀ n, Lift B P n f := by
  obtain ⟨Y, sy, h⟩ := smooth_first d
  let S := {p : Pt | B.lo ≤ p.v}
  have c (i) : SmoothField (S.indicator (delta B r P Y i)) := by
    intro p hp
    have cd : ContDiffAt ℝ ∞ (delta B r P Y i) p :=
      contDiffAt_infty.mpr fun n =>
        ((h (i+n)).cd_delta (d _) hb (Nat.le_add_right ..) hp).lower (by omega)
    apply cd.indicator_flat_infty
    filter_upwards [open_angles.mem_nhds hp] with q hq fr j
    have hv : B.lo = q.v := frontier_le_subset_eq continuous_const continuous_fst.fst fr
    exact ((h (i+j)).flat_delta (d _) hb (Nat.le_add_right ..) hq hv.symm).iter
      (Nat.le_add_left ..)
  obtain ⟨C, cc, jet, z⟩ := cw.borel 0 open_angles c
  have sc : SmoothField C := fun p hp => cc p (by rw [cw_put]; exact hp)
  have zero (q) (hq : q.v < B.lo) : C q = 0 := by
    refine z q fun i => indicator_of_notMem ?_ _
    rw [cw_put]
    exact not_le.mpr hq
  refine ⟨fun q => Y q + C q, fun p hp => (sy p hp).add (sc p hp),
    fun n => (h n).correct (d n) hb (fun p hp => (sc p hp).of_le (castBelow _)) ?_ ?_⟩
  · intro p hp
    refine eqJet_frequently ((sc p hp.1.2.2).of_le (castBelow _)) contDiffAt_const ?_
    have fr := frequently_lt_nhds p.1.1
    rw [← map_fst_nhds p.1, ← map_fst_nhds p, frequently_map, frequently_map] at fr
    exact fr.mono fun _ hv =>
      (continuousAt_fst.fst.eventually (gt_mem_nhds (hv.trans_eq hp.2))).mono zero
  · intro i _ p hp
    have hv : p ∈ S := hp.1.1.1
    exact (jet p hp.1.2.2 (base_zero hb hp) i).trans (indicator_of_mem hv _)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep
