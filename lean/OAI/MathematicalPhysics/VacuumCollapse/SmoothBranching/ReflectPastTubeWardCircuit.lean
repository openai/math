module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardReduction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabScale
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Retarded reduction: form of the equations and algebra

Proof of `ReductionAPI`. See the definition file `Reduction` for
the equations and a mathematical outline.

* Certificates for right hand sides (Wired).
* Algebra on currents for the polynomial coframe method.
* Dirac uniqueness via a divergence identity and compactness.
* `Trial` and the verdict: a fixed solution with auxiliary is reduced.
* Projector characterization on lower rows.
* `Channel` calculus: linearity of projector and action on
  negligible errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace ADS.Tube
open scoped Extensions.Matrix
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix
open Ultra

namespace Panel
open scoped FilterAll PolyFamily VRing
open Rules

poly_compile [both, each, sealMat, fileAt, stain, trail,
  State.V, State.aux, lowDiff, ellDiff, curlLegs]

lemma bi_both : IsBilinearMap ℝ both := by poly_fam
lemma bi_each : IsBilinearMap ℝ each := by poly_fam
lemma trail_linear (m : Mtx) : IsLinearMap ℝ (trail m) := by poly_fam

/-! ## Certificates for the right hand sides -/

section
variable [Setup]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma Wired.via {f : Action E} (hf : Wired f) (B : ℝ → Prim → E → F)
    (cd : ContDiff ℝ ∞ (fun x : ℝ × Prim × E => B x.1 x.2.1 x.2.2))
    (test : ∀ z p, IsLinearMap ℝ (fun x => B z p ((0:ℝ) • x)))
    (lin : ∀ p, IsLinearMap ℝ (B 0 p)) :
    Wired (fun z u Y s x => B z (primer u x) (f z u Y s x)) :=
  Wired.gate _ cd (fun z p => by simpa only [zero_smul] using (test z p).map_zero) lin hf

-- For efficient unification through formulas involving polynomials.

attribute [local irreducible] lowDiff

lemma wired : Wired drive := by
  refine Wired.input.via (fun z p i => i.1 - lowDiff z p.1 i.2.V) ?_ ?_ ?_
  · poly_fam
  · intro z p; poly_fam
  · intro p
    simp only [lowDiff, zero_smul, pow_succ, mul_zero, add_zero]
    poly_fam

lemma wired_newDM : Wired newDM := by
  have step := wired.via (fun _ _ r => r.F) (by poly_fam) (by intros; poly_fam) (by intro; poly_fam)
  refine (Wired.wave H₂ step).via (fun _ _ b i => legsMat (legs (b i))) ?_ ?_ ?_ <;>
    intros <;> poly_fam

lemma wired_wedgeDM : Wired wedgeDM := by
  refine (Wired.input.pair wired_newDM).via (fun z p i =>
    pack12 i.1.2.V.a (curlLegs ((fun j => (p.2 j).cof) + z • i.2))) ?_ ?_ ?_ <;>
    intros <;> poly_fam

lemma wired_quietTerm : Wired quietTerm := by
  refine ((wired.pair Wired.input).pair (wired_newDM.pair wired_wedgeDM)).via (fun _ p i =>
    -i.1.1.H + hWedge i.1.2.2.V.e (d₁ (Split.a ∘ p.2))
      - pack12 p.1.a (curlLegs i.2.1) - i.2.2) ?_ ?_ ?_ <;> intros <;> poly_fam

lemma wired_report : Wired report := by
  refine ((wired_quietTerm.pair wired_wedgeDM).pair Wired.input).via (fun z p i =>
    let m := p.1.cof + z • i.2.2.V.cof
    trail m i.1.1 + fileAt m i.1.2) ?_ ?_ ?_ <;> intros <;> poly_fam

lemma Wired.frame {f : Action E} (hf : Wired f) (B : Mtx → Frm Mtx → E → F)
    (cd : ContDiff ℝ ∞ (fun x : Mtx × Frm Mtx × E => B x.1 x.2.1 x.2.2))
    (lin : ∀ m dm, IsLinearMap ℝ (B m dm)) :
    Wired (fun z u Y s x => B (coframe z u s x) (fullDM z u Y s x) (f z u Y s x)) := by
  refine (without_expected_type Wired.gate (E := (Res × State) × Frm Mtx × E) (fun x =>
      B (x.2.1.1.cof + x.1 • x.2.2.1.2.V.cof)
        ((fun j => (x.2.1.2 j).cof) + x.1 • x.2.2.2.1) x.2.2.2.2)
    ?_ ?_ ?_ (Wired.input.pair (wired_newDM.pair hf)))
  · exact cd.comp (f := fun x : ℝ × Prim × (Res × State) × Frm Mtx × E =>
      (x.2.1.1.cof + x.1 • x.2.2.1.2.V.cof,
       (fun j => (x.2.1.2 j).cof) + x.1 • x.2.2.2.1, x.2.2.2.2)) (by poly_fam)
  · exact fun _ _ => (lin _ _).map_zero
  · intro p
    simp only [zero_smul, add_zero]
    constructor
    · exact fun x y => (lin _ _).map_add x.2.2 y.2.2
    · exact fun c x => (lin _ _).map_smul c x.2.2

lemma wired_verdict : Wired verdict := by
  refine (((Wired.groutDiv wired_report).pair Wired.input).pair wired_report).frame
    (fun m _ i => each (unsealMat m) (i.1.1 + i.1.2.2.aux - i.2)) ?_ ?_
  · poly_fam [unsealMat]
    exact (blanket_cd.comp contDiff_fst).contDiffAt
  · intro m _; poly_fam

lemma wiredA : Wired driveA := by
  refine (wired_verdict.pair wired_wedgeDM).frame (fun m _ i => read m (i.1 + i.2)) ?_ ?_
  · poly_fam [blanket]
    exact (blanket_cd.comp contDiff_fst).contDiffAt
  · intro m _; poly_fam

omit [Setup] in
lemma rub_cd : ContDiff ℝ ∞ (fun x : Mtx × Frm Mtx × Tri HP => rub x.1 x.2.1 x.2.2) := by
  poly_fam [DFunLike.coe]
  intro i
  exact (((show ContDiff ℝ ∞ sealMat by poly_fam).fderiv_right (by simp)).comp
    contDiff_fst).contDiffAt.clm_apply (by poly_fam)

lemma wiredAux : Wired driveAux :=
  wired_verdict.frame rub rub_cd (by intros; poly_fam)

end

/-! ## Converting currents -/

lemma both_mul (m n : Mtx) (u : HP) : both m (both n u) = both (m * n) u := by
  simp only [both, Matrix.mulVec_mulVec]

lemma both_one (u : HP) : both 1 u = u := by simp only [both, Matrix.one_mulVec, Prod.mk.eta]

section
variable {m : Mtx}

lemma adj_eq (hm : m.det ≠ 0) : m.adjugate = m.det • m⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_inv_smul₀ hm]

lemma stain_eq (hm : m.det ≠ 0) (t : LorAlg) :
    stain m t = fileAt m (lowLiftAt m t) := by
  simp only [stain, adj_eq hm, bi.push.smul_left, fileAt, sealMat, lowLiftAt,
    bi_each.smul_left, bi_each.smul_right]

lemma trail_eq (hm : m.det ≠ 0) (h : Tri HP) :
    trail m h = fileAt m (h - lowLiftAt m (lowSlot (colegs m) h)) := by
  rw [trail, stain_eq hm, (plin% (fileAt m)).map_sub]

variable [Setup]

lemma agree_port {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Mtx → F}
    (hf : ∀ l : Mtx, l.det ≠ 0 → ContDiffAt ℝ ∞ f l) (hm : m ∈ port.range) :
    blanket port.range f m = f m :=
  (blanket_agree port.compact (U := {l : Mtx | l.det ≠ 0}) (isOpen_ne_fun (by poly_fam) continuous_const)
    (fun _ h => (port_vertical h).det) hf _ hm).eq_of_nhds

lemma read_eq (hm : m ∈ port.range) (h : Tri HP) : read m h = readAt m h := by
  unfold read
  rw [agree_port _ hm]
  · rfl
  · intro l hl; poly_fam; exact hl

lemma unseal_eq (hm : m ∈ port.range) : unsealMat m = (m.det ^ 2)⁻¹ • m :=
  agree_port (fun _ h => by poly_fam; exact pow_ne_zero _ h) hm

lemma seal_unseal (hm : m ∈ port.range) : sealMat m * unsealMat m = 1 := by
  have hn := port_vertical hm
  rw [sealMat, adj_eq hn.det, smul_smul, ← pow_two, unseal_eq hm, smul_mul_assoc,
    mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ hn.det), hn.inv_mul]

lemma both_unseal (hm : m ∈ port.range) (u : HP) :
    both (unsealMat m) (both (sealMat m) u) = u := by
  rw [both_mul, mul_eq_one_comm.mp (seal_unseal hm), both_one]

lemma unseal_file (hm : m ∈ port.range) (h : Tri HP) :
    each (unsealMat m) (fileAt m h) = h :=
  funext fun _ => both_unseal hm _

lemma file_unseal (hm : m ∈ port.range) (h : Tri HP) :
    fileAt m (each (unsealMat m) h) = h := by
  funext i
  simp only [fileAt, each, both_mul, seal_unseal hm, both_one]

lemma low_trail (hm : m ∈ port.range) (h : Tri HP) :
    lowSlot (colegs m) (each (unsealMat m) (trail m h)) = 0 := by
  rw [trail_eq (port_vertical hm).det, unseal_file hm, (plin% (lowSlot _)).map_sub,
    lowSlot_lowLiftAt (port_vertical hm).det, sub_self]

lemma low_symm (hm : m ∈ port.range) {h : Tri HP}
    (ha : ∀ i j, (h i).1 j = (h j).1 i) (hb : ∀ i j, (h i).2 j = (h j).2 i) :
    lowSlot (colegs m) (each (unsealMat m) h) = 0 := by
  let g : Tri HP := fun i => ((fun j => (h j).1 i), (fun j => (h j).2 i))
  have he : g = h := funext fun _ => Prod.ext (funext fun _ => ha ..) (funext fun _ => hb ..)
  have hs : h = (2 : ℝ)⁻¹ • (h + g) := by rw [he, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]
  rw [unseal_eq hm, bi_each.smul_left, bi.lowSlot.smul_right, hs, show
      lowSlot (colegs m) (each m ((2 : ℝ)⁻¹ • (h + g))) = 0 by unfold g; vring,
    smul_zero]

end

lemma d_fileAt {m : Fld Mtx} {h : Fld (Tri HP)} {x : V 4}
    (hm : DifferentiableAt ℝ m x) (hh : DifferentiableAt ℝ h x) :
    edge₃ (fun y => fileAt (m y) (h y)) x =
      rub (m x) (parts m x) (h x) + both (sealMat (m x)) (edge₃ h x) := by
  have dc : DifferentiableAt ℝ sealMat (m x) := by poly_fam
  have e : parts (fun y => fileAt (m y) (h y)) x =
      (fun i => each (fderiv ℝ sealMat (m x) (parts m x i)) (h x)) +
      (each (sealMat (m x)) ∘ parts h x) := by
    funext i
    unfold parts
    rw [Pi.add_apply, ← pd_comp dc hm]
    exact pd_bilinear bi_each.toContinuousBilinearMap (dc.comp x hm) hh
  rw [edge₃, e, linear.d₃.map_add]
  simp only [d₃, rub, sum4, each, Function.comp_apply, edge₃, bi_both.add_right]

lemma parts_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Fld E} (hf : Fine f)
    {L : E → F} (h : IsLinearMap ℝ L) (x : V 4) :
    parts (L ∘ f) x = L ∘ parts f x :=
  funext fun i => congrFun (hf.pdMap h i) x

/-! ## Evaluating the fixed equations -/

open CEFE.FormCalc

section
open Tube.Extensions
variable [Setup] [UIdx]

private lemma Wired.still {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Action E} (hf : Wired (@f)) (z : ℝ)
    {u : Fld Split} {Y : Fld Res} {s : Fld State} (hu : Fine u) (hY : Quiet Y) (hs : Quiet s) :
    Quiet (f z u Y s) := by
  induction hf with
  | input => exact hY.pair hs
  | pair _ _ a b => exact a.pair b
  | gate B cd off _ _ a =>
    refine ⟨((Fine.const z).pair ((hu.pair hu.parts).pair a.toFine)).post
      (fun _ => cd.contDiffAt), fun x hx => ?_⟩
    simp only [a.still x hx, off]
  | wave W _ a => exact (W.quiet_send a).parts
  | groutDiv _ a => exact grout.quiet_send a.edge₃

structure Trial (z : ℝ) (u : Fld Split) (Y : Fld Res) (s : Fld State) : Prop where
  hu : Fine u
  hY : Quiet Y
  hs : Quiet s
  span : Span
  safe : ∀ x ∈ slab, coframe z u s x ∈ port.range
  fixed : Fixed z u Y s

variable {z : ℝ} {u : Fld Split} {Y : Fld Res} {s : Fld State}

lemma Fixed.newDM_eq (h : Fixed z u Y s) (hb : Span)
    (hu : Fine u) (hY : Quiet Y) (hs : Quiet s) :
    slab.EqOn (newDM z u Y s) (parts (Split.cof ∘ State.V ∘ s)) := by
  have gd := H₂.fine_send ((wired.still z hu hY hs).toFine.map linear.Res.F)
  have gv := hs.toFine.map (plin% (Split.U ∘ State.V))
  intro x hx
  change _ = parts ((legsMat ∘ legs) ∘ (fun y => (Split.U ∘ State.V) (s y))) x
  rw [parts_map gv (plin% (legsMat ∘ legs)), hb.start.eq_parts gv gd h.U hx]
  rfl

lemma Fixed.fullDM_eq (h : Fixed z u Y s) (hb : Span)
    (hu : Fine u) (hY : Quiet Y) (hs : Quiet s) :
    slab.EqOn (fullDM z u Y s) (parts (coframe z u s)) := by
  have gv := hs.toFine.map (plin% (Split.cof ∘ State.V))
  have gm := hu.map linear.Split.cof
  intro x hx
  rw [fullDM, h.newDM_eq hb hu hY hs hx]
  funext i
  rw [Pi.add_apply, Pi.smul_apply, ← congrFun (hu.pdMap linear.Split.cof i) x]
  exact ((pd_add (gm.diff x) ((gv.smul z).diff x)).trans
    (congrArg (_ + ·) (pd_const_smul z))).symm

/-! ## Dirac defect -/

open Filter Topology MeasureTheory

-- Choose the time weight exponent to make the weighted divergence
-- argument strictly coercive on the whole cell. Here d will be the
-- divergence of the inverse coframe and n its time row.

lemma choose_weight {n d : Fld (V 4)} (hn : Continuous n) (hd : Continuous d)
    (ht : ∀ x ∈ slab, timelike (n x)) :
    ∃ Λ : ℝ, ∀ x ∈ cell, timelike (d x + Λ • n x) := by
  have ho : IsOpen {k | timelike k} :=
    (isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (show Continuous (fun k => mdot k k) by poly_fam) continuous_const)
  have hc : Continuous (fun z : ℝ × V 4 => z.1 • d z.2 + n z.2) :=
    (continuous_fst.smul (hd.comp continuous_snd)).add (hn.comp continuous_snd)
  obtain ⟨s,t,hs,_,h0,hc',h⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0:ℝ))) compact_cell (ho.preimage hc)
      (by
        rintro ⟨a,x⟩ ⟨ha,hx⟩
        change a = 0 at ha
        subst a
        change timelike _
        simpa only [zero_smul, zero_add] using ht x (cell_sub hx))
  obtain ⟨a,ha,h0a⟩ := (show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ s ∧ 0 < a from
    Eventually.and (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds (h0 rfl))) self_mem_nhdsWithin).exists
  refine ⟨a⁻¹, fun x hx => ?_⟩
  rw [show _ + a⁻¹ • n x = a⁻¹ • (a • d x + n x) by rw [smul_add, inv_smul_smul₀ h0a.ne']]
  have h' : timelike (a • d x + n x) := h (a := (a,x)) ⟨ha, hc' hx⟩
  refine ⟨mul_pos (by positivity) h'.1, ?_⟩
  rw [bi.mdot.smul_left, bi.mdot.smul_right]
  have hi := inv_pos.mpr h0a
  exact mul_neg_of_pos_of_neg hi (mul_neg_of_pos_of_neg hi h'.2)

lemma dissipates (hb : Span) {e : Fin 4 → Fld ℝ} (he : ∀ i, Fine (e i))
    (h₀ : ∀ z, e 0 (tx firstTime z) = 0) (h₁ : ∀ z, 0 ≤ e 0 (tx topTime z))
    (Λ : ℝ) (h : ∀ x ∈ cell, ∑ i, pd i (e i) x ≤ Λ * e 0 x) :
    ∀ x ∈ cell, ∑ i, pd i (e i) x = Λ * e 0 x := by
  let f (x : V 4) := -(wt Λ (x 0) * ((∑ i, pd i (e i) x) - Λ * e 0 x))
  have hc : Continuous f := ((cont_wt Λ).mul ((continuous_finsetSum _ (fun i _ =>
    ((he i).pd i).cont)).sub (continuous_const.mul (he 0).cont))).neg
  have hp : 0 ≤ᵐ[svol] f := ae_cell.mono fun x hx => neg_nonneg.mpr <|
    mul_nonpos_of_nonneg_of_nonpos (wt_pos ..).le (sub_nonpos.mpr (h x hx))
  have hi : ∫ x, f x ∂svol = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hp)
    simp only [f, integral_neg, weighted_div hb Λ he, h₀, integral_zero, sub_zero]
    exact neg_nonpos.mpr (mul_nonneg (wt_pos ..).le (integral_nonneg h₁))
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hc.integrable_svol).mp hi
  intro x hx
  have hx' := Measure.eqOn_of_ae_eq hz hc.continuousOn continuousOn_const (cell_regular hb) hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp hx')).resolve_left (wt_pos ..).ne')

omit [Setup] [UIdx] in
lemma dirac_step [MaxwellAPI] {a : Fld HP} {n : Fld (V 4)} (ha : Fine a) (hn : Fine n)
    (i : Fin 4) (x : V 4) :
    let D := fun y => dirac (n y) (a y)
    pd i (fun y => dotHP (D y) (a y)) x =
      2 * dotHP (pd i D x) (a x) - dotHP (dirac (pd i n x) (a x)) (a x) := by
  have comm (v w) : dotHP v w = dotHP w v := by vring
  dsimp only
  rw [(hn.bi bi.dirac ha).pdBi ha bi.dotHP, Pi.add_apply, MaxwellAPI.dirac_sym,
    comm (a x), hn.pdBi ha bi.dirac, Pi.add_apply, bi.dotHP.add_left]
  ring

lemma dirac_vanish [MaxwellAPI] (hb : Span) {a : Fld HP} {n : Fin 4 → Fld (V 4)}
    {Y : Fld (Tri HP)} (ha : Quiet a) (hn : ∀ i, Fine (n i)) (hY : Fine Y)
    (ht : ∀ x ∈ slab, timelike (n 0 x))
    (he : ∀ x ∈ slab, ∀ i, Y x i = dirac (n i x) (a x))
    (hd : slab.EqOn (edge₃ Y) 0) :
    slab.EqOn Y 0 := by
  let D i x := dirac (n i x) (a x)
  let e i x := dotHP (D i x) (a x)
  let d x := ∑ i, pd i (n i) x
  have hf i : Fine (D i) := (hn i).bi bi.dirac ha.toFine
  have hc : Continuous d := continuous_finsetSum _ (fun i _ => ((hn i).pd i).cont)
  obtain ⟨Λ,hΛ⟩ := choose_weight (hn 0).cont hc ht
  have hi i : Fine (e i) := (hf i).bi bi.dotHP ha.toFine
  have eqn x (hx : x ∈ slab) :
      (∑ i, pd i (e i) x) - Λ * e 0 x =
      -dotHP (dirac (d x + Λ • n 0 x) (a x)) (a x) := by
    have hder i : pd i (D i) x = pd i Y x i := by
      have hp := plin% (fun y : Tri HP => y i)
      exact ((hf i).eq_pd (hY.map hp) hb.start.unique (fun y hy => (he y hy i).symm) i hx).trans
        (congrFun (hY.pdMap hp i) x)
    have hsum : ∑ i, pd i (D i) x = 0 := by
      simp only [hder, Fin.sum_univ_four]; exact hd hx
    have step i : pd i (e i) x = 2 * dotHP (pd i (D i) x) (a x) -
        dotHP (dirac (pd i (n i) x) (a x)) (a x) :=
      dirac_step ha.toFine (hn i) i x
    simp only [step, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Fin.sum_univ_four] at hsum
    rw [bi.dirac.add_left, bi.dotHP.add_left, bi.dirac.smul_left, bi.dotHP.smul_left]
    simp only [d, Fin.sum_univ_four, ← bi.dotHP.add_left, ← bi.dirac.add_left, hsum]
    rw [show dotHP 0 (a x) = 0 by generalize a x = y; vring]
    simp only [e, D, smul_eq_mul]
    ring
  have dz y : dotHP y 0 = 0 := by vring
  have pos {k} (hk : timelike k) (v) : 0 ≤ dotHP (dirac k v) v := by
    by_cases hz : v = 0
    · rw [hz, dz]
    · exact (MaxwellAPI.dirac_pos hk hz).le
  have dis := dissipates hb hi
    (fun z => by simp only [e, ha.first, dz])
    (fun _ => pos (ht _ ⟨hb.order.le,le_rfl⟩) _) Λ
    (fun x hx => sub_nonpos.mp ((eqn x (cell_sub hx)).trans_le (neg_nonpos.mpr (pos (hΛ x hx) _))))
  intro x hx
  obtain ⟨k,hk⟩ := exists_cell hx
  have zero : a x = 0 := by
    rw [← ha.periodic x k]
    have h := eqn _ (cell_sub hk)
    rw [dis _ hk, sub_self] at h
    exact not_not.mp fun hn => (MaxwellAPI.dirac_pos (hΛ _ hk) hn).ne' (neg_eq_zero.mp h.symm)
  funext i
  rw [he x hx, zero, (plin% (dirac _)).map_zero]; rfl

lemma coframe_dirac [MaxwellAPI] (hb : Span) {m : Fld Mtx} {X : Fld (Tri HP)}
    (hm : Fine m) (hs : ∀ x ∈ slab, m x ∈ port.range)
    (hX : Quiet X)
    (hl : ∀ x ∈ slab, lowSlot (colegs (m x)) (X x) = 0)
    (hr : ∀ x ∈ slab, readAt (m x) (X x) = 0)
    (hd : slab.EqOn (edge₃ X) 0) :
    slab.EqOn X 0 := by
  let n i x := blanket port.range (fun l => l⁻¹ i) (m x)
  let g (l : Mtx) := (-mdot (l⁻¹ 0) (l⁻¹ 0))⁻¹
  let c := blanket port.range g ∘ m
  have hn i : Fine (n i) := hm.post fun _ => blanket_cd.contDiffAt
  have hc : Fine c := hm.post fun _ => blanket_cd.contDiffAt
  let B (q : ℝ × V 4) (h : Tri HP) := q.1 • (q.2 0 • h 0 - diracSp (tail q.2) (h 0))
  let a x := B (c x, n 0 x) (X x)
  have qa : Quiet a :=
    ⟨((hc.pair (hn 0)).pair hX.toFine).post (φ := Function.uncurry B)
        (fun _ => by unfold B; poly_fam),
      fun x hx => by unfold a; rw [hX.still x hx]; exact (show IsLinearMap ℝ (B _) by unfold B; poly_fam).map_zero⟩
  have N i x (hx : x ∈ slab) : n i x = (m x)⁻¹ i :=
    agree_port (f := fun l => l⁻¹ i) (fun _ h => by poly_fam; exact h) (hs x hx)
  have C x (hx : x ∈ slab) : c x = g (m x) := by
    have cd (l : Mtx) (hl : TimeFrame l) : ContDiffAt ℝ ∞ g l := by
      unfold g
      poly_fam
      · exact hl.det
      · exact neg_ne_zero.mpr hl.dt.2.ne
    exact (blanket_agree port.compact MaxwellAPI.open_timeFrame
      (fun _ h => (port_vertical h).toTimeFrame) cd _ (hs x hx)).eq_of_nhds
  refine dirac_vanish hb qa hn hX.toFine ?_ ?_ hd
  · exact fun x hx => (N 0 x hx).symm ▸ (port_vertical (hs x hx)).dt
  intro x hx i
  have h := MaxwellAPI.build_readAt (port_vertical (hs x hx)).toTimeFrame (hl x hx)
  rw [hr x hx, MaxwellAPI.buildAt_zero] at h
  unfold a
  rw [C x hx, N 0 x hx, N i x hx]
  exact congrFun h.symm i

/-! ## Low rows and quiet residual -/

lemma high_quiet {v : Fld Split} {k : Fld (Two HP)} (hv : Quiet v) (hk : Quiet k) :
    Quiet (dHigh v k) := by
  have h := (hv.map linear.Split.I).edge₀.pair <|
    (hv.map linear.Split.U).edge₁.pair <|
      (hv.map linear.Split.b).edge₂.pair hk.edge₂
  exact h

lemma paired_quiet {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Fld E} {g : Fld F} (hf : Fine f) (hg : Quiet g) (B : E → F → G)
    (hc : ContDiff ℝ ∞ (Function.uncurry B)) (hz : ∀ x, B x 0 = 0) :
    Quiet (fun x => B (f x) (g x)) :=
  ⟨(hf.pair hg.toFine).post (fun _ => hc.contDiffAt),
   fun x hx => by rw [hg.still x hx, hz]⟩

lemma ell_quiet (z : ℝ) {v : Fld Split} (hu : Fine u) (hv : Quiet v) :
    Quiet (fun x => ellDiff z (u x) (v x)) :=
  paired_quiet hu hv (ellDiff z) (by poly_fam) fun x => by
    simpa only [zero_smul] using (plin% (fun v => ellDiff z x ((0:ℝ) • v))).map_zero

omit [Setup] [UIdx] in
lemma residual_eq (z : ℝ) (u : Fld Split) (Y : Fld Res) (s : Fld State) :
    diffT z u (State.V ∘ s) - Y =
      dHigh (State.V ∘ s) (fun x => ellDiff z (u x) (s x).V) - drive z u Y s := by
  funext x
  simp only [Pi.sub_apply, diffT, drive, Function.comp_apply]
  abel

namespace Trial

variable (p : Trial z u Y s)
include p

local notation "v" => State.V ∘ s
local notation "A" => Split.a ∘ State.V ∘ s
local notation "M" => coframe z u s
local notation "L" => (fun x => kinetic (colegs (M x)) (A x))
local notation "W" => verdict z u Y s
local notation "R" => report z u Y s
local notation "rhs" => edge₃ R + driveAux z u Y s
local notation "S" => grout.send (rhs)
local notation "F" => (fun x => fileAt (M x) (W x))

lemma qv : Quiet (v) := by have h := (p.hs.map (plin% State.V)); exact h
lemma qa : Quiet (A) := by have h := (p.qv.map linear.Split.a); exact h
lemma fm : Fine M :=
  ((p.hu.map linear.Split.cof).add ((p.qv.toFine.map linear.Split.cof).smul z) : Fine _)
lemma qL : Quiet L :=
  Quiet.bilin bi.kinetic.toContinuousBilinearMap (p.fm.map linear.colegs) p.qa
lemma qW : Quiet W := wired_verdict.still z p.hu p.hY p.hs
lemma qR : Quiet R := wired_report.still z p.hu p.hY p.hs
lemma qAux : Quiet (driveAux z u Y s) := wiredAux.still z p.hu p.hY p.hs
lemma qF : Quiet F :=
  Quiet.bilin bi_each.toContinuousBilinearMap (p.fm.post (φ := sealMat) (fun _ => by poly_fam)) p.qW

lemma qrhs : Quiet (rhs) := p.qR.edge₃.add p.qAux

lemma glued : slab.EqOn (F + R) S := by
  intro x hx
  rw [grout.send_add p.qR.toFine.edge₃ p.qAux.toFine, Pi.add_apply, Pi.add_apply,
    ← p.fixed.aux hx, verdict]
  exact (congrArg (· + R x) (file_unseal (p.safe x hx) _)).trans (sub_add_cancel ..)

lemma div_glued : slab.EqOn (edge₃ (F + R)) (rhs) :=
  (extD_congr alt₃ (p.qF.toFine.add p.qR.toFine) (grout.fine_send p.qrhs.toFine)
    p.span.start.unique p.glued).trans (grout_div p.span p.qrhs)

lemma div_verdict : slab.EqOn (edge₃ W) 0 := by
  intro x hx
  have hd := p.div_glued hx
  have hadd : edge₃ (F + R) = edge₃ F + edge₃ R := extD_add alt₃ p.qF.toFine p.qR.toFine
  rw [hadd, Pi.add_apply, Pi.add_apply, d_fileAt (p.fm.diff x) (p.qW.diff x), driveAux,
    p.fixed.fullDM_eq p.span p.hu p.hY p.hs hx, add_comm (edge₃ R x)] at hd
  rw [← both_unseal (p.safe x hx) (edge₃ W x),
    add_eq_left.mp (add_right_cancel hd), (plin% (both _)).map_zero]
  rfl

variable [EngineAPI]
local notation "D" => wedgeDM z u Y s
local notation "Residual" => (diffT z u (v) - Y)
local notation "X" => (edge₂ L - W)

lemma principal {x} (hx : x ∈ slab) :
    edge₂ L x = hWedge (colegs (M x)) (edge₁ (A) x) - D x := by
  have hi := EngineAPI.d_kinetic (e := colegs ∘ M) ((p.fm.map linear.colegs).diff x) (p.qa.diff x)
  rw [parts_map p.fm linear.colegs, ← p.fixed.fullDM_eq p.span p.hu p.hY p.hs hx] at hi
  exact hi

lemma row_H {x} (hx : x ∈ slab) :
    (Residual x).H = hWedge (colegs (M x)) (edge₁ (A) x) + quietTerm z u Y s x := by
  let B := Split.a ∘ u
  let e := colegs ∘ Split.cof ∘ v
  have hb : Fine B := by have h := p.hu.map linear.Split.a; exact h
  have gv := p.qv.toFine.map linear.Split.cof
  have ge : Fine e := by have h := gv.map linear.colegs; exact h
  let b := fun y => kinetic (e y) (B y)
  have ell : (fun y => ellDiff z (u y) ((v) y)) = L + b := by
    funext y
    rw [ellDiff, ell₁, Pi.add_apply, coframe, linear.colegs.map_add, linear.colegs.map_smul,
      bi.kinetic.add_left, bi.kinetic.smul_left, add_right_comm]
    rfl
  have d_ell : edge₂ (L + b) = edge₂ L + edge₂ b :=
    extD_add alt₂ p.qL.toFine (ge.bi bi.kinetic hb)
  have db := EngineAPI.d_kinetic (ge.diff x) (hb.diff x)
  have gv' : Fine (Split.cof ∘ v) := gv
  dsimp only [e, B] at db
  rw [parts_map p.hu linear.Split.a, parts_map gv' linear.colegs,
    ← p.fixed.newDM_eq p.span p.hu p.hY p.hs hx] at db
  change edge₂ b x = hWedge (s x).V.e (d₁ (Split.a ∘ parts u x))
      - pack12 (u x).a (curlLegs (newDM z u Y s x)) at db
  rw [Pi.sub_apply, diffT, ell]
  change edge₂ (L + b) x + (lowDiff z (u x) (s x).V).H - (Y x).H = _
  rw [d_ell, Pi.add_apply, db, p.principal hx, quietTerm, drive, linear.Res.H.map_sub]
  abel

lemma trail_row {x} (hx : x ∈ slab) :
    trail (M x) (Residual x).H = fileAt (M x) (edge₂ L x) + R x := by
  have hh (a) :
      trail (M x) (hWedge (colegs (M x)) a) = fileAt (M x) (hWedge (colegs (M x)) a) := by
    rw [trail, lowSlot_hWedge, (plin% (stain _)).map_zero, sub_zero]
  rw [p.row_H hx, (trail_linear _).map_add, hh, p.principal hx, report,
    (plin% (fileAt _)).map_sub]
  abel

-- Hence X = kinetic derivative minus verdict solves homogeneous
-- Dirac: divergence-free, with both Maxwell and low slots zero.

lemma defect_file {x} (hx : x ∈ slab) :
    fileAt (M x) (X x) = trail (M x) (Residual x).H - S x := by
  rw [p.trail_row hx, ← p.glued hx, Pi.sub_apply, Pi.add_apply,
    (plin% (fileAt _)).map_sub, add_sub_add_right_eq_sub]

lemma defect_low {x} (hx : x ∈ slab) : lowSlot (colegs (M x)) (X x) = 0 := by
  have hm := p.safe x hx
  have hs := grout_sym p.qrhs.toFine x
  rw [← unseal_file hm (X x), p.defect_file hx, (plin% (each _)).map_sub,
    (plin% (lowSlot _)).map_sub, low_trail hm,
    low_symm hm (fun i j => (hs i j).1) (fun i j => (hs i j).2), sub_zero]

lemma defect_read {x} (hx : x ∈ slab) : readAt (M x) (X x) = 0 := by
  have hm := p.safe x hx
  have ht : antiAt (M x) (edge₁ (A) x) = driveA z u Y s x := p.fixed.maxwell hx
  rw [Pi.sub_apply, p.principal hx, sub_sub, add_comm (D x),
    (plin% (readAt _)).map_sub, readAt_hWedge (port_vertical hm).det,
    ht, driveA, read_eq hm, sub_self]

omit [EngineAPI] in
lemma defect_div : slab.EqOn (edge₃ X) 0 := by
  have hi : edge₃ X = edge₃ (edge₂ L) - edge₃ W :=
    extD_sub alt₃ p.qL.toFine.edge₂ p.qW.toFine
  intro x hx
  rw [hi, dd₂ p.qL.toFine, Pi.sub_apply, p.div_verdict hx, sub_self]
  rfl

variable [MaxwellAPI]

lemma verdict_eq : slab.EqOn W (edge₂ L) :=
  have h := coframe_dirac p.span p.fm p.safe (p.qL.edge₂.sub p.qW)
    (fun _ => p.defect_low) (fun _ => p.defect_read) p.defect_div
  fun _ hx => (sub_eq_zero.mp (h hx)).symm

lemma purge_residual : slab.EqOn (purge M (Res.H ∘ Residual)) 0 := by
  have hr : Quiet Residual := by
    rw [residual_eq]
    exact (high_quiet p.qv (ell_quiet z p.hu p.qv)).sub (wired.still z p.hu p.hY p.hs)
  let t x := trail (M x) (Residual x).H
  have ht : Quiet t := paired_quiet p.fm (hr.map linear.Res.H) trail
    (by poly_fam) fun m => (trail_linear m).map_zero
  have eqn : slab.EqOn t S := by
    intro x hx
    rw [show t x = _ from p.trail_row hx, ← p.verdict_eq hx]
    exact p.glued hx
  have hs := grout.fine_send p.qrhs.toFine
  have hd : slab.EqOn (edge₃ t) (rhs) :=
    (extD_congr alt₃ ht.toFine hs p.span.start.unique eqn).trans (grout_div p.span p.qrhs)
  intro x hx
  exact sub_eq_zero.mpr ((eqn hx).trans (grout.send_congr p.span.start hd hx).symm)

end Trial

/-! ## Lower rows -/

section

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
lemma vanish_d (d : Frm E →ₗ[ℝ] F) (hb : Span) {f : Fld E} (hf : Fine f)
    (hz : slab.EqOn f 0) : slab.EqOn (extD d f) 0 := by
  intro x hx
  rw [extD_congr d hf .zero hb.start.unique hz hx]
  have h : parts (0 : Fld E) x = 0 := funext fun _ => by simp [parts, pd_zero]
  simp only [extD, h, map_zero, Pi.zero_apply]

lemma low_slot (hb : Span)
    (d : Frm E →ₗ[ℝ] F) (W : Wavelet F E) (A : Fld E → Fld E)
    (cartan : ∀ {f}, Quiet f → ∀ x ∈ slab, A f x + W.send (extD d f) x = f x)
    (kill : ∀ {f y}, Quiet f → Quiet y → slab.EqOn f (W.send y) → slab.EqOn (A f) 0)
    {f : Fld E} {y : Fld F} (hf : Quiet f) (hy : Quiet y) :
    slab.EqOn f (W.send y) ↔
      slab.EqOn (extD d (W.send (extD d f - y))) 0 ∧ slab.EqOn (A f) 0 := by
  let b := W.send (extD d f - y)
  have hr := (hf.extD d).sub hy
  have hq := W.quiet_send hr
  have eqn (ha : slab.EqOn (A f) 0) : slab.EqOn b (f - W.send y) := by
    intro x hx
    have e := cartan hf x hx
    rw [ha hx, Pi.zero_apply, zero_add] at e
    simp only [b, W.send_sub (hf.toFine.extD d) hy.toFine, Pi.sub_apply, e]
  constructor
  · intro h
    have ha := kill hf hy h
    exact ⟨vanish_d d hb hq.toFine (fun _ hx => (eqn ha hx).trans (sub_eq_zero.mpr (h hx))), ha⟩
  · rintro ⟨hz,ha⟩ x hx
    have h₀ : b x = 0 := by
      have e : A b x + W.send (extD d b) x = b x := cartan hq x hx
      rw [← e, kill hq hr (fun _ _ => rfl) hx, W.send_congr hb.start hz hx,
        W.send_zero, Pi.zero_apply, add_zero]
    exact sub_eq_zero.mp ((eqn ha hx).symm.trans h₀)

lemma low₀_slot (hb : Span) {f : Fld E} {y : Fld (Frm E)} (hf : Quiet f) (hy : Quiet y) :
    slab.EqOn f (H₁.send y) ↔
      slab.EqOn (edge₀ (H₁.send (edge₀ f - y))) 0 ∧ slab.EqOn (fun _ => (0:E)) 0 :=
  low_slot hb alt₀ H₁ (fun _ => 0)
    (fun h _ hx => (zero_add _).trans (cartan₀ hb h hx)) (fun _ _ _ _ _ => rfl) hf hy

lemma low₁_slot (hb : Span) {f : Fld (Frm E)} {y : Fld (Two E)} (hf : Quiet f) (hy : Quiet y) :
    slab.EqOn f (H₂.send y) ↔
      slab.EqOn (edge₁ (H₂.send (edge₁ f - y))) 0 ∧ slab.EqOn (edge₀ (H₁.send f)) 0 :=
  low_slot hb alt₁ H₂ (fun g => edge₀ (H₁.send g)) (fun h _ hx => cartan₁ hb h hx)
    (fun hf hy h => vanish_d alt₀ hb (H₁.fine_send hf.toFine)
      (by simpa only [twice₁ hy] using H₁.send_congr hb.start h)) hf hy

lemma low₂_slot (hb : Span) {f : Fld (Two E)} {y : Fld (Tri E)} (hf : Quiet f) (hy : Quiet y) :
    slab.EqOn f (H₃.send y) ↔
      slab.EqOn (edge₂ (H₃.send (edge₂ f - y))) 0 ∧ slab.EqOn (edge₁ (H₂.send f)) 0 :=
  low_slot hb alt₂ H₃ (fun g => edge₁ (H₂.send g)) (fun h _ hx => cartan₂ hb h hx)
    (fun hf hy h => vanish_d alt₁ hb (H₂.fine_send hf.toFine)
      (by simpa only [twice₂ hy] using H₂.send_congr hb.start h)) hf hy

end

omit [Setup] [UIdx] in
lemma pair_zero {E F : Type} [Zero E] [Zero F] {s : Set (V 4)} {a : Fld E} {b : Fld F} :
    s.EqOn (fun x => (a x, b x)) 0 ↔ s.EqOn a 0 ∧ s.EqOn b 0 :=
  ⟨fun h => ⟨fun _ hx => congrArg Prod.fst (h hx), fun _ hx => congrArg Prod.snd (h hx)⟩,
    fun h _ hx => Prod.ext (h.1 hx) (h.2 hx)⟩

omit [Setup] [UIdx] in
lemma quad_zero {E F G H : Type} [Zero E] [Zero F] [Zero G] [Zero H] {s : Set (V 4)}
    {a : Fld E} {b : Fld F} {c : Fld G} {d : Fld H} :
    s.EqOn (fun x => (a x, b x, c x, d x)) 0 ↔
      s.EqOn a 0 ∧ s.EqOn b 0 ∧ s.EqOn c 0 ∧ s.EqOn d 0 := by
  rw [pair_zero, pair_zero, pair_zero]

lemma reduced_iff (hb : Span) {m : Fld Mtx} {v : Fld Split} {k : Fld (Two HP)} {y : Fld Res}
    (hv : Quiet v) (hy : Quiet y) :
    Reduced m (dHigh v k - y) v ↔
    (slab.EqOn (Split.I ∘ v) (H₁.send (Res.E ∘ y)) ∧
     slab.EqOn (Split.U ∘ v) (H₂.send (Res.F ∘ y)) ∧
     slab.EqOn (Split.b ∘ v) (H₃.send (Res.G ∘ y))) ∧
    slab.EqOn (purge m (Res.H ∘ (dHigh v k - y))) 0 ∧
    slab.EqOn (edge₀ (H₁.send (Split.a ∘ v))) 0 := by
  have ei : Res.E ∘ (dHigh v k - y) = edge₀ (Split.I ∘ v) - (Res.E ∘ y) := rfl
  have eu : Res.F ∘ (dHigh v k - y) = edge₁ (Split.U ∘ v) - (Res.F ∘ y) := rfl
  have eb : Res.G ∘ (dHigh v k - y) = edge₂ (Split.b ∘ v) - (Res.G ∘ y) := rfl
  have de (r) : Reduced m r v ↔ slab.EqOn (project m r) 0 ∧ slab.EqOn (longitudinal v) 0 :=
    ⟨fun h => ⟨h.projected, h.gauge⟩, fun ⟨a,b⟩ => ⟨a,b⟩⟩
  have shuffle (a b c d e f g h : Prop) :
      ((a ∧ b ∧ c ∧ d) ∧ (e ∧ f ∧ g ∧ h)) ↔
      (((a ∧ e) ∧ (b ∧ f) ∧ (c ∧ g)) ∧ d ∧ h) := by tauto
  rw [de]
  unfold project longitudinal
  erw [quad_zero, quad_zero, ei, eu, eb]
  rw [shuffle, ← low₀_slot hb, ← low₁_slot hb, ← low₂_slot hb]
  · exact (without_expected_type hv.map linear.Split.b)
  · exact (without_expected_type hy.map linear.Res.G)
  · exact (without_expected_type hv.map linear.Split.U)
  · exact (without_expected_type hy.map linear.Res.F)
  · exact (without_expected_type hv.map linear.Split.I)
  · exact (without_expected_type hy.map linear.Res.E)

/-- Verdict for potential solved above; this puts back the lower rows. -/
lemma Trial.reduced [EngineAPI] [MaxwellAPI] (p : Trial z u Y s) :
    Reduced (coframe z u s) (diffT z u (State.V ∘ s) - Y) (State.V ∘ s) := by
  have h := p.purge_residual
  rw [residual_eq] at h ⊢
  rw [reduced_iff p.span p.qv (wired.still z p.hu p.hY p.hs)]
  exact ⟨⟨p.fixed.I, p.fixed.U, p.fixed.b⟩, h, p.fixed.gauge⟩

end

/-! ## Linearity and negligible errors -/

variable [Setup]

abbrev Test (E : Type) := [UIdx] → Fld Mtx → Fld Res → Fld E

structure Channel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Test E) : Prop where
  quiet [UIdx] {m y} : Fine m → Quiet y → Quiet (B m y)
  add [UIdx] {m y y'} : Fine m → Quiet y → Quiet y' → B m (y + y') = B m y + B m y'
  smul [UIdx] {m y} : Fine m → Quiet y → ∀ a : ℝ, B m (a • y) = a • B m y
  ghost [Ready] [Pick] {y : HF Res} : Ev (Quiet y) → Ghost (Spot slab 2) y →
    Ghost (Spot slab 2) (B frame y)

namespace Channel
open Size.Extensions
open scoped DecArith RealArith

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : Test E}

lemma start : Channel (fun _ y => y) :=
  ⟨fun _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => h⟩

lemma pair {C : Test F} (b : Channel B) (c : Channel C) :
    Channel (fun m y x => (B m y x, C m y x)) where
  quiet hm hy := (b.quiet hm hy).pair (c.quiet hm hy)
  add hm hy hz := by rw [b.add hm hy hz, c.add hm hy hz]; rfl
  smul hm hy a := by rw [b.smul hm hy a, c.smul hm hy a]; rfl
  ghost hy h := fun v =>
    have f := b.ghost hy h v
    have g := c.ghost hy h v
    Spot.ofTilt (filter_all _ => Fine.pair ¡f.fine ¡g.fine)
      (fun _ hx => (f.tilt hx).prodMk (g.tilt hx))

lemma frame_spot [Ready] [Pick] : Spot slab 2 0 frame :=
  (spotRef.map linear.Split.cof).rate (by unfold q₀; darith)

lemma gate [FiniteDimensional ℝ E] (b : Channel B) (L : Mtx → E → F)
    (hc : ContDiff ℝ ∞ (Function.uncurry L)) (hl : ∀ m, IsLinearMap ℝ (L m)) :
    Channel (fun m y x => L (m x) (B m y x)) where
  quiet hm hy := paired_quiet hm (b.quiet hm hy) L hc fun m => (hl m).map_zero
  add hm hy hz := by rw [b.add hm hy hz]; exact funext fun _ => (hl _).map_add ..
  smul hm hy a := by rw [b.smul hm hy a]; exact funext fun _ => (hl _).map_smul ..
  ghost hy h := by
    let A := fun m => (hl m).tubeCL
    have ha : ContDiff ℝ ∞ A := contDiff_clm_apply_iff.mpr fun t =>
      hc.comp (contDiff_id.prodMk (contDiff_const (c := t)))
    have hp : Spot slab 2 0 (A ∘ frame) :=
      Spot.of_unit_tilt
        (filter_all _ => (¡frame_spot.fine).post (fun _ => ha.contDiffAt))
        (fun x hx => (frame_spot.unit_tilt hx).post
          (.of_compact port.compact (fun _ _ => ha.contDiffAt)
            (filter_all _ => (¡sound).mem ¡hx)))
    intro v
    have hs := (b.ghost hy h v).bilin (ContinuousLinearMap.apply ℝ F) hp
    exact (hs.mono (show v ≤ v + 0 by simp))

lemma map [FiniteDimensional ℝ E] (b : Channel B) {L : E → F} (hl : IsLinearMap ℝ L) :
    Channel (fun m y => L ∘ B m y) :=
  b.gate (fun _ => L) (hl.tubeCL.contDiff.comp contDiff_snd) (fun _ => hl)

lemma send [CompleteSpace F] (b : Channel B) (W : Wavelet E F) :
    Channel (fun m y => W.send (B m y)) where
  quiet hm hy := W.quiet_send (b.quiet hm hy)
  add hm hy hz := by
    rw [b.add hm hy hz]
    exact W.send_add (b.quiet hm hy).toFine (b.quiet hm hz).toFine
  smul hm hy a := by rw [b.smul hm hy a]; exact W.send_smul (b.quiet hm hy).toFine a
  ghost hy h := fun v => (b.ghost hy h v).send W (filter_all _ => b.quiet ¡frame_spot.fine ¡hy)

lemma d (b : Channel B) : Channel (fun m y => parts (B m y)) where
  quiet hm hy := (b.quiet hm hy).parts
  add hm hy hz := by
    rw [b.add hm hy hz]
    exact extD_add FormCalc.alt₀ (b.quiet hm hy).toFine (b.quiet hm hz).toFine
  smul hm hy a := by
    rw [b.smul hm hy a]
    exact funext fun _ => funext fun _ => pd_const_smul _
  ghost hy h := fun v => ((b.ghost hy h (v+2)).parts.mono (by rarith))

lemma sub [FiniteDimensional ℝ E] (b : Channel B) {C : Test E} (c : Channel C) :
    Channel (fun m y => B m y - C m y) :=
  (b.pair c).map (plin% (fun z : E × E => z.1-z.2))

end Channel

lemma project_channel : Channel project := by
  have h := Channel.start
  have a := ((h.map linear.Res.E).send H₁).d
  have b := ((h.map linear.Res.F).send H₂).d.map linear.d₁
  have c := ((h.map linear.Res.G).send H₃).d.map linear.d₂
  have t := (h.map linear.Res.H).gate trail (by poly_fam) trail_linear
  have k := t.sub ((t.d.map linear.d₃).send grout)
  exact (without_expected_type a.pair (b.pair (c.pair k)))

lemma projected_negl [Ready] [Pick] {y y' : HF Res}
    (hy : Ev (Quiet y)) (hy' : Ev (Quiet y'))
    (h : Ghost (Spot slab 2) (y - y'))
    (h' : Ev (slab.EqOn (project frame y') 0)) :
    Ghost (Spot slab 2) (project frame y) := by
  have p := project_channel
  intro v
  refine (p.ghost (filter_all _ => Quiet.sub ¡hy ¡hy') h v).eqOn
    (filter_all _ => Span.start ¡span)
    (filter_all _ => (p.quiet ¡Channel.frame_spot.fine ¡hy).toFine) ?_
  exact filter_all _ =>
    have e := p.add ¡Channel.frame_spot.fine (Quiet.sub ¡hy ¡hy') ¡hy'
    fun _ hx => by
      rw [sub_add_cancel] at e
      rw [e, Pi.add_apply, (¡h') hx, Pi.zero_apply, add_zero]

omit [Setup] in
lemma diffT_zero (u v : Fld Split) : diffT 0 u v = linT u v := by
  funext x
  simp only [diffT, ellDiff, lowDiff, pow_succ, mul_zero, zero_smul, add_zero, linT]

open CEFE.FormCalc
omit [Setup] in
lemma high_add {u v : Fld Split} {k l : Fld (Two HP)}
    (hu : Fine u) (hv : Fine v) (hk : Fine k) (hl : Fine l) :
    dHigh (u + v) (k + l) = dHigh u k + dHigh v l := by
  have hi (u k x) : dHigh u k x =
      (extD alt₀ (fun y => (u y).I) x, extD alt₁ (fun y => (u y).U) x,
       extD alt₂ (fun y => (u y).b) x, extD alt₂ k x) := rfl
  have i : (fun y => ((u+v) y).I) = (fun x => (u x).I) + (fun x => (v x).I) := rfl
  have s : (fun y => ((u+v) y).U) = (fun x => (u x).U) + (fun x => (v x).U) := rfl
  have b : (fun y => ((u+v) y).b) = (fun x => (u x).b) + (fun x => (v x).b) := rfl
  funext x
  rw [hi, i, s, b, Pi.add_apply, hi, hi,
    extD_add alt₀ (hu.map linear.Split.I) (hv.map linear.Split.I),
    extD_add alt₁ (hu.map linear.Split.U) (hv.map linear.Split.U),
    extD_add alt₂ (hu.map linear.Split.b) (hv.map linear.Split.b),
    extD_add alt₂ hk hl]
  simp only [Pi.add_apply]
  rfl

omit [Setup] in
lemma diffT_one [EngineAPI] {u v : Fld Split} (hu : Fine u) (hv : Fine v) :
    diffT 1 u v = T (u + v) - T u := by
  have ell : Split.ell ∘ (u+v) = Split.ell ∘ u + (fun x => ellDiff 1 (u x) (v x)) := by
    funext x
    simpa only [Function.comp_apply, Pi.add_apply, ellDiff, one_smul, one_pow, add_assoc]
      using EngineAPI.ell_poly (u x) (v x) 1
  funext x
  have ha : Fine (Split.ell ∘ u) := hu.post fun _ => by poly_fam
  have hb := (hu.pair hv).post (φ := fun p => ellDiff 1 p.1 p.2) (fun _ => by poly_fam)
  have lo : low₀ ((u+v) x) = low₀ (u x) + lowDiff 1 (u x) (v x) := by
    simpa only [Pi.add_apply, lowDiff, one_smul, one_pow, add_assoc]
      using EngineAPI.low_poly (u x) (v x) 1
  rw [Pi.sub_apply, EngineAPI.form ((hu.add hv).diff x), EngineAPI.form (hu.diff x),
    diffT, ell, high_add hu hv ha, Pi.add_apply, lo]
  · abel
  · exact hb

end Panel

theorem reduction [EngineAPI] [MaxwellAPI] : ReductionAPI where
  reduced hb _ _ _ _ hu hY hs safe h := Panel.Trial.reduced ⟨hu,hY,hs,hb,safe,h⟩
  verdict_eq hb _ _ _ _ hu hY hs safe h := Panel.Trial.verdict_eq ⟨hu,hY,hs,hb,safe,h⟩
  wired := Panel.wired
  wiredA := Panel.wiredA
  wiredAux := Panel.wiredAux
  diffT_zero := Panel.diffT_zero
  diffT_one := Panel.diffT_one
  quiet_project _ := Panel.project_channel.quiet
  project_add _ := Panel.project_channel.add
  project_smul _ := Panel.project_channel.smul
  projected_negl := Panel.projected_negl
  lower hb _ _ _ _ hv hy _ h := ((Panel.reduced_iff hb hv hy).mp h).1

end ADS.Tube
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.reduction

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
