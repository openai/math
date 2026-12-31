module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.VertexAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.ModalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Geometric input to local division

Rf5.3. After splitting into clusters, the modal symbols satisfy
the hypotheses of the angular division result. We verify this from
the system hypotheses. See `Division.good_triad`.

Also set up algebra for matching actual interactions
to quantized symbols. The assembly is finished later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Stat.Rf
open scoped Extensions.Matrix

open Micro Ultra Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Division
open scoped FilterAll Ultra.Grow

open Angular

section

variable [Freq] [VertexAPI] [Later] {I : Type} [Fintype I] {X : Indices} {s : Hy (Sys I X)}
    {A B C : Hy (ℝ → FOp 3 I I)}

/-- Once reduced to the quantization of a triad satisfying the angular
hypotheses, transport its division. -/
theorem WavePiece.of_triad [ModalAPI] {d : Hy (Triad I I I)} {a b : Mode} {c : Bool}
    (h : Triad.Good sharp a b c d (qCost d.p d.q))
    (ha : Input s d.p (genOp I capFreq 0 d.f) A)
    (hb : Input s d.q (genOp I capFreq 0 d.g) B)
    (hc : Output s d.r (genOp I capFreq 1 d.h) C) :
    WavePiece s d.p d.q d.r (fun t => sandwich (A t) (B t) (C t) (d.vertex t)) := by
  have e : qCost d.p d.q / d.s ≲[sharp] divCost d.p d.q d.r :=
    .of_ev_eq (h.order.mono fun hi => by rw [divCost, min_eq_right hi, Triad.s])
  have g := h.estimates
  refine .transfer ha hb hc (n := d.normal) ?_
    (fun t => (g.fee_normal t).trans sharp_le e) (fun t => ?_)
  · simpa only [Ck, Nat.cast_one] using g.nice_normal.contDiff 1
  · refine ((g.fee_error t).trans sharp_le e).congr (.of_forall ?_)
    intro
    rw [Triad.error, defect, Angular.comm, pairGen, LinearMap.comp_add]
    congr 1
    abel

end

/-! ## Annular geometry -/

variable {I : Type} {X : Indices}

/-- Closed annulus, in bracket scale. -/
def ringSet (M p : ℝ) : Set (V 3) :=
  brk ⁻¹' Set.Icc (p / M) (M * p)

theorem ring_closed (M p : ℝ) : IsClosed (ringSet M p) :=
  isClosed_Icc.preimage continuous_brk

/-- Working scale for division: large even if not a high input scale,
and well within the render cap. -/
structure Focus [Freq] (p : Hy ℝ) : Prop where
  one_le : Ev (1 ≤ p)
  large : 1 ≺[sharp] p
  cap : p ≲ₛ Freq.N

structure AtFocus [Freq] (p : Hy ℝ) (ξ : Hy (V 3)) : Prop extends Focus p where
  brk_same : brk ξ ≐[sharp] p

section

variable [Freq] {p : Hy ℝ} {ξ : Hy (V 3)}

theorem Focus.pos (hp : Focus p) : Ev (0 < p) :=
  hp.one_le.mono zero_lt_one.trans_le

theorem Focus.at_ring (hp : Focus p) {M : ℝ} (hm : 0 < M)
    (h : Ev (ξ ∈ ringSet M p)) : AtFocus p ξ := by
  have h₁ : Ev (brk ξ ≤ M * p) := h.mono fun hx => hx.2
  have h₂ : Ev (p ≤ brk ξ * M) := h.mono fun hx => (div_le_iff₀ hm).mp hx.1
  refine ⟨hp, ⟨?_, ?_⟩⟩
  · exact (Budget.Bound.of_le (.of_forall (brk_nonneg _)) h₁).trans (.mul_left (.const _) (.refl _))
  · exact (Budget.Bound.of_le (hp.pos.mono le_of_lt) h₂).trans (.mul_right (.refl _) (.const _))

theorem Focus.at_buf (hp : Focus p) {M : ℝ} (hm : 1 ≤ M)
    (h : Ev (bufSym M p ξ ≠ 0)) : AtFocus p ξ :=
  hp.at_ring (by positivity : 0 < 4 * M)
    (filter_all _ => bufSym_support hm ¡(hp.one_le) ¡h)

namespace AtFocus

variable (h : AtFocus p ξ)
include h

theorem norm_same : ‖ξ‖ ≐[sharp] p := by
  have h₁ : ‖ξ‖ ≲[sharp] brk ξ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _))
  have h₂ : brk ξ ≲[sharp] 1 + Fintype.card (Fin 3) * ‖ξ‖ :=
    .of_le (.of_forall (brk_nonneg _)) (.of_forall (brk_le _))
  ugrow [h₁, h₂, h.brk_same, h.large]

theorem eucl_same : eucl ξ ≐[sharp] p :=
  ⟨(Budget.Bound.of_le (.of_forall (eucl_nonneg _))
    (.of_forall (eucl_le_brk _))).trans h.brk_same.1,
   h.norm_same.2.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_eucl _)))⟩

theorem norm_gt (r : ℝ) : Ev (r < ‖ξ‖) := by
  have hn : Ev (0 ≤ ‖ξ‖) := .of_forall (norm_nonneg _)
  ugrow [h.norm_same, h.large, hn]

theorem ne : Ev (ξ ≠ 0) := (h.norm_gt 0).mono norm_pos_iff.mp

theorem eucl_gt (r : ℝ) : Ev (r < eucl ξ) :=
  (h.norm_gt r).mono fun hi => hi.trans_le (norm_le_eucl _)

end AtFocus

end

/-! ## Scaled tests -/

section Plots

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A test frequency at scale p. -/
structure Spot [Freq] (p : Hy ℝ) (ξ : Hy (E → V 3)) (y : Hy E) : Prop
    extends AtFocus p (ξ y) where
  shift : ShiftJet sharp (fun z => p⁻¹ • ξ z) y

private theorem low_plot (ξ : Hy (E → V 3)) (r : Hy ℝ) {y : Hy E}
    (h : ShiftJet sharp (fun z => r⁻¹ • ξ z) y) :
    AllJetAt sharp 1 (fun z => lpLowSym r (ξ z)) y := by
  simp only [fun [UIdx] z => lpLowSym_dilate r (ξ z)]
  apply h.post (g := lpLowSym 1)
  by_cases hs : Ev (r⁻¹ • ξ y ∈ Metric.closedBall 0 2)
  · exact .of_compact (isCompact_closedBall 0 2) (fun _ _ => (contDiff_lpLowSym 1).contDiffAt) hs
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hs] with _ hn
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hn] with x hx
    exact lpLowSym_one_large ((le_of_not_ge (fun hh => hx
      (mem_closedBall_zero_iff.mpr hh))).trans (norm_le_eucl _))

namespace Spot

variable [Freq] {p : Hy ℝ} {ξ : Hy (E → V 3)} {y : Hy E}
    (h : Spot p ξ y)
include h

theorem shift' {c : Hy ℝ} (hc : c * p ≲[sharp] 1) :
    ShiftJet sharp (fun z => c • ξ z) y := by
  have g := h.shift.csmul hc
  unfold ShiftJet at g ⊢
  refine g.congr ?_
  filter_upwards [h.pos] with _ hp
  simp only [smul_smul, mul_inv_cancel_right₀ hp.ne']
  exact EventuallyEq.rfl

theorem buffer {M : ℝ} (hm : 1 ≤ M) :
    AllJetAt sharp 1 (fun z => bufSym M p (ξ z)) y := by
  have hm' : 0 < M := zero_lt_one.trans_le hm
  refine ((low_plot ξ (M * p) (h.shift' ?_)).sub
    (low_plot ξ (p / (4 * M)) (h.shift' ?_))).congr ?_
  · ugrow [h.pos, hm']
  · ugrow [h.pos, hm']
  · have hg : Ev (4 * M < p) := by ugrow [h.large, h.pos]
    exact hg.mono fun hi => .of_forall fun _ => by beta_reduce; rw [bufSym, ite_eq_left hi]

theorem hom {m : ℝ} {a : Hy (ℝ → PS 3 → F)} (ha : HomGood m a)
    {t : Hy (E → ℝ)} {x : Hy (E → V 3)} (ht : ShiftJet sharp t y) (hx : ShiftJet sharp x y) :
    AllJetAt sharp (p ^ m) (fun z => a (t z) (x z, ξ z)) y := by
  refine (ha.test t x ξ h.ne ht hx (h.shift' ?_)).mono
    (rpow_same h.eucl_same (h.eucl_gt 0) h.pos _).1
  ugrow [h.eucl_same, h.eucl_gt 0]

end Spot

variable [Freq] {p : Hy ℝ} {ξ : Hy (V 3)} {u : Hy (E → V 3)} {y : Hy E}

theorem spot_zoom (h : AtFocus p ξ) (hu : ShiftJet sharp u y) (hz : Ev (u y = 0)) :
    Spot p (fun z => ξ + p • u z) y := by
  refine ⟨⟨h.toFocus, ?_⟩, ?_⟩
  · have e : Ev (brk (ξ + p • u y) = brk ξ) :=
      hz.mono fun hi => by rw [hi, smul_zero, add_zero]
    ugrow [e, h.brk_same]
  · have g := (ShiftJet.const (c := p⁻¹ • ξ)).add hu
    unfold ShiftJet at g
    refine g.congr ?_
    exact h.pos.mono fun hp => .of_forall fun _ => by
      simp only [smul_add, inv_smul_smul₀ hp.ne']

theorem spot_shift (hu : ShiftJet sharp u y) (h : AtFocus p (u y)) :
    Spot p u y :=
  ⟨h, hu.csmul (by ugrow [h.large, h.pos])⟩

end Plots

/-! ## The triad -/

def mode : X.Cluster → Mode := Sum.elim .wave fun _ => .damp

def gen (s : Sys I X) (p : ℝ) (i : X.Cluster) : Gen :=
  fun t z => bufSym 512 p z.2 • s.eig i t z

def taper (p q o : ℝ) (ξ η ζ : V 3) : ℝ :=
  bufSym 64 p ξ * bufSym 64 q η * bufSym 64 o ζ

variable [Fintype I]

def modalMatrix (s : Sys I X) (side : QuadSide) (i j k : X.Cluster) : TriSym I I I :=
  fun t x ξ η ζ => Matrix.of fun c ab =>
    s.modal side i j k t x ξ η ζ (unit ab.1) (unit ab.2) c

def cutModal (s : Sys I X) (side : QuadSide) (p q o : ℝ) (i j k : X.Cluster) : TriSym I I I :=
  fun t x ξ η ζ => taper p q o ξ η ζ • modalMatrix s side i j k t x ξ η ζ

/-- Use the unperturbed eigenvalues for generators; use the modal symbol
with a taper on each port. On (slightly more than) the support of
those tapers, the generator cutoff on that port equals 1. -/
def triad (s : Sys I X) (side : QuadSide) (p q o : ℝ) (i j k : X.Cluster) : Triad I I I where
  p := p
  q := q
  r := o
  f := gen s p i
  g := gen s q j
  h := gen s o k
  m := cutModal s side p q o i j k

private def Active (p q o : ℝ) (ξ η ζ : V 3) : Prop :=
  ξ ∈ ringSet 256 p ∧ η ∈ ringSet 256 q ∧ ζ ∈ ringSet 256 o

variable {side : QuadSide}

section

variable {p q o : ℝ} {ξ η ζ : V 3}

private theorem active_taper (hp : 1 ≤ p) (hq : 1 ≤ q) (ho : 1 ≤ o)
    (h : taper p q o ξ η ζ ≠ 0) : Active p q o ξ η ζ := by
  simp only [taper, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  rw [Active, show (256 : ℝ) = 4 * 64 by norm_num]
  exact ⟨bufSym_support (by norm_num) hp a, bufSym_support (by norm_num) hq b,
    bufSym_support (by norm_num) ho c⟩

private theorem active_locus (hp : 1 ≤ p) (hq : 1 ≤ q) (ho : 1 ≤ o)
    {s : Sys I X} {i j k : X.Cluster} {t : ℝ} {x : V 3}
    (h : (t, x, ξ, η, ζ) ∈ locus (cutModal s side p q o i j k)) :
    Active p q o ξ η ζ := by
  have hc : IsClosed {z : TriPoint | Active p q o z.2.2.1 z.2.2.2.1 z.2.2.2.2} :=
    ((ring_closed ..).preimage continuous_snd.snd.fst).inter
      (((ring_closed ..).preimage continuous_snd.snd.snd.fst).inter
        ((ring_closed ..).preimage continuous_snd.snd.snd.snd))
  refine @closure_minimal _ _ _ _ ?_ hc (t, x, ξ, η, ζ) h
  rintro ⟨_, _, _, _, _⟩ hne
  exact active_taper hp hq ho fun e => hne (by simp only [cutModal, e, zero_smul])

end

/-! ## Testing the modal symbol -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J K : Type} [Fintype J] [Fintype K] {b : Budget} {y : Hy E} {A B : Hy ℝ}

private theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.mv' {u : Hy (E → Matrix J K ℂ)}
    {v : Hy (E → Arr K)}
    (hu : AllJetAt b A u y) (hv : AllJetAt b B v y) :
    AllJetAt b (A * B) (fun z => u z *ᵥ v z) y := by
  simpa only [mvB_apply] using hu.bilinear mvB hv

private theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.outer' {u : Hy (E → Arr J)} {v : Hy (E → Arr K)}
    (hu : AllJetAt b A u y) (hv : AllJetAt b B v y) :
    AllJetAt b (A * B) (fun z => outer (u z) (v z)) y := by
  simpa only [outerB_apply] using hu.bilinear outerB hv

end

/-- Symbolic input, to be paired with a null requirement. -/
structure StageSet (s : Hy (Sys I X)) : Prop extends Modes s where
  L : HomGood (-1) s.L.top
  U₀ : HomGood 0 s.U₀.top
  U₁ : HomGood 1 s.U₁.top
  V₀ : HomGood 0 s.V₀.top
  V₁ : HomGood 1 s.V₁.top
  q₀ : Macro s.q₀
  q₁ : Macro s.q₁
  q₂ : Macro s.q₂

section Modal

variable [Freq]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : Hy E} {t : Hy (E → ℝ)} {x ξ η ζ : Hy (E → V 3)}
    {p q o : Hy ℝ} {s : Hy (Sys I X)}
    (hs : StageSet s) (ht : ShiftJet sharp t y) (hx : ShiftJet sharp x y)
    (ha : Spot p ξ y) (hb : Spot q η y) (hc : Spot o ζ y)
    (hcap : o ≲[sharp] max p q)

include hs ht hx ha hb hc hcap

private theorem jet_frozenRaw {u v : Hy (E → Arr I)}
    (hu : AllJetAt sharp 1 u y) (hv : AllJetAt sharp 1 v y) :
    AllJetAt sharp (qCost p q)
      (fun z => s.frozenRaw (t z) (x z) (ξ z) (η z) (ζ z) (u z) (v z)) y := by
  have l := (ha.hom hs.L ht hx).mv' hu
  have a := (ha.hom hs.U₀ ht hx).mv' hu
  have b := (hb.hom hs.U₀ ht hx).mv' hv
  have c := (hb.hom hs.U₁ ht hx).mv' hv
  have h₀ := (ha.hom hs.q₀.hom ht hx).mv' (l.outer' b)
  have h₁ := (ha.hom hs.q₁.hom ht hx).mv' (l.outer' c)
  have h₂ := (ha.hom hs.q₂.hom ht hx).mv' (a.outer' b)
  have o₁ := hc.hom hs.V₁ ht hx
  have o₀ := hc.hom hs.V₀ ht hx
  simp only [Real.rpow_neg_one, Real.rpow_zero, Real.rpow_one, one_mul, mul_one] at h₀ h₁ h₂ o₀ o₁
  refine ((o₁.mv' h₀).mono ?_).add
    ((o₀.mv' ((h₁.mono (B := qCost p q) ?_).add (h₂.mono ?_))).mono
      (.of_ev_eq (.of_forall (one_mul _))))
  all_goals unfold qCost; ugrow [ha.pos, hb.pos, hc.pos, hcap, max_facts p q]

private theorem jet_modal (i j k : X.Cluster) (u v : Arr I) :
    AllJetAt sharp (qCost p q)
      (fun z => s.modal side i j k (t z) (x z) (ξ z) (η z) (ζ z) u v) y := by
  have h₁ := ha.hom (hs.toModes.proj i) ht hx
  have h₂ := hb.hom (hs.toModes.proj j) ht hx
  have h₃ := hc.hom (hs.toModes.proj k) ht hx
  have hu := h₁.mv' (.const (c := u) (.const _))
  have hv := h₂.mv' (.const (c := v) (.const _))
  simp only [Real.rpow_zero, mul_one] at hu hv h₃
  have h := jet_frozenRaw hs ht hx ha hb hc hcap hu hv
  have h' := jet_frozenRaw hs ht hx hb ha hc (by simpa only [max_comm] using hcap) hv hu
  simp only [fun [UIdx] => qCost_comm q p] at h'
  let L := (2 : ℂ)⁻¹ • ContinuousLinearMap.id ℝ (Arr I)
  unfold Sys.modal Sys.frozen
  cases side with
  | sym => exact (h₃.mv' ((h.add h').map L)).mono (.of_ev_eq (.of_forall (one_mul _)))
  | raw => exact (h₃.mv' h).mono (.of_ev_eq (.of_forall (one_mul _)))
  | flip => exact (h₃.mv' h').mono (.of_ev_eq (.of_forall (one_mul _)))

private theorem jet_matrix (i j k : X.Cluster) :
    AllJetAt sharp (qCost p q)
      (fun z => modalMatrix s side i j k (t z) (x z) (ξ z) (η z) (ζ z)) y := by
  refine AllJetAt.pi fun r => .pi fun ab => ?_
  exact (jet_modal (side := side) hs ht hx ha hb hc hcap i j k (unit ab.1) (unit ab.2)).apply r

omit hs ht hx hcap in
private theorem jet_taper :
    AllJetAt sharp 1 (fun z => taper p q o (ξ z) (η z) (ζ z)) y := by
  have h64 : (1 : ℝ) ≤ 64 := by norm_num
  simpa only [taper, one_mul] using
    ((ha.buffer h64).mul (hb.buffer h64)).mul (hc.buffer h64)

private theorem jet_cut (i j k : X.Cluster) :
    AllJetAt sharp (qCost p q)
      (fun z => cutModal s side p q o i j k (t z) (x z) (ξ z) (η z) (ζ z)) y := by
  unfold cutModal
  simpa only [one_mul] using
    (jet_taper ha hb hc).smul (jet_matrix (side := side) hs ht hx ha hb hc hcap i j k)

end Modal

section

variable [Freq] {p q o : Hy ℝ}

structure Working (p q o : Hy ℝ) : Prop where
  fp : Focus p
  fq : Focus q
  fo : Focus o
  cap : o ≲[sharp] max p q

variable {s : Hy (Sys I X)}

private theorem Working.active (w : Working p q o) {ξ η ζ : Hy (V 3)}
    (h : Ev (Active p q o ξ η ζ)) :
    AtFocus p ξ ∧ AtFocus q η ∧ AtFocus o ζ :=
  have ⟨a, r⟩ := ev_and.mp h
  have ⟨b, c⟩ := ev_and.mp r
  have hpos : (0 : ℝ) < 256 := by norm_num
  ⟨w.fp.at_ring hpos a, w.fq.at_ring hpos b, w.fo.at_ring hpos c⟩

private theorem Working.active_of_locus (w : Working p q o)
    {t : Hy ℝ} {x ξ η ζ : Hy (V 3)} {i j k : X.Cluster}
    (h : Ev ((t, x, ξ, η, ζ) ∈ locus (cutModal s side p q o i j k))) :
    Ev (Active p q o ξ η ζ) :=
  filter_all _ => active_locus ¡(w.fp.one_le) ¡(w.fq.one_le) ¡(w.fo.one_le) ¡h

variable (hs : StageSet s) (w : Working p q o)
include hs w

private theorem per_cut (t : Hy ℝ) (ξ η ζ : Hy (V 3)) (i j k : X.Cluster) :
    Ev (TPer fun x => cutModal s side p q o i j k t x ξ η ζ) := by
  by_cases hz : Ev (taper p q o ξ η ζ = 0)
  · exact hz.mono fun hi x l => by simp only [cutModal, hi, zero_smul]
  have hh : Ev (Active p q o ξ η ζ) := (filter_all _ =>
    active_taper ¡(w.fp.one_le) ¡(w.fq.one_le) ¡(w.fo.one_le) ¡(ev_not.mpr hz))
  obtain ⟨a, b, c⟩ := Working.active w hh
  filter_upwards [a.ne, b.ne, c.ne, (hs.toModes.proj i).per, (hs.toModes.proj j).per,
    (hs.toModes.proj k).per,
    hs.q₀.per, hs.q₁.per, hs.q₂.per, hs.L.per, hs.U₀.per, hs.U₁.per,
    hs.V₀.per, hs.V₁.per] with _ ha hb hc pi pj pk q0 q1 q2 L U0 U1 V0 V1
  intro x l
  simp only [cutModal, modalMatrix, Sys.modal, Sys.frozen.eq_def, Sys.frozenRaw, Sys.frozen₁,
    Sys.frozen₀, pi _ _ ha x l, pj _ _ hb x l, pk _ _ hc x l, q0 t x l, q1 t x l, q2 t x l,
    L _ _ ha x l, L _ _ hb x l, U0 _ _ ha x l, U0 _ _ hb x l,
    U1 _ _ ha x l, U1 _ _ hb x l, V0 _ _ hc x l, V1 _ _ hc x l]

private theorem good_cut (i j k : X.Cluster) :
    TriGood sharp p q o (qCost p q) (cutModal s side p q o i j k) where
  per := by
    refine ev_forall.mpr fun t => ev_forall.mpr fun ξ =>
      ev_forall.mpr fun η => ev_forall.mpr fun ζ => per_cut hs w t ξ η ζ i j k
  good t x ξ η ζ := by
    by_cases hl : Ev ((t, x, ξ, η, ζ) ∈ locus (cutModal s side p q o i j k))
    · obtain ⟨a, b, c⟩ := w.active (w.active_of_locus hl)
      have z := ShiftJet.id (E := TriPoint) (x := 0) (b := sharp)
      exact jet_cut (side := side) hs (.add .const z.fst) (.add .const z.snd.fst)
        (spot_zoom a z.snd.snd.fst (.of_forall rfl))
        (spot_zoom b z.snd.snd.snd.fst (.of_forall rfl))
        (spot_zoom c z.snd.snd.snd.snd (.of_forall rfl)) w.cap i j k
    refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hl] with _ hn
    have hc : ContinuousAt (fun z : TriPoint => (t + z.1, x + z.2.1,
        ξ + p • z.2.2.1, η + q • z.2.2.2.1, ζ + o • z.2.2.2.2)) 0 := by
      fun_prop
    simp only [ContinuousAt, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] at hc
    have e := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hc
    exact e
  supp _ _ _ _ _ h :=
    let ⟨a, b, c⟩ := w.active (w.active_of_locus h)
    ⟨a.norm_same, b.norm_same, c.norm_same⟩

end

/-! ## Wave cancellation -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def DoubleZero (f : E → F) (x : E) : Prop :=
  f x = 0 ∧ HasFDerivAt (𝕜 := ℝ) f 0 x

variable {f : E → F} {x : E}

private theorem DoubleZero.of_zero (h : f =ᶠ[𝓝 x] 0) : DoubleZero f x :=
  ⟨h.self_of_nhds, (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq h⟩

private theorem DoubleZero.of_dir (hf : DifferentiableAt ℝ f x) (h0 : f x = 0)
    (h : ∀ v, deriv (fun r : ℝ => f (x + r • v)) 0 = 0) :
    DoubleZero f x := by
  have e : fderiv ℝ f x = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hd : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have he : HasFDerivAt (𝕜 := ℝ) f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hf.hasFDerivAt
    exact (he.comp_hasDerivAt (f := fun r : ℝ => x + r • v) 0 hd).deriv.symm.trans (h v)
  exact ⟨h0, e ▸ hf.hasFDerivAt⟩

private theorem DoubleZero.pi {f : E → I → F} :
    DoubleZero f x ↔ ∀ i, DoubleZero (fun y => f y i) x := by
  unfold DoubleZero
  rw [forall_and]
  exact and_congr funext_iff (hasFDerivAt_pi (φ' := fun _ => 0))

private theorem DoubleZero.smul (h : DoubleZero f x)
    {g : E → ℝ} (hg : DifferentiableAt ℝ g x) :
    DoubleZero (fun y => g y • f y) x :=
  ⟨by simp only [h.1, smul_zero], by simpa [h.1] using! hg.hasFDerivAt.smul h.2⟩

end

section

variable [Freq] {p q o : Hy ℝ} {s : Hy (Sys I X)}

private theorem cancels (hs : StageSet s) (hn : Ev (NullQuadratic s side))
    (w : Working p q o) (i j k : Bool) :
    Ev (Cancels i j k (cutModal s side p q o (.inl i) (.inl j) (.inl k))) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun x =>
    ev_forall.mpr fun ξ => ev_forall.mpr fun η => ?_
  let A : X.Cluster := .inl i
  let B : X.Cluster := .inl j
  let C : X.Cluster := .inl k
  by_cases hl : Ev ((t, x, ξ, η, ξ + η) ∈ locus (cutModal s side p q o A B C))
  swap
  · filter_upwards [ev_not.mpr hl] with _ hn
    have hc : ContinuousAt (fun z : V 3 × V 3 => (t, x, z.1, z.2, z.1 + z.2)) (ξ, η) :=
      (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_fst.add continuous_snd))))).continuousAt
    have e := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hc
    have hd : DoubleZero
        (fun z : V 3 × V 3 => cutModal s side p q o A B C t x z.1 z.2 (z.1 + z.2)) (ξ, η) :=
      .of_zero e
    intros; exact hd
  obtain ⟨a, b, c⟩ := w.active (w.active_of_locus hl)
  have z := ShiftJet.id (x := (ξ, η)) (b := sharp)
  have ha := spot_shift z.fst a
  have hb := spot_shift z.snd b
  have hc := spot_shift (z.fst.add z.snd) c
  have hf : Ev (∀ l m, DifferentiableAt ℝ (fun z : V 3 × V 3 =>
      s.modal side A B C t x z.1 z.2 (z.1 + z.2) (unit l) (unit m)) (ξ, η)) := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun m => ?_
    have h := jet_modal (side := side) hs (ShiftJet.const (c := t)) (ShiftJet.const (c := x))
      ha hb hc w.cap A B C (unit l) (unit m)
    exact (h 1).cd.mono fun hi => hi.differentiableAt (by simp)
  filter_upwards [hn, hf, (jet_taper ha hb hc 1).cd] with _ hn hf' hg
  intro hξ hη he hu hv
  have h : DoubleZero
      (fun z : V 3 × V 3 => modalMatrix s side A B C t x z.1 z.2 (z.1 + z.2)) (ξ, η) := by
    refine DoubleZero.pi.mpr fun r => DoubleZero.pi.mpr fun lm => ?_
    obtain ⟨v, d⟩ := hn i j k t x (unit lm.1) (unit lm.2) ξ η hξ hη he hu hv
    exact DoubleZero.pi.mp (DoubleZero.of_dir (hf' lm.1 lm.2) v (fun w => d w.1 w.2)) r
  exact h.smul (hg.differentiableAt (by simp))

end

/-! ## Generator symbol and dispersion -/

section
variable [Freq] {p : Hy ℝ} {s : Hy (Sys I X)}
    (hs : Modes s) (hp : Focus p)

include hs hp in
theorem good_gen (i : X.Cluster) : GenGood sharp p (gen s p i) where
  per := by
    refine ev_forall.mpr fun t => ev_forall.mpr fun ξ => ?_
    by_cases hz : Ev (bufSym 512 p ξ = 0)
    · exact hz.mono fun hi x l => by simp only [gen, hi, zero_smul]
    filter_upwards [(hs.eig i).per, (hp.at_buf (by norm_num) (ev_not.mpr hz)).ne] with _ e hn
    intro x l
    simp only [gen, e t ξ hn x l]
  good t x ξ := by
    simp only [TGoodAt, inv_one, one_mul, one_smul]
    by_cases hm : Ev (ξ ∈ ringSet (4 * 512) p)
    · have z := ShiftJet.id (E := ℝ × PS 3) (x := 0) (b := sharp)
      have h := spot_zoom (hp.at_ring (by norm_num) hm) z.snd.snd (.of_forall rfl)
      simpa only [gen, Real.rpow_one, one_mul] using
        (h.buffer (by norm_num : (1 : ℝ) ≤ 512)).smul
          (h.hom (hs.eig i) (.add (.const (c := t)) z.fst) (.add (.const (c := x)) z.snd.fst))
    refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hm, hp.one_le] with _ hn h1
    have hc : Tendsto (fun z : ℝ × PS 3 => ξ + p • z.2.2) (𝓝 0) (𝓝 ξ) := by
      have hg : ContinuousAt (fun z : ℝ × PS 3 => ξ + p • z.2.2) 0 :=
        (continuous_const.add (continuous_snd.snd.const_smul p)).continuousAt
      simpa only [ContinuousAt, Prod.snd_zero, smul_zero, add_zero] using hg
    filter_upwards [hc ((ring_closed ..).isOpen_compl.mem_nhds hn)] with z hz
    have e : bufSym 512 p (ξ + p • z.2.2) = 0 :=
      not_ne_iff.mp fun h => hz (bufSym_support (by norm_num) h1 h)
    simp only [gen, e, zero_smul]
  supp _ _ _ h := by
    refine (hp.at_buf (by norm_num : (1 : ℝ) ≤ 512) ?_).norm_same
    exact h.mono fun hi he => hi (by simp only [gen, he, zero_smul])

end

theorem buffer_one_near {M K p : ℝ} {ξ : V 3} (hm : 1 ≤ M) (hk : M < K)
    (hp : 1 ≤ p) (h : ξ ∈ ringSet M p) :
    ∀ᶠ z in 𝓝 ξ, bufSym K p z = 1 := by
  have h₁ := (div_lt_div_of_pos_left (zero_lt_one.trans_le hp)
    (zero_lt_one.trans_le hm) hk).trans_le h.1
  have h₂ := lt_of_le_of_lt h.2 (mul_lt_mul_of_pos_right hk (zero_lt_one.trans_le hp))
  filter_upwards [continuous_brk.continuousAt (Icc_mem_nhds h₁ h₂)] with z hz
  exact bufSym_one (hm.trans hk.le) hp hz

section
variable [Freq] {p q o : Hy ℝ} {s : Hy (Sys I X)}

private theorem coherent (hs : Modes s) (hp : Focus p)
    {v : Hy (ℝ → V 3 → V 3)} {g : Hy (ℝ → V 3 → Matrix (Fin 3) (Fin 3) ℝ)}
    (hd : Dispersion s v g) (i : X.Cluster) (t : Hy ℝ) (x : Hy (V 3))
    {ξ : Hy (V 3)} (h : Ev (ξ ∈ ringSet 256 p)) :
    Coherent sharp (mode i) p (fun z => (v z.1 z.2, g z.1 z.2)) (gen s p i) t x ξ := by
  have a := hp.at_ring (by norm_num) h
  have e : Ev (∀ᶠ z in 𝓝 ξ, bufSym 512 p z = 1) :=
    filter_all _ => buffer_one_near (by norm_num) (by norm_num) ¡(hp.one_le) ¡h
  cases i with
  | inl i =>
    filter_upwards [e, a.ne, hd.phase] with _ he hn hd'
    have hc : Tendsto (fun z : ℝ × PS 3 => z.2.2) (𝓝 (t, x, ξ)) (𝓝 ξ) :=
      continuous_snd.snd.continuousAt
    filter_upwards [hc.eventually he, hc.eventually (eventually_ne_nhds hn)] with z hz hn'
    simp only [gen, hz, one_smul, Sys.eig, Sum.elim_inl, hd' i _ _ _ hn']
    rfl
  | inr d =>
    have he : Ev ((gen s p (.inr d) t (x, ξ)).re = -(s.rate d * s.length (x, ξ))) := by
      filter_upwards [e] with _ he
      simp [gen, he.self_of_nhds, Sys.eig]
    have hl := hs.length.elliptic (x, ξ)
    have hl0 : Ev (0 < s.length (x, ξ)) :=
      filter_all _ => lt_of_le_of_ne ((¡(hs.length.nonneg)) _)
        (¡(hl.nz ((a.eucl_gt 0).mono ne_of_gt))).symm
    constructor
    · filter_upwards [he, (hs.rate d).1, hl0] with _ he' hr hξ
      rw [he']
      exact neg_lt_zero.mpr (mul_pos hr hξ)
    · ugrow [he, hl, (hs.rate d).2, a.eucl_same]

theorem good_working [Later] (h : DivCore p q o) : Working p q o where
  fp := ⟨h.one_le_p, fun e => h.high_p (e.mono sharp_le), h.up_p⟩
  fq := ⟨h.one_le_q, fun e => h.high_q (e.mono sharp_le), h.up_q⟩
  fo := ⟨h.one_le_o, h.large, h.up_o⟩
  cap := h.cap.trans (.of_le (h.one_le_p.mono zero_le_one.trans) (.of_forall (le_max_left ..)))

/-- All geometric hypotheses for angular division of a modal interaction
with wave output. -/
theorem good_triad [Later] (hs : StageSet s) (hn : Ev (NullQuadratic s side))
    (h : DivCore p q o) (i j : X.Cluster) (k : Bool) :
    Triad.Good sharp (mode i) (mode j) k (triad s side p q o i j (.inl k)) (qCost p q) := by
  have w := good_working h
  exact {
    budget := sharp_le
    hp := h.left
    hq := h.right
    hr := h.out
    large := h.large
    order := h.order
    tame := h.base
    fst := good_gen hs.toModes w.fp i
    snd := good_gen hs.toModes w.fq j
    out := good_gen hs.toModes w.fo (.inl k)
    vertex := good_cut hs w _ _ _
    agrees := by
      intro t x ξ η hl
      obtain ⟨v, g, hd⟩ := hs.dispersion
      have ⟨a, h'⟩ := ev_and.mp (w.active_of_locus hl)
      have ⟨b, c⟩ := ev_and.mp h'
      exact ⟨fun z => (v z.1 z.2, g z.1 z.2),
        (hd.shift.jet _).prodMk (hd.form.jet _), hd.elliptic t x,
        coherent hs.toModes w.fp hd i t x a,
        coherent hs.toModes w.fq hd j t x b,
        coherent hs.toModes w.fo hd (.inl k) t x c⟩
    cancels := by
      intro a b ha hb
      cases i <;> cases ha
      cases j <;> cases hb
      exact cancels hs hn w _ _ _
  }

end

attribute [irreducible] cutModal

/-! ## Modeling by a quantized symbol

We express an approximation statement relating a physical-space
vertex and its symbol, in the context of the division. It's set up
for easy reduction to atoms and switching the ports.
-/

abbrev Interaction (I : Type) := FireMap (Port I) (Port I) (Port I)

/-- Symbol of a quadratic vertex (args: point, three frequencies,
two amplitudes). -/
abbrev Sig (I : Type) := V 3 → V 3 → V 3 → V 3 → Arr I → Arr I → Arr I

def flipSig (σ : Sig I) : Sig I := fun x ξ η ζ u v => σ x η ξ ζ v u

/-- A quadratic vertex has entries exactly quantized from a symbol. -/
def Quantizes (f : Interaction I) (σ : Sig I) : Prop :=
  ∀ (i j k : Port I), f (unit i) (unit j) k =
    analyze (fun x => σ x (freq i.1) (freq j.1) (freq k.1) (unit i.2) (unit j.2) k.2)
      (k.1 - i.1 - j.1)

namespace Quantizes

omit [Fintype I]
variable {f g : Interaction I} {σ τ : Sig I}

theorem eq (hf : Quantizes f σ) (hg : Quantizes g σ)
    {x y : FSeq 3 I} (hx : FinSupp x) (hy : FinSupp y) :
    f x y = g x y := by
  refine hy.apply_eq fun k j => ?_
  have e : f.flip (unit j) x = g.flip (unit j) x :=
    hx.apply_eq fun k i => (hf i j k).trans (hg i j k).symm
  exact congrFun e k

theorem add (hf : Quantizes f σ) (hg : Quantizes g τ) : Quantizes (f + g) (σ + τ) := by
  intro i j k
  simp only [LinearMap.add_apply, Pi.add_apply, hf i j k, hg i j k]
  rw [← Pi.add_apply, ← map_add]; rfl

theorem smul (hf : Quantizes f σ) (c : ℂ) : Quantizes (c • f) (c • σ) := by
  intro i j k
  simp only [LinearMap.smul_apply, Pi.smul_apply, hf i j k]
  rw [← Pi.smul_apply, ← map_smul]; rfl

theorem flip (hf : Quantizes f σ) : Quantizes f.flip (flipSig σ) := by
  intro i j k
  rw [LinearMap.flip_apply, hf, sub_right_comm]
  rfl

end Quantizes

/-- Data about one port in a model statement. -/
structure Bind (I : Type) where
  scale : ℝ
  /-- Intertwiner. -/
  op : FOp 3 I I
  /-- Frozen (homogeneous) projector. -/
  proj : MSym 3 I I

/-- Apply the projection and taper on each port. -/
def masked (A B C : Bind I) (σ : Sig I) : Sig I :=
  fun x ξ η ζ u v => taper A.scale B.scale C.scale ξ η ζ • (C.proj (x, ζ) *ᵥ
    σ x ξ η ζ (A.proj (x, ξ) *ᵥ u) (B.proj (x, η) *ᵥ v))

theorem masked_add (A B C : Bind I) (σ τ : Sig I) :
    masked A B C (σ + τ) = masked A B C σ + masked A B C τ := by
  funext x ξ η ζ u v
  simp only [masked, Pi.add_apply, Matrix.mulVec_add, smul_add]

theorem masked_smul (A B C : Bind I) (c : ℂ) (σ : Sig I) :
    masked A B C (c • σ) = c • masked A B C σ := by
  funext x ξ η ζ u v
  simp only [masked, Pi.smul_apply, Matrix.mulVec_smul, smul_comm (_ : ℝ) c]

theorem masked_flip (A B C : Bind I) (σ : Sig I) :
    masked B A C (flipSig σ) = flipSig (masked A B C σ) := by
  funext x ξ η ζ u v
  simp only [masked, flipSig, taper]
  rw [mul_comm (bufSym _ B.scale _)]

/-- A bilinear interaction, at division price. -/
def Funded [Freq] (p q o : Hy ℝ) (f : Hy (Interaction I)) : Prop :=
  ∃ T : Hy (FVertex I I I), Ev (fire T = f) ∧
    Fee sharp p q o T (divCost p q o)

namespace Funded

omit [Fintype I]
variable [Freq] {p q o : Hy ℝ} {f g : Hy (Interaction I)}

theorem congr (h : Funded p q o f) (e : Ev (f = g)) : Funded p q o g :=
  let ⟨T, he, hf⟩ := h
  ⟨T, filter_all _ => (¡he).trans ¡e, hf⟩

theorem add (h : Funded p q o f) (k : Funded p q o g) : Funded p q o (f + g) :=
  let ⟨T, he, hf⟩ := h
  let ⟨U, ke, kf⟩ := k
  ⟨T + U, filter_all _ => by rw [map_add, ¡he, ¡ke], hf.add kf⟩

theorem smul [Later] (h : Funded p q o f) (c : ℂ) : Funded p q o (c • f) := by
  obtain ⟨T, he, hf⟩ := h
  refine ⟨c • T, filter_all _ => by rw [map_smul, ¡he], ?_⟩
  simpa only [one_mul] using hf.smul (c := c) sharp_le (.const _)

theorem flip (h : Funded p q o f) : Funded q p o f.flip := by
  obtain ⟨T, he, hf⟩ := h
  refine ⟨swapV T, ?_, ?_⟩
  · filter_upwards [he] with _ e
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    rw [fire_swapV, e]; rfl
  · simpa only [divCost_comm] using hf.swap

end Funded

/-- Sandwich between the bind operators, in interaction language. -/
def through (A B C : Bind I) : Interaction I →ₗ[ℂ] Interaction I :=
  ports A.op (ports B.op C.op)

omit [Fintype I] in
theorem through_apply (A B C : Bind I) (f : Interaction I) (u v : FSeq 3 I) :
    through A B C f u v = C.op (f (A.op u) (B.op v)) := by
  simp only [through, ports_apply]

omit [Fintype I] in
theorem through_flip (A B C : Bind I) (f : Interaction I) :
    through A B C f.flip = (through B A C f).flip := by
  ext u v
  simp only [through_apply, LinearMap.flip_apply]

/-- An interaction is modeled by a symbol with respect to three ports
if it's well approximated (division price) by binding an interaction
quantized from the masked symbol. Often the target interaction itself
includes binding; it need not use the same operators. -/
def Model [Freq] (A B C : Hy (Bind I)) (f : Hy (Interaction I)) (σ : Hy (Sig I)) : Prop :=
  ∃ g : Hy (Interaction I),
    Ev (Quantizes g (masked A B C σ)) ∧
    Funded A.scale B.scale C.scale (f - through A B C g)

namespace Model

variable [Freq] {A B C : Hy (Bind I)}
    {f f' : Hy (Interaction I)} {σ σ' : Hy (Sig I)}

theorem congr (h : Model A B C f σ) (ef : Ev (f = f')) (e : Ev (σ = σ')) :
    Model A B C f' σ' := by
  obtain ⟨g, hq, hf⟩ := h
  refine ⟨g, ?_, hf.congr (ef.mono fun hi => by beta_reduce; rw [hi])⟩
  filter_upwards [hq, e] with _ h e
  rw [← e]; exact h

theorem add (h : Model A B C f σ) (h' : Model A B C f' σ') :
    Model A B C (f + f') (σ + σ') := by
  obtain ⟨g, hq, hf⟩ := h
  obtain ⟨g', hq', hf'⟩ := h'
  refine ⟨g + g', ?_, (hf.add hf').congr (.of_forall ?_)⟩
  · simp only [masked_add]
    exact filter_all _ => (¡hq).add ¡hq'
  · intro; simp only [map_add]; exact sub_add_sub_comm (show Interaction I from f) ..

theorem smul [Later] (h : Model A B C f σ) (c : ℂ) :
    Model A B C (c • f) (c • σ) := by
  obtain ⟨g, hq, hf⟩ := h
  refine ⟨c • g, ?_, (hf.smul c).congr (.of_forall ?_)⟩
  · simp only [masked_smul]
    exact filter_all _ => (¡hq).smul c
  · intro; simp only [map_smul]; exact smul_sub c (show Interaction I from f) _

theorem flip (h : Model A B C f σ) : Model B A C f.flip (flipSig σ) := by
  obtain ⟨g, hq, hf⟩ := h
  refine ⟨g.flip, ?_, hf.flip.congr (.of_forall ?_)⟩
  · simp only [masked_flip]
    exact filter_all _ => (¡hq).flip
  · intro; rw [through_flip]; rfl

end Model

section Atom

variable {J K R : Type} [Fintype J] [Fintype K] [Fintype R]

/-- Symbol of a quadratic atom. -/
def atomSig (f : MSym 3 I J) (g : MSym 3 I K)
    (c : V 3 → Matrix R (J × K) ℂ) (h : MSym 3 R I) : Sig I :=
  fun x ξ η ζ u v => h (x, ζ) *ᵥ (c x *ᵥ outer (f (x, ξ) *ᵥ u) (g (x, η) *ᵥ v))

def Bind.inSym (A : Bind I) (f : MSym 3 I J) : MSym 3 I J :=
  fun z => bufSym 64 A.scale z.2 • (f z * A.proj z)

def Bind.outSym (C : Bind I) (h : MSym 3 R I) : MSym 3 R I :=
  fun z => bufSym 64 C.scale z.2 • (C.proj z * h z)

theorem masked_atomSig (f : MSym 3 I J) (g : MSym 3 I K)
    (c : V 3 → Matrix R (J × K) ℂ) (h : MSym 3 R I) (A B C : Bind I) :
    masked A B C (atomSig f g c h) =
      atomSig (A.inSym f) (B.inSym g) c (C.outSym h) := by
  funext x ξ η ζ u v
  have aux (a b : ℝ) (x : Arr J) (y : Arr K) :
      outer (a • x) (b • y) = (a * b) • outer x y := by
    funext z
    simp only [outer_apply, Pi.smul_apply, smul_mul_assoc]
    rw [mul_smul_comm, smul_smul]
  simp only [masked, atomSig, Bind.inSym, Bind.outSym, taper, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, aux]
  simp only [Matrix.mulVec_smul, smul_smul]
  rw [mul_comm _ (bufSym _ C.scale _)]

end Atom

/-! ## Binding choices

We specify:
* operators to split the system state into clusters (and damped
  splitters will serve as approximate intertwiners too),
* port intertwiners for the angular divisions: compose splitters with
  the current filter on the port. Include the Galerkin filter as well
  so we can more simply recover the bare quadratic interaction.
-/

def splitter (s : Sys I X) (p : ℝ) (i : X.Cluster) (t : ℝ) : FOp 3 I I :=
  buf 16 p ∘ₗ qt 0 (homCut (s.proj i t)) ∘ₗ buf 16 p

def inBind (s : Sys I X) (N p : ℝ) (F : FOp 3 I I) (i : X.Cluster) (t : ℝ) : Bind I :=
  ⟨p, lpLow (N ^ 2) ∘ₗ F ∘ₗ splitter s p i t, s.proj i t⟩

def outBind (s : Sys I X) (N p : ℝ) (F : FOp 3 I I) (i : X.Cluster) (t : ℝ) : Bind I :=
  ⟨p, splitter s p i t ∘ₗ F ∘ₗ lpLow (N ^ 2), s.proj i t⟩

attribute [irreducible] splitter

/-- Orders of atoms in the equation. -/
inductive Shape : ℝ → ℝ → ℝ → Prop
  | q₀ : Shape (-1) 0 1
  | q₁ : Shape (-1) 1 0
  | q₂ : Shape 0 0 0

omit [Fintype I] in
theorem boxed_sandwich {A B C : FOp 3 I I} (ha : Boxed A) (hb : Boxed B)
    (hc : Boxed C) (v : FVertex I I I) : Boxed (sandwich A B C v) := by
  obtain ⟨_, _, a, _, ha⟩ := ha
  obtain ⟨_, _, b, _, hb⟩ := hb
  obtain ⟨_, _, _, c, hc⟩ := hc
  exact Box.boxed ⟨(((box_cross ha hb).inp.comp _).comp _), hc.out.comp _⟩ (a.prod b) c

theorem splitter_box (s : Sys I X) {p : ℝ} (hp : 1 ≤ p) (i t) :
    OpAnn 64 p (splitter s p i t) := by
  rw [splitter, show (64 : ℝ) = 4 * 16 by norm_num]
  exact ⟨((inSupp_buf (by norm_num) hp).comp _).comp _, (outSupp_buf (by norm_num) hp).comp _⟩

theorem splitter_boxed (s : Sys I X) {p : ℝ} (hp : 1 ≤ p) (i t) :
    Boxed (splitter s p i t) :=
  (splitter_box s hp i t).boxed (finite_ann ..) (finite_ann ..)

theorem quantizes_triad (s : Sys I X) (side : QuadSide) (p q o t : ℝ) (i j k : X.Cluster)
    (A B C : FOp 3 I I) :
    Quantizes (fire ((triad s side p q o i j k).vertex t))
      (masked ⟨p, A, s.proj i t⟩ ⟨q, B, s.proj j t⟩ ⟨o, C, s.proj k t⟩ (s.frozen side t)) := by
  intro a b c
  rw [fire_unit, ← mat, Triad.mat_vertex, triad]
  simp only [cutModal, modalMatrix, Sys.modal]
  rfl

variable [Freq] {p q o : Hy ℝ}

theorem Working.swap (w : Working p q o) : Working q p o :=
  ⟨w.fq, w.fp, w.fo, w.cap.trans (.of_ev_eq (.of_forall (max_comm ..)))⟩

end Division

end Stat.Rf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
