module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Mild
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.NearlyInternal.AsymptoticHomotopy
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.AsymptoticField.Saturation
import OAI.Analysis.AsymptoticField.VectorRepresentatives


open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.VectorCalculus
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ChronologicalExpansion
open Analysis.AsymptoticField Set Function CascadeTransport CapsuleExposure ParabolicEvolution
open Metric
open scoped FastVector ContDiff
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Galley

/-! ## The value-and-derivatives test -/

abbrev VF := R3 → R3

/-- Values match. -/
def Reads (F : RepresentativeSequence VF) (f : Plume) : Prop :=
  ∀ ⦃x v⦄, VRep v x → VRep (fun i => F i (v i)) (f x)

/-- Smooth representative; values match and tame, thus derivatives match too. -/
def Paper (F : RepresentativeSequence VF) (f : Plume) : Prop :=
  SMRep F (fun x : CEu 3 => CEu.ofVc (f x.toVc))

section
variable {F : RepresentativeSequence VF} {f : Plume}

lemma Paper.reads (h : Paper F f) : Reads F f :=
  fun _ _ hx => h.repOn trivial hx

lemma Paper.reg (h : Paper F f) : Regular f :=
  CEu.toVc_smooth.regOn.after (h.regOn.after CEu.ofVc_smooth.regOn)

lemma Paper.closed (h : Paper F f)
    (hd : Ev i, coordDivergence (F i) = 0) (x) :
    cdiv univ f x = 0 := by
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  have he := (h.coordDivergence isOpen_univ).repOn (mem_univ (CEu.ofVc x)) hx
  exact (he.congr (hd.mono fun _ hi => congrFun hi _)).eq Represents.zero

variable {a : ℝ}

lemma Paper.jet (h : Paper F f) {x v} (hx : VRep v x) (σ) :
    JetBound pitch f x (Real.exp a) ↔
      ∀ k : ℕ, ∀ b, a < b → Ev i, JetBoundAt k σ 1 (F i) (v i) (scalePower b i) := by
  have hr := SMRepOn.cjet_iff_jetAt h (a := a) (r := 0) isOpen_univ (mem_univ (CEu.ofVc x)) hx σ
  simp only [Real.exp_zero, scalePower_zero, Pi.one_apply] at hr
  rw [← hr]
  exact ⟨fun j => ⟨h.regOn.regAt Filter.univ_mem, j.bound⟩,
    fun j => ⟨h.reg.regAt Filter.univ_mem, j.bound⟩⟩

/-- Jet price through all orders. -/
def Flat (F : RepresentativeSequence VF) (σ a : ℝ) : Prop :=
  ∀ k : ℕ, ∀ b, a < b → Ev i, JetBoundOn k σ 1 (F i) univ (scalePower b i)

variable {σ : ℝ}

-- Flat prices readily imply tameness; invoke generic smooth descent.
lemma Flat.paper (hf : Flat F σ a) (h : Reads F f) : Paper F f := by
  obtain ⟨_, hg, _⟩ := jetNorm_descend (CEu 3) (CEu 3) (g := F) (σ := σ) (a := a + 1) (r := 0)
    (fun k => by
      simpa using (hf k _ (lt_add_one a)).mono fun _ hi => fun x => hi x trivial)
  exact ⟨hg.tameOn, fun _ _ _ hx => h hx⟩

lemma Paper.soft (h : Paper F f) (hf : Flat F σ a) : Soft univ f := by
  refine ⟨h.reg, Real.exp a, fun x _ => ?_⟩
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  exact (h.jet hx σ).mpr fun k b hb => (hf k b hb).mono fun _ hi => hi _ trivial

/-- If raw support has moderate radius, get the global raw jet
price from the wick jet price by jet correspondence. -/
lemma Paper.flat (h : Paper F f) {r : RepresentativeSequence ℝ} (hr : PolyGrowth r)
    (hs : Ev i, support (F i) ⊆ closedBall 0 (r i))
    (hb : ∀ x, JetBound pitch f x (Real.exp a)) (σ) :
    Flat F σ a := by
  intro k b hba
  refine holds_all.mpr fun v => holds_imp.mpr fun _ => ?_
  by_cases hmem : Ev i, v i ∈ closedBall 0 (r i)
  · have hg : PolyGrowth v := hr.mono (hmem.mono fun _ hi =>
      (mem_closedBall_zero_iff.mp hi).trans (le_abs_self _))
    obtain ⟨x, hx⟩ := VRep.of_poly hg
    exact (h.jet hx σ).mp (hb x) k b hba
  · have hout := holds_not.mpr hmem
    internal i
    exact (JetBoundAt.zero.weaken (scalePower_pos ..).le).congr (notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hout (closure_minimal hs isClosed_closedBall h)))

end

/-! ## Reading off packet fields -/

variable [p : Params]

omit [Scale] in
lemma power_lt (d : Dock) : 0.25 * p.S 146 < outlay d :=
  mul_lt_mul_of_pos_right (by cases d <;> norm_num [Dock.power]) (p.S_pos _)

omit [Scale] in
lemma outlay_pos (d : Dock) : 0 < outlay d :=
  (mul_pos (by norm_num) (p.S_pos _)).trans (power_lt d)

lemma radius_pos (d : Dock) (i) : 0 < radius d i := by rw [dock_radius_eq]; exact scalePower_pos ..

lemma radius_high (d : Dock) (c : ℝ) : Ev i, c ≤ radius d i := by
  rw [dock_radius_eq]; exact holds_le_scalePower (outlay_pos d) c

lemma radius_represents (d : Dock) : Represents (radius d) (cpowN (outlay d)) := by
  rw [dock_radius_eq]
  exact represents_cpowN _

private lemma tight_lt_half (d : Dock) {x : AsymptoticVector3} (ht : x ∈ tight) :
    clen x < cpowN (outlay d) / 2 := by
  by_contra! h
  have hn := norm_mono (half_pos (cpowN_pos _)).le h
  rw [norm_div, norm_cpowN, norm_ofNat_col, div_one, norm_clen] at hn
  exact (Real.exp_lt_exp.mpr (power_lt d)).not_ge (hn.trans ht)

lemma inner_half (d : Dock) {x v} (hx : VRep v x) (ht : x ∈ tight) :
    Ev i, ‖v i‖ < radius d i / 2 := by
  have two : Represents (fun _ => (2 : ℝ)) (2 : 𝓡) := Represents.natCast 2
  exact hx.clen.lt ((radius_represents d).div two (by norm_num)) (tight_lt_half d ht)

variable {d : Dock}

/-- Through every order at one price. -/
def Paid (a : ℝ) (X : ∀ i, Raw.Parcel d i) :=
  ∀ k, (fun i => (X i).atOrder k) ≼ scalePower a

variable {X : ∀ i, Raw.Parcel d i} {a : ℝ}

lemma paid_iff_flat : Paid a X ↔ Flat (fun i => X i) 1 a := by
  constructor
  · intro h k b hb
    exact ((h k).lt_scalePower hb).mono fun _ hi => (Sm.norm_le_iff _).mp hi.le
  · intro h k
    exact growth_iff_le_scalePower.mpr fun b hb =>
      (h k b hb).mono fun _ hi => (Sm.norm_le_iff _).mpr hi

lemma paid_of_paper {f : Plume} (h : Paper (fun i => X i) f)
    (hb : ∀ x, JetBound pitch f x (Real.exp a)) :
    Paid a X :=
  paid_iff_flat.mpr <| h.flat (dock_radius_poly d)
    (holds_of_all fun _ => Pkt.support_subset _) hb 1

lemma Paid.exists_represents (h : Paid a X) : ∃ x : Parcel d, Represents X x :=
  poly_iff_represents.mp (h grade).polyGrowth

variable {x : Parcel d}

lemma Paid.paper (h : Paid a X) (hx : Represents X x) :
    Paper (fun i => X i) (printField x) :=
  (paid_iff_flat.mp h).paper fun _ _ hv => printField_represents hx hv

/-- With all-order prices, only check values to certify packet lift. -/
lemma Paid.payload (h : Paid a X) (hx : Represents X x) {f : Plume}
    (ho : ∀ ⦃v⦄, v ∉ tight → f v = 0)
    (hr : Reads (fun i => X i) f) :
    Gazette x ∧ printField x = f := by
  have he : printField x = f := by
    funext v
    obtain ⟨_, hv⟩ := VRep.exists_rep v
    exact (printField_represents hx hv).eq (hr hv)
  exact ⟨⟨⟨X, hx, a, h⟩, he.symm ▸ ho⟩, he⟩

/-! ## Surjectivity

Get raw smooth compact solenoidal lift (`exists_packet_ball`), including
its curl-homotopy provenance. Even the correction has a through-all-orders
jet bound; so this lift is representative even through derivatives, and
the actual jet price thus comes just from wick price.
-/

omit [Params] in
lemma scaled {x : RepresentativeSequence ℝ} {a : ℝ} (h : x ≼ scalePower a) (C : ℝ) :
    (fun i => C * x i) ≼ scalePower a := by
  rw [← one_mul (scalePower a)]
  exact (Growth.const C).mul h

lemma loose {f : Plume} (h : WickBound f a) : WickBound f (Real.exp a) :=
  h.mono ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

variable {f : Plume}

private lemma Flat.packet {F} (h : Flat F 2 a) (d : Dock) :
    Flat (fun i => curl (bogCurl 0 (radius d i) (F i))) 2 (outlay d + (a + 1)) := by
  intro k b hb
  have hin := h (k + 1) _ (lt_add_one a)
  have hw := radius_high d Bog.totalCost
  have gr : radius d ≼ scalePower (outlay d) := by rw [dock_radius_eq]; exact Growth.refl _
  have hout := (scaled ((scaled gr Bog.totalCost).mul_scalePower (Growth.refl _))
    (3 * pdCost k 2 1)).lt_scalePower hb
  internal i
  have hj := (Bog.bogCurl_est ℝ 0 (radius_pos d i)).jetOn le_rfl zero_le_one
    ((one_le_div Bog.totalCost_pos).mpr hw)
    (hin.subset (subset_univ _))
  exact (hj.curl zero_lt_one).weaken ((le_abs_self _).trans hout.le)

/-- Lift to a packet of the right price with matching field. -/
lemma recovery (hf : Wick f) (hb : WickBound f (Real.exp a)) (d : Dock) :
    ∃ X : ∀ i, Raw.Parcel d i, Paid a X ∧ Reads (fun i => X i) f := by
  have hr := cpowN_pos (outlay d)
  obtain ⟨F, hF, hs, he, hc⟩ :=
    NearlyInternal.RegOn.exists_packet_ball hf.reg hr (radius_represents d)
    (fun _ h => hf.out fun ht => h.not_ge
      ((tight_lt_half d ht).trans (half_lt_self hr)).le) (funext hf.closed)
  let G i := curl (bogCurl 0 (radius d i) (F i))
  -- G already matches f as values. For derivatives: F has flat prices
  -- by compact support; then G has flat prices by homotopy estimates.
  have hp : Paper G f :=
    ((Paper.flat hF (dock_radius_poly d) hs (hf.jet_all hb) 2).packet d).paper
      (fun _ _ h => he trivial h)
  obtain ⟨X, hx⟩ : ∃ X : ∀ i, Raw.Parcel d i, Ev i, ⇑(X i) = G i := by
    rw [← holds_exists_dep (P := fun i (x : Raw.Parcel d i) => ⇑x = G i)]
    refine hc.mono fun i h => ?_
    have kc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) h.2.1
    exact ⟨Pkt.mk (Sm.mk _ (fun k => contDiff_bc (contDiff_infty.mp h.1 k) kc)) h.2.2 h.2.1, rfl⟩
  have hp' : Paper (fun i => X i) f := hp.congr_represents fun _ _ _ _ =>
    hx.mono fun _ hi => Filter.EventuallyEq.of_eq hi
  exact ⟨X, paid_of_paper hp' (hf.jet_all hb), hp'.reads⟩

end Galley

/-! ## Isometry -/

variable [Params] {d : Dock}
open Galley
open RegularStages
open scoped FastMatrix

lemma Gazette.wick {x : Parcel d} (hx : Gazette x) : Wick (printField x) := by
  obtain ⟨Y, hy, a, ha⟩ := hx.fine
  have hp := Paid.paper ha hy
  exact ⟨hp.soft (paid_iff_flat.mp ha), hx.out,
    hp.closed (holds_of_all fun _ => Pkt.divg_eq_zero _)⟩

lemma Gazette.norm_bound {x : Parcel d} (hx : Gazette x) {B} (hb : WickBound (printField x) B) :
    ‖x‖ ≤ B := by
  obtain ⟨Y, hy, a, ha⟩ := hx.fine
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨b, rfl⟩ : ∃ b, Real.exp b = c := ⟨_, Real.exp_log (hb.nonneg.trans_lt hc)⟩
  exact hy.norm_le_exp_iff.mpr <| paid_of_paper (Paid.paper ha hy)
    (hx.wick.jet_all (hb.mono hc.le)) grade

/-- Reading off values is isometric. -/
lemma Gazette.bound_iff {x : Parcel d} (h : Gazette x) {B} :
    WickBound (printField x) B ↔ ‖x‖ ≤ B :=
  ⟨h.norm_bound, fun hb u _ => (printField_le x u).trans hb⟩

lemma Gazette.ext {x : Parcel d} (hx : Gazette x) {y : Parcel d} (hy : Gazette y)
    (he : printField x = printField y) : x = y := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp ((hx.sub hy).norm_bound ?_))
  rw [printField_sub, he, sub_self]
  exact WickBound.zero le_rfl

/-- Surjectivity onto wicks. -/
lemma Wick.wrap_spec {f} (hf : Wick f) (d : Dock) :
    Gazette (wrap d f) ∧ printField (wrap d f) = f := by
  refine @Classical.epsilon_spec _ (fun x => Gazette x ∧ printField x = f) ?_
  obtain ⟨b, hb⟩ := hf.air.exists_wickBound
  obtain ⟨X, hp, hr⟩ := recovery hf (loose hb) d
  obtain ⟨x, hx⟩ := hp.exists_represents
  exact ⟨x, hp.payload hx hf.out hr⟩

lemma Wick.gazette_wrap {f} (h : Wick f) (d) : Gazette (wrap d f) :=
  (h.wrap_spec d).1

lemma Wick.print_wrap {f} (h : Wick f) (d) : printField (wrap d f) = f :=
  (h.wrap_spec d).2

lemma Wick.norm_wrap_le {f} (h : Wick f) (d) {B} : ‖wrap d f‖ ≤ B ↔ WickBound f B := by
  rw [← (h.gazette_wrap d).bound_iff, h.print_wrap]

lemma Gazette.wrap_print {x : Parcel d} (h : Gazette x) : wrap d (printField x) = x :=
  (h.wick.gazette_wrap d).ext h (h.wick.print_wrap d)

lemma wrap_zero : wrap d 0 = 0 :=
  printField_zero (d := d) ▸ Gazette.zero.wrap_print

lemma Wick.wrap_add {f g} (h : Wick f) (k : Wick g) (d) :
    wrap d (f + g) = wrap d f + wrap d g := by
  have eq := ((h.gazette_wrap d).add (k.gazette_wrap d)).wrap_print
  rwa [printField_add, h.print_wrap, k.print_wrap] at eq

lemma Wick.wrap_smul {f} (h : Wick f) (a : 𝓡) (d) :
    wrap d (a • f) = a • wrap d f := by
  have eq := ((h.gazette_wrap d).smul a).wrap_print
  rwa [printField_smul, h.print_wrap] at eq

lemma Journal.lit {x : Dot (Parcel d)} (h : Journal x) : Lit (publish x) :=
  ⟨h.1.wick, h.2.wick⟩

lemma Journal.price_iff {x : Dot (Parcel d)} (h : Journal x) {w B} (hw : 0 < w) :
    Price w (publish x) B ↔ dm w x ≤ B := by
  rw [price_pair_iff hw, dm_le_iff hw]
  exact and_congr h.1.bound_iff h.2.bound_iff

lemma Lit.journal_issue {X} (h : Lit X) (d) : Journal (issue d X) :=
  ⟨h.stem.gazette_wrap d, h.tip.gazette_wrap d⟩

lemma Lit.publish_issue {X} (h : Lit X) (d) : publish (issue d X) = X := by
  unfold publish issue; rw [h.stem.print_wrap, h.tip.print_wrap]

lemma Journal.issue_publish {x : Dot (Parcel d)} (h : Journal x) : issue d (publish x) = x :=
  Prod.ext h.1.wrap_print h.2.wrap_print

lemma Lit.dm_issue_le {X} (h : Lit X) (d) {w B} (hw : 0 < w) :
    dm w (issue d X) ≤ B ↔ Price w X B := by
  rw [← (h.journal_issue d).price_iff hw, h.publish_issue]

lemma Lit.issue_add {X Y} (h : Lit X) (k : Lit Y) (d) :
    issue d (X + Y) = issue d X + issue d Y :=
  Prod.ext (h.stem.wrap_add k.stem d) (h.tip.wrap_add k.tip d)

lemma Lit.issue_smul {X} (h : Lit X) (a : 𝓡) (d) :
    issue d (a • X) = a • issue d X :=
  Prod.ext (h.stem.wrap_smul a d) (h.tip.wrap_smul a d)

/-! ## Joint NI including inverse -/

variable {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀] {S : Set α}

/-- Choose packets internally by all-order prices and value tests.
For each family member there's such a lift with uniform price.
Thus one internal selector meeting those tests will do
on any representative of any family member (by packet uniqueness). -/
lemma WickFamily.ni_wrap {f : α → Plume} (h : WickFamily f S) (d : Dock) :
    NearlyInternalOn (fun i => wrap d (f i)) S := by
  obtain ⟨a, hb⟩ := h.bound
  obtain ⟨G, hG⟩ := h.ni
  let F i u (x : R3) : R3 := WithLp.toLp 2 (G i (u, x.ofLp))
  let R (u : ∀ i, α₀ i) (X : ∀ i, Raw.Parcel d i) :=
    Paid a X ∧ ∀ v : RepresentativeSequence R3, PolyGrowth v →
      Rapid (fun i => X i (v i) - F i (u i) (v i))
  obtain ⟨s, hs⟩ := NClosed.selection (R := R) (by unfold R Paid; ns_closed)
  refine ⟨s, fun u x hx hu => ?_⟩
  have hw := h.wick hx
  have hr : Reads (fun i => F i (u i)) (f x) :=
    fun _ _ hv => hG ⟨hx, trivial⟩ (hu.prod hv)
  obtain ⟨X, hp, hrx⟩ := recovery hw (loose (hb x hx)) d
  have hX : R u X := by
    refine ⟨hp, fun v hv => ?_⟩
    obtain ⟨_, hv'⟩ := VRep.of_poly hv
    exact ((hrx hv').eq_iff (hr hv')).mp rfl
  obtain ⟨hp', ht⟩ := hs u X hX
  obtain ⟨y, hy⟩ := hp'.exists_represents
  obtain ⟨hg, he⟩ := hp'.payload hy hw.out fun _ _ hv =>
    (hr hv).congr_rapid (ht _ hv.rep.poly)
  dsimp only
  rwa [← he, hg.wrap_print]

lemma Lantern.ni_issue {X : α → Flame} (h : Lantern X S) (d) :
    NearlyInternalOn (fun i => issue d (X i)) S :=
  (h.stem.ni_wrap d).prod (h.tip.ni_wrap d)

lemma WickFamily.printField {x : α → Parcel d} {B}
    (hx : NearlyInternalOn x S) (hg : ∀ i ∈ S, Gazette (x i)) (hb : ∀ i ∈ S, ‖x i‖ ≤ B) :
    WickFamily (fun i => printField (x i)) S where
  wick i hi := (hg i hi).wick
  bound := ⟨B, fun i hi => (hg i hi).bound_iff.mpr (hb i hi)⟩
  ni := ni_two (g := peek) peek_ni ((Pkt.tracks_view le_rfl).ni.after
    (hx.comp NearlyInternalOn.id.fst fun _ hp => hp.1)) NearlyInternalOn.id.snd

lemma Lantern.publish {x : α → Dot (Parcel d)} {B}
    (hx : NearlyInternalOn x S) (hg : ∀ i ∈ S, Journal (x i)) (hb : ∀ i ∈ S, ‖x i‖ ≤ B) :
    Lantern (fun i => publish (x i)) S :=
  (WickFamily.printField hx.fst (fun i hi => (hg i hi).1)
    (fun i hi => (le_max_left ..).trans (hb i hi))).light
    (WickFamily.printField hx.snd (fun i hi => (hg i hi).2)
      (fun i hi => (le_max_right ..).trans (hb i hi)))

end StableCascade.ChronologicalExpansion

end

end OAI.MathematicalPhysics.NavierStokes
