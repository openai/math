module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Free
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Dense
import OAI.NumberTheory.Langlands.Surplus
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.Mark.Exists
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.BlochKato.Ambient.RegisterObjective
import Mathlib.Tactic.LinearCombination

/-!
# Preservation of proximal outputs on pure stabilized degrees
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cart

open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F] (C : Cart F)
  {A : Lab finiteKit}


private theorem center_prox {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (g : Concave (Score2 L))
    (h : ∀ a : ℝ, Score2.constant a ∈ g.dom ∧ g (Score2.constant a) = 0)
    {t : ℝ} (ht : 0 < t) (x : Centered L) :
    g.prox t x.val ∈ Set.range Centered.val := by
  let y := g.prox t x.val
  refine ⟨⟨y, ?_⟩, rfl⟩
  have d (z : Score2 L) a : dist z (.constant a)^2 =
      dist z 0 ^ 2 + dist (Score2.constant (L := L) a) 0 ^ 2 - 2 * (a * z.mean) := by
    rw [dist_sq_eq]
    simp [Score2.pairing_eq, mul_comm]
  by_contra hn
  let R := dist x.val 0 ^ 2 + 2*t*(g y)
  let a := -(R+1)/(2*y.mean)
  have e : a * y.mean = -(R+1)/2 := by unfold a; field_simp
  have m := g.gap' ht x.val (h a).1
  rw [d, d x.val, x.mean_zero, (h a).2, e] at m
  dsimp [R, y] at m
  suffices (1:ℝ) ≤ 0 by linarith only [this]
  linear_combination m + sq_nonneg (dist x.val y) + sq_nonneg (dist y 0)

namespace Valid

variable {C} (h : C.Valid)
include h

variable [Fam.BasicAPI] [Fam.AxisAPI] [Fam.RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private theorem ext (i : Bool) (z : Score2 C.Ext) :
    C.hom.mapScore2 z ∈ (F.free.pot i).dom ∧ F.free.pot i (C.hom.mapScore2 z) = 0 := by
  have := h.sound
  exact ⟨(C.ext.free_slope C.exact h.localized i z).mem, C.ext.free_zero C.exact h.localized i z⟩

theorem free_line (i : Bool) (s) (a) :
    (C.amb.line s a).val ∈ (F.free.pot i).dom ∧ F.free.pot i (C.amb.line s a).val = 0 :=
  h.ext i (C.heat.line s a).val

private theorem constant (i : Bool) (a) :
    Score2.constant a ∈ (F.free.pot i).dom ∧ F.free.pot i (Score2.constant a) = 0 := by
  have e : C.hom.mapScore2 (.constant a) = .constant a :=
    Score2.toScore_injective (C.hom.mapScore_constant a)
  simpa only [e] using h.ext i (Score2.constant a)

variable [Fam.SweepAPI] [StabilizeAPI]

theorem drawback (i : Bool) : C.Drawback i (C.free.side i A) := by
  have := h.sound
  obtain ⟨p, _⟩ := Place.exists_disjoint A Local.empty
  have hz : C.draw p 0 ∈ (F.free.pot i).dom := by
    rw [h.draw_zero]
    exact (h.constant i 0).1
  let g := (F.free.pot i).comap (h.isometry_draw p) ⟨0,hz⟩
  have hg : C.Drawback i g := by
    constructor <;> intro q x <;> obtain ⟨c,hc⟩ := p.exists_sends q <;> rw [← h.draw_sends hc]

    · exact (F.free_circuit_mem ..).symm
    · exact (F.free_circuit ..).symm
  cases i <;> exact Concave.pickAt_spec 0 ⟨g,hz,hg⟩

private theorem exactOn_aux (i : Bool) {p : Place A} {w} (hw : C.Correction p w)
    (g : Concave (Score2 F.Generic)) (hd : g.dom = (F.free.pot i).dom)
    (he : ∀ z, g z = F.free.pot i z + w z)
    (f : Concave (State C.X A))
    (hf : ∀ x, x ∈ f.dom ↔ C.draw p x ∈ g.dom) (hv : ∀ x, f x = g (C.draw p x)) :
    f.ExactOn g (C.draw p) := by
  have := h.sound
  have const a : Score2.constant a ∈ g.dom ∧ g (Score2.constant a) = 0 := by
    rw [hd, he, hw.constant, add_zero]
    exact h.constant i a
  let k := g.comap Centered.isometry_val ⟨0, (const 0).1⟩
  have hk : k.ExactOn g Centered.val :=
    Concave.exactOn_of_mem Centered.isometry_val (fun _ => Iff.rfl) (fun _ _ => rfl)
      (fun _ ht => center_prox _ const ht)
  have stable : C.amb.Stable p.wires k := by
    constructor
    · intro σ hσ x
      change x.val ∈ g.dom →
        σ • x.val ∈ g.dom ∧ g (σ • x.val) = g x.val
      rw [hd, he, he, F.free_sym, F.free_sym_mem, hw.sym σ hσ]
      exact fun hx => ⟨hx,rfl⟩
    · intro c hc x
      change x.val ∈ g.dom →
        c • x.val ∈ g.dom ∧ g (c • x.val) = g x.val
      rw [hd, he, he, F.free_circuit, F.free_circuit_mem, hw.circuit c hc]
      exact fun hx => ⟨hx,rfl⟩
    · intro a
      change (C.amb.line _ a).val ∈ g.dom
      rw [hd]
      exact (h.free_line ..).1

    · refine ⟨0, fun a => ?_⟩
      change 0 ≤ g (C.amb.line _ a).val + g (C.amb.line _ _).val
      rw [he, he, (h.free_line ..).2, (h.free_line ..).2, zero_add, zero_add, hw.line]
  have hp : f.ExactOn k (C.eval p) :=
    h.stab.exactOn h.amb stable hf (fun x _ => hv x)
  exact ⟨h.isometry_draw _, fun ht x => (hp.M ht x).trans (hk.M ht _)⟩

theorem free_exactOn (i : Bool) (p : Place A) :
    (C.free.side i A).ExactOn (F.free.pot i) (C.draw p) :=
  h.exactOn_aux i (.zero ..) _ rfl (fun _ => (add_zero _).symm) _
    ((h.drawback i).mem p) ((h.drawback i).eq p)

theorem free_perturb (i : Bool) {p : Place A} {w} (hw : C.Correction p w)
    (hc : GeoConcaveOn (F.free.pot i).dom (fun x => F.free.pot i x + w x)) :
    ((C.free.side i A).perturb (w ∘ C.draw p)).ExactOn ((F.free.pot i).perturb w) (C.draw p) :=
  h.exactOn_aux i hw ((F.free.pot i).perturb w) rfl
    ((F.free.pot i).perturb_apply hw.continuous hc) ((C.free.side i A).perturb (w ∘ C.draw p))
    ((h.drawback i).mem p) fun x => by
      have e := h.isometry_draw p
      rw [Concave.perturb_apply _ (hw.continuous.comp e.continuous)
        ((h.drawback i).concave e hc), Concave.perturb_apply _ hw.continuous hc,
        (h.drawback i).eq p]
      rfl


omit [Fam.BasicAPI] [Fam.AxisAPI] [Fam.RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] in
private theorem draw_pad (p : Place A) {D : Lab finiteKit} (q : Place D) (d) (x) :
    C.draw (p.prod q d) (x ⊗ₑ 0) = C.draw p x := by
  rw [h.draw_tens, h.draw_zero, add_zero]

private theorem free_side (i) : (C.free.side i).Law := by
  have := h.sound
  have hd (A : Lab finiteKit) := h.drawback (A := A) i
  constructor
  · intro A x hx
    obtain ⟨p,_⟩ := Place.exists_disjoint A Local.empty
    rw [(hd _).eq p]
    exact F.free_nonpos _ (((hd _).mem p x).mp hx)
  · intro A t
    obtain ⟨p,_⟩ := Place.exists_disjoint A Local.empty
    rw [(hd _).mem p, (hd _).eq p, h.draw_anchor]
    exact h.free_line ..
  · intro A D e x hx
    obtain ⟨q,_⟩ := Place.exists_disjoint D Local.empty
    rw [(hd _).mem q, (hd _).eq q, h.draw_push, ← (hd _).mem, ← (hd _).eq]
    exact ⟨hx,rfl⟩
  · intro A x r hx hr
    obtain ⟨p,_⟩ := Place.exists_disjoint A Local.empty
    rw [(hd _).mem p, (hd _).eq p, (hd _).eq p x, h.draw_dilate]
    exact ⟨F.free.dilate_mem _ (((hd _).mem p x).mp hx) hr, F.free.pot_dilate _ _ hr⟩
  · intro A D x hx
    obtain ⟨p,_⟩ := Place.exists_disjoint A Local.empty
    obtain ⟨q,d⟩ := Place.exists_disjoint D (Local.of_finite p.finite)
    rw [(hd (A.prod D)).mem (p.prod q d.symm), (hd (A.prod D)).eq (p.prod q d.symm),
      h.draw_pad, ← (hd _).mem, ← (hd _).eq]
    exact ⟨hx,le_rfl⟩

theorem free_pair (p : Place A) :
    (C.free A).ExactOn F.free.pair (C.draw p) :=
  ⟨h.free_exactOn false p, h.free_exactOn true p⟩

private theorem free_pad : (C.free.mix 1 1).PadM := by
  intro A D x t ht
  obtain ⟨p,_⟩ := Place.exists_disjoint A Local.empty
  obtain ⟨q,d⟩ := Place.exists_disjoint D (Local.of_finite p.finite)
  exact (((h.free_pair (A := A.prod D) (p.prod q d.symm)).mix 1 1).M ht _).trans
    ((congrArg _ (h.draw_pad ..)).trans (((h.free_pair p).mix 1 1).M ht _).symm)

open _root_.Filter _root_.Topology in
private theorem free_dense (A) : Dense (C.free A).dom := by
  have := h.sound
  intro x
  obtain ⟨p,_⟩ := Place.exists_disjoint A Local.empty
  let f := (C.free A).mix 1 1
  let g := F.free.pair.mix 1 1
  have hh : f.ExactOn g (C.draw p) := (h.free_pair p).mix 1 1
  have hd : Dense g.dom := F.free.dense_pair
  have ht : Tendsto (fun t => f.prox t x) (𝓝[>] 0) (𝓝 x) := by
    apply hh.iso.isEmbedding.tendsto_nhds_iff.mpr
    refine (g.tendsto_prox_zero_of_closure (hd (C.draw p x))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hh.prox ht x).symm
  exact isClosed_closure.mem_of_tendsto ht
    (eventually_mem_nhdsWithin.mono fun _ ht => subset_closure (f.prox_mem ht x))

variable [Fam.ReserveAPI]

private theorem free_reserve (A) : (C.free A).HasReserve 0 := by
  have := h.sound
  obtain ⟨p,_⟩ := Place.exists_disjoint A Local.empty
  apply (h.free_pair p).hasReserve
  have hc := F.ax.chi_free
  have hfin : F.free.FiniteChi := by rw [Fam.Model.FiniteChi, hc]; simp
  simpa only [hc, EReal.toReal_zero] using Fam.Model.hasReserve_chi hfin

private theorem extract_slope (p : Place A) {x s}
    (hx : ((C.free A).mix 1 1).SlopeLe x s) (i : Bool) :
    (F.free.pot i).SlopeLe (C.draw p x) s := by
  have hl (t : ℝ) (ht : 0 < t) :
      t^2 * 0 ≤ (C.free A).surplus (t*1) (t*1) x := by
    simpa using h.free_reserve A ht ht x
  obtain ⟨hh, hv⟩ := DegreePair.slopeLe_of_mix one_pos one_pos hl hx
  simp only [mul_zero, sub_zero, Real.sqrt_sq hx.nonneg, div_one] at hh hv
  apply (h.free_exactOn i p).slopeLe.mp
  cases i
  · exact hh
  · exact hv

private theorem free_regular : (C.free.mix 1 1).RegularAdds := by
  refine ⟨2, by norm_num, ?_⟩
  intro A D x y s t hx hy
  obtain ⟨p,_⟩ := Place.exists_disjoint A Local.empty
  obtain ⟨q,d⟩ := Place.exists_disjoint D (Local.of_finite p.finite)
  have sx := h.extract_slope p hx
  have sy := h.extract_slope q hy
  have ha : Apart (C.draw p x) (C.draw q y) :=
    ⟨_, _, Local.of_finite p.finite, Local.of_finite q.finite,

      (h.draw_on p x).2.1, (h.draw_on q y).2.1, d.symm⟩
  have ht := h.sweep.tensor ha (fun i => ⟨_,sx i⟩) (fun i => ⟨_,sy i⟩)
  let z := C.draw p x + C.draw q y
  have hs : (F.free.pair.mix 1 1).SlopeLe z (2*(s+t)) := by
    have hu i := (ht i).2 (sx i) (sy i)
    refine (F.free.pair.mix_slopeLe one_pos one_pos (hu false) (hu true)).mono ?_
    have hs := hx.nonneg
    have ht := hy.nonneg
    have : Real.sqrt (s^2 + t^2) ≤ s+t := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith only [mul_nonneg hs ht]⟩
    linarith only [this]
  have e := (h.free_pair (A := A.prod D) (p.prod q d.symm)).mix 1 1
  have hs' := (e.slopeLe (x := x ⊗ₑ y) (s := 2*(s+t))).mpr (by rw [h.draw_tens]; exact hs)
  refine ⟨hs', ?_⟩
  change (C.free _).mix 1 1 _ = (C.free _).mix 1 1 x + (C.free _).mix 1 1 y
  rw [e.eq hs'.mem, ((h.free_pair p).mix 1 1).eq hx.mem, ((h.free_pair q).mix 1 1).eq hy.mem,
    h.draw_tens]
  simp only [DegreePair.mix_apply _ one_pos one_pos, one_mul]
  exact (congrArg₂ (· + ·) (ht false).1 (ht true).1).trans (add_add_add_comm ..)

private theorem free_facts : C.FreeFacts where
  draw _ i := h.drawback i
  law := ⟨h.free_side false, h.free_side true, h.free_pad, h.free_regular, h.free_dense, h.free_reserve⟩
  exactOn i := h.free_exactOn i
  perturb i := h.free_perturb i

end Valid

theorem freeAPI_of
    [Fam.BasicAPI] [Fam.AxisAPI] [Fam.RRAPI] [Fam.ReserveAPI]
    [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
    [Fam.SweepAPI] [StabilizeAPI] :
    FreeAPI where
  facts := fun h => Valid.free_facts h

end OAI.NumberTheory.Langlands.BlochKato.Cart
