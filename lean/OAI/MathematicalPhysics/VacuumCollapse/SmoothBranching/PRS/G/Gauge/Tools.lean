module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Step
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetTools

/-!
# Compact bands and inheritance of the sketch

For the closed diamond chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
local notation "π" => Real.pi

open TopologicalSpace Cabinet CapWing

variable {X : Type} [TopologicalSpace X] {a : Car X} {r : Raw X}

lemma distant (ha : Prepared a r) (b : Bool) :
    ∃ M, ∀ x (p : V 4), M ≤ rad (sp p) →
      (p ∈ (a.cap b x).area a.R ↔ p ∈ wedge a.R) := by
  obtain ⟨M, hM⟩ := (ha.ready.sweep b).compact.bddAbove_image
    (continuous_rad.comp (continuous_sp.comp continuous_snd)).continuousOn
  obtain ⟨m, hm⟩ := exists_gt M
  refine ⟨m, fun x p hp => ⟨fun h => ?_, Or.inr⟩⟩
  exact h.resolve_left fun hk =>
    (hm.trans_le hp).not_ge (hM ⟨(x,p), hk, rfl⟩)

variable [CompactSpace X]

lemma trunc [Static.API] (ha : Prepared a r) (b : Bool) (M : ℝ) :
    IsCompact {z : X × V 4 | z.2 ∈ (a.cap b z.1).area a.R ∧ rad (sp z.2) ≤ M} := by
  have hR := ha.ready.radius
  have hw : IsCompact {p : V 4 | p ∈ wedge a.R ∧ rad (sp p) ≤ M} := by
    have box := ((isCompact_Icc (a := -3) (b := 0)).prod (isCompact_rad_le (n := 3) M)).image
      (continuous_fst.tx continuous_snd)
    refine box.of_isClosed_subset ((wedge_closed hR).inter
      (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)) ?_
    rintro p ⟨hp, hm⟩
    exact ⟨(p 0, sp p),
      ⟨⟨(height_bounds hR _).1.trans (sub_nonneg.mp hp.2.2.1), hp.2.1⟩, hm⟩, tx_sp p⟩
  have hclosed : IsClosed {z : X × V 4 | rad (sp z.2) ≤ M} :=
    isClosed_le (continuous_rad.comp (continuous_sp.comp continuous_snd)) continuous_const
  convert ((ha.ready.sweep b).compact.inter_right hclosed).union (isCompact_univ.prod hw) using 1
  ext
  simp only [mem_ofPred, area, mem_union, mem_inter_iff, mem_prod, mem_univ, true_and,
    or_and_right]

variable {L L' : Charts X}

lemma Sketch.band [Static.API] [T2Space X] (s : Sketch a L) (ha : Prepared a r)
    (b : Bool) {d : ℝ} (hd : 0 < d) :
    IsCompact {z : X × V 4 | z.2 ∈ (a.cap b z.1).area a.R ∧ d ≤ L b z.1 z.2 0} := by
  obtain ⟨M, hM⟩ := s.small d hd
  have hc := trunc ha b M
  have closed := hc.isClosed.isClosed_le (continuousOn_const (c := d))
    (show ContinuousOn (fun z : X × V 4 => L b z.1 z.2 0) _ from fun z hz =>
      ContinuousAt.continuousWithinAt (tendsto_pi_nhds.mp (s.smooth b _ _ hz.1).ten 0))
  convert hc.of_isClosed_subset closed (fun _ => And.left) using 1
  ext z
  exact ⟨fun h => ⟨⟨h.1, le_of_not_gt fun h' => (hM b _ _ h.1 h'.le).1.not_ge h.2⟩, h.2⟩,
    fun h => ⟨h.1.1, h.2⟩⟩

/-- For transformations of the spatial coordinate fixing a neighborhood of low
times, all that needs to be checked is regularity, nonsingularity, radial test. -/
lemma Sketch.change (s : Sketch a L) (ha : Prepared a r)
    (smooth : ∀ b x p, p ∈ (a.cap b x).area a.R → Through (L' b) x p)
    (inj : ∀ b x p, p ∈ (a.cap b x).area a.R → Function.Injective (fderiv ℝ (L' b x) p))
    (radial : ∀ b x p, p ∈ (a.cap b x).face a.R → p ≠ (a.cap b x).v →
      Radial (a.cap b x).c.Ω (L' b x) p)
    (time : ∀ b x p, L' b x p 0 = L b x p 0)
    (low : ∃ ε > 0, ∀ b x p, p ∈ (a.cap b x).area a.R → L b x p 0 < ε →
      ∀ᶠ z in 𝓝 (x,p), L' b z.1 z.2 = L b z.1 z.2) :
    Sketch a L' := by
  obtain ⟨ε, hε, eq⟩ := low
  have dt b x p (hp : p ∈ (a.cap b x).area a.R) v :
      fderiv ℝ (L' b x) p v 0 = fderiv ℝ (L b x) p v 0 := by
    have e := congrArg (fun g => fderiv ℝ g p) (funext (time b x))
    beta_reduce at e
    rw [fderiv_apply ((smooth _ _ _ hp).cd.differentiableAt (by simp)),
      fderiv_apply ((s.smooth _ _ _ hp).cd.differentiableAt (by simp))] at e
    exact DFunLike.congr_fun e v

  obtain ⟨f, fzero, fbase⟩ := s.seam
  have eq_base b x y :
      ∀ᶠ z in 𝓝 (x, base a.R y), L' b z.1 z.2 = L b z.1 z.2 :=
    eq _ _ _ ((ha.sound b x).base_mem _).1 (by rwa [fbase, tx_zero])

  refine {
    smooth := smooth
    inj := inj
    radial := radial
    temporal := fun b x p hp hs v hv hn =>
      (s.temporal _ _ _ hp hs _ hv hn).trans_eq (dt b x p hp v).symm
    speed := fun b x p hp => (s.speed _ _ _ hp).trans_eq (dt b x p hp _).symm
    time := fun b x p hp => by rw [time]; exact s.time _ _ _ hp
    seam := ⟨f, fzero, fun b x y => (eq_base b x y).self_of_nhds.trans (fbase b x y)⟩
    core := ?_
    flip := ?_
    low := ?_
    small := ?_
    tail := ?_ }
  · intro b
    have h : ∀ᶠ p in 𝓝 0, ∀ x ∈ (univ : Set X), L' b x p = L b x p := by
      rw [← base_origin ha.ready.radius]
      exact isCompact_univ.eventually_forall_of_forall_eventually fun x _ => by
        have t := (continuous_swap.tendsto (base a.R 0, x)).eventually (eq_base b x 0)
        exact t
    exact (h.and (s.core b)).mono fun p hp x => (hp.1 x trivial).trans (hp.2 x)
  · intro x y hy
    obtain ⟨g, hg, ge, he⟩ := s.flip x y hy
    refine ⟨g, hg, ge, ?_⟩
    have tg := hg.tendsto
    rw [ge] at tg
    filter_upwards [he,
      (tendsto_const_nhds.prodMk_nhds tg).eventually (eq_base false x y),
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (eq_base true x y)] with p hp h₁ h₂
    exact ⟨hp.1, hp.2.1, h₁.trans (hp.2.2.trans (congrArg _ h₂.symm))⟩
  · obtain ⟨δ, hδ, low⟩ := s.low
    refine ⟨min ε δ, lt_min hε hδ, fun b x p hp ht => ?_⟩
    rw [time, lt_min_iff] at ht
    have e : L' b x p = _ := (eq _ _ _ hp ht.1).self_of_nhds
    rw [e]
    exact low _ _ _ hp ht.2
  · intro δ hδ
    obtain ⟨M, hM⟩ := s.small (min ε δ) (lt_min hε hδ)
    refine ⟨M, fun b x p hp hm => ?_⟩
    obtain ⟨ht, hr⟩ := hM _ _ _ hp hm
    rw [lt_min_iff] at ht
    have e : L' b x p = _ := (eq _ _ _ hp ht.1).self_of_nhds
    rw [e]
    exact ⟨ht.2, (sub_le_sub_left (min_le_right ε δ) _).trans_lt hr⟩
  · obtain ⟨M, hM⟩ := s.small ε hε
    obtain ⟨N, hN⟩ := s.tail
    choose d hd using distant ha
    obtain ⟨D, hD⟩ := (finite_range d).bddAbove
    refine ⟨max (max M N) D, fun b x p hp hm => ?_⟩
    obtain ⟨hm, hD'⟩ := max_le_iff.mp hm
    obtain ⟨hm, hn⟩ := max_le_iff.mp hm
    have hw := (hd b x p ((hD (mem_range_self b)).trans hD')).mp hp
    have e (i) : L' b i =ᶠ[𝓝 p] L b i := by
      have ha : p ∈ (a.cap b i).area a.R := Or.inr hw
      have h := eq _ _ _ ha (hM _ _ _ ha hm).1
      have t := ((tendsto_const_nhds (x := i)).prodMk_nhds tendsto_id).eventually h
      exact t
    obtain ⟨hend, hall⟩ := hN _ _ _ hp hn
    exact ⟨(e x).self_of_nhds.symm ▸ hend,
      fun i => (e x).trans ((hall i).trans (e i).symm)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge
