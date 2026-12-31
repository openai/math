module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork.Bend
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Book binding

Putting coordinates on a whole block of news: chosen linear markers
and, if needed, the flattening for angular energy. Also extend the
pages smoothly beyond the block; this is convenient when feeding them to
the pulse construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter SNews
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

variable {q : ℕ} {m : Mode} {T : SNews →L[ℝ] V q}
variable {x : Param → SNews} {φ : SNews} {a b : ℝ}
variable {F G : SNews → SNews} {U W : Set SNews}

/-- The bump in the final chart is smooth (test on plots), with a fixed
support window. This suffices for continuity in the late topology. -/
private lemma bump_control {C : NewsBook}
    (hU : IsOpen U) (hz : (0 : SNews) ∈ U)
    (hm : NewsMapOn (Function.uncurry C.f) (U ×ˢ univ))
    (late : ∀ h ∈ U, ∀ z, C.f h z - (C.f 0 z + h) ∈ window (Icc b a)) :
    (∀ h ∈ U, PulseFamily univ (C.bump h)) ∧
    ∀ h ∈ U, ∀ s, Tendsto s atTop (𝓝 h) →
      Faint a (fun i => C.bump (s i) - C.bump h) := by
  let r h z := C.f h z - (C.f 0 z + h)
  -- Test convergence along smooth curves.
  have tends {h} (hh : h ∈ U) (z : Param) {p} (hp : p ∈ NP.cyl) :
      TendsCAt ∞ (𝓝 h) (fun n => Function.uncurry (C.bump n))
        (Function.uncurry (C.bump h)) (z, p) := by
    refine tends_via_curve ?_
    rintro c hc rfl
    let D := (c ⁻¹' U) ×ˢ (univ : Set Param)
    have hD : IsOpen D :=
      (hU.preimage (continuousOn_univ.mp hc.continuousOn)).prod isOpen_univ
    have u : PlotOn (fun t => c t.1) D := hc.comp contDiffOn_fst (mapsTo_univ ..)
    have v : PlotOn (fun t => r (c t.1) t.2) D :=
      (hm.plots hD u contDiffOn_snd fun _ ht => ht).sub
        ((hm.plots hD (.const 0) contDiffOn_snd fun _ _ => ⟨hz, trivial⟩).add u)
    have ne : sp p ≠ 0 := fun e =>
      zero_ne_one ((show rad (sp p) = 0 by rw [e, rad_zero]).symm.trans hp)
    have cd := v.cd hD (show (0, z) ∈ D from ⟨hh, trivial⟩) ne
    exact (((tendsCAt_const tendsto_id).prodMk (tendsCAt_fst (p := (z, p)))).prodMk
      tendsCAt_snd).post cd
  obtain ⟨R, hR⟩ := window_width b a
  have family : ∀ h ∈ U, PulseFamily univ (C.bump h) :=
    fun h hh => ⟨fun z _ => (r h z).schwartz.toSmooth,
      fun z _ _ hp => (tends hh z hp).contDiffAt, R, fun z _ => hR _ (late h hh z)⟩
  refine ⟨family, fun h hh s hs => ⟨?_, ⟨b, ?_⟩, ?_⟩⟩
  · filter_upwards [hs (hU.mem_nhds hh)] with i hi
    simpa [sub_eq_add_neg, Pi.add_def, Pi.neg_def] using
      (family _ hi).add ((family _ hh).smul (-1))
  · filter_upwards [hs (hU.mem_nhds hh)] with i hi
    exact fun z => (window _).sub_mem (late _ hi z) (late _ hh z)
  · intro z p hp
    have t := (tends hh z hp).reindex hs
    have d := t.sub t.contDiffAt.tendsCAt
    simp only [sub_self] at d
    exact d

/-- Extend the pages to all parameters z, still having center x. Use σ,
a smooth saturation near the block. Only the nonlinear correction needs
saturation; it is written as a difference to vanish at h=0. -/
private lemma extend (hx : PlotOn x univ)
    (bend : Bend m T (x 0) φ (Icc b a) (x '' params) F G U W) :
    ∃ (A : Set SNews) (f : SNews → Param → SNews), IsOpen A ∧ 0 ∈ A ∧
      NewsMapOn (Function.uncurry f) (A ×ˢ univ) ∧ f 0 = x ∧
      (m = .line → ∀ h z, f h z = x z + h) ∧
      (∀ h ∈ A, ∀ z, f h z - (x z + h) ∈ window (Icc b a)) ∧
      ∀ h ∈ A, ∀ z ∈ params, x z + h ∈ U ∧ f h z = F (x z + h) := by
  have cx := continuousOn_univ.mp hx.continuousOn
  obtain ⟨A, K, hA, hK, h0, sub, good⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:SNews))) isCompact_params
    (bend.open_U.preimage ((cx.comp continuous_snd).add continuous_fst)) (by
      rintro ⟨h, z⟩ ⟨rfl : h = 0, hz⟩
      simpa using (bend.center _ ⟨z, hz, rfl⟩).1)
  obtain ⟨σ, cd, idσ, σK⟩ := saturate (hK.mem_nhdsSet.mpr sub)
  let y := x ∘ σ
  have p := hx.comp cd.contDiffOn (mapsTo_univ σ (univ : Set Param))
  have cy : Continuous y := cx.comp cd.continuous
  have ok {h} (hh : h ∈ A) z : y z + h ∈ U := @good (h, σ z) ⟨hh, σK z⟩
  have ok0 z : y z ∈ U := by simpa using ok (h0 rfl) z
  refine ⟨A, fun h z => x z + (F (y z+h) - F (y z)), hA, h0 rfl, ⟨?_, ?_⟩, by simp, ?_, ?_, ?_⟩
  · have yc := cy.comp (continuous_snd (X := SNews))
    exact (cx.comp continuous_snd).continuousOn.add
      ((bend.smooth.cont.comp (yc.add continuous_fst).continuousOn
        (fun _ hz => ok hz.1 _)).sub
        (bend.smooth.cont.comp yc.continuousOn fun _ _ => ok0 _))
  · intro X _ _ _ D n z ho hn hz hm
    have v := p.comp hz (mapsTo_univ ..)
    exact (hx.comp hz (mapsTo_univ ..)).add
      ((bend.smooth.plots ho (v.add hn) (fun _ ht => ok (hm _ ht).1 _)).sub
        (bend.smooth.plots ho v fun _ _ => ok0 _))
  · intro h; simp [bend.line h]
  · intro h hh z
    dsimp only
    convert (window _).sub_mem (bend.late _ (ok hh z)) (bend.late _ (ok0 z)) using 1
    abel
  · intro h hh z hz
    have e : y z = x z := congrArg x (idσ.filter_mono (nhds_le_nhdsSet hz)).eq_of_nhds
    refine ⟨@good (h, z) ⟨hh, sub hz⟩, ?_⟩
    dsimp only
    rw [e, (bend.center _ ⟨z, hz, rfl⟩).2, add_sub_cancel]

private lemma target_iff {C : NewsBook} {v : SNews} :
    v ∈ C.target m ↔ (m = .curve → D v = D (C.f 0 0) ∧ I v = I (C.f 0 0)) := by
  cases m
  · exact ⟨fun _ e => (by cases e), fun _ => trivial⟩
  · exact ⟨fun h _ => h, fun h => h rfl⟩

/-- Enter with:
* centers x with exact linear readback ℓ, in the flat level;
* the bending, which preserves the centers;
* a reading lift L, compact, in the linear subspace we will use for h.

We get a book and the confinement/faintness properties, just on this input.
-/
lemma bind (family : PulseFamily univ (fun z => (x z).val))
    (ℓ : News →L[ℝ] Param) (proj : ∀ z, ℓ (x z).val = z)
    (line : m = .line → StrengthAffine params (fun z => (x z).val))
    (rd : ∀ z ∈ params, T (x z) = T (x 0))
    (mm : ∀ z ∈ params, D (x z) = D (x 0))
    (flat : ∀ z ∈ params, B φ (x z) = I φ)
    (bend : Bend m T (x 0) φ (Icc b a) (x '' params) F G U W)
    (L : V q →L[ℝ] SNews) (P : ℝ)
    (lift : ∀ δ, L δ ∈ NewsBook.admissible m ∧ L δ ∈ window (Icc (-P) P))
    (right : ∀ δ ∈ T '' (NewsBook.admissible m), T (L δ) = δ)
    (blank : ∀ δ, ℓ (L δ).val = 0 ∧ B φ (L δ) = 0) :
    ∃ (C : NewsBook) (A : Set SNews), C.base = (fun z => (x z).val) ∧
      IsOpen A ∧ 0 ∈ A ∧ C.Valid m T params A ∧
      (∀ h ∈ A, PulseFamily univ (C.bump h)) ∧
      (∀ h ∈ A, ∀ z p, p 0 ∉ Icc b a → C.bump h z p = 0) ∧
      ∀ h ∈ A, ∀ s, Tendsto s atTop (𝓝 h) →
        Faint a (fun i => C.bump (s i) - C.bump h) := by
  have hx : PlotOn x univ := plotOn family isOpen_univ
  obtain ⟨A, f, hA, h0, smooth, e, translate, late, wr⟩ := extend hx bend
  -- Center is literally f at h=0.
  subst x
  let π := ℓ.comp valL
  let C : NewsBook := ⟨π.ker ⊓ ⨅ (_ : m = .curve), D.ker ⊓ (B φ).ker, f⟩
  have mem (h) : h ∈ C.E ↔ π h = 0 ∧ (m = .curve → D h = 0 ∧ B φ h = 0) :=
    Submodule.mem_inf.trans (and_congr_right' (Submodule.mem_iInf _))
  have memory h (hh : h ∈ A) z (hz : z ∈ params) : D (f h z) = D (f 0 0) + D h := by
    obtain ⟨hu, eq⟩ := wr _ hh _ hz
    rw [eq, bend.memory _ hu, map_add, mm _ hz]
  have left h (hh : h ∈ A) (he : h ∈ C.E) z (hz : z ∈ params) :
      f h z ∈ C.target m ∩ W ∧ G (f h z) = f 0 z + h := by
    obtain ⟨hu, eq⟩ := wr _ hh _ hz
    have lev := ((mem _).mp he).2
    have out := bend.left _ hu (fun hm => by rw [map_add, flat _ hz, (lev hm).2, add_zero])
    rw [← eq] at out
    exact ⟨⟨target_iff.mpr (fun hm =>
      ⟨(memory _ hh _ hz).trans (by rw [(lev hm).1, add_zero]), out.2.1 hm⟩),
      out.1⟩, out.2.2⟩
  obtain ⟨bump, faint⟩ := bump_control (C := C) hA h0 smooth late
  refine ⟨C, A, rfl, hA, h0,
    ⟨smooth, ?_, family, fun hm => ⟨family.mono (subset_univ _), line hm, ℓ, 0,
      fun z _ => (proj z).trans (zero_add _).symm⟩,
      translate, ?_, fun _ he hm => (((mem _).mp he).2 hm).1, ?_, memory,
      fun hm h hh he z hz => (target_iff.mp (left h hh he z hz).1.1 hm).2, ?_, ?_⟩,
    bump, late, faint⟩
  · show IsClosed ((_ ⊓ _ : Submodule ℝ SNews) : Set SNews)
    rw [Submodule.coe_inf, Submodule.coe_iInf]
    exact π.isClosed_ker.inter (isClosed_iInter fun _ => D.isClosed_ker.inter (B φ).isClosed_ker)
  · intro hm
    have e : C.E = π.ker := by simp [C, hm]
    rw [e]
    exact ⟨π.toLinearMap.quotKerEquivOfSurjective (fun z => ⟨_, proj z⟩)⟩
  · intro h hh z hz
    obtain ⟨hu, eq⟩ := wr _ hh _ hz
    change T (f h z) = T (f 0 0) + T h
    rw [eq, bend.reads _ hu, map_add, rd _ hz]
  · intro K hK oK H hH oH
    refine coordinates oH oK hx (ℓ := π) (a := 0)
      (fun z _ => (proj z).trans (zero_add _).symm) inf_le_left
      (smooth.mono (prod_mono hH (subset_univ _))) bend.smooth_back bend.open_W
      (fun z hz h hh => left h (hH hh.1) hh.2 z (hK hz)) ?_
    rintro v ⟨hv, hw⟩ z hz h hh he inv
    obtain ⟨hu, eq⟩ := wr _ (hH hh) _ (hK hz)
    rw [← inv] at hu eq
    have lev := target_iff.mp hv
    obtain ⟨fg, e⟩ := bend.right _ hw (fun hm => (lev hm).2) hu
    have fe := eq.trans e
    refine ⟨(mem _).mpr ⟨he, fun hm => ⟨?_, ?_⟩⟩, fe⟩
    · exact (add_eq_left (a := D (f 0 0))).mp (by
        rw [← memory _ (hH hh) _ (hK hz), fe]; exact (lev hm).1)
    · exact (add_eq_left (a := B φ (f 0 z))).mp (by
        rw [← map_add, ← inv, fg hm, flat _ (hK hz)])
  · -- Lift readings while keeping compact support.
    obtain ⟨r, hr⟩ := family.support
    obtain ⟨s, hs⟩ := window_width b a
    obtain ⟨t, ht⟩ := window_width (-P) P
    refine ⟨L, max s (max r t), fun δ hδ =>
      ⟨(mem _).mpr ⟨(blank δ).1, fun hm => ⟨(lift δ).1 hm, (blank δ).2⟩⟩, right _ hδ, ?_⟩⟩
    intro hu z _ p hp
    obtain ⟨hp, hq⟩ := max_le_iff.mp hp
    obtain ⟨hq, hw⟩ := max_le_iff.mp hq
    have eq := hs _ (late _ hu z) p hp
    rwa [val_sub, Pi.sub_apply, val_add, Pi.add_apply,
      ht _ (lift δ).2 p hw, hr _ trivial p hq, add_zero, sub_zero] at eq

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork
