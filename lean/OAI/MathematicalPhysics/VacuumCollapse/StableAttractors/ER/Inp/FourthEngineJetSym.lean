module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Symbol and Taylor estimates for the reduced equation

For an arbitrary fixed regular jet expression the size grows by
a fixed power under composition. Importantly this loss is independent
of the order of differentiation. We suppose the metric slots are
bounded with all relevant derivatives in one slope test, other slots
may grow even at value.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Filter Topology

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Symbol test on the jet. The metric slots are the only ones
required to have no size loss on this test. -/
public structure JetSym (G : Gauge) (k : ℕ∞) (p : ℋ (E → Inp ℝ))
    (x : ℋ E) (c : ℋ (ι → ℝ)) (s : ℋ ℝ) (m : Mask ι := ⊤) : Prop where
  size : G.Dom (1 : ℋ ℝ) s
  sym : G.Sym k p x c s m
  metric : G.Sym k (fun z => (p z).g) x c 1 m
  cv : ∃ a, Cv (p x).g a ∧ Temporal (unpack a)

variable {G : Gauge} {k : ℕ∞} {p q : ℋ (E → Inp ℝ)}
  {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask ι}

namespace JetSym

public theorem temporal (h : JetSym G k p x c s m) :
    Ev (Temporal (unpack (p x).g)) := by
  obtain ⟨_, ha, ht⟩ := h.cv
  exact ha.ev (temporal_eventually ht)

public theorem good (h : JetSym G k p x c s m) : Ev (p x).Good :=
  h.temporal.mono fun a => good_of_temporal a

public theorem good_nhds (h : JetSym G k p x c s m) :
    Ev (∀ᶠ z in 𝓝 x, (p z).Good) := by
  evt [h.good, h.sym.uc.continuous] with hg hc
  exact hc.eventually (good_eventually hg)

private theorem safe (h : JetSym G k p x c s m) :
    G.Safe {a | Temporal (unpack a)} (p x).g := by
  obtain ⟨_, ha, ht⟩ := h.cv
  have op : IsOpen {a | Temporal (unpack a)} :=
    isOpen_iff_mem_nhds.mpr fun _ => temporal_eventually
  obtain ⟨_, hd, hi, hs⟩ := exists_compact_subset op ht
  exact (Gauge.Safe.of_compact hd (ha (mem_interior_iff_mem_nhds.mp hi))).mono hs

private theorem recip (h : JetSym G k p x c s m)
    {f} (hf : Regular f) (he : f = detG ∨ f = uTime) :
    G.Sym k (fun z => (f (p z))⁻¹) x c 1 m := by
  let i : Ten ℝ → Inp ℝ := fun a => Inp.mk a 0 0 0
  have hi (a) : CAt k i a := by
    refine contDiffAt_pi.mpr fun j => ?_
    cases j with
    | g j => exact contDiffAt_pi.mp contDiffAt_id j
    | _ => exact contDiffAt_const
  have hh : COn k (fun a => (f (i a))⁻¹) {a | Temporal (unpack a)} :=
    fun a ha => (((hf.inv he).cAt (j := i a) (good_of_temporal ha)).lower le_top).chain (hi a)
  have h' := h.metric.smooth hh h.safe
  rcases he with rfl | rfl <;> exact h'

private theorem loss (h : JetSym G k p x c s m) {n n' : ℕ} (hle : n ≤ n') :
    G.Dom (s ^ n) (s ^ n') := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa only [pow_add, one_pow, mul_one] using
    (Gauge.Dom.refl : G.Dom (s ^ n) (s ^ n)).mul (h.size.pow d)

end JetSym

private theorem Regular.sym {f} (hf : Regular f) :
    ∃ N : ℕ, ∀ {G : Gauge} {k : ℕ∞} {p : ℋ (E → Inp ℝ)}
      {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask ι},
      JetSym G k p x c s m → G.Sym k (fun z => f (p z)) x c (s ^ N) m := by
  induction hf with
  | const a =>
    refine ⟨0, fun _ => ?_⟩
    simp only [pow_zero]
    exact Gauge.Sym.fixed _
  | slot i =>
    refine ⟨1, fun h => ?_⟩
    simp only [pow_one]
    exact h.sym.clm (ContinuousLinearMap.proj i)
  | add _ _ a b =>
    obtain ⟨n, a⟩ := a
    obtain ⟨l, b⟩ := b
    exact ⟨max n l, fun h => ((a h).mono (h.loss (le_max_left ..))).add
      ((b h).mono (h.loss (le_max_right ..)))⟩
  | mul _ _ a b =>
    obtain ⟨n, a⟩ := a
    obtain ⟨l, b⟩ := b
    exact ⟨n+l, fun h => by simp only [pow_add]; exact (a h).mul (b h)⟩
  | inv hf he =>
    exact ⟨0, fun h => by simp only [pow_zero]; exact h.recip hf he⟩
  | congr _ he a =>
    obtain ⟨n, a⟩ := a
    exact ⟨n, fun h => (a h).congr (h.good_nhds.mono
      fun h => h.mono fun _ hz => (he _ hz).symm)⟩

variable [FiniteDimensional ℝ F] {f : Inp ℝ → F}

/-- Any regular jet expression costs a fixed power. -/
public theorem VReg.sym (hf : VReg f) :
    ∃ N : ℕ, ∀ {G : Gauge} {k : ℕ∞} {p : ℋ (E → Inp ℝ)}
      {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask ι},
      JetSym G k p x c s m → G.Sym k (fun z => f (p z)) x c (s ^ N) m := by
  choose n hn using fun i => (hf (Auer.proj F i)).sym (E := E)
  refine ⟨Finset.univ.sup n, fun h => ?_⟩
  have h' := Gauge.Sym.sum Finset.univ fun i hi =>
    ((hn i h).clm (Auer.incl F i)).mono (h.loss (Finset.le_sup hi))
  simpa only [Auer.sum] using h'

public theorem JetSym.line (hp : JetSym G k p x c s m)
    (hq : JetSym G k q x c s m) (hd : Cv ((q x).g - (p x).g) 0)
    {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) :
    JetSym G k (fun z => p z + t • (q z - p z)) x c s m := by
  obtain ⟨a, ha, hta⟩ := hp.cv
  obtain ⟨u, _, hu⟩ := exists_cv_mem isCompact_Icc ht
  have td : G.Dom t 1 := hu.dom.of_ordinary
  refine ⟨hp.size, hp.sym.add ?_, hp.metric.add ?_, ⟨a, ?_, hta⟩⟩
  · simpa only [one_mul] using (Gauge.Sym.const td).smul (hq.sym.sub hp.sym)
  · simpa only [one_mul] using! (Gauge.Sym.const td).smul (hq.metric.sub hp.metric)
  · simpa only [smul_zero, add_zero] using! ha.add (hu.smul hd)

public theorem VReg.pds (hf : VReg f) (w : List IdI) : VReg (StableAttractors.pds w f) := by
  induction w with
  | nil => exact hf
  | cons i _ ih => exact ih.fderiv.eval (axis _ i)

variable [Fintype ι]

section
variable (E)

/-- Uniform Taylor cost to third order. -/
public structure TaylorCost (f : Inp ℝ → F) (N : ℕ) : Prop where
  single {G : Gauge} {k : ℕ∞} {p : ℋ (E → Inp ℝ)}
    {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask ι} :
    JetSym G k p x c s m →
    G.Sym k (fun z => f (p z)) x c (s ^ N) m

  diff {G : Gauge} {k : ℕ∞} {p q : ℋ (E → Inp ℝ)}
    {x : ℋ E} {c : ℋ (ι → ℝ)} {s r : ℋ ℝ} {m : Mask ι} :
    JetSym G k p x c s m → JetSym G k q x c s m →
    Cv ((q x).g - (p x).g) 0 → G.Sym k (fun z => q z - p z) x c r m →
    G.Sym k (fun z => f (q z) - f (p z)) x c (r * s ^ N) m

  quad {G : Gauge} {k : ℕ∞} {p q : ℋ (E → Inp ℝ)}
    {x : ℋ E} {c : ℋ (ι → ℝ)} {s r : ℋ ℝ} {m : Mask ι} :
    JetSym G k p x c s m → JetSym G k q x c s m →
    Cv ((q x).g - (p x).g) 0 → G.Sym k (fun z => q z - p z) x c r m →
    G.Sym k (fun z => f (q z) - f (p z) - fderiv ℝ f (p z) (q z - p z))
      x c (r ^ 2 * s ^ N) m

  cubic {G : Gauge} {k : ℕ∞} {p q : ℋ (E → Inp ℝ)}
    {x : ℋ E} {c : ℋ (ι → ℝ)} {s r : ℋ ℝ} {m : Mask ι} :
    JetSym G k p x c s m → JetSym G k q x c s m →
    Cv ((q x).g - (p x).g) 0 → G.Sym k (fun z => q z - p z) x c r m →
    G.Sym k (fun z => f (q z) - f (p z) - fderiv ℝ f (p z) (q z - p z) -
        (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) (p z) (q z - p z) (q z - p z))
      x c (r ^ 3 * s ^ N) m

section
omit [FiniteDimensional ℝ F]

private lemma rad₁ (j v : Inp ℝ) :
    radPoly (0+1) f j v = f j := by simp [radPoly]

private lemma rad₂ (j v : Inp ℝ) :
    radPoly (1+1) f j v = f j + fderiv ℝ f j v := by
  simp [radPoly, Finset.sum_range_succ, iteratedFDeriv_one_apply]

private lemma rad₃ (j v : Inp ℝ) :
    radPoly (2+1) f j v = f j + fderiv ℝ f j v +
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) j v v := by
  simp [radPoly, Finset.sum_range_succ, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply]

end

/-- Taylor estimates with one fixed degree loss for a jet expression. -/
public theorem VReg.taylor (hf : VReg f) : ∃ N, TaylorCost E f N := by
  -- Degree: max over jet-space derivative words up to length 3
  choose l hl using fun w : TapeIdx IdI 3 => (hf.pds w.val).sym (E := E)
  let N := Finset.univ.sup l
  have loss (w) : l w ≤ N := Finset.le_sup (Finset.mem_univ w)
  -- Taylor remainder, for each order needed
  have rem (n : ℕ) (hn : n+1 ≤ 3)
      {G : Gauge} {k : ℕ∞} {p q : ℋ (E → Inp ℝ)}
      {x : ℋ E} {c : ℋ (ι → ℝ)} {s r : ℋ ℝ} {m : Mask ι}
      (hp : JetSym G k p x c s m) (hq : JetSym G k q x c s m)
      (hd : Cv ((q x).g - (p x).g) 0) (hb : G.Sym k (fun z => q z - p z) x c r m) :
      G.Sym k (fun z => f (q z) - radPoly (n+1) f (p z) (q z - p z))
        x c (r^(n+1)*s^N) m := by
    refine (Gauge.sym_taylor (n := n) (f := fun _ => f) ?_ hp.sym.uc hb ?_).congr ?_
    · intro t ht
      refine UCAt.of_ev ?_
      evt [(hp.line hq hd ht).good] with hg
      exact ((hf.cAt hg).lower le_top).chain (f := Prod.snd)
        (x := (x, p x + t • (q x - p x))) contDiffAt_snd
    · intro t ht w hw
      exact (hl ⟨w, hw.trans_le hn⟩ (hp.line hq hd ht)).mono (hp.loss (loss _))
    · evt [hp.good_nhds] with hg
      filter_upwards [hg] with z hz
      rw [add_sub_cancel, evalAt_radPoly ((hf.cAt hz).lower le_top)]
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · exact fun hp => (hl ⟨[], by simp⟩ hp).mono (hp.loss (loss _))
  · exact fun hp hq hd hb => by
      simpa only [rad₁, pow_one, Nat.zero_add] using rem 0 (by decide) hp hq hd hb
  · exact fun hp hq hd hb => by
      simpa only [rad₂, ← sub_sub] using rem 1 (by decide) hp hq hd hb
  · exact fun hp hq hd hb => by
      simpa only [rad₃, ← sub_sub] using rem 2 (by decide) hp hq hd hb

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp
