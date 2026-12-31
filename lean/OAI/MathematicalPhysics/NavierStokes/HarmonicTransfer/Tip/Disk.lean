module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Drift
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Data.Disks
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Soft

/-!
# The step disk

Here: completeness and integral closure, a lemma for naturality
under an operator change, and the interface between disk and seam
data.

## Completeness

Use conormal closure for the coarse component budgets; add weak
tests using approximation for limits, and Fubini for averages. For
the frame budget use its characterization by rigidity on balls.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

set_option autoImplicit false

variable [Scale]

namespace Step

section Product

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀] [Model Z Z₀]

theorem ni_slice {u : 𝓡 → X → Y}
    (hn : NearlyInternalOn (fun z => u z.1 z.2) (Icc 0 1 ×ˢ univ)) (x : X) :
    NearlyInternalOn (fun t => u t x) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact hn.holdRight (mem_univ x)

theorem std_interval {t : 𝓡} (ht : t ∈ uIcc 0 1) : t ∈ Icc (0 : 𝓡) 1 :=
  uIcc_of_le (zero_le_one (α := 𝓡)) ▸ ht

private theorem ni_swap {u : 𝓡 → X → Y}
    (hn : NearlyInternalOn (fun z => u z.1 z.2) (Icc 0 1 ×ˢ univ)) :
    NearlyInternalOn (fun z => u z.2 z.1) (univ ×ˢ uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact hn.swapPair

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

theorem intervalIntegral_ni {u : 𝓡 → X → Y}
    (hn : NearlyInternalOn (fun z => u z.1 z.2) (Icc 0 1 ×ˢ univ)) :
    NearlyInternal (fun x => intervalIntegral 0 1 fun t => u t x) :=
  NearlyInternalOn.intervalIntegral_const (ni_swap hn)

variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]
  [FiniteDimensional 𝓡 Y] [FiniteDimensional 𝓡 Z]

private theorem box_prod {B : (X → Y) → Prop} {D : (X → Z) → Prop}
    (h : Sig.LocalBox univ B) (k : Sig.LocalBox univ D) :
    Sig.LocalBox univ (fun f : X → Y × Z => B (fun x => (f x).1) ∧ D (fun x => (f x).2)) where
  zero := ⟨h.zero, k.zero⟩
  add _ _ hu hv := ⟨h.add hu.1 hv.1, k.add hu.2 hv.2⟩
  smul _ _ ha hu := ⟨h.smul ha hu.1, k.smul ha hu.2⟩
  bound := by
    obtain ⟨_, hb⟩ := h.bound
    obtain ⟨_, hd⟩ := k.bound
    exact ⟨_, fun _ hu x hx => max_le_max (hb hu.1 x hx) (hd hu.2 x hx)⟩
  closed _ _ hu hl :=
    ⟨h.closed (fun n => (hu n).1) (uniformContinuous_fst.comp_tendstoUniformlyOn hl),
     k.closed (fun n => (hu n).2) (uniformContinuous_snd.comp_tendstoUniformlyOn hl)⟩
  ni _ hu := (h.ni hu.1).prod (k.ni hu.2)
  avg {u} hu hn :=
    ⟨h.congr (h.avg (u := fun t x => (u t x).1) (fun t ht => (hu t ht).1) hn.fst)
       (fun x _ => intervalIntegral_clm (ni_slice hn x) (.fst ..)),
     k.congr (k.avg (u := fun t x => (u t x).2) (fun t ht => (hu t ht).2) hn.snd)
       (fun x _ => intervalIntegral_clm (ni_slice hn x) (.snd ..))⟩

end Product

variable [Params] [FarApart] {s : Shape} {A : ℝ}

namespace Stamp

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] {v : AsymptoticVector3 → Y}

omit [FarApart] in
theorem le (hv : Stamp s A v) (ha : 0 ≤ A) (x : AsymptoticVector3) : ‖v x‖ ≤ A := by
  by_cases hx : s.mark x
  · exact (hv.co hx).le
  · rw [hv.supp hx, norm_zero]; exact ha

variable [ModelVectorSpace Y Y₀]

theorem closed (hs : s.Good) {u : ℕ → AsymptoticVector3 → Y}
    (hu : ∀ n, Stamp s A (u n)) (hl : TendstoUniformlyOn u v atTop univ) :
    Stamp s A v := by
  have hp x hx : v x = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hl.tendsto_at (mem_univ x)) tendsto_const_nhds
      (Eventually.of_forall fun n => (hu n).supp hx)
  have hc x hx : s.Co x v A :=
    Shape.Co.of_limit hs hx (fun n => (hu n).co hx) hl
  have hn := niOn_of_tendstoUniformlyOn (fun n => (hu n).reg.ni) hl
  exact ⟨Shape.Co.global_regular hs hn hp hc, fun x => hp x, fun x => hc x⟩

theorem avg (hs : s.Good) {u : 𝓡 → AsymptoticVector3 → Y}
    (hu : ∀ t ∈ Icc 0 1, Stamp s A (u t))
    (hn : NearlyInternalOn (fun z => u z.1 z.2) (Icc 0 1 ×ˢ univ)) :
    Stamp s A (fun x => intervalIntegral 0 1 fun t => u t x) := by
  have hp x hx : (intervalIntegral 0 1 fun t => u t x) = 0 :=
    intervalIntegral_eq_zero_of_uIcc (fun _ ht => (hu _ (std_interval ht)).supp hx)
  have hc x hx : s.Co x (fun y => intervalIntegral 0 1 fun t => u t y) A :=
    Shape.Co.ci hs hx (fun t ht => (hu t ht).co hx) hn
  exact ⟨Shape.Co.global_regular hs (intervalIntegral_ni hn) hp hc, fun x => hp x, fun x => hc x⟩

theorem box (hs : s.Good) (ha : 0 ≤ A) : Sig.LocalBox univ (Stamp (Y := Y) s A) where
  zero := ⟨RegularOn.const _, fun _ _ => rfl, fun _ _ => Shape.Co.zero ha⟩
  add _ _ hu hv := hu.add hv
  smul _ _ hc hu := (hu.smul _).mono (mul_le_of_le_one_left ha hc)
  bound := ⟨_, fun _ hu x _ => hu.le ha x⟩
  ni _ hu := hu.reg.ni
  closed _ _ := closed hs
  avg _ := avg hs

end Stamp

end Step

open Step

variable [Params] {s : Shape} {A B R : ℝ}

namespace Shape.Tame

theorem localBox (hs : s.Good) (hr : 1 ≤ R) (ha : 0 ≤ A) :
    Sig.LocalBox univ (s.Tame R A) where
  zero := of_rig hs (zero_lt_one.trans_le hr) (.const _) (Soft.zero ha) (fun _ => .const _)
  add _ _ hu hv := hu.add hv
  smul _ _ hc hu := (hu.smul _).mono (mul_le_of_le_one_left ha hc)
  bound := ⟨_, fun _ hu x _ => hu.bound x⟩
  ni _ hu := hu.reg.ni
  closed _ _ hu hl := by
    have h x := hl.tendsto_at (mem_univ x)
    refine of_rig hs (zero_lt_one.trans_le hr)
      (niOn_of_tendstoUniformlyOn (fun n => (hu n).reg.ni) hl) ⟨?_, ?_⟩ ?_
    · exact fun x => le_of_tendsto' (h x).norm (fun n => (hu n).bound x)
    · exact fun x y => le_of_tendsto' ((h x).sub (h y)).norm (fun n => (hu n).lip x y)
    · exact fun x => RigOn.of_tendsto (fun n => (hu n).rig hs hr x) (fun y _ => h y)
  avg u hu hn := by
    have hg t ht := hu t (std_interval ht)
    have hv := ni_slice (u := u) hn
    refine of_rig hs (zero_lt_one.trans_le hr) (intervalIntegral_ni hn) ⟨?_, ?_⟩ ?_
    · intro x
      exact norm_intervalIntegral_le_unit (hv x) (fun t ht => (hg t ht).bound x)
    · intro x y
      rw [← intervalIntegral_sub (hv x) (hv y)]
      exact norm_intervalIntegral_le_unit ((hv x).sub (hv y)) (fun t ht => (hg t ht).lip x y)
    · exact fun x _ hp hm => Disc.ci (fun t ht => (hg t ht).rig hs hr x hp hm)
        fun _ _ => hv _

end Shape.Tame

namespace Shape.Vort

theorem zero (ha : 0 ≤ A) (hb : 0 ≤ B) : s.Vort A B (fun _ => 0) where
  reg := RegularOn.const _
  supp _ _ := rfl
  div _ := by simp
  co _ _ := .zero (mul_nonneg (norm_nonneg _) ha)
  weak _ _ _ := Weak.zero (mul_nonneg (norm_nonneg _) hb)

theorem stamp {u} (hu : s.Vort A B u) (hs : s.Good) (ha : 0 ≤ A) : Stamp s A u :=
  ⟨hu.reg, hu.supp, fun _ hx =>
    (hu.co hx).mono (mul_le_of_le_one_left ha (hs.box hx).horiz_le)⟩

variable [FarApart]

theorem closed (hs : s.Good) (ha : 0 ≤ A) {u : ℕ → AsymptoticVector3 → AsymptoticVector3} {v}
    (hu : ∀ n, s.Vort A B (u n)) (hl : TendstoUniformlyOn u v atTop univ) :
    s.Vort A B v := by
  have hu' n := (hu n).stamp hs ha
  have hp : (Step.box (de (-200)) : Set AsymptoticVector3) ∈ 𝓝 0 :=
    um_box_mem_nhds (by trop [])
  obtain ⟨hr, -, hd⟩ := regularOn_limit_cjet isOpen_univ hp
    JetThick.univ.step
    (fun n => (hu n).reg) (fun n x _ => (hu' n).jet hs ha x) hl
  have hc x hx := Co.of_limit hs (x := x) hx (fun n => (hu n).co hx) hl
  refine ⟨hr, ?_, ?_, fun x => hc x, fun x hx he => ?_⟩
  · exact (Stamp.closed hs hu' hl).supp
  · intro x
    have ht : Tendsto (fun n => cdiv univ (u n) x) atTop (𝓝 (cdiv univ v x)) := by
      unfold cdiv
      exact tendsto_finsetSum _ fun i _ =>
        (tendsto_pi_nhds.mp ((hd [asymptoticUnitVec i]).tendsto_at (mem_univ x))) i
    exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
      (Eventually.of_forall fun n => (hu n).div x)
  · refine Weak.of_approx (hc x hx).reg (fun ε hε => ?_)
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hl ε hε).exists
    exact ⟨_, (hu n).weak hx he, fun y _ =>
      le_of_lt (by simpa [dist_eq_norm] using hn _ (mem_univ (pos x y)))⟩

theorem avg (hs : s.Good) (ha : 0 ≤ A) {u : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hu : ∀ t ∈ Icc 0 1, s.Vort A B (u t))
    (hn : NearlyInternalOn (fun z => u z.1 z.2) (Icc 0 1 ×ˢ univ)) :
    s.Vort A B (fun x => intervalIntegral 0 1 fun t => u t x) := by
  have h t ht := hu t (std_interval ht)
  have h' t ht := (hu t ht).stamp hs ha
  have hv := Stamp.avg hs h' hn
  have hc x hx := Co.ci hs (x := x) hx (fun t ht => (hu t ht).co hx) hn
  refine ⟨hv.reg, hv.supp, ?_, fun x => hc x, fun x hx he => ?_⟩
  · intro x
    have hn' := hn.dirDerivWithin_of_map_ball (F := u) (fun t ht => (hu t ht).reg)
      (fun t ht x => ((h' t ht).jet hs ha x).map) (by trop [])
    have he := ((isNIFunctional_intervalIntegral 0 1).diff
      (f := fun y t => u t y) (.of_isOpen isOpen_univ)
      uniqueDiffOn_univ (ni_swap hn) (fun t ht => (h t ht).reg.diff)
      (fun v => ni_swap (u := fun t => dirDerivWithin univ v (u t)) (hn' v))).2 x trivial
    have hd i := ni_slice (u := fun t => dirDerivWithin univ (asymptoticUnitVec i) (u t))
      (hn' (asymptoticUnitVec i)) x
    unfold cdiv
    trans ∑ i : Fin 3, intervalIntegral 0 1 fun t => dirDerivWithin univ
      (asymptoticUnitVec i) (u t) x i
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [he]
      exact (intervalIntegral_clm (hd i) (.proj i)).symm
    · rw [← intervalIntegral_sum (fun i _ => (hd i).apply i)]
      exact intervalIntegral_eq_zero_of_uIcc (fun t ht => (h t ht).div x)
  · have hw := Weak.integrate (a := 0) (b := 1) (F := fun t v => u t (pos x v))
      (hc x hx).reg
        (hn.comp (NearlyInternalOn.id.fst.prod ((regular_pos x).ni.after NearlyInternalOn.id.snd))
        (fun _ hz => ⟨std_interval hz.1, trivial⟩))
      (fun t ht => (h t ht).weak hx he)
    rw [sub_zero, norm_one, one_mul] at hw
    exact hw

theorem localBox (hs : s.Good) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Sig.LocalBox univ (s.Vort A B) where
  zero := zero ha hb
  add _ _ hu hv := hu.add hv
  smul _ _ hc hu := (hu.smul _).mono (mul_le_of_le_one_left ha hc)
    (mul_le_of_le_one_left hb hc)
  bound := ⟨_, fun _ hu x _ => (hu.stamp hs ha).le ha x⟩
  ni _ hu := hu.reg.ni
  closed _ _ := closed hs ha
  avg _ := avg hs ha

end Shape.Vort

namespace Step

namespace Sway

variable [FarApart]

theorem localBox (hs : s.Good) : Sig.LocalBox univ (Sway s) where
  zero :=
    { reg := RegularOn.const _
      supp := fun _ _ => rfl
      cap := fun _ _ _ => .zero (by trop [])
      safe := fun _ _ _ => .zero (by trop [])
      normal := fun x _ _ => by
        change ‖s.normal x 0 0‖ ≤ _
        rw [map_zero, norm_zero]; trop [] }
  add _ _ hu hv :=
    { reg := hu.reg.add hv.reg
      supp := fun _ hx => by rw [Pi.add_apply, hu.supp hx, hv.supp hx, add_zero]
      cap := fun _ hx hc => (hu.cap hx hc).add_same (hv.cap hx hc)
      safe := fun _ hx hc => (hu.safe hx hc).add_same (hv.safe hx hc)
      normal := fun _ hx hc => by
        rw [Pi.add_apply, map_add]
        trop [hu.normal hx hc, hv.normal hx hc] }
  smul c _ he hu :=
    { reg := (RegularOn.const _).smul hu.reg
      supp := fun _ hx => by rw [Pi.smul_apply, hu.supp hx, smul_zero]
      cap := fun _ hx hc => ((hu.cap hx hc).const_smul c).mono (by trop [he])
      safe := fun _ hx hc => ((hu.safe hx hc).const_smul c).mono (by trop [he])
      normal := fun _ hx hc => by
        rw [Pi.smul_apply, map_smul]
        trop [he, hu.normal hx hc] }
  bound := ⟨_, fun _ hu x _ => (hu.stamp hs).le zero_le_one x⟩
  ni _ hu := hu.reg.ni
  closed _ _ hu hl :=
    let h := Stamp.closed hs (fun n => (hu n).stamp hs) hl
    { reg := h.reg
      supp := h.supp
      cap := fun _ hx hc => Shape.Co.of_limit hs hx (fun n => (hu n).cap hx hc) hl
      safe := fun _ hx hc => Shape.Co.of_limit hs hx (fun n => (hu n).safe hx hc) hl
      normal := fun x hx hc => le_of_tendsto' (((s.normal x 0).continuous.tendsto _).comp
        (hl.tendsto_at (mem_univ x))).norm (fun n => (hu n).normal hx hc) }
  avg u hu hn :=
    let h := Stamp.avg hs (fun t ht => (hu t ht).stamp hs) hn
    { reg := h.reg
      supp := h.supp
      cap := fun _ hx hc => Shape.Co.ci hs hx (fun t ht => (hu t ht).cap hx hc) hn
      safe := fun _ hx hc => Shape.Co.ci hs hx (fun t ht => (hu t ht).safe hx hc) hn
      normal := fun x hx hc => by
        have hi := ni_slice (u := u) hn x
        change ‖s.normal x 0 (intervalIntegral 0 1 fun t => u t x)‖ ≤ _
        rw [← intervalIntegral_clm hi]
        exact norm_intervalIntegral_le_unit (hi.clm (s.normal x 0)) (fun _ ht =>
          (hu _ (std_interval ht)).normal hx hc) }

end Sway

namespace Disk

variable [FarApart]

theorem bound (hs : s.Good) : Sig.BoxBound univ (Disk s R) 1 := by
  intro d hd x _
  exact max_le (max_le
    ((hd.tame.bound x).trans (by trop []))
    (((hd.vort.stamp hs (by trop [])).le (by trop []) x).trans (by trop [])))
    (max_le
      ((hd.film.le (by trop []) x).trans (by trop []))
      ((hd.sway.stamp hs).le zero_le_one x))

theorem localBox (hs : s.Good) (hr : 1 ≤ R) :
    Sig.LocalBox univ (Disk s R) := by
  have he : Disk s R = fun d =>
      (s.Tame R (de (-1.77)) (fun x => (d x).1.1) ∧
       s.Vort (de (-0.27)) (de (-1.835)) (fun x => (d x).1.2)) ∧
      (Stamp s (de (-0.27)) (fun x => (d x).2.1) ∧ Sway s (fun x => (d x).2.2)) :=
    funext fun _ => propext ⟨fun h => ⟨⟨h.tame, h.vort⟩, h.film, h.sway⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
  rw [he]
  exact box_prod (box_prod (Shape.Tame.localBox hs hr (by trop []))
    (Shape.Vort.localBox hs (by trop []) (by trop [])))
    (box_prod (Stamp.box hs (by trop [])) (Sway.localBox hs))

end Disk

end Step
end HarmonicTransfer.Tip

/-! ## Naturality -/

namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Set Sig

set_option autoImplicit false

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
  {B : (X → Y) → Prop}

private def viaMap (L : Y →L[𝓡] Y) (σ : X → X) : (X → Y) →ₗ[𝓡] (X → Y) where
  toFun u := L ∘ u ∘ σ
  map_add' _ _ := funext fun _ => map_add L ..
  map_smul' _ _ := funext fun _ => map_smul L ..

variable (L : Y →L[𝓡] Y) {σ : X → X}

private theorem via_box (h : LocalBox univ B) (hn : NearlyInternal σ) :
    LocalBox univ (fun u => B u ∧ B (viaMap L σ u)) where
  zero := ⟨h.zero, by rw [map_zero]; exact h.zero⟩
  add _ _ hu hv := ⟨h.add hu.1 hv.1, by rw [map_add]; exact h.add hu.2 hv.2⟩
  smul _ _ ha hu := ⟨h.smul ha hu.1, by rw [map_smul]; exact h.smul ha hu.2⟩
  bound :=
    let ⟨C, hc⟩ := h.bound
    ⟨C, fun _ hu => hc hu.1⟩
  closed _ _ hu hl :=
    ⟨h.closed (fun n => (hu n).1) hl,
      h.closed (fun n => (hu n).2)
        (L.uniformContinuous.comp_tendstoUniformlyOn (hl.comp σ))⟩
  ni _ hu := h.ni hu.1
  avg u hu hv :=
    ⟨h.avg (fun t ht => (hu t ht).1) hv,
      h.congr (h.avg (fun t ht => (hu t ht).2)
        ((hv.comp (NearlyInternalOn.id.fst.prod (hn.after NearlyInternalOn.id.snd))
          (fun _ hp => ⟨hp.1, trivial⟩)).clm L))
        (fun _ _ => intervalIntegral_clm (ni_slice hv _) L)⟩

variable {F G : 𝓡 → Op X Y} {δ : 𝓡} {I : Set 𝓡}

/-- Naturality for disk evolution. Require the transformed RHS identity
only **when both inputs are admissible**. Use the Picard theorem again
in the intersection with the pulled-back disk; thus no need to first
prove invariance of every disk constraint under symmetry. -/
theorem solve_maps [SolveTheory]
    (hn : NearlyInternal σ) (h : Evo univ B I δ F)
    (small : ∀ t ∈ I, ∀ ⦃u⦄, B u → B (δ⁻¹ • G t u))
    (e : ∀ t ∈ I, ∀ u, B u → B (L ∘ u ∘ σ) → G t (L ∘ u ∘ σ) = L ∘ F t u ∘ σ) :
    Solution univ B I G 0 (fun t => L ∘ solve F 0 t ∘ σ) := by
  have e' t ht u hu hv : G t (viaMap L σ u) = viaMap L σ (F t u) := e t ht u hu hv
  have h' : Evo univ (fun u => B u ∧ B (viaMap L σ u)) I δ F :=
    { box := via_box L h.box hn
      time := h.time
      gain := h.gain
      small := fun t ht u hu => ⟨h.small t ht hu.1, by
        rw [map_smul, ← e' t ht u hu.1 hu.2]; exact small t ht hu.2⟩
      ni := fun _ _ _ _ _ _ mt nt hu => h.ni mt nt (fun z hz => (hu z hz).1)
      plot := fun t ht _ hu => h.plot t ht (fun z hz => (hu z hz).1) }
  have sol := solve_solution h' h'.box.zero
  change Solution univ B I G 0 (fun t => viaMap L σ (solve F 0 t))
  exact
    { mem := fun t ht => (sol.mem t ht).2
      ni := (sol.ni.comp (NearlyInternalOn.id.fst.prod (hn.after NearlyInternalOn.id.snd))
        (fun _ hp => ⟨hp.1, trivial⟩)).clm L
      start := by rw [eqOn_univ, (eqOn_univ ..).mp sol.start, map_zero]
      deriv := fun t ht x _ => by
        rw [e' t ht _ (sol.mem t ht).1 (sol.mem t ht).2]
        exact L.hasFDerivAt.comp_hasDerivWithinAt t (sol.deriv t ht (σ x) trivial) }

end HarmonicTransfer.Tip.Step

/-!
## Angular bookkeeping

Read the spin coefficient and price both directions between label vorticity
and seam data. Check the representation of a symmetric endpoint's
physical fields by seam storage. The calculations use two types of
angular symmetry: true scalars for tagged fields (with additional
group action on the tag space), and signed vectors for vorticity.
-/

namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

set_option autoImplicit false

variable [Scale]

/-- Pseudovector transformation law. -/
def Pseudo (ω : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ (g : O2) x, ω (g.act x) = g.sign • g.act (ω x)

open O2 (readSpin)

theorem spin_eq {u : AsymptoticVector3 → AsymptoticVector3} (hu : Regular u)
    (he : ∀ (g : O2) x, u (g.act x) = g.act (u x)) (x : AsymptoticVector3) :
    jacobianWithin univ u x *ᵥ O2.spin x = O2.spin (u x) := by
  rw [jacobianWithin_mulVec]
  exact O2.dirDerivWithin_spin_eq hu.atPoint fun _ => he _ _

variable {ω : AsymptoticVector3 → AsymptoticVector3}

private def radialSq (x : AsymptoticVector3) := O2.spin x ⬝ᵥ O2.spin x

private def dual (x : AsymptoticVector3) := (radialSq x)⁻¹ • O2.spin x

private theorem radial_norm (x : AsymptoticVector3) : ‖radialSq x‖ = ‖L x‖ ^ 2 := by
  rw [radialSq, norm_dotProduct_self, spin_length]

private theorem read_dot (x : AsymptoticVector3) : O2.readSpin ω x = dual x ⬝ᵥ ω x := by
  rw [dual, smul_dotProduct, dotProduct_comm, O2.readSpin, div_eq_inv_mul]
  rfl

variable {x : AsymptoticVector3}

private theorem spin_jet (v : AsymptoticVector3) (hv : ‖v‖ < 1) :
    JetBound (Metric.closedBall 0 1) (fun w => O2.spin (pos x w)) v ‖L x‖ :=
  (CJet.inj2 (CJet.spin2 (jet_hor_pos x hv))).mono_set fun _ => mem_closedBall_zero_iff.mp

private theorem spin_reg (x : AsymptoticVector3) : RegularOn (fun v => O2.spin (pos x v)) small :=
  ((regular_pos x).clm O2.spin).mono (subset_univ _)

private theorem spin_short (x : AsymptoticVector3) :
    Short 2 small (fun v => O2.spin (pos x v)) ‖L x‖ :=
  Short.of_cjet Metric.isOpen_ball (spin_reg x) (norm_nonneg _) fun _ hv =>
    spin_jet _ (mem_small.mp hv)

private theorem radial_ne (hx : Spot x) : radialSq x ≠ 0 :=
  norm_ne_zero_iff.mp (by
    rw [radial_norm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx.horiz.ne'))

private theorem radial_ne_pos (hx : Spot x) {v : AsymptoticVector3} (hv : ‖v‖ < 1) :
    radialSq (pos x v) ≠ 0 :=
  radial_ne (hx.of_cell (hx.pos_mem_cell.mpr hv))

private theorem dual_reg (hx : Spot x) : RegularOn (fun v => dual (pos x v)) small :=
  (((spin_reg x).dot (spin_reg x)).inv
    (fun _ hv => radial_ne_pos hx (mem_small.mp hv))).smul (spin_reg x)

private theorem dual_jet (hx : Spot x) (v : AsymptoticVector3) (hv : ‖v‖ < 1) :
    JetBound (Metric.closedBall 0 1) (fun w => dual (pos x w)) v ‖L x‖⁻¹ := by
  have hj := spin_jet (x := x) v hv
  have hr : JetBound (Metric.closedBall 0 1) (fun w => radialSq (pos x w)) v
      (‖L x‖ * ‖L x‖) := hj.dot hj
  exact ((hr.inv (radial_ne_pos hx hv)
    (by rw [radial_norm, (len_pos_at hx hv).1, pow_two])).smul hj).mono (by trop [])

private theorem dual_short (hx : Spot x) :
    Short 2 small (fun v => dual (pos x v)) ‖L x‖⁻¹ :=
  Short.of_cjet Metric.isOpen_ball (dual_reg hx) (by positivity)
    fun _ hv => dual_jet hx _ (mem_small.mp hv)

/-- Package vorticity and tag for storage. -/
def pack (ω : AsymptoticVector3 → AsymptoticVector3) (q : AsymptoticVector3 → Tag) : Data :=
  fun x => (O2.readSpin ω x, q x)

theorem pack_sub (ω ω' : AsymptoticVector3 → AsymptoticVector3) (q q' : AsymptoticVector3 → Tag) :
    pack ω q - pack ω' q' = pack (ω - ω') (q - q') := by
  funext x
  refine Prod.ext ?_ rfl
  change O2.readSpin ω x - O2.readSpin ω' x = O2.readSpin (ω - ω') x
  rw [read_dot, read_dot, read_dot, Pi.sub_apply, dotProduct_sub]

variable [Params] {s : Shape} {A B : ℝ} {d : Data}

theorem pseudo (hd : d.Fits s A B) : Pseudo d.ω := by
  intro g x
  rw [Data.ω, Data.ω, O2.spin_act, map_smul, smul_comm, Data.b, hd.equiv]; rfl

theorem tag_symm (hd : d.Fits s A B) (g : O2) (x) :
    d.tag (g.act x) = Tag.act g (d.tag x) := by rw [Data.tag, hd.equiv]; rfl

theorem film (hd : d.Fits s A B) : Stamp s A d.tag where
  reg := hd.reg.snd
  supp _ hx := by rw [Data.tag, hd.outside hx]; rfl
  co _ hx := (hd.co _ hx).snd

theorem pack_id (hd : d.Fits s A B) (hs : s.Good) : pack d.ω d.tag = d := by
  funext x
  refine Prod.ext ?_ rfl
  change O2.readSpin d.ω x = d.b x
  rw [O2.readSpin, Data.ω, smul_dotProduct, smul_eq_mul]
  by_cases hx : s.mark x
  · exact mul_div_cancel_right₀ _ (radial_ne (hs.box hx))
  · rw [Data.b, hd.outside hx]
    simp

variable [FarApart]

/-- The axis causes no difficulty for near-internality when we use
the support gap. -/
theorem ni_read {J : Type} {J₀ : ℕ → Type} [Model J J₀]
    {S : Set J} {w : J → AsymptoticVector3 → AsymptoticVector3} {y : J → AsymptoticVector3}
    (hw : NearlyInternalOn (fun z => w z (y z)) S) (hy : NearlyInternalOn y S)
    (h : ∀ z ∈ S, w z (y z) ≠ 0 → ∃ s : Shape, s.Good ∧ s.mark (y z)) :
    NearlyInternalOn (fun z => O2.readSpin (w z) (y z)) S := by
  have hv := hy.clm O2.spin
  refine (NearlyInternalOn.inv_smul_masked (hw.dot hv)
    (hv.dot hv) (c := ds (-200)) (cpowN_pos _) ?_).congr
    fun _ _ => div_eq_inv_mul ..
  intro z hz hn
  have he : w z (y z) ≠ 0 := fun he => hn (by rw [he, zero_dotProduct])
  obtain ⟨s, hs, hx⟩ := h z hz he
  refine ⟨asymptoticVector_dot_self_nonneg _, ?_⟩
  rw [norm_dotProduct_self, spin_length]
  trop [hs.L_ge hx]

theorem vort (hd : d.Fits s A B) (hs : s.Good) : s.Vort A B d.ω := by
  have hr : Regular d.ω := hd.reg.fst.smul (RegularOn.id.clm _)
  refine ⟨hr, fun x hx => ?_, O2.cdiv_pseudo (pseudo hd), fun x hx => ?_, fun x hx hc => ?_⟩
  · rw [Data.ω, Data.b, hd.outside hx]
    simp
  · exact ((hd.co x hx).fst.smul (spin_co hs hx)).mono (mul_comm ..).le
  · refine Weak.pi (fun i => ((hd.weak _ hx hc).smul ((spin_short x).apply i)).congr
      (fun _ _ => ?_))
    exact mul_comm ..

theorem pack_fits {q : AsymptoticVector3 → Tag} (hs : s.Good) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hw : s.Vort A B ω) (hq : Stamp s A q) (hp : Pseudo ω)
    (ht : ∀ (g : O2) x, q (g.act x) = Tag.act g (q x)) :
    (pack ω q).Fits s A B := by
  have hn : NearlyInternal (O2.readSpin ω) :=
    ni_read (w := fun _ => ω) hw.reg.ni NearlyInternalOn.id
      (fun _ _ hx => ⟨_, hs, not_not.mp fun he => hx (hw.supp he)⟩)
  have hv x (hx : ¬s.mark x) : O2.readSpin ω x = 0 := by rw [read_dot, hw.supp hx, dotProduct_zero]
  have hc x (hx : s.mark x) : s.Co x (O2.readSpin ω) A := by
    rw [funext (read_dot (ω := ω))]
    have hd := Shape.Co.of_box_jet (f := dual) hs hx (dual_reg (hs.box hx))
      (fun v hv => (dual_jet (hs.box hx) v hv).mono_set
        (fun _ hh => mem_closedBall_zero_iff.mpr (le_trans hh (by trop []))))
    exact (hd.dot (hw.co hx)).mono (by trop [ha])
  refine
    { nonneg := ha
      weak_nonneg := hb
      reg := (Shape.Co.global_regular hs hn hv hc).prod hq.reg
      support := fun x he => not_not.mp fun hx => he (Prod.ext (hv x hx) (hq.supp hx))
      equiv := fun g x => Prod.ext (O2.read_act (fun g => hp g x) g) (ht g x)
      co := fun x hx => (hc x hx).prodMk_same (hq.co hx)
      weak := fun x hx he => ?_ }
  change Weak _ (fun v => O2.readSpin ω (pos x v)) B
  simp_rw [read_dot]
  unfold dotProduct
  refine Weak.sum hb (fun i _ => ?_)
  exact (((hw.weak hx he).apply i).smul ((dual_short (hs.box hx)).apply i)).mono (by trop [hb])

variable {r R : ℝ} {c : Route} {e : Delta} {p : AsymptoticVector3 → AsymptoticVector3}

namespace Route.Valid

theorem sound (h : c.Valid r R) (hp : Pose r p) (he : Disk c.shape R e) :
    Sound c.shape r R (c.atPose p e) where
  scene := ⟨h.good, h.rates, hp, h.tame.add (he.tame.mono (by trop []))⟩
  splits := by
    obtain ⟨d, hb, hv⟩ := h.splits
    refine ⟨_, _, vort hb h.good, (vort hv h.good).add (he.vort.mono (by trop []) (by trop [])), ?_⟩
    funext x
    change _ = d.ω x + ((c.data - d).ω x + (e x).1.2)
    change _ = d.b x • O2.spin x + ((c.data.b x - d.b x) • O2.spin x + _)
    rw [sub_smul, ← add_assoc, add_sub_cancel]
    rfl
  film := (film h.splits.total).add (he.film.mono (by trop []))
  sway := he.sway

theorem turn (h : c.Valid r R) {g : O2} {p' : AsymptoticVector3 → AsymptoticVector3}
    (hp : ∀ x, p' (g.act x) = g.act (p x)) :
    (c.atPose p e).Turn g (c.atPose p' (Delta.act g e)) := by
  have he x : Delta.act g e (g.act x) = Fields.act g (e x) := by simp [Delta.act]
  refine
    { p := hp
      y := fun x => by simp only [atPose, h.equiv, he, map_add]; rfl
      ω := fun x => by simp only [atPose, pseudo h.splits.total g, he, map_add, smul_add]; rfl
      q := fun x => by simp only [atPose, tag_symm h.splits.total, he, map_add]; rfl
      B := fun x => by simp only [atPose, he]; rfl }

theorem entry (h : c.Valid r R) : (c.atPose p 0).data = c.data := by
  have hw : (c.atPose p 0).ω = c.data.ω := by funext x; exact add_zero _
  have hq : (c.atPose p 0).q = c.data.tag := by funext x; exact add_zero _
  change pack (c.atPose p 0).ω (c.atPose p 0).q = _
  rw [hw, hq]
  exact pack_id h.splits.total h.good

theorem inc (h : c.Valid r R) (he : Disk c.shape R e)
    (ht : ∀ g, (c.atPose p e).Turn g (c.atPose p e)) :
    let d := (c.atPose p e).data
    Data.Err c.shape ((ds (-0.01))⁻¹ • (d - c.data)) ∧
    c.shape.Tame R (de (-1.77)) ((c.atPose p e).y - c.y) := by
  intro d
  let f := c.atPose p e
  have hw : f.ω - c.data.ω = fun x => (e x).1.2 := funext fun _ => add_sub_cancel_left ..
  have hq : f.q - c.data.tag = fun x => (e x).2.1 := funext fun _ => add_sub_cancel_left ..
  have hy : (c.atPose p e).y - c.y = fun x => (e x).1.1 := funext fun _ => add_sub_cancel_left ..
  have hd : Data.Fits c.shape (de (-0.27)) (de (-1.835)) (d - c.data) := by
    have hd : d - c.data = pack (f.ω - c.data.ω) (f.q - c.data.tag) := by
      rw [← pack_sub, pack_id h.splits.total h.good]; rfl
    rw [hd]
    refine pack_fits h.good (by trop []) (by trop []) (hw.symm ▸ he.vort)
      (hq.symm ▸ he.film) (fun g x => ?_) (fun g x => ?_)
    · unfold f
      simp only [Pi.sub_apply, (ht g).ω, pseudo h.splits.total g, map_sub, smul_sub]
    · unfold f
      simp only [Pi.sub_apply, (ht g).q, tag_symm h.splits.total, map_sub]
  rw [hy]
  exact ⟨(hd.smul _).mono (by trop []) (by trop []), he.tame⟩

end Route.Valid

/-- At a symmetric seam, storage after reset gives exactly the
physical tag and raw fields. -/
theorem Sound.seam {f : Slice} (h : Sound s r R f) (ht : ∀ g, f.Turn g f) :
    f.raw = (f.data.reset (Function.invFun f.Φ)).raw ∧
    f.ink = (f.data.reset (Function.invFun f.Φ)).tag := by
  let ψ := Function.invFun f.Φ
  have ha x : f.Φ (ψ x) = x := h.chart.right x
  have he (g : O2) x : ψ (g.act x) = g.act (ψ x) := by
    apply h.chart.bijective.1
    rw [ha, (ht g).chart, ha]
  have hz x : f.Z x = O2.spin x := by
    rw [Slice.Z, ← spin_eq h.ξ_regular (fun g => (ht g).xi), inv_mulVec _ (h.ξ_unit x)]
  have hp : Pseudo f.ω := fun g => (ht g).ω
  refine ⟨funext (fun x => Prod.ext ?_ (Prod.ext ?_ rfl)), rfl⟩
  · change (jacobianWithin univ ψ x).adjugate *ᵥ f.ω (ψ x) =
      ((jacobianWithin univ ψ x).det * O2.readSpin f.ω (ψ x)) • O2.spin x
    rw [← O2.reconstruct (fun g => hp g (ψ x)), ← spin_eq h.chart.regInv he,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, mul_comm]
  · change (f.q (ψ x)).g • f.span (ψ x) = (f.q (ψ x)).g • O2.spin x
    rw [Slice.span, hz, spin_eq h.chart.reg (fun g => (ht g).chart), ha]

theorem Batch.data {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J}
    {f : J → Slice} {s : J → Shape} (h : Batch S s r R f) :
    NearlyInternalOn (fun z => (f z.1).data z.2) (S ×ˢ univ) := by
  unfold Slice.data
  refine NearlyInternalOn.prod ?_ h.q
  refine ni_read (S := S ×ˢ (univ : Set AsymptoticVector3))
    (w := fun z => (f z.1).ω) (y := Prod.snd) h.ω NearlyInternalOn.id.snd ?_
  intro z hz he
  have hs := h.sound _ hz.1
  exact ⟨s z.1, hs.good, not_not.mp (fun hx => he (hs.splits.supp hx))⟩

omit [FarApart] in
theorem Pencil.data {f : 𝓡 → Slice} (h : Pencil s r R f) :
    Data.Plot (fun z => (f z).data) := by
  intro x
  simp only [Slice.data, read_dot]
  exact ((Disc.const _).dot (h.ω x)).prodMk (h.q x)

end HarmonicTransfer.Tip.Step

end

end OAI.MathematicalPhysics.NavierStokes
