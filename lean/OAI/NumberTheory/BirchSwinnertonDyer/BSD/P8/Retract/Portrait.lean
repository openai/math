module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Retract.Whole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Clamp.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Taper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds.RapidBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Substitution.PullResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Old

/-!
# The projected disk Euler formula on the closed restricted model

Global pair with projector, using either of our schedules. Focus
the whole-plane formulas by holomorphic substitution onto any disk.
We recover the actual closed fixed spaces of the local theorem
and the actual realization, hence can use that theorem for cohomology.
This gives the projected disk Euler formula for normalized potential from
the restricted pivot determinants.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P8.Retract
open P3 Vol Paired Depth Lv P4 Spec Relative Clamp StepDown Germ Ramp Tier

variable {P : Probe} [P.Saturated] {Q : Panel P} {b : Q ⟶ Q} {p : Plan}
  {D : Disk} (g : Hol D)

abbrev arena (Q : Panel P) := Q.map (g.coneCat _)

lemma Trained.scheduled (h : Trained Q p) :
    Scheduled (arena g Q) p.exponent (p.rate base) := by
  intro t n
  change Slack (δ (arena g Q) t n) _ _ _
  rw [arena, δ_map]
  obtain ⟨_,_,k,z⟩ := (h.leap t base base).fit n
  exact ⟨h.nonneg _, h.nonneg _, _,k.focus g,z⟩

abbrev Trained.fixed (h : Trained Q p) :
    Fixed (arena g Q) p.exponent (p.rate base) where
  blocks := (h.blocks base).map (g.cone _)
  operates t n := by
    rw [Pair.map_blocks, Blocks.map_get]
    erw [Blocks.map_get (h.blocks base)]
    exact (h.play base t n).emits.focus ((h.blocks base).get t n).isEntire g

abbrev role (b : Q ⟶ Q) : arena g Q ⟶ arena g Q := Pair.mapHom _ b

lemma test_role (b : Q ⟶ Q) (n : ℤ) :
    𝟙 _ - (role g b).f n = (g.coneCat _).map (𝟙 _ - b.f n) := by
  rw [Functor.map_sub, CategoryTheory.Functor.map_id]
  rfl

namespace Lens
variable (h : Lens b p)

lemma stamp (h : Lens b p) : Stamp (role g b) p.exponent (p.rate base) where
  idem := ((Pair.mapFunctor _ (g.coneCat _)).map_comp b b).symm.trans
    (congrArg (Pair.mapHom (g.coneCat _)) h.idem)
  bound n :=
    let ⟨_,a,k,t⟩ := h.test.fit n
    ⟨_,k.focus g,a,t.2⟩
  still n := by
    rw [test_role]
    intro j i
    rw [← (h.op.pinned n).back]
    have e : 𝟙 (Q.R n) = (EntCat.static _).map
        (𝟙 ((EntCat.head _).obj (Q.R n))) := by rw [CategoryTheory.Functor.map_id]
    erw [e, ← Functor.map_sub]
    suffices ∀ f, g.focus (Formal.const f) = Formal.const (g.focus (Formal.const f) 0) from this _
    intro f
    rw [g.focus_const]
    rfl

abbrev view : Window (h.amb.fixed g).pair where
  V n := h.pin.fix n
  blocks := h.K.blocks.map (g.cone _)
  inter := by
    let v (n) : Clamp.Sub ((h.amb.fixed g).pair.R n) := h.pin.fix n
    have e : (fun n => Clamp.incl (v n)) = (fun n => (g.cone _).map (h.j.f n)) :=
      (funext fun n => LSeries.ext (g.focus_const (h.pin.fix n).ι)).symm
    rw [e]
    exact h.j.comm.map (g.cone _)

lemma correct : Correct (role g b) (h.amb.fixed g) (h.view g) := by
  intro n
  refine ⟨p.rate high n, (g.cone _).map (h.pin.paper n),?_,?_⟩
  · rw [test_role]
    exact (h.pin.paper_spec n).emits.focus (h.pin.paper n).isEntire g
  · change _ = Ban.ker (g.focus (h.pin.paper n).series 0)
    rw [h.pin.paper_static n, g.focus_const]
    rfl

lemma length_eq {C : Type*} [Category C] [Abelian C] [LengthInf C]
    {X Y : C} {j : X ⟶ Y} {z : Y ⟶ Y} (h : Summand j z) :
    elen X = erk z := by
  obtain ⟨p,e,rfl⟩ := h
  have := mono_of_mono_fac e
  have := epi_of_epi_fac e
  exact (((LengthInf.std C).rk_comp_mono p j).trans ((LengthInf.std C).rk_of_epi p)).symm

section
variable {g : Hol D} {i : Precision.Index}
  {m : ∀ n, Nursery half (reader i D) ((arena g Q).R n)}
  {U : Taken (arena g Q) m} {z : U.pair ⟶ U.pair}

lemma view_length (hz : Pooled (role g b) U z) (n) :
    lengths ((h.view g).K.map (reader i D)) n =
      erk ((reading _ n .whole).map z) := by
  have s := h.amb.scheduled g
  have a := h.stamp g
  have w := h.correct g
  cases p with
  | unit =>
    have l : ∃ t, Scheduled (arena g Q) linear t := by
      obtain ⟨_,k⟩ := (choose_scripts (train h.rays)).exists
      obtain ⟨_,_,_,_,hs⟩ := k.exists
      exact ⟨_,hs.scheduled _⟩
    exact length_eq (summand_slow (reach_reader i D) s l a w hz n .whole)
  | lin => exact length_eq (summand_linear (reach_reader i D) s a w hz n .whole)

lemma projected_length (hz : Pooled (role g b) U z) (n) :
    lengths ((h.K.map (g.cone _)).map (reader i D)) n =
      erk ((reading _ n .whole).map z) :=
  h.view_length hz n
end

open Potential TopologicalSpace

lemma charge : Charge h.K := Charge.of_hyp h.rapidBounds.hyp

section
variable {Ω : Opens ℂ} {f : ℂ → ℂ} (hf : Substitution Ω f) (hD : D.set ⊆ Ω)
  {i : Precision.Index} {m : ∀ n, Nursery half (reader i D) ((arena (Hol.sub hD hf.analytic) Q).R n)}
  {U : Taken (arena (Hol.sub hD hf.analytic) Q) m} {z : U.pair ⟶ U.pair}

/-- Projected disk formula, including holomorphic substitution. -/
theorem euler (hz : Pooled (role (Hol.sub hD hf.analytic) b) U z) :
    HasEuler LengthInf.chosen (fun n => (reading _ n .whole).map z)
      ((Jensen.potMass h.K.blocks.p).integral (countZeros f D)) := by
  obtain ⟨a,k⟩ := h.charge.euler hf i D hD
  exact (Alternates.mk a k.symm).congr (h.projected_length hz)

end

variable {i : Precision.Index}
  {m : ∀ n, Nursery half (reader i D) ((arena (Hol.self D) Q).R n)}
  {U : Taken (arena (Hol.self D) Q) m} {z : U.pair ⟶ U.pair}

theorem disk (hz : Pooled (role (Hol.self D) b) U z) :
    HasEuler LengthInf.chosen (fun n => (reading _ n .whole).map z)
      ((Jensen.potMass h.K.blocks.p).eval D.set) := by
  have ht : D.set ⊆ (⊤ : Opens ℂ) := fun _ _ => trivial
  have hf : Substitution ⊤ id :=
    .of_preconnected analyticOnNhd_id isPreconnected_univ ⟨0,trivial,1,trivial,zero_ne_one⟩
  have k := h.euler hf ht hz
  rwa [hf.integral_injOn ht Function.injective_id.injOn, Set.image_id] at k

end Lens
end BSD.P8.Retract


open CategoryTheory Category Filter MeasureTheory
open scoped Topology TensorProduct

namespace BSD.P8.Retract
open P3 Vol Paired Dyad Jensen P4 Fold Relative Potential Ramp

variable {P : Probe} [P.Saturated] {Q : Panel P} {b : Q ⟶ Q}

lemma root (h : Input b) : Lens b .unit :=
  (Ramp.eventually_iff.mp (lenses h)).1

lemma linear_choice (h : Input b) : ∃ s, Lens b (.lin s) :=
  let ⟨_,k⟩ := (choose_scripts (lenses h)).exists
  let ⟨_,s,_,_,hs⟩ := k.exists
  ⟨s,hs⟩

namespace Lens

variable {p : Plan} (h : Lens b p)

/-- Restricted potential. -/
abbrev phi := pot h.K.blocks.p

lemma intrinsic (z : ℂ) (hz : Acyclic (Fiber (foldPair h.A) z)) :
    Tendsto h.phi (ap z) (𝓝 (τ (h.restricted z))) :=
  h.rapidBounds.pot_ap (h.acyclic z hz)

lemma center_ac (h : Lens b .unit) (hc : Acyclic (centerPair Q)) :
    Acyclic (h.restricted 0) := by
  apply h.acyclic
  rw [A, h.amb.unit]
  exact hc

lemma taper : BSDSpec.Ports.Pair.Tapered (absSum h.K.blocks.p) :=
  h.rapidBounds.uniformTaper.self h.rapidBounds.sector.nuc

abbrev M := Q.mask b h.idem

lemma ld_eq (u : Lens b .unit) (n) :
    ld (h.K.blocks.p n) = ld (pivots h.M n) := by
  funext z
  rw [h.ld_mask, h.mask.ld_stable u.mask _ .base, u.mask.unit]
  rfl

/-- Conclusion for the projected series, via the intrinsic potentials. -/
lemma result (u : Lens b .unit) : SeriesResult h.M h.phi :=
  .of_rapidBounds h.mask.toStrict h.rapidBounds (h.ld_eq u)

lemma center (h : Lens b .unit) (hc : Acyclic (centerPair Q)) :
    Tendsto (potential h.M) (ap 0) (𝓝 (τ (h.restricted 0))) := by
  rw [← (h.result h).formula]
  apply h.intrinsic
  rw [A,h.amb.unit]
  exact hc

lemma center_id (h : Lens (𝟙 Q) .unit) (hc : Acyclic (centerPair Q)) :
    τ (h.restricted 0) = τ (centerPair Q) := by
  have k := h.center hc
  rw [M, Pair.mask_id] at k
  exact tendsto_nhds_unique k (h.amb.pot_ap _ hc)

open Germ Depth Lv Clamp in
lemma plots (i : Precision.Index) : Plots i b h.phi := by
  refine ⟨h.rapidBounds.summary.normalized, _, h.charge.curvature, fun D => ?_⟩
  let U : Taken (arena (Hol.self D) Q) (fun n => oldNursery i D (Q.R n)) :=
    { blocks := Q.blocks.map (diskRealization i D)
      pools t n := by
        rw [Pair.map_blocks, Blocks.map_get]
        erw [Blocks.map_get Q.blocks]
        exact oldPools i D (Q.blocks.get t n) }
  have hz : Pooled (role (Hol.self D) b) U (Pair.mapHom (diskRealization i D) b) :=
    fun n => oldPools i D (b.f n)
  exact h.disk (U := U) (z := Pair.mapHom (diskRealization i D) b) hz

end Lens

/-! ## The input hypotheses in application -/

open Spec Common OpenPort

private lemma rays {C : Context} {Q : Panel C.R.P.up}
    (h : JumpBridge.ReadyPair C Q) : Rays Q := by
  obtain ⟨k,hk⟩ := h.ticks
  exact ⟨strict_of_ticks h.nonneg h.slender hk, fun t => ⟨k,hk t⟩⟩

variable (B : Basin) {S : Finset Nat.Primes} (hs : Guarded S)

theorem input_act (X : Entries S) {b : ℂ ⊗[ℤ] (X.obj.obj ⟶ X.obj.obj)}
    (hb : tcomp b b = b) : Input (act (analytic B S hs) X X b) where
  idem := act_sq _ X hb
  op := analyticActTicking B S hs X X b
  amb := rays (analyticReadyPair B S hs X)
  mask := rays (analyticMaskReadyPair B S hs X hb)

theorem input_id (X : Entries S) : Input (𝟙 ((analytic B S hs).obj X)) := by
  rw [← act_id]
  apply input_act
  simp

variable {Y : GS ℚ} [Y.IsSplitSemiAV] (hy : Entry S Y.primary)
  {b : ℂ ⊗[ℤ] End Y}

theorem input (hb : IsIdempotentElem b) :
    Input (entryProj (analytic B S hs) hy b) := by
  rw [entryProj_eq, entryAct_eq]
  apply input_act
  erw [← cofTensor_comp, ← endAsHom_mul, hb.eq]

theorem prism (hb : IsIdempotentElem b) :
    Lens (entryProj (analytic B S hs) hy b) .unit :=
  root (input B hs hy hb)


variable (hb : IsIdempotentElem b)

abbrev Record : Prop :=
  SeriesResult (sheet B hs hy hb) (primary B Y b S) ∧
    ∀ i, Plots i (entryProj (analytic B S hs) hy b) (primary B Y b S)

theorem record {p : Plan} (h : Lens (entryProj (analytic B S hs) hy b) p) :
    Record B hs hy hb := by
  have u := prism B hs hy hb
  have e : primary B Y b S = h.phi :=
    (primary_eq B hs hy hb).trans (h.result u).formula.symm
  unfold Record
  rw [e]
  exact ⟨h.result u,h.plots⟩

theorem via_linear : Record B hs hy hb := by
  obtain ⟨_,h⟩ := linear_choice (input B hs hy hb)
  exact record B hs hy hb h

theorem via_root : Record B hs hy hb :=
  record B hs hy hb (prism B hs hy hb)

section

variable (A : AV ℚ) [A.BlochSetup]
  (hg : Entry S A.G.primary) (hc : Acyclic (atCenter B A S hs hg))
  {b : ℂ ⊗[ℤ] End A.toGS} (hb : IsIdempotentElem b)

/-- Central restricted pair. -/
abbrev center := (prism B hs hg (hb.map A.Gact)).restricted 0

include hc

theorem projected :
    FastPair (center B hs A hg hb) ∧
    Acyclic (center B hs A hg hb) ∧
    τ (center B hs A hg hb) = torsion B A b S ∧
    Tendsto (marked B A b S) (ap 0) (𝓝 (torsion B A b S)) := by
  have h := prism B hs hg (hb.map A.Gact)
  refine ⟨h.rapid.fastPair _, h.center_ac hc, ?_⟩
  have ht : Tendsto (marked B A b S) (ap 0) (𝓝 (τ (center B hs A hg hb))) := by
    rw [marked_eq_potential B A hs hg hb]
    exact h.center hc
  rw [torsion,ht.limUnder_eq]
  exact ⟨rfl,ht⟩

end
end BSD.P8.Retract

end OAI.NumberTheory.BirchSwinnertonDyer
