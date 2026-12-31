module

public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMapDefs
public import OAI.MathematicalPhysics.NewtonianGravity.AngularDefs
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMap
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.Constructions

/-!
# Regularized flow with physical readout

For passages with ordinary initial point. Along any passage, `flowPhys` gives
the ordinary phase point at ordinary times, and its physical reading (omitting
the missing momentum) at contacts. Continuous observables on physical states
independent of any pair momentum therefore give continuous functions along
passages.

This uses the general `RegSys` theory. See also e.g. `TidePass` for applications.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.RegSys

open Set Filter
open scoped Topology

variable {ι Z : Type} {d : ℕ}
variable [Fintype ι]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (R : RegSys ι d Z)

/-- Start at an ordinary state, take the flow and read off physical variables.
At contact the missing pair momentum reads as zero. -/
def flowPhys (t : ℝ) (z : Z) : Z :=
  R.phys (R.flow (R.H z) t (R.ofOrd z))

variable {R} {t u : ℝ} {z w : Z}

lemma Good.ordinary_phys {h : ℝ} {x : RegPoint ι Z} (hx : R.Good h x) (hR : R.Valid) :
    R.phys x ∈ R.ordinary ↔ x.Ordinary := by
  constructor
  · intro h
    rcases hx.ordinary_or_contact hR with ho | ⟨i, hi⟩
    · exact ho
    · exact (h.2 i ((hx.contact_iff hR).mp hi)).elim
  · intro ho
    rw [phys_of_ordinary R ho]
    exact hx.mem_ordinary hR ho

lemma PassOrd.subpass (hp : R.PassOrd z w t) (hu : u ∈ uIcc 0 t) :
    R.Pass (R.H z) (R.ofOrd z) (R.flow (R.H z) u (R.ofOrd z)) u :=
  R.pass_flow (uIcc_subset_times hp.pass.mem_times hu)

lemma PassOrd.flowPhys_eq [FiniteDimensional ℝ Z] (hp : R.PassOrd z w t) (hR : R.Valid) :
    R.flowPhys t z = w := by
  rw [flowPhys, hp.pass.flow hR, phys_ofOrd hp.right_mem]

lemma PassOrd.flowPhys_mem (hp : R.PassOrd z w t) (hR : R.Valid) (hu : u ∈ uIcc 0 t) :
    R.flowPhys u z ∈ R.dom := (hp.subpass hu).good_right.mem_dom hR

lemma PassOrd.flowPhys_of_mem (hp : R.PassOrd z w t) (hR : R.Valid) (hu : u ∈ uIcc 0 t)
    (ho : R.flowPhys u z ∈ R.ordinary) : R.PassOrd z (R.flowPhys u z) u := by
  have hs := hp.subpass hu
  have hr := (hs.good_right.ordinary_phys hR).mp ho
  have h := hs.passOrd hR (ordinary_ofOrd hp.left_mem) hr
  rw [flowPhys, phys_of_ordinary _ hr]
  rwa [read_ofOrd hp.left_mem] at h

lemma Morphism.flowPhys {κ W : Type} [Fintype κ] {e : ℕ}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {S : RegSys κ e W} {ρ : ι → κ} {a b : ℝ} {f : Z →L[ℝ] W}
    (hf : R.Morphism S ρ a b f) (hp : R.PassOrd z w t) (hu : u ∈ uIcc 0 t) :
    S.flowPhys (a / b * u) (f z) = f (R.flowPhys u z) := by
  have hs := hp.subpass hu
  have h := hf.pass hs
  rw [push_ofOrd _ _ _ _ _ hp.left_mem, ← hf.energy z hp.left_mem] at h
  rw [RegSys.flowPhys, h.flow hf.target]
  exact hf.phys_push hs.good_right

variable {B : Type*} [NormedAddCommGroup B]

namespace FamilyOn

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {F : A → RegSys ι d Z} {s : Set A} {a : A}
variable (hF : FamilyOn F s) (ha : a ∈ s)
variable {g : A → Z → B}
variable (hg : ∀ a ∈ s, ∀ i z v, g a (z + (F a).inj i (0, v)) = g a z)
include hF ha hg

omit [NormedAddCommGroup B] in
private lemma local_phys {x : RegPoint ι Z} {h : ℝ} (hx : (F a).Good h x) :
    ∃ L : A × RegPoint ι Z → Z, AnalyticAt ℝ L (a, x) ∧ L (a, x) ∈ (F a).dom ∧
      ∀ᶠ p in 𝓝[{p | ∃ h, (F p.1).Good h p.2}] (a, x),
        g p.1 ((F p.1).phys p.2) = g p.1 (L p) := by
  have hv := hF.valid a ha
  obtain ⟨c, hc⟩ := hx.exists_has hv
  have hr : AnalyticAt ℝ (fun p : A × RegPoint ι Z => p.2.read c) (a, x) :=
    (RegPoint.analyticAt_read hc).comp_of_eq analyticAt_snd rfl
  have he : ∀ᶠ p : A × RegPoint ι Z in 𝓝 (a, x), p.2.Has c ∧ p.1 ∈ s :=
    ((continuousAt_snd (p := (a, x))).eventually ((RegPoint.isOpen_has c).eventually_mem hc)).and
      (continuousAt_fst.eventually (hF.isOpen.eventually_mem ha))
  cases c with
  | none =>
    refine ⟨_, hr, (hx.mem hv hc).1, ?_⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with p hp
    rw [phys_of_ordinary _ hp.1]
  | some i =>
    refine ⟨fun p => (F p.1).base i (p.2.read (some i)), ?_, (hx.mem hv hc).2.1, ?_⟩
    · exact (hF.analyticAt_base ha i _).comp_of_eq (analyticAt_fst.prod hr) rfl
    · filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with p hp hps
      obtain ⟨_, hp⟩ := hp
      rw [hp.phys_of_has (hF.valid _ hps.2) hps.1, invert_eq_base_add, hg _ hps.2]

lemma analyticWithinAt_phys [NormedSpace ℝ B]
    (hd : ∀ a ∈ s, ∀ z ∈ (F a).dom, AnalyticAt ℝ (Function.uncurry g) (a, z))
    {x : RegPoint ι Z} {h : ℝ} (hx : (F a).Good h x) :
    AnalyticWithinAt ℝ (fun p : A × RegPoint ι Z => g p.1 ((F p.1).phys p.2))
      {p | ∃ h, (F p.1).Good h p.2} (a, x) := by
  obtain ⟨L, hL, hm, he⟩ := hF.local_phys ha hg hx
  have h := (hd _ ha _ hm).comp_of_eq (analyticAt_fst.prod hL) rfl
  exact h.analyticWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin ⟨_, hx⟩)

variable (hc : ∀ a ∈ s, ∀ z ∈ (F a).dom, ContinuousAt (Function.uncurry g) (a, z))
include hc

lemma continuousWithinAt_phys {x : RegPoint ι Z} {h : ℝ} (hx : (F a).Good h x) :
    ContinuousWithinAt (fun p : A × RegPoint ι Z => g p.1 ((F p.1).phys p.2))
      {p | ∃ h, (F p.1).Good h p.2} (a, x) := by
  obtain ⟨L, hL, hm, he⟩ := hF.local_phys ha hg hx
  have h := (hc _ ha _ hm).comp_of_eq (continuousAt_fst.prodMk hL.continuousAt) rfl
  exact h.continuousWithinAt.congr_of_eventuallyEq_of_mem he ⟨_, hx⟩

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ A]

lemma continuousAt_flowPhys (hp : (F a).PassOrd z w t) (hu : u ∈ uIcc 0 t) :
    ContinuousAt
      (fun p : A × ℝ × Z => g p.1 ((F p.1).flowPhys p.2.1 p.2.2))
      (a, u, z) := by
  have hz := hp.left_mem
  have ht := (hp.subpass hu).mem_times
  let p₀ := (a, u, z)
  let G (p : A × ℝ × Z) := (p.1, (F p.1).H p.2.2, p.2.1, (F p.1).ofOrd p.2.2)
  have hv : ContinuousAt (fun p : A × ℝ × Z => (p.1, p.2.2)) p₀ :=
    continuousAt_fst.prodMk continuousAt_snd.snd
  have hG : ContinuousAt G p₀ :=
    continuousAt_fst.prodMk (((hF.analyticAt_H ha hz).continuousAt.comp_of_eq hv rfl).prodMk
      (continuousAt_snd.fst.prodMk ((hF.analyticAt_ofOrd ha hz).continuousAt.comp_of_eq hv rfl)))
  have he : ∀ᶠ p in 𝓝 p₀, (F p.1).Good (G p).2.1 (G p).2.2.2 :=
    (hv.eventually (hF.isOpen_ordinary.eventually_mem ⟨ha, hz⟩)).mono fun _ hm => good_ofOrd hm.2
  have hf := (hF.continuousWithinAt_flow ha ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hG, he⟩)
  exact (hF.continuousWithinAt_phys ha hg hc
    (hp.subpass hu).good_right).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨continuousAt_fst.prodMk_nhds hf,
        ((hG.eventually (hF.eventually_times ha ht)).and he).mono fun _ h =>
          ⟨_, (pass_flow _ (h.1 h.2)).good_right⟩⟩)

end FamilyOn

variable {g : Z → B}

variable {h : ℝ} {I : Set ℝ} {f : ℝ → RegPoint ι Z}

lemma Arc.continuousOn_phys (hf : R.Arc h f I) (hR : R.Valid)
    (hg : ∀ i z v, g (z + R.inj i (0, v)) = g z) (hc : ContinuousOn g R.dom) :
    ContinuousOn (fun t => g (R.phys (f t))) I := by
  intro t ht
  have hs := (hR.familyOn (A := ℝ)).continuousWithinAt_phys (a := t) (g := fun _ => g)
    (mem_univ _) (fun _ _ => hg)
    (fun _ _ _ hz => (hc.continuousAt (hR.isOpen.mem_nhds hz)).comp_of_eq continuousAt_snd rfl)
    (hf.good ht)
  exact hs.comp_of_eq (continuousWithinAt_id.prodMk (hf.continuous t ht))
    (fun _ hu => ⟨_, hf.good hu⟩) rfl

lemma PassOrd.continuousOn_flowPhys [FiniteDimensional ℝ Z]
    (hp : R.PassOrd z w t) (hR : R.Valid)
    (hg : ∀ i z v, g (z + R.inj i (0, v)) = g z) (hc : ContinuousOn g R.dom) :
    ContinuousOn (fun u => g (R.flowPhys u z)) (uIcc 0 t) := by
  exact ((hR.arc_flow _ _).mono (uIcc_subset_times hp.pass.mem_times)).continuousOn_phys hR hg hc

lemma Arc.hasDerivWithinAt_phys (hf : R.Arc h f I) (ht : t ∈ I) (ho : (f t).Ordinary) :
    HasDerivWithinAt (fun u => R.phys (f u)) (R.vec (R.phys (f t))) I t := by
  rw [phys_of_ordinary _ ho]
  refine (hf.deriv ht ho).congr_of_eventuallyEq_of_mem ?_ ht
  exact ((hf.continuous t ht).eventually (RegPoint.isOpen_ordinary.eventually_mem ho)).mono
    fun _ => phys_of_ordinary R

omit [NormedAddCommGroup B] in
lemma Good.eq_of_invariant {x : RegPoint ι Z} {c : Option ι}
    (hx : R.Good h x) (hR : R.Valid) (hc : x.Has c)
    (hg : ∀ i z, g (R.invert i z) = g z) :
    g (R.phys x) = g (x.read c) := by
  cases c with
  | none => rw [phys_of_ordinary _ hc]
  | some i => rw [hx.phys_of_has hR hc, hg]

/-- A first integral invariant under chart inversion, e.g., angular momentum. -/
lemma Pass.invariant [NormedSpace ℝ B] {x y : RegPoint ι Z}
    (hp : R.Pass h x y t) (hR : R.Valid)
    (hg : ∀ i z, g (R.invert i z) = g z) (hc : Differentiable ℝ g)
    (hd : ∀ z ∈ R.ordinary, fderiv ℝ g z (R.vec z) = 0) :
    g (R.phys y) = g (R.phys x) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hp
  refine hf.eq_of_deriv_zero ordConnected_uIcc (k := fun u => g (R.phys (f u)))
    ?_ ?_ right_mem_uIcc left_mem_uIcc
  · intro u hu
    obtain ⟨c, hh⟩ := (hf.good hu).exists_has hR
    have hr := hc.continuous.continuousAt.comp (RegPoint.analyticAt_read hh).continuousAt
    refine (hr.comp_continuousWithinAt (hf.continuous u hu)).congr_of_eventuallyEq_of_mem ?_ hu
    filter_upwards [self_mem_nhdsWithin,
      (hf.continuous u hu).eventually ((RegPoint.isOpen_has c).eventually_mem hh)] with v hv hh
    exact (hf.good hv).eq_of_invariant hR hh hg
  · intro u hu ho
    rw [← hd _ (((hf.good hu).ordinary_phys hR).mpr ho)]
    exact (hc _).hasFDerivAt.comp_hasDerivWithinAt u (hf.hasDerivWithinAt_phys hu ho)

lemma wedge_invert (u : V d × V d) :
    wedge (Kepler.invert u).1 (Kepler.invert u).2 = wedge u.1 u.2 := by
  unfold Kepler.invert
  dsimp only
  by_cases h : u.2 = 0
  · simp only [h, smul_zero, map_zero]
  · vector [wedge_self u.2, norm_ne_zero_iff.mpr h]

end OAI.MathematicalPhysics.NewtonianGravity.RegSys
