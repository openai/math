module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.ConeStep
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreSinglePlateau
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Solving in flat space

Pass to a diagonal in the cone solving, leaving only regular source.
Then invoke the regular (Fourier) solve. Includes the special case of a
quadratic forcing: up to our Lin of an angularly screened field, the
source fed to the regular solve is still that exact forcing — as
required there for the stronger radiation conclusion.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.Plateau.Tac
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : Budget} {w A a c : Hy ℝ} {f : Hy (X → E)} {z : Hy X}

/-- The larger testing scale can be paid for by powers. -/
lemma round_widen (ha : Ev (0 < a ∧ a ≤ c))
    (hf : ∀ k : ℕ, RoundAt β a (A * (a/c)^k) f z) :
    RoundAt β c A f z := by
  intro k
  let L : Hy (X →L[ℝ] X) := (c / a) • ContinuousLinearMap.id ℝ X
  let g : Hy (X → E) := fun y => f ((disk a z).go y)
  have h : JetAt β k (A * (a/c)^k) g (L 0) := by
    simp only [map_zero]
    exact hf k k
  have cost : max 1 ‖L‖ ^ k * (A * (a/c)^k) ≲[β] A := by
    have e : Ev (max 1 ‖L‖ * (a/c) = 1) := ha.mono fun t => by
      have hc := t.1.trans_le t.2
      simp only [L,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hc t.1),
        ContinuousLinearMap.norm_id, mul_one,
        max_eq_right ((one_le_div t.1).mpr t.2)]
      have := t.1
      field_simp
    have q : Ev ((max 1 ‖L‖ * (a/c)) ^ k = 1) := e.mono fun x => by rw [x,one_pow]
    simp only [mul_pow] at q
    ugrow [q]
  have j : JetAt β k A (fun y => g (L y)) 0 :=
    .of_bound (B := max 1 ‖L‖ ^ k * jnorm k g (L 0))
      (by ugrow [h.bound,cost]) (h.cd.mono fun d =>
      ⟨d.comp _ L.contDiff.contDiffAt, jnorm_comp_clm L d⟩)
  exact j.congr (ha.mono fun e => .of_forall fun y => by
    change f (z + c • y) = f (z + a • ((c / a) • y))
    rw [smul_smul,mul_div_cancel₀ _ e.1.ne'])

lemma absorb (hw : Ev (0 < w))
    (hf : ∀ k : ℕ, Thin β w (A * (d w z / R w z)^k) f z) :
    Pulse.Reg β w A f z :=
  round_widen ((sizes hw z).mono fun g => ⟨g.1.trans_le g.2.1,g.2.2⟩)
    fun k => (hf k).small hw

variable {g : Hy Fabric} {α : Hy ℝ} {j : ℕ}

lemma absorb_pace (hw : Ev (0 < w)) (hg : ∀ k : ℕ, Pace β w α j k g z) :
    Pulse.Reg β w (level w j 0 z / (R w z ^ 2 * α^3)) g z :=
  absorb hw fun k => (hg (k+1)).mono (by
    simp only [level,pow_succ,pow_zero]
    ugrow [])

end

lemma lin_flatP [Gravity.API] [CovarianceAPI] {f : Fabric} {z : X}
    (hf : ContDiffAt ℝ 2 f z) : Lin 1 f z = flatP f z := by
  have c (i j) : Pulse.principal 1 i j = (2 : ℝ)⁻¹ • (flatCoeff i j + flatCoeff j i) :=
    principal_eq (fun _ => by rw [flatCoeff_symbol]; simp [lead]) i j
  have e : (∑ i, ∑ j, flatCoeff j i *ᵥ pd i (pd j f) z) =
      ∑ i, ∑ j, flatCoeff i j *ᵥ pd i (pd j f) z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [pd_comm hf]
  rw [lin_flat hf,flatP]
  simp only [c,smul_mulVec, ← Finset.smul_sum,add_mulVec,Finset.sum_add_distrib]
  rw [e, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

lemma Quad_flatQ (f : Fabric) : Quad 1 f = flatQ f := by
  funext x
  rw [Quad,dress_one,ground_one,Pi.one_apply,decode_one,rawQuad,quadJet,flatQ,flatQJet]

  have e : WJ.j2 (fun _ => mink) x = ((mink,0),0) := by
    have d (j : Ix) : pd j (fun _ : X => mink) = fun _ => 0 := funext fun _ => pd_const _
    exact Prod.ext (Prod.ext rfl (funext fun _ => pd_const _))
      (funext fun i => funext fun j => show pd i (pd j _) x = 0 from by rw [d,pd_const])
  rw [e]
  rfl

variable [Zoom] [Early]

section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : Hy (ι → X))

lemma plat_flat (f g : Hy (ι → ℝ)) :
    Plateau (fun x : Hy ι => f x ≲[Pulse.flat (y x)] g x) :=
  Plateau.bound_subpow (fun x => b⁻¹ * R 1 (y x)) f g fun _ => FlatCost.huge _

lemma plat_flat_seen (e : Hy (ι → Eye)) (A : Hy (ι → ℝ)) (f : Hy (ι → X → E)) :
    Plateau (fun x : Hy ι => Seen (Pulse.flat (y x)) (e x) (A x) (f x)) := by
  plateau [plat_flat]

lemma plat_flat_polar (w A : Hy (ι → ℝ)) (f : Hy (ι → Fabric)) (z : Hy (ι → X)) :
    Plateau (fun x : Hy ι => Polar (Pulse.flat (y x)) (w x) (A x) (f x) (z x)) := by
  plateau [plat_flat_seen]

lemma plat_flat_ax (w A : Hy (ι → ℝ)) (f : Hy (ι → X → E)) (z : Hy (ι → X)) :
    Plateau (fun x : Hy ι => Ax (Pulse.flat (y x)) (w x) (A x) (f x) (z x)) := by
  plateau [plat_flat_seen]

end

namespace Plane

variable [Bench]

def Source (j : ℕ) (p : Hy Plan) (L : ℝ) (g : Hy Fabric) : Prop :=
  ∀ z : Hy X, FlatDrive p L z False (level 1 j 0 z) g

structure Seed (j : ℕ) (p : Hy Plan) (M : ℝ) (g u : Hy Fabric) : Prop where
  screened : Screened 1 univ (p.quiet weak δ M) u
  thin (z : Hy X) : Thin (Pulse.flat z) 1 (level 1 j 0 z) u z
  regular : RegularSource j (g - Lin 1 u)

def Test (j : ℕ) (p : Hy Plan) (L M : ℝ) (g u : Hy Fabric) (k : ℕ) : Prop :=
  Screened 1 univ (p.quiet weak δ M) u ∧
  ∀ z : Hy X, Thin (Pulse.flat z) 1 (level 1 j 0 z) u z ∧
    Pace (Pulse.flat z) 1 1 j k (skim weak δ L M p 1 g - Lin 1 u) z

variable {L M : ℝ} {j : ℕ}
variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)}
  {p : Hy (I → Plan)} {g : Hy (I → Fabric)}

omit [Zoom] [Early] [Bench] in
lemma everywhere (z : Hy X) : Ev (z ∈ (univ : Set X)) :=
  .of_forall trivial

omit [Zoom] [Early] [Bench] in
lemma space (back : Bool) : Room 1 univ back :=
  fun _ => .of_forall ⟨rfl,rfl⟩

lemma plant [Gravity.API] [Calibrated] [Brief]
    (e : Fades L M) (hp : Steady K p) (hg : Streams K g)
    (hs : ∀ t : Hy I, Ev (t ∈ K) → Source j (p t) L (g t)) :
    ∃ u : Hy (I → Fabric), Streams K u ∧
      ∀ t : Hy I, Ev (t ∈ K) → Seed j (p t) M (g t) (u t) := by
  have pp (m : ℕ) : Plateau (fun u : Hy (I → Fabric) => Streams K u ∧
      ∀ t : Hy I, Ev (t ∈ K) → Test j (p t) L M (g t) (u t) m) := by
    plateau [plat_flat_seen]
  have hw := house_flat.width
  obtain ⟨u,hu⟩ := Plateau.diag pp (fun k =>
    ⟨fun i => rush weak δ L M (p i) 1 1 j (g i) k,
      fun m h => ⟨(venue_flat K).rush_travel L M (fun _ _ => space _) hp hg,
      fun t ht => ⟨house_flat.rush_screened e (space _) _ _, fun z =>
        let c := house_flat.rush_cost e (space (rearward j k)) (p t)
          (fun y _ => (hs t ht y).thin) (everywhere z)
        ⟨c.1.thin.mono (by simp only [Pi.one_apply]; ugrow []), c.2.lower hw h⟩⟩⟩⟩)
  refine ⟨u,(hu 0).1,fun t ht => ?_⟩
  have c (k) := (hu k).2 t ht
  refine ⟨(c 0).1, fun z => ((c 0).2 z).1, fun z => ?_⟩
  have l := house_flat.lees_reg e (everywhere z) (hs t ht z)
  have s := absorb_pace hw fun k => ((c k).2 z).2
  refine ((l.add s).mono (by simp only [level,pow_zero,Pi.one_apply]; ugrow [])).congr ?_
  exact .of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm)

variable [Gravity.API] [CovarianceAPI] [Brief]

section
variable {p : Hy Plan} {g u v : Hy Fabric}

lemma Seed.quadratic (hm : 0 ≤ M) (hu : Seed 0 p M g u)
    (hq : QuadraticStart p 1 g) (hw : weak = true) (h : Hy Half) :
    Quadratic (p.quiet weak δ M h)ᶜ (g - Lin 1 u) := by
  obtain ⟨f,b,e⟩ := hq
  refine ⟨f,-u,b,?_,fun z => (hu.thin z).neg.mono (by simp only [level,pow_zero]; ugrow []),?_,?_⟩
  · rw [hw]
    filter_upwards [δ_pos,e] with i d e x n
    change _ ∈ ((p.beam.sector _)ᶜ)ᶜ
    rw [compl_compl]
    exact Beam.area_subset_sector _ (by positivity) (e.1 x n)
  · filter_upwards [hu.screened.ongoing] with i b z n
    rw [hw] at b ⊢
    exact b z trivial fun m => n (by simp [m])
  · have d : Ev (∀ z, ContDiffAt ℝ 2 (-u) z) :=
      ev_forall.mpr fun z => ((hu.thin z).cd house_flat.width 2).mono fun t => t.neg
    filter_upwards [d,e] with i d e
    have t : flatP (-u) = Lin 1 (-u) := funext fun z => (lin_flatP (d z)).symm
    rw [t,Lin.neg,e.2,one_smul,Quad_flatQ,sub_eq_add_neg]

omit [CovarianceAPI] [Brief] in
lemma recover [Calibrated] (hs : Source j p L g)
    (he : Ev (Lin 1 u = g))
    (ht : ∀ z : Hy X, Thin (Pulse.flat z) 1 (level 1 j 0 z) u z) (z : Hy X) :
    Polar (Pulse.flat z) 1 (level 1 j 0 z) u z := by
  refine house_flat.polar (everywhere z) (ht z) fun _ _ y c _ => ?_
  have e : level 1 j 0 y ≲[Pulse.flat z] level 1 j 0 z := by
    simp only [level,pow_zero]
    ugrow [c.radial,c.radial.1.pow j]
  exact ⟨((ht y).mono_budget c.budget).mono e,
    (((hs y).thin.mono_budget c.budget).mono (by simp only [Pi.one_apply]; ugrow [e])).congr
      (he.mono fun t => .of_forall (congrFun t))⟩

lemma Seed.soften [Calibrated] {J : ℝ}
    (hu : Seed j p J g u) (e : Fades L J) (e' : Fades J M)
    (hs : Source j p L g) (hq : weak = true → j = 0 ∧ QuadraticStart p 1 g)
    (hv : RegularSolution j (g - Lin 1 u) v)
    (hd : QuietOff j (fun h => Function.support (selector weak δ L J p h)) v)
    (hb : j = 0 → ∀ S : Hy (Set (V 3)), Quadratic S (g - Lin 1 u) →
      QuietOff j (fun _ => S) v) :
    Ev (Lin 1 (u+v) = g) ∧
    ∀ z : Hy X, FlatSignal p M z False (level 1 j 0 z) (u+v) := by
  have he : Ev (Lin 1 (u+v) = g) := by
    have t : Ev (∀ z, Lin 1 (u+v) z = g z) := by
      refine ev_forall.mpr fun z => ?_
      filter_upwards [(hu.thin z).cd house_flat.width 2,(hv.thin z).cd house_flat.width 2,hv.eqn]
        with _ du dv eq
      rw [lin_add (sound_one z) du dv,lin_flatP dv, eq, Pi.sub_apply,add_sub_cancel]
    exact t.mono fun q => funext q
  have le (z : Hy X) : R 1 z ^ j / R 1 z ≲[Pulse.flat z] level 1 j 0 z := by
    simp only [level,pow_zero]; ugrow []
  have ht := recover hs he (fun z => (hu.thin z).add ((hv.thin z).mono (le z)))
  refine ⟨he, fun z => ⟨?_,fun qt => ?_,False.elim⟩⟩
  · exact (ht z).mono (by ugrow [])
  · refine (hu.screened (everywhere z) (Quiet.mono e'.lt.le qt).shutter).seen.add ?_
    obtain ⟨h,c⟩ := ev_exists.mp qt
    obtain ⟨hc,hm⟩ := ev_and.mp c
    have a := le z
    cases hw : weak
    · exact (hd hc (clear_selector e e' hm hw)).mono (by ugrow [a])
    · obtain ⟨rfl,q⟩ := hq hw
      exact (hb rfl _ (hu.quadratic e'.zero q hw h) hc (clear_quiet e' hm)).mono
        (by ugrow [a])

end

variable [Calibrated] [FourierTheory] [FirstCountableTopology I]

lemma solve
    (hk : Ev (IsCompact K)) (hp : Steady K p) (e : Fades L M) (hg : Streams K g)
    (hs : ∀ t : Hy I, Ev (t ∈ K) → Source j (p t) L (g t))
    (hq : weak = true → ∀ t : Hy I, Ev (t ∈ K) → j = 0 ∧ QuadraticStart (p t) 1 (g t)) :
    ∃ u : Hy (I → Fabric), Streams K u ∧ ∀ t : Hy I, Ev (t ∈ K) →
      Ev (Lin 1 (u t) = g t) ∧
      ∀ z : Hy X, FlatSignal (p t) M z False (level 1 j 0 z) (u t) := by
  obtain ⟨J,e₁,e₂⟩ := e.split
  obtain ⟨u,hu,d⟩ := plant e₁ hp hg hs
  obtain ⟨v,hv,k⟩ := FourierTheory.solve j hk (m := fun t => selector weak δ L J (p t))
    (fun _ _ => selector_selects e₁ _) (hp.map _)
    (hg.sub ((venue_flat K).linearize hu)) (fun t ht => (d t ht).regular)
  exact ⟨u+v,hu.add hv,fun t ht =>
    let ⟨a,b,c⟩ := k t ht
    (d t ht).soften e₁ e₂ (hs t ht) (fun w => hq w t ht) a b c⟩

lemma solve_zero (hk : Ev (IsCompact K)) (hp : Steady K p)
    (e : Fades L M) {c : Hy ℝ} (hc : Ev (0 < c)) (hg : Streams K g)
    (hs : ∀ t : Hy I, Ev (t ∈ K) → ∀ z : Hy X,
      FlatDrive (p t) L z False (c / R 1 z) (g t))
    (hq : weak = true → ∀ t : Hy I, Ev (t ∈ K) → QuadraticStart (p t) c (g t)) :
    ∃ u : Hy (I → Fabric), Streams K u ∧ ∀ t : Hy I, Ev (t ∈ K) →
      Ev (Lin 1 (u t) = g t) ∧
      ∀ z : Hy X, FlatSignal (p t) M z False (c / R 1 z) (u t) := by
  have s (t : Hy I) (ht : Ev (t ∈ K)) : Source 0 (p t) L (c⁻¹ • g t) := fun z =>
    ((hs t ht z).const_smul .rfl).mono (by simp only [level,pow_zero]; ugrow [])
  have q (hw : weak = true) (t : Hy I) (ht : Ev (t ∈ K)) :
      QuadraticStart (p t) 1 (c⁻¹ • g t) := by
    obtain ⟨f,b,d⟩ := hq hw t ht
    refine ⟨f,b,?_⟩
    filter_upwards [d,hc] with _ d c
    exact ⟨d.1, by rw [d.2,one_smul,inv_smul_smul₀ c.ne']⟩
  obtain ⟨u,hu,d⟩ := solve hk hp e (hg.scale c⁻¹) s (fun w t k => ⟨rfl,q w t k⟩)
  refine ⟨c • u,hu.scale c,fun t ht => ⟨?_,fun z => ?_⟩⟩
  · filter_upwards [(d t ht).1,hc] with i e c
    rw [Pi.smul_apply,lin_smul,e,Pi.smul_apply,smul_inv_smul₀ c.ne']
  · exact (((d t ht).2 z).const_smul .rfl house_flat.width).mono
      (by simp only [level,pow_zero]; ugrow [])

end Plane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
