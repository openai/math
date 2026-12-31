module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.PermissibleAngularDependencies
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-! # Charts and section calculus

On a banner we can locally lift the angles; differentiated, this gives
the connection term `tiltDir`. So substituting phases into periodic sheet
functions preserves regularity (we also give a converse), and sections
differentiate using this connection.

Parallel to the Phase calculus in [Structure](../Structure.lean), but here
for absolute sheet functions (no symbol algebra); we use the same
cover lemma to get charts.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack.Banner

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol Asymptotic.FastAngles

variable [Scale] {I : Type} {J : ℕ} {E : Type} (b : Banner I J)

variable [Fintype I] {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-! ## Lift charts -/

/-- Connection direction. -/
def tiltDir (x v : AsymptoticVector3) : I → 𝓡 :=
  fun k => b.grad k x ⬝ᵥ v

omit [Fintype I] in
lemma tiltDir_asymptoticUnitVec (x j) :
    b.tiltDir x (asymptoticUnitVec j) = fun k => b.grad k x j := by
  funext; simp [tiltDir, asymptoticUnitVec]

/-- Local lift of the common phases. -/
structure Chart (Ω : Set AsymptoticVector3) (a : AsymptoticVector3 → I → 𝓡) : Prop where
  isOpen : IsOpen Ω
  reg : RegularOn a Ω
  lattice : ∀ x ∈ Ω, ∀ k, b.theta x k - a x k ∈ cInt
  cd : ∀ x ∈ Ω, ∀ v, dirDerivWithin univ v a x = b.tiltDir x v

variable {b}

lemma OK.charts (hb : b.OK) :
    ∃ d : (I → ℕ) → Set AsymptoticVector3, b.W ⊆ ⋃ n, d n ∧
      ∀ n, OpenRep (d n) ∧ ∃ a, b.Chart (d n ∩ b.W) a := by
  choose u hu hg using hb.lift
  obtain ⟨cover, op⟩ := chartCover hu (fun k n => (hg k n).1)
  refine ⟨fun n => ⋂ k, u k (n k), cover, fun n => ?_⟩
  have o := op n
  choose l hr hl hc using fun k => (hg k (n k)).2
  let Ω := (⋂ k, u k (n k)) ∩ b.W
  let a := fun x k => l k x
  have sub (k) : Ω ⊆ u k (n k) ∩ b.W := fun _ hx => ⟨mem_iInter.mp hx.1 k, hx.2⟩
  have ho : IsOpen Ω := o.isOpen.inter hb.open_W
  have ha : RegularOn a Ω := RegularOn.pi fun k => (hr k).mono (sub k)
  refine ⟨o, a, ho, ha, fun _ hx k => hl k _ (sub k hx), ?_⟩
  intro x hx v
  funext k
  rw [← (ha.regAt (ho.mem_nhds hx)).cdr.dirDerivWithin_apply k v]
  change dirDerivWithin univ v (l k) x = _
  rw [dirDerivWithin_eq_sum_asymptoticUnitVec]
  simp [tiltDir, dotProduct, hc k x (sub k hx), mul_comm]

private lemma Chart.cd_shift {Ω a} (c : b.Chart Ω a) {x} (hx : x ∈ Ω) (ξ v) :
    HasRegularDerivAlongAt x v (fun y => a y + ξ) (b.tiltDir x v) :=
  have h := c.reg.regAt (c.isOpen.mem_nhds hx)
  ((h.cdat v).add (.const ξ)).of_eq (by rw [add_zero, c.cd x hx v])

lemma OK.chart_at (hb : b.OK) {x} (hx : x ∈ b.W) :
    ∃ Ω a, x ∈ Ω ∧ b.Chart Ω a ∧ a x = b.theta x := by
  obtain ⟨d, hd, hc⟩ := hb.charts
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hd hx)
  obtain ⟨a, c⟩ := (hc n).2
  let e := b.theta x - a x
  refine ⟨d n ∩ b.W, fun y => a y + e, ⟨hn, hx⟩,
    ⟨c.isOpen, c.reg.add (.const _), ?_, ?_⟩, by simp [e]⟩
  · intro y hy k
    rw [Pi.add_apply, ← sub_sub]
    exact cInt.sub_mem (c.lattice y hy k) (c.lattice x ⟨hn, hx⟩ k)
  · exact fun y hy v => (c.cd_shift hy e v).eqn

/-! ## Phase substitution -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] {D : Set X}

lemma OK.reg_of_charts (hb : b.OK) (ho : IsOpen D) {f : X → E} {x : X → AsymptoticVector3}
    (hx : NearlyInternal x) (hs : MapsTo x D b.W)
    (hr : ∀ Ω a, b.Chart Ω a → RegularOn f (D ∩ x ⁻¹' Ω)) : RegularOn f D := by
  obtain ⟨d, hd, hc⟩ := hb.charts
  apply regularOn_of_cover ho (fun n => (hc n).1.preimage hx)
  · rw [← preimage_iUnion]
    exact fun _ hp => hd (hs hp)
  · intro n
    obtain ⟨_, c⟩ := (hc n).2
    exact (hr _ _ c).mono fun _ hp => ⟨hp.1, hp.2, hs hp.1⟩

variable [DecidableEq I]

lemma Chart.subst {Ω a} (c : b.Chart Ω a) {x} (hx : x ∈ Ω)
    {f : (I → 𝓡) → E} (h : NearlyInternal f) (hl : ∀ θ k, f (θ + Pi.single k 1) = f θ) (ξ) :
    f (b.theta x + ξ) = f (a x + ξ) :=
  lattice_eq h hl fun k => by simpa using c.lattice x hx k

/-- Joint regularity is invariant under the phase shift.
Neither direction needs a regularity hypothesis on the raw phase. -/
lemma OK.regular_pose_iff (hb : b.OK) {x : X → AsymptoticVector3} {f : X × (I → 𝓡) → E}
    (ho : IsOpen D) (hx : Regular x) (hs : MapsTo x D b.W)
    (hl : ∀ p ∈ D, ∀ θ k, f (p, θ + Pi.single k 1) = f (p, θ)) :
    RegularOn (fun q => f (q.1, b.theta (x q.1) + q.2)) (D ×ˢ univ) ↔ RegularOn f (D ×ˢ univ) := by
  let y (q : X × (I → 𝓡)) := x q.1
  have hy : Regular y := hx.comp RegularOn.id.fst (fun _ _ => trivial)
  constructor
  all_goals
    intro h
    apply hb.reg_of_charts (ho.prod isOpen_univ) hy.ni (fun _ hq => hs hq.1)
    intro Ω a c
    have ha : RegularOn (a ∘ y) ((D ×ˢ univ) ∩ y ⁻¹' Ω) :=
      c.reg.comp (hy.mono (subset_univ _)) (fun _ hq => hq.2)
  · refine (h.comp (RegularOn.id.fst.prod (RegularOn.id.snd.sub ha)) (fun _ hq =>
      ⟨hq.1.1, trivial⟩)).congr ?_
    intro q hq
    -- For the period argument we need NI in the angle. We have
    -- it from shifted coordinates, since here the base is fixed.
    have n : NearlyInternal (fun θ => f (q.1, θ)) :=
      (h.ni.comp ((NearlyInternalOn.const q.1).prod
        (NearlyInternalOn.id.sub (.const (b.theta (y q)))))
        (fun _ _ => ⟨hq.1.1, trivial⟩)).congr fun _ _ => by simp [y]
    simpa using (c.subst hq.2 n (hl _ hq.1.1) (q.2 - a (y q))).symm
  · refine (h.comp (RegularOn.id.fst.prod (ha.add RegularOn.id.snd)) (fun _ hq =>
      ⟨hq.1.1, trivial⟩)).congr ?_
    intro q hq
    exact c.subst hq.2
      (h.ni.comp ((NearlyInternalOn.const q.1).prod .id) (fun _ _ => ⟨hq.1.1, trivial⟩))
      (hl _ hq.1.1) _

/-! ## Sections -/

namespace OK

section

variable {Ω : Set AsymptoticVector3} {f : Z I → E}
    (hb : b.OK) (ho : IsOpen Ω) (hs : Ω ⊆ b.W)
    (hl : ∀ x ∈ Ω, ∀ θ k, f (x, θ + Pi.single k 1) = f (x, θ))

include hb ho hs hl

lemma reg_slice_iff :
    RegularOn (fun z => b.slice z.2 f z.1) (Ω ×ˢ univ) ↔ RegularOn f (Ω ×ˢ univ) :=
  hb.regular_pose_iff ho RegularOn.id hs hl

lemma reg_slice (hr : RegularOn f (Ω ×ˢ univ)) (ξ) : RegularOn (b.slice ξ f) Ω :=
  ((hb.reg_slice_iff ho hs hl).mpr hr).comp (RegularOn.id.prod (.const ξ))
    (fun _ hx => ⟨hx, trivial⟩)

lemma dirDerivWithin_slice (hr : RegularOn f (Ω ×ˢ univ)) {x} (hx : x ∈ Ω) (ξ v) :
    dirDerivWithin univ v (b.slice ξ f) x = dirDerivWithin univ
      (v, b.tiltDir x v) f (x, b.theta x + ξ) := by
  obtain ⟨_, a, m, c, e⟩ := hb.chart_at (hs hx)
  have he : b.slice ξ f =ᶠ[𝓝 x] f ∘ (fun y => (y, a y + ξ)) := by
    filter_upwards [ho.mem_nhds hx, c.isOpen.mem_nhds m] with y hy my
    exact c.subst my (hr.ni.comp ((NearlyInternalOn.const y).prod .id)
      (fun _ _ => ⟨hy, trivial⟩)) (hl y hy) ξ
  rw [dirDerivWithin_congr_near he, ← e]
  have lift := c.cd_shift m ξ v
  exact ((HasRegularDerivAlongAt.id.prod lift).after f
    (hr.regAt ((ho.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩))).eqn

end

variable {U : Set (𝓡 × AsymptoticVector3)} {f : SymbolAlgebra.Pt I → E}
    (hb : b.OK) (ho : IsOpen U) (hs : U ⊆ univ ×ˢ b.W)
    (hl : ∀ t x, (t, x) ∈ U → ∀ θ k, f (t, x, θ + Pi.single k 1) = f (t, x, θ))

omit [DecidableEq I] [ModelVectorSpace E E₀] in
private lemma reg_reassoc_iff :
    RegularOn f (sheets I U) ↔ RegularOn (fun q => f (q.1.1, q.1.2, q.2)) (U ×ˢ univ) :=
  ⟨fun h => h.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.prod RegularOn.id.snd))
      (fun _ hq => hq.1),
   fun h => h.comp ((RegularOn.id.fst.prod RegularOn.id.snd.fst).prod RegularOn.id.snd.snd)
      (fun _ hq => ⟨hq, trivial⟩)⟩

include hb ho hs hl

lemma reg_sect_iff :
    RegularOn (fun p => b.sect p.2.2 f (p.1, p.2.1)) (sheets I U) ↔ RegularOn f (sheets I U) := by
  rw [reg_reassoc_iff, reg_reassoc_iff (f := f)]
  exact hb.regular_pose_iff (f := fun q => f (q.1.1, q.1.2, q.2)) ho RegularOn.id.snd
    (fun _ hp => (hs hp).2) (fun _ hp => hl _ _ hp)

lemma dirDerivWithin_sect (hr : RegularOn f (sheets I U)) {p} (hp : p ∈ U) (ξ v) :
    dirDerivWithin univ v (b.sect ξ f) p = dirDerivWithin univ (v.1, v.2, b.tiltDir p.2 v.2) f
      (p.1, p.2, b.theta p.2 + ξ) := by
  obtain ⟨_, a, m, c, e⟩ := hb.chart_at (hs hp).2
  have he : b.sect ξ f =ᶠ[𝓝 p] f ∘ (fun q => (q.1, q.2, a q.2 + ξ)) := by
    filter_upwards [ho.mem_nhds hp, (c.isOpen.preimage continuous_snd).mem_nhds m]
      with q hq mq
    exact c.subst mq
      (hr.ni.comp ((NearlyInternalOn.const q.1).prod ((NearlyInternalOn.const q.2).prod .id))
      (fun _ _ => hq)) (hl _ _ hq) ξ
  rw [dirDerivWithin_congr_near he, ← e]
  have id := HasRegularDerivAlongAt.id (x := p) (v := v)
  have lift := id.snd.prod ((c.cd_shift m ξ v.2).comp id.snd)
  exact ((id.fst.prod lift).after f (hr.regAt ((open_sheets ho).mem_nhds hp))).eqn

end OK

end PressureFeedback.NonlinearStack.Banner

end

end OAI.MathematicalPhysics.NavierStokes
