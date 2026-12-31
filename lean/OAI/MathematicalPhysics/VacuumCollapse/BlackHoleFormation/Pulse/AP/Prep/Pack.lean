module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Moll
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.APSpinRep
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveTurn
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Raw

/-! # Projected preparation -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Packages

We want an equivariant lift of order n+1 so the residual vanishes
through n. A pack bundles the needed regularity and data assumptions
too.

Differences between such lifts of the same data are completely flat
through n+1 at both faces (since all normal jets agree there), and
actually zero near any face carrying a thick datum. So these differences
can be added to such a lift of *any* data for this box: we use this
to recenter at a reference solution. -/

public section
open SmoothBranching

/-- A package producing clean residuals through order n. -/
structure Pack (B : Box) (r : ℝ) (P : Problem) (n : ℕ) (f : Pt → State) : Prop where
  data : Data B r P (n+1)
  lift : Lift B P (n+1) f
  equiv : IsEquiv f
  cd : ∀ p ∈ B.set, CD (n+2) f p

/-- Flat freedom. -/
structure Free (B : Box) (n : ℕ) (f : Pt → State) : Prop where
  equiv : IsEquiv f
  cd : ∀ p ∈ B.set, CD (n+2) f p
  flat : ∀ p ∈ B.axis ∪ B.base, Flat (n+1) f p
  thick : B.bot ≠ 0 → ∀ p ∈ B.base, ∀ᶠ q in 𝓝 p, f q = 0

variable {B : Box} {r : ℝ} {P : Problem} {n : ℕ} {p : Pt} {f g : Pt → State} {c : ℂ}

namespace Pack

lemma trace (h : Pack B r P n f) : Trace B P f := h.lift.trace

lemma clean (h : Pack B r P n f) : Clean B P n f :=
  h.data.clean h.cd h.lift (Nat.lt_succ_self _)

lemma add (h : Pack B r P n f) (w : Free B n g) :
    Pack B r P n (fun p => f p + g p) := by
  have e (p) (hp : p ∈ B.axis ∪ B.base) (v : Pt) (i) (hi : i ≤ n+1) :
      dn v i (fun p => f p + g p) p = dn v i f p := by
    have hs : p ∈ B.set := hp.elim (·.1) (·.1)
    rw [dn_add _ ((h.cd p hs).pred.lower hi) ((w.cd p hs).pred.lower hi),
      (w.flat p hp).dn_zero _ hi, add_zero]
  exact
    { data := h.data
      lift :=
        { left := fun i hi p hp => (e p (.inl hp) _ i hi).trans (h.lift.left i hi hp)
          bottom := fun hb i hi p hp =>
            (e p (.inr hp) _ i hi).trans (h.lift.bottom hb i hi hp)
          thick := fun hb p hp => by
            filter_upwards [h.lift.thick hb p hp, w.thick hb p hp] with q hf hg
            rw [hf, hg, add_zero] }
      equiv := fun p hp c hc => by
        simp only [h.equiv p hp c hc, w.equiv p hp c hc]
        exact (map_add (State.turnL c) (f p) (g p)).symm
      cd := fun p hp => (h.cd p hp).add (w.cd p hp) }

lemma sub (h : Pack B r P n f) (h' : Pack B r P n g) :
    Free B n (fun p => f p - g p) := by
  have cd (p) (hp : p ∈ B.set) : CD (n+2) (fun q => f q - g q) p :=
    (h.cd p hp).sub (h'.cd p hp)
  have th (hb : B.bot ≠ 0) (p) (hp : p ∈ B.base) :
      ∀ᶠ q in 𝓝 p, f q - g q = 0 := by
    filter_upwards [h.lift.thick hb p hp, h'.lift.thick hb p hp] with q hf hg
    rw [hf, hg, sub_self]
  refine ⟨?_, cd, ?_, th⟩
  · intro p hp c hc
    simp only [h.equiv p hp c hc, h'.equiv p hp c hc]
    exact (map_sub (State.turnL c) (f p) (g p)).symm
  rintro p (hp | hp)
  · refine h.data.axisValid.det.flat (fun q hq => (cd q hq.1).pred) ?_ hp
    intro i hi q hq
    rw [dn_sub _ ((h.cd q hq.1).pred.lower hi) ((h'.cd q hq.1).pred.lower hi),
      h.lift.left i hi hq, h'.lift.left i hi hq, sub_self]
  rcases eq_or_ne B.bot 0 with hb | hb
  · refine (h.data.scriValid hb).det.flat (fun q hq => (cd q hq.1).pred) ?_ hp
    intro i hi q hq
    rw [dn_sub _ ((h.cd q hq.1).pred.lower hi) ((h'.cd q hq.1).pred.lower hi),
      h.lift.bottom hb i hi hq, h'.lift.bottom hb i hi hq, sub_self]
  · exact Flat.zero.congr_left (th hb p hp)

lemma of_solves (d : Data B r P (n+1))
    (h : P.Solves ((n+2 : ℕ) : ℕ∞ω) B f) (ht : Thick B P f) : Pack B r P n f :=
  ⟨d, d.of_solves (Nat.succ_pos n) h ht, h.equiv, h.cd⟩

end Pack

/-! ## Spin projection of lifts

To avoid asking equivariance of tentative jets wherever they are used
(e.g. in a finite Taylor polynomial), we construct raw lifts ignoring
spin. A fixed projection then enforces equivariance without changing
the jets (using one spare order).

At a given spinor, projection is an affine combination of two turns.
Turning preserves the trace (left face by axis uniqueness) and high
order residual vanishing (covariance). Thus by normal jet uniqueness
both turns have the correct jets. -/

private lemma project_at {A : Type} {T : Test A} {f : A → Pt → State} (hp : p.u ≠ 0)
    (hf : ∀ c : ℂ, c ≠ 0 → T.At n f (p.turn c)) :
    T.At n (fun a => project (f a)) p := by
  let F (g : T.Y → A) (x : T.Y × (ℝ × ℝ)) (u : Q) := f (g x.1) (x.2, u)
  have h := rep.tendsCAt_proj (l := T.l) (x := (T.y, p.1))
    (f := fun i => F (T.seq i)) (g := F T.ref) hp (castBelow n) (fun c hc _ =>
      (tendsCAt_fst.fst.prodMk (tendsCAt_fst.snd.prodMk tendsCAt_snd)).andThen
        (x := ((T.y, p.1), c • p.u)) (hf c hc).tc)
  exact ((tendsCAt_fst.prodMk tendsCAt_snd.fst).prodMk tendsCAt_snd.snd).andThen (x := (T.y, p)) h

private lemma ne_near (hp : p.u ≠ 0) : ∀ᶠ q in 𝓝 p, q.u ≠ 0 :=
  continuousAt_snd.eventually_ne hp

/-! ### Turning a lift -/

private lemma pass_set (hp : p ∈ B.set) (hc : c ≠ 0) : p.turn c ∈ B.set :=
  ⟨hp.1, hp.2.1, Pt.turn_ne hp.2.2 hc⟩
private lemma pass_axis (hp : p ∈ B.axis) (hc : c ≠ 0) : p.turn c ∈ B.axis :=
  ⟨pass_set hp.1 hc, hp.2⟩
private lemma pass_base (hp : p ∈ B.base) (hc : c ≠ 0) : p.turn c ∈ B.base :=
  ⟨pass_set hp.1 hc, hp.2⟩

private def rotBack (c : ℂ) (f : Pt → State) (p : Pt) :=
  (f (p.turn c)).turn c⁻¹

private lemma cd_turn : CD n (Pt.turn c) p := (Pt.turnL c).contDiff.contDiffAt
private lemma cont_turn : ContinuousAt (Pt.turn c) p := (Pt.turnL c).continuous.continuousAt

private lemma back_cd (hf : CD n f (p.turn c)) : CD n (rotBack c f) p :=
  (State.turnL c⁻¹).contDiff.contDiffAt.comp p (hf.comp p cd_turn)

private lemma back_flat (h : Flat n f (p.turn c)) : Flat n (rotBack c f) p :=
  ((h.comp (.refl cd_turn)).clm (State.turnL c⁻¹)).congr_right
    (.of_forall fun _ => (map_zero _).symm)

private lemma back_fixed (hc : c ≠ 0) (hf : EquivAt f p) : rotBack c f p = f p := by
  rw [rotBack, hf c hc, State.turn_inv_turn hc]

private lemma back_turn {l : Pt → ℝ} (hi : IsInv l) (hc : c ≠ 0) (hp : p.u ≠ 0)
    (hl : DifferentiableAt ℝ l p) (hf : DifferentiableAt ℝ f p) :
    TurnAt c⁻¹ l l f (rotBack c f) p where
  ne := inv_ne_zero hc
  ds := hf
  dl := hl
  state := .of_forall fun q => by rw [rotBack, Pt.turn_turn_inv _ hc]
  lapse := (ne_near hp).mono fun q hq => hi q hq _ (inv_ne_zero hc)

private lemma axis_turn {l : Pt → ℝ} {e : ℝ}
    (ht : TurnAt c l l f g p) (h : AxisAt e l f p) : AxisAt e l g (p.turn c) where
  good := by
    rw [ht.state.self_of_nhds, ht.lapse.self_of_nhds, State.turn_good ht.ne]
    exact h.good
  curv j := by funext k; rw [ht.F e, h.curv j, Pi.zero_apply, mul_zero]
  a j hj := by rw [ht.A e j, h.a j hj, mul_zero]

namespace Data

variable (d : Data B r P n)
include d

private lemma axis_back (hc : c ≠ 0) :
    EqOn (rotBack c (leftTrace B P)) (leftTrace B P) B.axis := by
  refine Axis.unique d.axisValid.slab d.axisValid.det (fun _ hp => d.l_two hp.1) ?_
    (fun _ hp => ⟨d.left_two hp, d.axis hp⟩) ?_ ?_
  · intro p hp
    have hq := pass_axis hp hc
    have ht := back_turn d.works.inv hc hq.1.2.2
      (d.l_two hq.1).diff (d.left_two hq).diff
    have ha := axis_turn ht (d.axis hq)
    rw [Pt.turn_inv_turn _ hc] at ha
    exact ⟨back_cd (d.left_two hq), ha⟩
  · intro p hp
    have q := pass_axis hp hc
    have spin : P.left ((p.turn c).turn c⁻¹) = rot c⁻¹ ^ (2 : ℤ) * P.left (p.turn c) :=
      d.works.spin _ _ _ _ (inv_ne_zero hc) q.1.2.2
    rw [rotBack, State.turn_ψ, Axis.psi, Axis.psi]
    rw [Pt.turn_inv_turn _ hc] at spin
    exact spin.symm
  · intro p hp hw
    have h₀ : p ∈ B.corner := ⟨hp, base_mem hp hw⟩
    have h₁ : p.turn c ∈ B.corner := ⟨pass_axis hp hc, pass_base h₀.2 hc⟩
    rw [rotBack, d.corner h₁, d.corner h₀]
    exact back_fixed hc (d.works.equiv p hp.1.2.2)

private lemma back_trace (h : Trace B P f) (hc : c ≠ 0) :
    Trace B P (rotBack c f) where
  left p hp := by rw [rotBack, h.left (pass_axis hp hc)]; exact d.axis_back hc hp
  bot p hp := by
    rw [rotBack, h.bot (pass_base hp hc)]
    exact back_fixed hc (d.works.equiv p hp.1.2.2)
  thick hb p hp := by
    filter_upwards [ne_near hp.1.2.2, cont_turn.eventually (h.thick hb _ (pass_base hp hc))]
      with q hq he
    rw [rotBack, he]
    exact back_fixed hc (d.works.equiv q hq)

private lemma back_lift (hf : ∀ p ∈ B.set, CD (n+1) f p) (h : Trace B P f)
    (hr : Clean B P n f) (hc : c ≠ 0) :
    Lift B P n (rotBack c f) := by
  refine d.lift (fun _ hp => back_cd (hf _ (pass_set hp hc))) (d.back_trace h hc) ?_
  intro p hp
  have hq : p.turn c ∈ B.axis ∪ B.base :=
    hp.elim (fun h => .inl (pass_axis h hc)) (fun h => .inr (pass_base h hc))
  have hs : p.turn c ∈ B.set := hq.elim (·.1) (·.1)
  have cf := hf _ hs
  refine (back_flat (hr _ hq)).congr_left ?_
  filter_upwards [cont_turn.eventually cf.near, cont_turn.eventually (d.l_two hs).near,
    cont_turn.eventually (ne_near hs.2.2)] with q cf cl hu
  have eq := (back_turn d.works.inv hc hu cl.diff cf.diff).apRes P.e
  rw [Pt.turn_inv_turn _ hc] at eq
  exact eq

end Data

/-! ### Projection jets -/

/-- Projection preserves any normal jet common to all constant turns. -/
private lemma dn_project {v : Pt} {z : ℕ → Pt → State} (hv : v.u = 0) (hp : p.u ≠ 0)
    (hf : ∀ c : ℂ, c ≠ 0 → CD n f (p.turn c))
    (he : ∀ c : ℂ, c ≠ 0 → ∀ i ≤ n, dn v i (rotBack c f) p = z i p)
    (i : ℕ) (hi : i ≤ n) :
    dn v i (project f) p = z i p := by
  obtain ⟨w, c₀, c₁, -, -, -, h⟩ := rep.proj_local hp
  obtain ⟨⟨h₀, -⟩, ⟨h₁, -⟩, hm⟩ := h.self_of_nhds
  -- Only values at this spinor matter; freeze the coefficients of the projection.
  have m := dn_mix (contDiffAt_const (c := w p.u))
    (back_cd ((hf _ h₀).lower hi)) (back_cd ((hf _ h₁).lower hi))
    (fun j hj => (he _ h₀ j (hj.trans hi)).trans (he _ h₁ j (hj.trans hi)).symm)
  have d : CD n (project f) p := project_cd (castBelow n) hp hf
  refine (dn_line_congr (d.lower hi) m.1 ?_).trans (m.2.trans (he _ h₁ i hi))
  intro t
  have hu : (p + t • v).u = p.u := by
    change p.u + t • v.u = p.u
    rw [hv, smul_zero, add_zero]
  dsimp only [rotBack, project, Pt.turn]
  rw [hu]
  exact hm _

/-- With one order to spare, project a lift into a pack. -/
private theorem Data.project_pack (d : Data B r P (n+2))
    (hf : ∀ p ∈ B.set, CD (n+3) f p) (h : Lift B P (n+2) f) :
    Pack B r P n (project f) := by
  have d' := d.lower (Nat.le_succ _)
  have hr := d.clean hf h (Nat.lt_succ_self _)
  have back {c : ℂ} (hc : c ≠ 0) :=
    d'.back_lift (fun _ hp => (hf _ hp).pred) h.trace hr hc
  have cd {p : Pt} (hp : p ∈ B.set) (c : ℂ) (hc : c ≠ 0) := (hf _ (pass_set hp hc)).pred
  refine ⟨d', ?_, project_equiv _,
    fun _ hp => project_cd (castBelow _) hp.2.2 (cd hp)⟩
  constructor
  · intro i hi p hp
    exact dn_project rfl hp.1.2.2 (fun _ hc => (cd hp.1 _ hc).pred)
      (fun _ hc j hj => (back hc).left j hj hp) i hi
  · intro hb i hi p hp
    exact dn_project rfl hp.1.2.2 (fun _ hc => (cd hp.1 _ hc).pred)
      (fun _ hc j hj => (back hc).bottom hb j hj hp) i hi
  · intro hb p hp
    exact project_germ hp.1.2.2 d.works.equiv (fun _ hu => h.thick hb _
      ⟨⟨hp.1.1, hp.1.2.1, ne_zero_of_qsq hu⟩, hp.2⟩)

/-! ## Preparations -/

/-- The equivariant finite lift. -/
def finite (B : Box) (r : ℝ) (n : ℕ) (P : Problem) :=
  project (raw B r (n+2) P)

lemma Band.finite_at {T : Test Problem} (d : Band B r T (n+2))
    (p) (hp : p ∈ strip B r) :
    T.At (n+3) (finite B r n) p :=
  project_at hp.2 fun _ hc => d.raw_at ⟨hp.1, Pt.turn_ne hp.2 hc⟩

lemma Data.finite_pack (d : Data B r P (n+2)) :
    Pack B r P n (finite B r n P) :=
  d.project_pack (fun _ hp => (d.raw_at (d.strip_mem hp)).cd) d.raw_lift

/-- Smooth preparation (characteristic bottom). -/
theorem smooth_pack (d : ∀ n, Data B r P n) (hb : B.bot = 0) :
    ∃ f, SmoothField f ∧ ∀ n, Pack B r P n f := by
  obtain ⟨f, sm, l⟩ := raw_smooth d hb
  exact ⟨project f, sm.project, fun n =>
    (d (n+2)).project_pack (fun p hp => (sm p hp.2.2).of_le (castBelow _)) (l _)⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep
