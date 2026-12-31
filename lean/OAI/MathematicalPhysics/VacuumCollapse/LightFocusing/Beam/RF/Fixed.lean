module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic

/-!
# Compactness aids for fixed coefficient data

To check `Macro`, `MacroParam` or `HomGood`, periodicity in space, stationarity
at large values of the parameters (including time), homogeneity (for the
last), and ordinary smoothness suffice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false
noncomputable section
open SmoothBranching

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat.Rf Filter Set Metric
open scoped ContDiff Topology

variable {E F P : Type*}
  [NormedAddCommGroup E]
  [NormedAddCommGroup F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private def Returns (S : Set E) (r : E → E → Prop) : Prop :=
  ∃ K ⊆ S, IsCompact K ∧ ∀ x ∈ S, ∃ a, a + x ∈ K ∧ ∀ᶠ y in 𝓝 x, r (a + y) y

private lemma Returns.prod {S : Set E} {T : Set F} {r s}
    (h : Returns S r) (i : Returns T s) :
    Returns (S ×ˢ T) (fun x y => r x.1 y.1 ∧ s x.2 y.2) := by
  obtain ⟨K, sK, cK, h⟩ := h
  obtain ⟨L, sL, cL, i⟩ := i
  refine ⟨_, Set.prod_mono sK sL, cK.prod cL, fun x hx => ?_⟩
  obtain ⟨a, ha, ga⟩ := h _ hx.1
  obtain ⟨b, hb, gb⟩ := i _ hx.2
  exact ⟨(a, b), ⟨ha, hb⟩, (continuousAt_fst.eventually ga).and (continuousAt_snd.eventually gb)⟩

private def tail (R : ℝ) (x y : E) := x = y ∨ R < ‖x‖ ∧ R < ‖y‖

private lemma tail.eq {R : ℝ} {x y : E} (h : tail R x y)
    {α : Type*} (f : E → α) (he : R < ‖x‖ → R < ‖y‖ → f x = f y) : f x = f y :=
  h.elim (congrArg f) (fun h => he h.1 h.2)

private lemma returns_tail [ProperSpace E] (R : ℝ) :
    Returns (univ : Set E) (tail R) := by
  let A := closedBall (0 : E) R
  have cA : IsCompact A := isCompact_closedBall _ _
  classical
  let a := if h : ∃ x : E, R < ‖x‖ then h.choose else 0
  refine ⟨insert a A, subset_univ _, cA.insert _, fun x _ => ?_⟩
  rcases le_or_gt ‖x‖ R with hx | hx
  · exact ⟨0, Or.inr (by simpa [A] using hx), .of_forall fun y => .inl (zero_add y)⟩
  · have ha : R < ‖a - x + x‖ := by
      have h : ∃ x : E, R < ‖x‖ := ⟨x, hx⟩
      rw [sub_add_cancel]; simpa only [a, dite_eq_left h] using h.choose_spec
    exact ⟨a - x, Or.inl (sub_add_cancel ..),
      (((continuousAt_const.add continuousAt_id).norm.eventually (lt_mem_nhds ha)).and
        (continuousAt_id.norm.eventually (lt_mem_nhds hx))).mono fun _ => Or.inr⟩

private lemma returns_space : Returns (univ : Set (V 3)) (fun x y => ∃ k, x = y + grid k) := by
  refine ⟨Icc 0 (0 + 1), subset_univ _, isCompact_Icc, fun x _ => ?_⟩
  obtain ⟨k, hk⟩ := exists_grid_Icc 0 x
  exact ⟨grid k, add_comm x _ ▸ hk, .of_forall fun _ => ⟨k, add_comm ..⟩⟩

private lemma radial_ne {ξ : V 3} (h : eucl ξ = 1) : ξ ≠ 0 := by
  rintro rfl; simp [eucl] at h

public lemma compact_dir : IsCompact {ξ : V 3 | eucl ξ = 1} :=
  (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_eq (by unfold eucl; fun_prop) continuous_const)
    (fun ξ h => mem_closedBall_zero_iff.mpr ((norm_le_eucl ξ).trans (le_of_eq h)))

private lemma returns_dir :
    Returns {ξ : V 3 | eucl ξ = 1} (fun ξ η => ξ = η ∧ η ≠ 0) := by
  refine ⟨_, Subset.rfl, compact_dir, fun ξ h => ⟨0, (zero_add ξ).symm ▸ h, ?_⟩⟩
  exact (eventually_ne_nhds (radial_ne h)).mono fun _ he => ⟨zero_add _, he⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

private lemma Returns.jet {S : Set E} {r} {f : E → F} {b : Budget} {x : Hy E}
    (h : Returns S r) (hx : Ev (x ∈ S))
    (hc : ∀ y ∈ S, ContDiffAt ℝ ∞ f y)
    (hr : ∀ y z, r y z → f y = f z) : AllJetAt b 1 f x := by
  obtain ⟨K, sK, cK, h⟩ := h
  obtain ⟨a, ha⟩ := ev_exists.mp (hx.mono fun h' => h _ h')
  have hj := AllJetAt.of_compact (b := b) cK (fun y hy => hc y (sK hy)) (ha.mono And.left)
  exact (AllJetAt.comp_add_left a hj).congr (ha.mono fun hey => hey.2.mono fun _ e => (hr _ _ e).symm)

/-- Fixed smooth periodic function, stationary in time off a compact. -/
public lemma macro_of_fixed {f : ℝ → V 3 → E}
    (hc : ContDiff ℝ ∞ (fun z : ℝ × V 3 => f z.1 z.2))
    (hp : ∀ t, TPer (f t))
    (T : ℝ) (ht : ∀ t u, T < |t| → T < |u| → ∀ x, f t x = f u x) :
    Macro f := by
  refine ⟨.of_forall hp, fun z => ((returns_tail T).prod returns_space).jet
    (.of_forall ⟨trivial, trivial⟩) (fun _ _ => hc.contDiffAt) ?_⟩
  rintro ⟨t,x⟩ ⟨u,y⟩ ⟨h, k, rfl⟩
  rw [hp]
  exact h.eq (f · y) (fun a b => ht _ _ a b _)

/-- Fixed smooth periodic function, stationary off compacts
in time and (separately) other parameters. -/
public lemma macroParam_of_fixed [ProperSpace P] {f : ℝ → V 3 → P → E}
    (hc : ContDiff ℝ ∞ (fun z : (ℝ × V 3) × P => f z.1.1 z.1.2 z.2))
    (hp : ∀ t, TPer (f t))
    (T : ℝ) (ht : ∀ t u, T < |t| → T < |u| → ∀ x p, f t x p = f u x p)
    (R : ℝ) (hr : ∀ p q, R < ‖p‖ → R < ‖q‖ → ∀ t x, f t x p = f t x q) :
    MacroParam f := by
  refine ⟨.of_forall hp, fun z => (((returns_tail T).prod returns_space).prod (returns_tail R)).jet
    (.of_forall ⟨⟨trivial, trivial⟩, trivial⟩) (fun _ _ => hc.contDiffAt) ?_⟩
  rintro ⟨⟨t,x⟩,p⟩ ⟨⟨u,y⟩,q⟩ ⟨⟨h, k, rfl⟩, e⟩
  rw [hp]
  exact (h.eq (f · y p) (fun a b => ht _ _ a b _ _)).trans
    (e.eq (f u y) (fun a b => hr _ _ a b _ _))

variable {m : ℝ}

/-- Fixed smooth periodic homogeneous function, stationary in time off a compact. -/
public lemma homGood_of_fixed {f : ℝ → PS 3 → E}
    (hc : ∀ z : ℝ × PS 3, z.2.2 ≠ 0 → ContDiffAt ℝ ∞ (fun z => f z.1 z.2) z)
    (hp : ∀ t ξ, ξ ≠ 0 → TPer (fun x => f t (x, ξ)))
    (hh : ∀ t x ξ, ξ ≠ 0 → ∀ r : ℝ, 0 < r → f t (x, r • ξ) = r ^ m • f t (x, ξ))
    (T : ℝ) (ht : ∀ t u, T < |t| → T < |u| → ∀ z, z.2 ≠ 0 → f t z = f u z) :
    HomGood m f := by
  refine ⟨.of_forall hh, .of_forall hp, fun z hz =>
    ((returns_tail T).prod (returns_space.prod returns_dir)).jet
      (hz.mono fun he => ⟨trivial, trivial, he⟩) (fun _ h => hc _ (radial_ne h.2.2)) ?_⟩
  rintro ⟨t,x,ξ⟩ ⟨u,y,η⟩ ⟨h, ⟨k, e⟩, d, gn⟩
  dsimp only at *
  subst x ξ
  exact (hp t _ gn y k).trans (h.eq (f · (y, η)) (fun a b => ht _ _ a b _ gn))

/-- Fixed smooth periodic homogeneous function, stationary off compacts
in time and (separately) other parameters. -/
public lemma homGood₂_of_fixed [ProperSpace P] {f : ℝ → P → PS 3 → E}
    (hc : ∀ z : (ℝ × P) × PS 3, z.2.2 ≠ 0 → ContDiffAt ℝ ∞ (fun z => f z.1.1 z.1.2 z.2) z)
    (hp : ∀ t p ξ, ξ ≠ 0 → TPer (fun x => f t p (x, ξ)))
    (hh : ∀ t p x ξ, ξ ≠ 0 → ∀ r : ℝ, 0 < r → f t p (x, r • ξ) = r ^ m • f t p (x, ξ))
    (T : ℝ) (ht : ∀ t u, T < |t| → T < |u| → ∀ p z, z.2 ≠ 0 → f t p z = f u p z)
    (R : ℝ) (hr : ∀ p q, R < ‖p‖ → R < ‖q‖ → ∀ t z, z.2 ≠ 0 → f t p z = f t q z) :
    HomGood₂ m f := by
  refine ⟨.of_forall (fun _ => hh _ _), .of_forall (fun _ => hp _ _), fun z hz =>
    (((returns_tail T).prod (returns_tail R)).prod (returns_space.prod returns_dir)).jet
      (hz.mono fun he => ⟨⟨trivial, trivial⟩, trivial, he⟩) (fun _ h => hc _ (radial_ne h.2.2)) ?_⟩
  rintro ⟨⟨t,p⟩,x,ξ⟩ ⟨⟨u,q⟩,y,η⟩ ⟨⟨h, g⟩, ⟨k, e⟩, d, gn⟩
  dsimp only at *
  subst x ξ
  exact (hp t p _ gn y k).trans <|
    (h.eq (f · p (y, η)) (fun a b => ht _ _ a b _ _ gn)).trans
      (g.eq (f u · (y, η)) (fun a b => hr _ _ a b _ _ gn))

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
