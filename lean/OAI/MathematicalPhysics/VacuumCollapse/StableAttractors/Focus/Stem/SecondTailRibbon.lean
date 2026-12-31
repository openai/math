module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailCalyx
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.BoxBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Cusp estimates on the ribbon

For a `Job` the strip is the narrowing ribbon between the two barriers.
The spatial focus is `Cyl.focus` (the drum center, not one of the
diamond foci). We specialize wedge geometry to this fixed drum.
`Point j x`: a test point in the punctured wedge. `j.ρ` is angular
radius on the strip and one elsewhere, a convention for reading
bounds (not smooth!). `near`: infinitesimal spatial distance to
focus; here we are either on the ribbon or below. In the latter case
the cusp vanishes.

`Point.cusp_lab` gives the symbol estimate for the cusp term
on a plot, with the derivative costs of the job and unit cost for
parameters (used for slow plots).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW
open Set Filter Topology ER Wedge Tail Aug Cyl Veil Gauge

variable {c : Source.Config} {j : Job c} {K : Scale}

/-! ### Strip geometry -/

abbrev bounded (x : ℋ Pt) := ordinary.Dom (X.tail x) 1
abbrev near (x : ℋ Pt) := Cv (X.tail x) focus
abbrev cove (j : Job c) := j.D.cove j.D.tail
abbrev below (j : Job c) : Set Pt :=
  {x | x ∈ cove j ∩ j.D.punct ∧ j.D.v x ≤ j.D.lo (j.D.θ x)}
abbrev band (j : Job c) := j.D.strip ∩ j.D.punct

private lemma full_bounded {x : ℋ Pt} (hx : Ev (x ∈ j.D.full)) : bounded x := by
  apply Dom.of_const (C := 1)
  simpa using hx.mono fun h => (norm_le_len _).trans (show len (X.tail x) ≤ 1 from h.1)

lemma wedge_bounded {x : ℋ Pt} (hx : Ev (x ∈ j.D.wedge)) : bounded x :=
  full_bounded (hx.mono And.left)

section

variable (hg : Ground j)
include hg

lemma band_cove : j.D.strip ⊆ cove j := hg.deck.sound.strip_subset_cove

lemma band_arena : band j ⊆ j.arena := fun _ hx =>
  ⟨hg.deck.sound.strip_subset_wedge hx.1, hx.2⟩

private lemma enlarge : cove j ⊆ j.D.cove (20*j.D.tail) :=
  hg.deck.sound.cove_mono (by linarith only [hg.deck.sound.tail_pos])

lemma wedge_cove {x : Pt} (hx : x ∈ cove j) :
    x ∈ j.D.wedge ↔ j.D.v x ≤ j.D.hi (j.D.θ x) :=
  hg.deck.sound.wedge_on_cove (enlarge hg hx)

lemma below_core : below j ⊆ j.D.core ∩ j.D.punct := fun _ hx =>
  ⟨(hg.deck.sound.core_on_cove
    (hg.deck.sound.cove_mono (by linarith only [hg.deck.sound.tail_pos]) hx.1.1)).mpr hx.2, hx.1.2⟩

lemma below_arena : below j ⊆ j.arena := fun _ hx =>
  ⟨hg.deck.sound.core_subset_wedge (below_core hg hx).1, hx.1.2⟩

lemma cove_bounded {x : ℋ Pt} (hx : Ev (x ∈ cove j)) : bounded x :=
  full_bounded (hx.mono fun h =>
    interior_subset (hg.deck.sound.cove_full (enlarge hg h)))

lemma weights : Weights j.D.b := hg.deck.sound.weights

lemma near_cove {x : ℋ Pt} (hx : near x) : Ev (x ∈ interior (cove j)) :=
  hg.deck.sound.cove_focus hg.deck.sound.tail_pos hx

end

/-- Punctured wedge point. -/
structure Point (j : Job c) (x : ℋ Pt) : Prop where
  ground : Ground j
  here : Ev (x ∈ j.arena)

abbrev strip (j : Job c) (x : ℋ Pt) := Ev (x ∈ j.D.strip)

abbrev fees (j : Job c) (x : Pt) : Unit ⊕ Fin 4 → ℝ := Sum.elim 1 (j.cost x)

namespace Point
open StableAttractors.Extensions

variable {x : ℋ Pt}

lemma rho (hs : strip j x) : Ev (j.ρ x = j.D.ρ x) :=
  hs.mono fun h => ite_eq_left h

lemma cost (hs : strip j x) : Ev (j.cost x = j.D.cost x) :=
  hs.mono fun h => ite_eq_left h

lemma plain (hs : ¬ strip j x) : Ev (j.ρ x = 1 ∧ j.cost x = 1) :=
  (Ev.not_iff.mpr hs).mono fun h => ⟨ite_eq_right h, ite_eq_right h⟩

lemma of_band (hg : Ground j) (hx : Ev (x ∈ band j)) : Point j x :=
  ⟨hg, hx.mono fun e => band_arena hg e⟩

variable (p : Point j x)
include p

lemma sound : j.D.Sound := p.ground.deck.sound
lemma bd : bounded x := wedge_bounded (p.here.mono And.left)

lemma band (hs : strip j x) : Ev (x ∈ Stem.band j) :=
  hs.and (p.here.mono And.right)

lemma pos : Ev (0 < j.ρ x) := p.here.mono fun h => (j.ρ_mem p.sound h.2).1
lemma small : Ev (j.ρ x ≤ 1) := p.here.mono fun h => (j.ρ_mem p.sound h.2).2

lemma cost_spec (i : Fin 4) : Ev (j.cost x i ∈ Icc 1 (j.ρ x)⁻¹) :=
  p.here.mono fun h => j.cost_mem p.sound h.2 i

lemma unit {G : Gauge} (i : Fin 4) : G.Dom (1 : ℋ ℝ) (j.cost x i) := by
  dominance only [(p.cost_spec i).mono And.left]

lemma one {G : Gauge} (i : Unit ⊕ Fin 4) : G.Dom (1 : ℋ ℝ) (fees j x i) :=
  match i with
  | .inl _ => Dom.refl
  | .inr i => p.unit i

lemma moderate (hm : ¬ K.Negl (j.ρ x)) (i : Unit ⊕ Fin 4) :
    K.Modt (fees j x i) := by
  cases i with
  | inl => change K.Modt (1 : ℋ ℝ); dominance only
  | inr i =>
    change K.Modt (j.cost x i)
    dominance only [hm, (p.cost_spec i).mono And.left, (p.cost_spec i).mono And.right]

omit p in
lemma strip_of (h : Cv (j.ρ x) 0) : strip j x := by
  by_contra hs
  exact zero_ne_one (tendsto_nhds_unique h
    (cv_const.congr_ev ((plain hs).mono fun e => e.1.symm)))

lemma coord (hs : strip j x) (i : Fin 3) :
    ordinary.Dom (j.D.rel x i) (j.ρ x ^ wt j.D.b i) := by
  evrw [rho hs]
  apply p.sound.rel_dom (p.sound.v_band ?_)
  exact hs.mono fun h => ⟨(p.sound.strip_ρ_lt h).le, h.2⟩

lemma close (h : Cv (j.ρ x) 0) : near x := by
  have hr : Cv (j.D.rel x) 0 :=
    tendsto_pi_nhds.mpr fun i =>
      (p.coord (strip_of h) i).cv_zero (by
        simpa [Real.zero_rpow ((weights p.ground).wt_mem i).1.ne'] using
          h.rpow_const (Or.inr ((weights p.ground).wt_mem i).1.le))
  simpa [Drum.rel, p.sound.center] using hr.add (cv_const (a := j.D.o))

omit p in
lemma cv_deep (hd : K.Negl (j.ρ x)) : Cv (j.ρ x) 0 := by
  rw [cv_zero_iff]
  dominance only [hd]

lemma cv_of_near (h : near x) (hs : strip j x) : Cv (j.ρ x) 0 := by
  refine Cv.congr_ev ?_ ((rho hs).mono Eq.symm)
  simp only [Drum.ρ, Drum.θ, Drum.rel, p.sound.center]
  simpa using Cv.post (h.sub (cv_const (a := focus))).xtail
    (weights p.ground).rho_reg.continuous.continuousAt

lemma underneath (h : near x) (hs : ¬ strip j x) : Ev (x ∈ below j) := by
  evt [p.here, near_cove p.ground h, Ev.not_iff.mpr hs] with hx h hs
  have hc := interior_subset h
  refine ⟨⟨hc, hx.2⟩, ?_⟩
  by_contra! he
  exact hs ⟨hc.1, he.le, (wedge_cove p.ground hc).mp hx.1⟩

end Point

/-! ### Cusp estimates -/

/-- Sector-clear. -/
abbrev freeSide (j : Job c) (x : Pt) :=
  j.D.v x < j.D.lower * j.D.ρ x ∨ (j.D.upper - 2) * j.D.ρ x < j.D.v x

lemma free_below (hg : Ground j) {x : Pt} (hx : x ∈ below j) : freeSide j x := by
  left
  rcases hx with ⟨⟨-, hp⟩, h⟩
  rcases eq_or_ne (j.D.θ x) 0 with hθ | hθ
  · simp only [Drum.lo, hθ, barrier_zero, Drum.ρ, rho_zero, mul_zero] at h ⊢
    refine h.lt_of_ne fun e => hp (sub_eq_zero.mp ?_)
    exact X.ext_tail e hθ
  · have hpos := hg.deck.sound.ρ_pos.mpr hθ
    apply h.trans_lt
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (sub_lt_self _ (Real.rpow_pos_of_pos hpos _)) hpos

/-- Where the cusp cannot be heard. The vanishing neighborhood is
uniform over all chords respecting the profile support box. -/
lemma mute (hg : Ground j) {x : Pt} (hx : freeSide j x) :
    ∀ᶠ y in 𝓝 x, ∀ b : Chord c, tsupport b.profile ⊆ j.box →
      (b.play j).cusp y = 0 ∧ b.cusp j y = 0 := by
  obtain ⟨v, hv⟩ := hg.scene
  have full {b : Chord c} (hb : tsupport b.profile ⊆ j.box) :
      Tail.Fits j.D b.profile := fun x hx => (hv.packed _ (hb hx)).2
  have low {b : Chord c} (hb : tsupport b.profile ⊆ j.box) :
      FitsLow j.D b.profile := fun z hz =>
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      ((weights hg).rho_nonneg _)).trans (full hb z hz).1
  have h : ∀ᶠ y in 𝓝 x, ∀ b : Chord c, tsupport b.profile ⊆ j.box → (b.play j).cusp y = 0 := by
    have he : ∀ b : Chord c, j.D.b = (b.play j).rates := fun _ => hg.deck.nest.rates
    rcases hx with h | h
    · filter_upwards [silent_lt hg.deck.sound.center (weights hg) h] with y hy b hb
      rw [Play.cusp, ← he b]
      exact (hy c _ (fun _ => low hb) _).2 _ _
    · filter_upwards [silent_gt hg.deck.sound.center (weights hg) h] with y hy b hb
      rw [Play.cusp, ← he b]
      exact (hy c _ (fun _ => full hb) _).2 _ _
  filter_upwards [h] with y hy b hb
  refine ⟨hy b hb, ?_⟩
  simp [Chord.cusp, hy b hb, ← pullSym_apply]

/-- Cusp estimate at a given point of a plot (here on component
functions in aligned coordinates, *before* Jacobian pullback).
Take unit-cost control of
* the profile (uniform in space),
* slot curve and axial metric (both at time of interest).
Obtain full symbol estimates on the cusp, at `x` in the punctured
wedge. Includes derivatives in the parameter at `e` (cost 1). -/
lemma Point.cusp_lab [c.Ready] {x : ℋ Pt} (p : Point j x) {G : Gauge}
    {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
    {f : ℋ (P → Chord c)} {e : ℋ P} {m : Mask ι}
    (hp : G.Safe {z | Source.Pose.Valid z} ((f e).slots (x 0)).pose)
    (ht : G.Safe {z | Temporal (unpack z)} (((f e).play j).G (X.cons (x 0) focus)))
    (hg : G.Sym ⊤ (fun z => ((f z.1).play j).G (X.cons z.2 focus)) (e, x 0) 1 1 m.left)
    (hs : G.Sym ⊤ (fun z => (f z.1).slots z.2) (e, x 0) 1 1 m.left)
    (hb : Ev (∀ e, tsupport (f e).profile ⊆ j.box))
    (hf : ∀ y : ℋ (X 3), G.Sym ⊤ (fun z => (f z.1).profile z.2) (e, y) 1 1 m.left) :
    G.Sym ⊤ (fun z => ((f z.1).play j).cusp z.2) (e, x)
      (Sum.elim 1 (j.cost x)) (j.ρ x ^ j.m) m.left := by
  -- Outside the strip but close to source: locally zero.
  by_cases h : ¬ strip j x ∧ near x
  · apply Sym.zero.congr
    evt [p.underneath h.2 h.1, hb] with hx h
    filter_upwards [continuousAt_snd.eventually
      (mute p.ground (free_below p.ground hx))] with y hy
    exact (hy _ (h _)).1
  have stage := p.ground.stage G
  have hne : Ev (X.tail x ≠ focus) := p.here.mono fun hx =>
    p.sound.center ▸ hx.2
  -- Relate each active echo depth to wedge depth.
  have hd (n : ℋ ℤ)
      (hn : Ev (n ∈ Source.audience j.box j.root.v j.root.L (x 0) (X.tail x))) :
      G.Dom (j.ρ x) (depth j.root.v (n * j.root.L) (x 0)) ∧
      G.Dom (depth j.root.v (n * j.root.L) (x 0)) (j.ρ x) := by
    by_cases hs : strip j x
    · evrw [Point.rho hs]
      unfold Drum.ρ Drum.θ Drum.rel
      rw [p.sound.center, p.ground.deck.nest.rates]
      exact (stage.depth_rho hn (Ev.all rfl)).symm
    · evrw [(Point.plain hs).mono And.left]
      have h₀ := stage.level.depth_dom hn (Ev.all rfl) p.bd.of_ordinary
      refine ⟨stage.level.lower_of_apart hn (Ev.all rfl) h₀ ?_, h₀⟩
      apply Dom.of_ordinary
      by_contra he
      exact h ⟨hs, by simpa using (cv_zero_iff.mpr he).add (cv_const (a := focus))⟩
  have he : Ev (j.cost x = Source.pulseCost j.root.v (j.ρ x) 1) := by
    rw [← p.ground.deck.nest.rates]
    evt []
    ext i
    cases i using Fin.cases <;> simp [Job.cost_rpow, Source.pulseCost]
  evrw [he]
  -- Cusp symbol calculus at this depth.
  refine (Source.sym_cusp_active (R := 1) (cap := 1) (S := 1)
    (g := fun y t => (Chord.play (f y) j).G (X.cons t focus))
    (s := fun y => (Chord.play (f y) j).slots)
    (φ := fun y _ => (f y).profile)
    stage.level hne hd p.pos (by dominance only [p.pos, p.small]) Dom.refl
    hp ht
    (hg.cost (fun i => by cases i <;> exact Dom.refl))
    (hs.cost (fun i => by cases i <;> exact Dom.refl))
    (hb.mono fun h => Eventually.of_forall fun _ _ => h _)
    (fun _ _ => ((hf _).lower le_top).cost
      (fun i => by cases i <;> exact Dom.refl))).mono ?_
  simp only [one_pow, one_mul]
  exact Dom.refl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem
