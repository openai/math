module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity.Interpolation
public import Mathlib.Topology.UnitInterval

/-!
# Moving punctures over a square
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter Topology
open OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity unitInterval

abbrev Box := I × I

private lemma near_matches {ι : Type} [Fintype ι]
    (p : I → Box → ι → ℂ) (c : Continuous (Function.uncurry p))
    (h : ∀ s t, Function.Injective (p s t)) (r : ℝ) (hr : 0 < r) (u : I) :
    ∀ᶠ ab : I × I in 𝓝 (u,u), ∀ t, Matches r (p ab.1 t) (p ab.2 t) := by
  suffices ∀ i j, ∀ᶠ ab : I × I in 𝓝 (u,u), ∀ t,
      Rel r (p ab.1 t i - p ab.1 t j) (p ab.2 t i - p ab.2 t j) from
    ((eventually_all.mpr fun i => eventually_all.mpr (this i))).mono
      fun _ e t i j => e i j t
  intro i j
  by_cases eq : i = j
  · subst i
    exact Eventually.of_forall fun _ _ => by simp [OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity.Rel]
  let g (s : I) t := p s t i - p s t j
  have cg : Continuous (Function.uncurry g) :=
    ((continuous_apply i).comp c).sub ((continuous_apply j).comp c)
  let bad : Set ((I × I) × Box) :=
    {x | r * ‖g x.1.1 x.2‖ ≤ ‖g x.1.2 x.2 - g x.1.1 x.2‖}
  have cbad : IsClosed bad :=
    have c1 : Continuous (fun x : ((I × I) × Box) => g x.1.1 x.2) :=
      cg.comp (continuous_fst.fst.prodMk continuous_snd)
    have c2 : Continuous (fun x : ((I × I) × Box) => g x.1.2 x.2) :=
      cg.comp (continuous_fst.snd.prodMk continuous_snd)
    isClosed_le (continuous_const.mul c1.norm) (c2.sub c1).norm
  have hp : (u,u) ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨ab,t⟩,b,e⟩
    change ab = _ at e
    subst ab
    change r * ‖g u t‖ ≤ ‖g u t - g u t‖ at b
    exact (mul_pos hr (norm_pos_iff.mpr (sub_ne_zero.mpr ((h u t).ne eq)))).not_ge
      (by simpa using b)
  filter_upwards [(isClosedMap_fst_of_compactSpace _ cbad).isOpen_compl.mem_nhds hp] with ab hgood t
  exact le_of_not_gt fun gt => hgood ⟨(ab,t),gt.le,rfl⟩

theorem move {ι : Type} [Fintype ι]
    (g : Box → ι → ℂ) (c : Continuous g) (h : ∀ x, Function.Injective (g x)) :
    ∃ M : Motion Box ℂ,
      (∀ s t i, M.e (s,t) (g (0,t) i) = g (s,t) i) ∧
      (∀ t z, M.e (0,t) z = z) ∧
      (∀ t, (∀ s, g (s,t) = g (0,t)) → ∀ s z, M.e (s,t) z = z) := by
  let p (a : I) (x : Box) := g (min a x.1,x.2)
  have cp : Continuous (Function.uncurry p) :=
    c.comp ((continuous_fst.min continuous_snd.fst).prodMk continuous_snd.snd)
  have cc (a) : Continuous (p a) :=
    cp.comp (continuous_const.prodMk continuous_id')
  let S : Set I := {a | ∃ M : Motion Box ℂ,
    (∀ x i, M.e x (p 0 x i) = p a x i) ∧ (∀ x, (∀ b, p b x = p 0 x) → ∀ z, M.e x z = z)}
  obtain ⟨r,hr,make⟩ := interpolate ι (1/2) (by norm_num)
  have step {a b} (hab : ∀ x, Matches r (p a x) (p b x)) : a ∈ S → b ∈ S := by
    obtain ⟨N,n,v⟩ := make id isProperMap_id (p a) (p b) (cc a) (cc b)
      (by intro x y e; change x = y at e; subst y; exact ⟨1,1,rfl,rfl⟩)
      (fun x => ⟨x,rfl,hab x⟩)
    rintro ⟨M,m,w⟩
    refine ⟨M.thenDo N, fun x i => ?_, fun x hx z => ?_⟩
    · change N.e x (M.e x _) = _
      rw [m]
      exact sub_eq_zero.mp (((n x (hab x) i _).zero_iff (by norm_num)).mp (sub_self _))
    · change N.e x (M.e x _) = _
      rw [w x hx]
      exact v x ((hx a).trans (hx b).symm) z
  have stable (a) : ∀ᶠ b in 𝓝 a, a ∈ S ↔ b ∈ S := by
    have s := near_matches p cp (fun _ _ => h _) r hr a
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually s,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually s] with b e f
    exact ⟨step e, step f⟩
  have cl : IsClopen S :=
    And.symm ⟨isOpen_iff_mem_nhds.mpr (fun a ha => (stable a).mono fun _ e => e.mp ha),
      isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr
        fun a ha => (stable a).mono fun _ e => mt e.mpr ha)⟩
  have u := cl.eq_univ ⟨0,Motion.still Box ℂ,fun _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨M,m,w⟩ := show (1:I) ∈ S from u.symm ▸ mem_univ 1
  refine ⟨M, fun s t i => ?_, fun t => w (0,t) ?_, fun t e s => w (s,t) ?_⟩
  · simpa [p, min_eq_right (show s ≤ 1 from s.property.2)] using m (s,t) i
  · simp [p]
  · exact fun _ => (e _).trans (e _).symm
