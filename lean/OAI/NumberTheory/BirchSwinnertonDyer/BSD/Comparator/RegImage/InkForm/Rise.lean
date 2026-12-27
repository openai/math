module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.InkForm.Term
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Spiral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Actual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Platform

/-!
# Smooth-logarithmic forms give F-witnesses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

namespace InkForm
open BSD.Common BSD.Plate BSDSpec.RegImage.Space
open Filter
open scoped Topology BSD.Common.Analytic

section

variable {R : Type} [CommRing R] {K : SNC R} {r : R →+* ℂ} {x : K.X.space.pt r}

lemma generated_spiral {a} (h : K.Spiral r x a) :
    ∃ b, Generated (K.dome r) (Set.range (K.rise r)) x b ∧ K.Twins r x a (K.float r b) := by
  induction h with
  | plain ha =>
    obtain ⟨b,g,e⟩ := generated_smooth ha (Set.range (K.rise r))
    exact ⟨b,g,e.twins⟩
  | congr _ e ih =>
    obtain ⟨b,g,t⟩ := ih
    exact ⟨b,g,e.symm.trans t⟩
  | add _ _ i j =>
    obtain ⟨b,g,t⟩ := i
    obtain ⟨c,h,s⟩ := j
    exact ⟨b+c,g.add h,map_add (K.float r) b c ▸ t.add s⟩
  | @left f _ hf _ ih =>
    obtain ⟨b,g,t⟩ := ih
    let u := fun x => f ⟨r,x⟩
    have v := K.X.holAt_of_algAt r hf.algAt
    have fit : Fits (K.dome r) (Set.range (K.rise r)) x .log u := by
      refine ⟨v,fun _ => ?_⟩
      obtain ⟨s,hs,h⟩ := K.sky_nz r hf
      filter_upwards [hs] with y hy
      rintro ⟨z,rfl⟩
      exact h (show z ∈ (K.rise r) ⁻¹' s from hy)
    have e : K.Twins r x (K.hook r f) (K.float r (slot (K.dome r) .log u)) := by
      filter_upwards [((K.rise r).tendsto_up x).eventually v.eventually] with y vy
      exact ((K.rise_smooth r y).pull_dLog vy.smooth).symm
    refine ⟨_, g.left fit, ?_⟩
    rw [map_mul]
    exact e.mul t

lemma expand_spiral {a} (h : K.Spiral r x a) {p : ℤ} (hp : (K.air r).High p a) (n : ℕ) :
    ∃ ws : List (Term _ n),
      (∀ w ∈ ws, Good (K.dome r) (Set.range (K.rise r)) x w ∧ p ≤ count w) ∧
      K.Twins r x ((K.air r).part n a) (K.float r (sum (K.dome r) ws)) := by
  obtain ⟨b,g,t⟩ := generated_spiral h
  obtain ⟨ws,hws,e⟩ := g.expand p n
  refine ⟨ws,hws,Stage.Twins.trans ?_ e.twins⟩
  have f : K.float r ((K.dome r).leftTint.tail p b)
      = (K.air r).leftTint.tail p (K.float r b) :=
    Tint.map_tail _ _ (K.float r).toLinearMap (K.rise_hol r).pull_left p b
  rw [Stage.pull_part,f]
  apply Stage.Twins.part
  rw [← (K.air r).leftTint.tail_eq_self.mpr hp]
  filter_upwards [t] with y hy
  rw [Scene.left_tail_apply,Scene.left_tail_apply,hy]

end

open Sing

variable {n : ℕ}

lemma termValid {Y : QP ℂ} {A U : Set (Y.space.pt (.id ℂ))}
    {w : Term _ n} {p : ℤ}
    (h : ∀ y ∈ U, Good (Y.space.scene (.id ℂ)) A y w)
    (hp : p ≤ count w) :
    Term.Valid (space Y.space) (.id ℂ) w A U p := by
  refine ⟨?_,fun i e z hz => ((h z hz.2).2 i).2 e |>.self_of_nhds hz.1,hp⟩
  intro _ φ y hy hφ
  have g := h _ hy
  have f := (plot_iff _ _ _ _).mp hφ
  exact ⟨(Stage.smoothAt_room_iff.mp (f.smooth.trans g.1)).self_of_nhds,
    fun i => (f.trans (g.2 i).1).analyticAt⟩

private lemma allList {X Y : Type} {p : X → Y → Prop} {l : Filter X} {ws : List Y}
    (h : ∀ w ∈ ws, ∀ᶠ x in l, p x w) : ∀ᶠ x in l, ∀ w ∈ ws, p x w := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.forall_mem_cons] at *
    exact h.1.and (ih h.2)


open AlgebraicGeometry MeasureTheory in
/-- Integration of a smooth logarithmic form of filtration at least p
on the interior of an SNC pair has an F-witness (degree by degree). -/
theorem witness {K : SNC ℂ} {p : ℤ} {a : (K.air (.id ℂ)).dR}
    (h : ∀ x, K.Spiral (.id ℂ) x a.val) (hp : (K.air (.id ℂ)).High p a.val)
    (v : (Box n → K.U.space.pt (.id ℂ)) → ℂ)
    (hv : ∀ (g) (hg : (boxRoom n).Smooth (K.air (.id ℂ)) g),
      v (cut g) = integrateRaw _ a (sCube hg)) :
    (space K.U.space).FWitness (.id ℂ) p v := by
  let r := RingHom.id ℂ
  let A := Set.range (K.rise r)
  let M := K.dome r
  let b := (K.air r).part n a.val
  refine ⟨space K.X.space, ⟨onSite K.X, spaceModel K.X.space.model, ?_, ?_⟩,
    spaceHom K.j.hom, fun (x : K.X.space.pt r) => ?_⟩
  · exact inferInstanceAs (Smooth K.X.space.scheme.hom)
  · exact inferInstanceAs (IsProper K.X.space.scheme.hom)
  obtain ⟨ws,hws,t⟩ := expand_spiral (h x) hp n
  obtain ⟨V,hV,e⟩ : ∃ V ∈ 𝓝 x, ∀ y, K.rise r y ∈ V →
      b y = K.float r (sum M ws) y := by
    obtain ⟨V,hV,sub⟩ := t
    exact ⟨V,hV,fun _ hy => sub hy⟩
  have H : ∀ᶠ y in 𝓝 x, ∀ w ∈ ws, Good M A y w :=
    allList (fun w hw => (hws w hw).1.eventually)

  obtain ⟨U,sub,o,hx⟩ := mem_nhds_iff.mp (inter_mem hV H)
  refine ⟨U,hx,analyticOpen _ _ o,ws,fun w hw => ?_, ?_⟩
  · exact termValid (fun _ hy => (sub hy).2 _ hw) (hws w hw).2
  intro g hg hgU
  have sg := (smoothPlot_iff _ _ _).mp hg
  rw [hv _ sg,integrateRaw_sCube,← boxIntegral_part,← Stage.pull_part,boxIntegral]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  have zu : K.rise r (g z) ∈ U :=
    hgU (fun i => ⟨z i,hz.1 i,hz.2 i⟩)
  refine Eq.trans ?_ (integrand_sum ((sg z).trans (K.rise_smooth r _)) (sub zu).2)
  dsimp only
  congr 1
  rw [← (sg z).pull_pull (K.rise_smooth r _)]
  exact congrArg (Blade.pull _) (e _ (sub zu).1)

end InkForm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
