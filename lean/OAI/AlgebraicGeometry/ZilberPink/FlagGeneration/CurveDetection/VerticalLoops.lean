module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberTopology
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AffineLoops

/-!
# Lifting vertical loops through maps preserving the fiber coordinate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι κ : Type} [Finite ι] [Finite κ] {P : Plain E ι} {Q : Plain E κ}
  {s : P.Strip} {t : Q.Strip} {g : Hom Q.H P.H}

open Filter Set
open scoped Polynomial

abbrev Line (s : P.Strip) (p : P.H.Pt) := {z // s.Good p z}

def onLine (s : P.Strip) (p : P.H.Pt) : C(Line s p, s.total.H.Pt) :=
  ⟨fun z => s.make p z.val z.prop, s.continuous_make continuous_const continuous_subtype_val⟩

lemma onLine_vert (p) {z w : Line s p} (q : Path z w) :
    FixedBase s.base.pt (q.map (onLine s p).continuous) := fun i =>
  (s.make_base _ _ (q i).prop).trans (s.make_base _ _ z.prop).symm

lemma onLine_loop (p) (z : Line s p) (r : Path (onLine s p z) (onLine s p z))
    (h : FixedBase s.base.pt r) :
    ∃ q : Path z z, q.map (onLine s p).continuous = r := by
  have b i := (h i).trans (s.make_base p _ z.prop)
  let q : Path z z := {
    toFun i := ⟨r i s.z, by have k := s.good_coord (r i); rw [b i] at k; exact k⟩
    continuous_toFun := continuous_induced_rng.mpr ((Sol.continuous_apply _).comp r.continuous)
    source' := Subtype.ext ((congrArg (· s.z) r.source).trans (s.make_z _ _ z.prop))
    target' := Subtype.ext ((congrArg (· s.z) r.target).trans (s.make_z _ _ z.prop)) }
  exact ⟨q,Path.ext (funext fun i => s.ext_pt
    ((s.make_base _ _ (q i).prop).trans (b i).symm) (s.make_z _ _ (q i).prop))⟩

private lemma line_avoid {p : P.H.Pt} (z : Line s p) {u : Set ℂ}
    (fin : u.Finite) (hz : z.val ∉ u) (q : Path z z) :
    ∃ q', q.Homotopic q' ∧ ∀ i, (q' i).val ∉ u := by
  have o : IsOpen {w | s.Good p w} := s.isOpen_good.preimage (continuous_const.prodMk continuous_id)
  let A : Arena (Line s p) := {
    ι := Unit
    pr := fun x _ => x.val
    emb := (Homeomorph.funUnique Unit ℂ).symm.isOpenEmbedding.comp o.isOpenEmbedding_subtypeVal
    x := z }
  refine A.reroute (P := fun x => x.val ∉ u) ?_ q
  have w : ∀ᶠ x in A.near, ∀ y ∈ u, x.val ≠ y := by
    refine (eventually_all_finite fin).mpr ?_
    intro y hy
    let p : MvPolynomial Unit ℂ := MvPolynomial.X () - MvPolynomial.C y
    have e (x : Line s _) : A.ev x p = x.val - y := by
      change MvPolynomial.aeval (fun _ => x.val) p = _
      simp [p]
    exact (A.away (p := p) (by rw [e]; exact sub_ne_zero.mpr (fun g => hz (g.symm ▸ hy)))).mono
      fun x g => sub_ne_zero.mp (by rw [← e]; exact g)
  exact w.mono fun x h a => h _ a rfl

lemma fixed_cast {X Y : Type} [TopologicalSpace X] {f : X → Y}
    {x y u v : X} {q : Path x y} (h : FixedBase f q)
    (e : u = x) (d : v = y) : FixedBase f (q.cast e d) := by subst u v; exact h

lemma vertical_lift {f : Hom t.total.H s.total.H} (h : s.Over t g f)
    (x) (r : Path (f.pt x) (f.pt x)) (k : FixedBase s.base.pt r) :
    ∃ q : Path x x, FixedBase t.base.pt q ∧ (q.map f.pt.continuous).Homotopic r := by
  let y := t.base.pt x
  let w : Line t y := ⟨_, t.good_coord x⟩
  let z : Line s (g.pt y) := ⟨_, h.good _ _ w.prop⟩
  have d : onLine t _ w = x := t.make_unique _
  have e : onLine s _ z = f.pt x :=
    (h.pt_make _ _ w.prop).symm.trans (congrArg f.pt d)
  obtain ⟨p,hp⟩ := onLine_loop _ z _ (fixed_cast k e e)
  obtain ⟨p',hom,tiny⟩ := line_avoid z (t.finite_bad (t.eval_ne x)) (not_not.mpr w.prop) p
  let u : Path w w := {
    toFun i := ⟨_,not_not.mp (tiny i)⟩
    continuous_toFun := continuous_induced_rng.mpr (by have t := continuous_subtype_val.comp p'.continuous; exact t)
    source' := Subtype.ext (congrArg (fun z : Line s _ => z.val) p'.source)
    target' := Subtype.ext (congrArg (fun z : Line s _ => z.val) p'.target) }
  let q := (u.map (onLine t y).continuous).cast d.symm d.symm
  have eq : q.map f.pt.continuous =
      (p'.map (onLine s _).continuous).cast e.symm e.symm :=
    Path.ext (funext fun i => h.pt_make _ _ (u i).prop)
  refine ⟨q,fixed_cast (onLine_vert _ u) _ _,?_⟩
  have ht := hom.map (onLine s _)
  rw [hp] at ht
  rw [eq]
  exact ht.symm.pathCast e.symm e.symm

lemma FullVerticalSpan.over {n : Type} [DecidableEq n] [Fintype n]
    {V : ArithmeticSystem 2 s.total.H n} (w : FullVerticalSpan s.base V)
    (f : Pass t.total.H s.total.H) (h : s.Over t g f.toHom) :
    FullVerticalSpan t.base (V.pull f) := by
  intro x
  refine top_unique ((w (f.lift x)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨r,k,rfl⟩
  have e := (f.loc_lift x).symm
  obtain ⟨q,q₁,q₂⟩ := vertical_lift h _ _ (fixed_cast k e e)
  refine ⟨q,q₁,?_⟩
  unfold loopMatrix
  congr 2
  refine V.pull_betti _ _ _ _ _ ?_
  have t := Path.Homotopic.Quotient.eq.mpr q₂
  rw [Path.Homotopic.Quotient.mk_cast] at t
  refine (heq_of_eq t).trans (Path.Homotopic.Quotient.cast_heq ..)
