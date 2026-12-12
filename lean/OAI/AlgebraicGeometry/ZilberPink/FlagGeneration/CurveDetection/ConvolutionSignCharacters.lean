module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionConfiguration

/-!
# Sign characters on the configuration space
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient
open Set Filter _root_.Topology
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι} {S : P.Strip}
  {s : Set ℂ} {n : Type} [DecidableEq n] [Fintype n]

namespace ConfigFamily

private lemma via {H : Hall} (V : ArithmeticSystem 2 H n) {X : Type} [TopologicalSpace X]
    (f : C(X,H.Pt)) (u : H.Mark) {x : X} (e : H.loc u = f x)
    {y : X} (p : Path x y) (q : Path y y) :
    ∃ (v : H.Mark) (k : H.loc v = f y),
      (rep V f u e (loop ((p.trans q).trans p.symm))).val = loopMatrix V v (sailPath f v k q) := by
  obtain ⟨v,h,t⟩ := slide V f u e p
  exact ⟨v,h,by rw [t,rep_val]⟩

variable (d : ConfigFamily S s)

structure Timed (τ : ι) : Prop where
  slice (t u) : MovingPuncture.Slice τ (d.param t) (d.param u)
  coord (t) : P.coord (d.param t) τ = t

variable (w : TwoPointConfig s) {τ : ι} (h : d.Timed τ)
  {V : ArithmeticSystem 2 S.total.H n} {u : S.total.H.Mark} (e : S.total.H.loc u = d.total w)

private def along (b : PuncturedPlane s) := d.total.comp (tLine b)

include h in
private lemma variation (b : PuncturedPlane s) (y : shorter b) (q : Path y y)
    (k : S.total.H.loc u = d.along b y) :
    MovingPuncture.Variation S τ (sailPath (d.along b) u k q) := by
  constructor
  · intro i
    change MovingPuncture.Slice τ _ (S.base.pt (d.total (tLine b (q i))))
    rw [k]
    unfold along; rw [ContinuousMap.comp_apply,d.base,d.base]
    exact h.slice _ _
  · intro i
    change d.total (tLine b (q i)) S.z = S.total.H.loc u S.z
    rw [k]; unfold along; rw [ContinuousMap.comp_apply,d.z,d.z]; rfl

private lemma play_t (V : ArithmeticSystem 2 S.total.H n) (j : Path (tBase w) (tBase w)) :
    d.play V w u e (tMap w (loop j)) =
      rep V (d.along (height w)) u (x := tBase w) e (loop j) := by
  rfl

include h in
private lemma hit {c M} (g : MovingPuncture.MeridianAction S τ V (d.param (time w)) (height w) c M) :
    ∃ P : ℂ → Prop, (∀ᶠ z in 𝓝[≠] c, P z) ∧
      ∀ (y : shorter (height w)) (p : Path (tBase w) y) (q : Path y y),
        P y → (∀ i, (q i : ℂ) = tateExpression c y i) →
        (d.play V w u e (tMap w (loop ((p.trans q).trans p.symm)))).val = M := by
  refine ⟨_,g,fun y p q hp hq => ?_⟩
  rw [d.play_t]
  obtain ⟨v,k,r⟩ := via V (d.along (height w)) u (x := tBase w) e p q
  rw [r]
  refine hp v _ (d.variation h (height w) y q k) ?_ ?_ ?_
  · rw [k]; unfold along; rw [ContinuousMap.comp_apply,d.base]
    exact h.slice _ _
  · rw [k]; exact d.z (tLine (height w) y)
  · intro i
    change P.coord (S.base.pt (d.total (tLine (height w) (q i)))) τ = _
    rw [d.base,h.coord]
    exact hq _

private lemma x_neg {c} (f : MovingPuncture.SignConditions S τ c V)
    {x} (hx : Fork.Seed (hBase w) c (time w) x) :
    (d.play V w u e (zMap w x)).val = -1 := by
  obtain ⟨y,p,q,_,hq,k,r⟩ := hx.shrinks _ (f.local_neg (d.param (time w)))
  rw [← r]
  let g := d.total.comp (zLine (time w))
  obtain ⟨v,kv,t⟩ := via V g u (x := hBase w) e p q
  apply t.trans
  have loc : S.base.pt (S.total.H.loc v) = d.param (time w) := by rw [kv]; exact d.base (zLine (time w) y)
  have yk := k 0
  rw [q.source] at yk
  exact yk v (sailPath g v kv q)
    (fun i => (d.base (zLine (time w) (q i))).trans loc.symm) loc
    (fun i => (d.z (zLine (time w) (q i))).trans (hq i))

include h in
lemma flash {c} (hc : c ∈ s) (f : MovingPuncture.SignConditions S τ c V) : d.ConfigSigns c V where
  hole := hc
  shines := f.shines
  blink w u e := by
    have clear : (height w : ℂ) ∉ MovingPuncture.holes S τ (d.param (time w)) :=
      fun k => k.2 ((d.away _ _).mpr (hBase w).property)
    refine ⟨?_,?_,d.x_neg w e f,?_⟩
    · intro k
      obtain ⟨j,rfl⟩ := all_loops k
      erw [d.play_t, rep_val]
      exact f.scalar _ _ (d.variation h (height w) (tBase w) j e)
    · obtain ⟨q,r,b⟩ := d.hit w h e (f.diag _ _ clear)
      obtain ⟨y,p,l,qy,a,t⟩ := diagonal w d.finite q r
      exact ⟨_,b y p l qy a,t⟩
    · intro y hy
      obtain ⟨q,r,b⟩ := d.hit w h e (f.fixed _ _ clear)
      obtain ⟨z,p,l,_,a,k,t⟩ := hy.shrinks q r
      have := k 0; rw [l.source] at this
      rw [← t]; exact b z p l this a
