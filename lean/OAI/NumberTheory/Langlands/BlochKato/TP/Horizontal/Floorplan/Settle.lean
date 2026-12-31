module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Imprint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.InkCost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Neon

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.LightCast

/-!
# Settling the raw imprint
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Fabric Y Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} [Fintype J] {I : Batch}
    {A : Aura K} {R : Rates K} (h : A.StageLights R) (q : QBatch I)

variable {E : Set (HD I K)} (ok : (A.dust I).Good E)

namespace Floorplan

/-- ray traced by input at a tableau. -/
def Presenter {t : HD I K}
    (d : HZ) (x : (A.dust I).X.W t) (ray : A.Tracing I) : Prop :=
  ∃ f, ∃ T : A.Tableau t f, ∃ x₀,
    h.Traces q T x₀ ray ∧ Quote ok d x₀ ((A.dust I).X.castZ E t x).val

lemma present {t : HD I K} {d : HZ} (den : Den d) {x : (A.dust I).X.W t} {ray : A.Tracing I}
    (l : (A.dust I).Lit t) {f} (T : A.Tableau t f)
    (rep : ∃ y, l.lightWin.Rep d y x ∧ h.Traces q T y ray) :
    Presenter h q ok d x ray := by
  obtain ⟨y,hy,trace⟩ := rep
  exact ⟨_,T,y,trace,l.cast den hy ok⟩

variable (s : Scanner K I J) {p : Floorplan K I} (a : p.Safe)
    (M : Option J → Op (A.dust I).X (A.dust I).X E p.fee)
    (cap : ℕ → ℝ) (d w : HZ)

/-- Input and output scales separately. -/
structure Contract : Prop where
  den : Den w
  low (v) (y : p.Ink A v) :
    Whisper h q s a v cap y → Low ok w y
  bill (v j) {t} (le : t + p.fee ≤ p.stand v) {x ray}
    (hx : Presenter h q ok d x ray)
    {y} (hy : Follows h q s a v j ray y) :
    Bill ok w y (M j) le x

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma fee_nonneg (p : Floorplan K I) : 0 ≤ p.fee :=
  mark_nonneg.mpr (HP.stamp_nonneg _ (pow_nonneg HB.natScale_nonneg _))

variable {h q ok s a M cap d w}

theorem settle
    (cost : Contract h q ok s a M cap d w)
    (one : M none = (1 : Op (A.dust I).X (A.dust I).X E 0).pay p.fee_nonneg)
    {nx : Needle (A.dust I).X p.S berth p.x}
    {ny : J → Needle (A.dust I).X p.S berth p.y}
    {ray} (ink : Imprint h q s a cap ray)
    (root : ∀ v, Presenter h q ok d (nx.pivot v p.A) (ray v none))
    (leaf : ∀ j v, Presenter h q ok d ((ny j).pivot v p.B) (ray v (some j))) :
    Patched ok (fun j => M (some j)) nx ny p.base p.A p.B := by
  obtain ⟨g,ink⟩ := ink
  refine ⟨w,cost.den,g, fun v hv => ⟨p.room v,a.branch v,?_⟩⟩
  obtain ⟨w₁,z,follows,low⟩ := ink v hv
  have hx : perch p.x berth v p.A + p.fee ≤ p.stand v :=
    add_le_add (a.perch_x v) le_rfl
  exact Patch.by_bill p.fee_nonneg hx one w₁ z
    (cost.bill v none hx (root v) (follows none))
    (fun j le => cost.bill v (some j) le (leaf j v) (follows (some j)))
    (fun h₁ h₂ => cost.low v _ (low h₁ h₂))

end Floorplan

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
