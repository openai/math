module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Fleet
public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryMetric

/-!
# Binding fleets
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Filter _root_.MeasureTheory WeakMean

theorem Lower.bind {I : Type*} {J : I → Type*} {U : UFrame I} {V : ∀ i, UFrame (J i)}
    {x} {f} {g : Sigma J → ℝ} (h : Lower U.f f x)
    (k : ∀ᶠ i in U.f, Lower (V i).f (fun j => g ⟨i,j⟩) (f i)) :
    Lower (U.bind V).f g x := by
  intro a ha
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  rw [U.eventually_bind]
  filter_upwards [k, h b hb'] with i hi hi'
  exact hi _ (hb.trans_le hi')

private lemma weak_bind {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {J : I → Type*} {U : UFrame I} {V : ∀ i, UFrame (J i)} {b : Bill μ}
    {d : Sigma J → Bill μ} {F f} {g : Sigma J → Ω → ℝ}
    (p : Weak U.ultra (fun _ => b) F f)
    (q : ∀ i, Weak (V i).ultra (fun j => d ⟨i,j⟩) (fun j => g ⟨i,j⟩) (F i)) :
    Weak (U.bind V).ultra d g f where
  integrable := p.integrable
  tendsto ht := UltraRealization.tendsto_bind (p.tendsto ht)
    (.of_forall fun i => by
      rw [b.integral ((q i).integrable ht)]
      exact (q i).tendsto ht)

namespace Fleet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {M : Age.Score G} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {lab : Ω → TimeGroup G}
  {X I : Type} {Y : I → Type} [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
  {U : UFrame I} (R : UltraRealization U X Y) (F : ∀ i, Fleet M μ lab (Y i))

@[instance_reducible]
noncomputable def bind : Fleet M μ lab X where
  I := Sigma (fun i => (F i).I)
  U := U.bind fun i => (F i).U
  B p := (F p.1).B p.2
  path := R.bind fun i => (F i).path

variable {R F}

theorem ready_bind {d e ch cv} (hr : R.RecoversPair d e ch cv)
    {χ cost} (lower : Lower U.f cost χ)
    (h : ∀ i, (F i).Ready (e i) (R.scale i) (cost i)) :
    (bind R F).Ready d 1 χ where
  law p := (h p.1).law p.2
  scale p := by
    change R.scale p.1 * (F p.1).path.scale p.2 = _
    rw [(h p.1).scale, mul_inv_cancel₀ (R.pos _).ne', inv_one]
  grades := by
    choose dh dv hg using fun i => (h i).grades
    exact ⟨_,_,hr.bind (dh:=dh) (dv:=dv) (.of_forall hg)⟩
  intercept := lower.bind (.of_forall fun i => (h i).intercept)

variable {f : Age G}

theorem sees_bind (b : Bill μ) {D} {d : ∀ i, Y i → Y i → Ω → ℝ}
    (p : ∀ x y, Weak U.ultra (fun _ => b)
      (fun i => d i (R.rep x i) (R.rep y i)) (D x y))
    (q : ∀ i, (F i).Sees f (d i)) :
    (bind R F).Sees f D :=
  fun x y => weak_bind (p x y) (fun i => q i (R.rep x i) (R.rep y i))

theorem swims_bind (b : Bill μ) {N ε χ j cost} {k : ∀ i, Y i → Y i → Ω → ℝ}
    (lower : Lower U.f cost χ)
    (p : ∀ x y, Weak U.ultra (fun _ => b)
      (fun i => k i (R.rep x i) (R.rep y i)) (j x y))
    (q : ∀ i, (F i).Swims f N ε (cost i) (k i)) :
    (bind R F).Swims f N ε χ j := by
  choose m a earn intercept norm w using q
  exact ⟨fun t => m t.1 t.2, fun t => a t.1 t.2,
    U.eventually_bind.mpr (.of_forall earn), lower.bind (.of_forall intercept),
    fun δ hd => U.eventually_bind.mpr (.of_forall fun i => norm i δ hd),
    fun x y => weak_bind (p x y) (fun i => w i (R.rep x i) (R.rep y i))⟩

end Fleet
end OAI.NumberTheory.Langlands.BlochKato.SR
