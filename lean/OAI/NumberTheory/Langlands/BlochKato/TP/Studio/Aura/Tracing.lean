module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Rub
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway

/-!
# Elementary rules for tracing representatives
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura

/-- Candidate batch of representatives as a function of environment. -/
abbrev Tracing (A : Aura K) (I : ℕ → Type) :=
  ∀ ω : A.T.Ω, I (A.T.idx ω) → A.D.M (dark (A.T.idx ω))

namespace StageLights

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
    {I : ℕ → Type} {d : HD I K} {f : ∀ n, I n → Paint K}
    (q : QBatch I) (t : A.Tableau d f)

/-- r traces representatives of x at this table. -/
def Traces (x : (A.ink.F I).W d) (r : A.Tracing I) : Prop :=
  ∀ᶠ ω in A.T.env, ∀ i, (A.T.rep (h.readEtch q t x) ω i).val = r ω i

lemma traces_symm (z : A.T.Obj (A.etch f)) :
    h.Traces q t ((h.readEtch q t).symm z) (fun ω i => (A.T.rep z ω i).val) := by
  unfold Traces
  rw [LinearEquiv.apply_symm_apply]
  exact Eventually.of_forall fun _ _ => rfl

lemma traces_zero :
    h.Traces q t 0 (fun _ _ => 0) := by
  unfold Traces
  rw [map_zero]
  filter_upwards [A.T.rep_zero (X := A.etch f)] with _ e _
  rw [e, Pi.zero_apply, Submodule.coe_zero]

variable {h q t} {x y : (A.ink.F I).W d} {r s : A.Tracing I}

lemma Traces.like (g : h.Traces q t x r)
    (eq : ∀ᶠ ω in A.T.env, ∀ i, r ω i = s ω i) :
    h.Traces q t x s := by
  filter_upwards [g,eq] with ω g e i using (g i).trans (e i)

lemma Traces.mem (g : h.Traces q t x r) :
    ∀ᶠ ω in A.T.env, ∀ i, r ω i ∈ A.D.X (dark _) (f (A.T.idx ω) i).1 := by
  filter_upwards [g] with ω g i
  rw [← g]
  exact Subtype.property _

lemma Traces.rise (g : h.Traces q t x r)
    {d' f'} (t' : A.Tableau d' f') (le : d ≤ d') :
    h.Traces q t' ((A.ink.F I).Wup le x) r := by
  have p := (h.readEtch_eq q t' ((A.ink.F I).Wup le x) t x).mp (Fabric.Wup_val _ le x)
  filter_upwards [p,g] with _ e g i using (e i).trans (g i)

lemma Traces.eq {d' f'} {t' : A.Tableau d' f'} {z : (A.ink.F I).W d'}
    (g : h.Traces q t x r) (k : h.Traces q t' z r) : x.val = z.val := by
  apply (h.readEtch_eq q t x t' z).mpr
  filter_upwards [g,k] with _ g k i using (g i).trans (k i).symm

lemma Traces.descend (g : h.Traces q t x r)
    {d' f'} (t' : A.Tableau d' f')
    (m : ∀ᶠ ω in A.T.env, ∀ i, r ω i ∈ A.D.X (dark _) (f' (A.T.idx ω) i).1) :
    ∃ y : (A.ink.F I).W d', h.Traces q t' y r ∧ y.val = x.val := by
  obtain ⟨z,hz⟩ := A.T.solve (Y := A.etch f') (X := A.etch f)
    (fun _ => {p | ∀ i, (p.1 i).val = (p.2 i).val})
    (Eventually.of_forall fun _ a _ e i => congrArg (A.E.of a • ·) (e i))
    (h.readEtch q t x) (by
      filter_upwards [m,g] with _ m g using ⟨fun i => ⟨_,m i⟩, g⟩)
  have k := (h.traces_symm q t' z).like (s := r) (by
    filter_upwards [hz,g] with _ hz g i using (hz i).symm.trans (g i))
  exact ⟨_,k,k.eq g⟩

lemma Traces.add (g : h.Traces q t x r) (k : h.Traces q t y s) :
    h.Traces q t (x + y) (fun ω i => r ω i + s ω i) := by
  unfold Traces
  rw [map_add]
  filter_upwards [g,k, A.T.rep_add (h.readEtch q t x) (h.readEtch q t y)]
      with ω g k e i
  rw [e, Pi.add_apply, Submodule.coe_add, g, k]

lemma Traces.neg (g : h.Traces q t x r) :
    h.Traces q t (-x) (fun ω i => -r ω i) := by
  unfold Traces
  rw [map_neg]
  filter_upwards [g, A.T.rep_neg (h.readEtch q t x)] with ω g e i
  rw [e, Pi.neg_apply, Submodule.coe_neg, g]

lemma Traces.sub (g : h.Traces q t x r) (k : h.Traces q t y s) :
    h.Traces q t (x - y) (fun ω i => r ω i - s ω i) := by
  simp only [sub_eq_add_neg]
  exact g.add k.neg

lemma Traces.sum {ι : Type*} (S : Finset ι) {x : ι → (A.ink.F I).W d}
    {r : ι → A.Tracing I} (g : ∀ i, h.Traces q t (x i) (r i)) :
    h.Traces q t (∑ i ∈ S, x i) (fun ω j => ∑ i ∈ S, r i ω j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h.traces_zero q t
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (g i).add ih

end StageLights
end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
