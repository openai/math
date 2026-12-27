module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term
import Mathlib.Topology.Sequences

/-! Sensors of a system of flags.

* `Readable` — a flag is given by an expression.
* `IsGate` — an element is a level of such a flag.
* `IsSensor` — an element is a gap limit of gates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open SharedCat Filter Topology

variable {L K : Type*} [CompleteLattice L] [CompleteLattice K]
variable {α β : Type*}

section Term

variable [Score.HasGap L] [Score.HasGap K]

/-- Scores readable as expression values. -/
def Readable (v : α → Score L) (f : Score L) : Prop :=
  ∃ e : Term α, e.eval v = f

/-- Condition given by a level of an expression. The threshold 0 suffices. -/
def IsGate (v : α → Score L) (x : L) : Prop :=
  ∃ e : Term α, (e.eval v).level 0 = x

namespace Readable

variable (v : α → Score L)

lemma eval (e : Term α) : Readable v (e.eval v) := ⟨_, rfl⟩

lemma atom (a : α) : Readable v (v a) := ⟨.atom a, rfl⟩

lemma const (c : ℝ) : Readable v (.const c) := ⟨.const c, rfl⟩

lemma zero : Readable v 0 := const _ _

variable {v} {f g : Score L}

lemma shift (hf : Readable v f) (c : ℝ) : Readable v (f.shift c) := by
  obtain ⟨e,rfl⟩ := hf; exact ⟨e.shift c, rfl⟩



lemma scale (hf : Readable v f) (c : ℝ) : Readable v (f.scale c) := by
  obtain ⟨e,rfl⟩ := hf; exact ⟨e.scale c, rfl⟩

lemma add (hf : Readable v f) (hg : Readable v g) : Readable v (f + g) := by
  obtain ⟨e,rfl⟩ := hf; obtain ⟨e',rfl⟩ := hg; exact ⟨e.add e', rfl⟩

lemma inf (hf : Readable v f) (hg : Readable v g) : Readable v (f ⊓ g) := by
  obtain ⟨e,rfl⟩ := hf; obtain ⟨e',rfl⟩ := hg; exact ⟨e.inf e', rfl⟩

lemma level (hf : Readable v f) (t : ℝ) : IsGate v (f.level t) := by
  obtain ⟨e,rfl⟩ := hf
  exact ⟨e.shift (-t), by simp⟩

lemma transfer {w : β → Score L} (hf : Readable v f) (hw : ∀ a, Readable w (v a)) :
    Readable w f := by
  obtain ⟨e,rfl⟩ := hf
  choose k hk using hw
  exact ⟨e.bind k, by rw [Term.eval_bind, show (fun i => (k i).eval w) = v from funext hk]⟩

lemma bounded (hf : Readable v f) (hv : ∀ a, (v a).Bounded) : f.Bounded := by
  obtain ⟨e,rfl⟩ := hf
  exact e.bounded_eval hv


lemma finset_inf' {s : Finset β} (hs : s.Nonempty) {g : β → Score L}
    (h : ∀ i ∈ s, Readable v (g i)) : Readable v (s.inf' hs g) :=
  Finset.inf'_induction _ _ (fun _ h _ => inf h) h

lemma map {w : β → Score K} {φ : L → K} (hf : Readable v f)
    (hφ : Score.IsMap φ) (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y)
    (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y)
    (hw : ∀ a, Readable w ((v a).map φ hφ)) :
    Readable w (f.map φ hφ) := by
  obtain ⟨e,rfl⟩ := hf
  rw [e.map_eval v φ hφ hi hs]
  exact (eval _ e).transfer hw

end Readable

namespace IsGate

variable (v : α → Score L)

lemma level (e : Term α) (t : ℝ) : IsGate v ((e.eval v).level t) :=
  (Readable.eval v e).level t

lemma atom (a : α) (t : ℝ) : IsGate v ((v a).level t) :=
  (Readable.atom v a).level t

lemma top : IsGate v ⊤ := ⟨.const 0, by simp⟩

lemma bot : IsGate v ⊥ := ⟨.const (-1), by simp⟩

variable {v} {x y : L}

lemma inf (hx : IsGate v x) (hy : IsGate v y) : IsGate v (x ⊓ y) := by
  obtain ⟨e,rfl⟩ := hx; obtain ⟨e',rfl⟩ := hy
  exact ⟨e.inf e', rfl⟩



lemma finset_inf {s : Finset β} {g : β → L}
    (h : ∀ i ∈ s, IsGate v (g i)) : IsGate v (s.inf g) :=
  Finset.inf_induction (top v) (fun _ h _ => inf h) h

lemma iInf [Finite β] {g : β → L} (h : ∀ i, IsGate v (g i)) :
    IsGate v (⨅ i, g i) := by
  cases nonempty_fintype β
  simpa [Finset.inf_eq_iInf] using finset_inf (s := Finset.univ) (fun i _ => h i)

lemma transfer {w : β → Score L} (hx : IsGate v x) (hw : ∀ a, Readable w (v a)) :
    IsGate w x := by
  obtain ⟨e,rfl⟩ := hx
  exact ((Readable.eval _ e).transfer hw).level _

lemma map {w : β → Score K} {φ : L → K} (hx : IsGate v x)
    (hφ : Score.IsMap φ) (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y)
    (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y)
    (hw : ∀ a, Readable w ((v a).map φ hφ)) :
    IsGate w (φ x) := by
  obtain ⟨e,rfl⟩ := hx
  exact ((Readable.eval _ e).map hφ hi hs hw).level _

end IsGate

end Term

variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable [MetricSpace K] [LengthLattice K] [CompleteSpace K]

/-- Sensors are the gap closure of upper expression levels. -/
def IsSensor (v : α → Score L) (x : L) : Prop :=
  x ∈ closure {y | IsGate v y}



lemma IsGate.isSensor {v : α → Score L} {x : L} (hx : IsGate v x) :
    IsSensor v x := subset_closure hx

namespace IsSensor

variable (v : α → Score L)

lemma isClosed : IsClosed {x | IsSensor v x} := isClosed_closure

lemma level (e : Term α) (t : ℝ) : IsSensor v ((e.eval v).level t) :=
  (IsGate.level v e t).isSensor

lemma atom (a : α) (t : ℝ) : IsSensor v ((v a).level t) :=
  (IsGate.atom v a t).isSensor

lemma top : IsSensor v ⊤ := (IsGate.top v).isSensor

lemma bot : IsSensor v ⊥ := (IsGate.bot v).isSensor

variable {v} {x y : L}

@[elab_as_elim]
lemma induction {P : L → Prop} (hx : IsSensor v x) (gate : ∀ x, IsGate v x → P x)
    (closed : IsClosed {x | P x}) : P x :=
  closure_minimal (fun x => gate x) closed hx

lemma of_tendsto {l : Filter β} [l.NeBot] {g : β → L}
    (h : Tendsto g l (𝓝 x)) (hv : ∀ᶠ i in l, IsSensor v (g i)) : IsSensor v x :=
  (isClosed v).mem_of_tendsto h hv


lemma seq_gate (hx : IsSensor v x) :
    ∃ s : ℕ → L, (∀ n, IsGate v (s n)) ∧ Tendsto s atTop (𝓝 x) :=
  mem_closure_iff_seq_limit.mp hx

lemma seq (hx : IsSensor v x) :
    ∃ e : ℕ → Term α, Tendsto (fun n => ((e n).eval v).level 0) atTop (𝓝 x) := by
  obtain ⟨s, hs, ht⟩ := hx.seq_gate
  choose e he using hs
  exact ⟨e, by simpa only [he]⟩

lemma approx (hx : IsSensor v x) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : Term α, dist x ((e.eval v).level 0) < ε := by
  obtain ⟨_,⟨e,rfl⟩,he⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨e, he⟩

lemma strict (v : α → Score L) (e : Term α) (t : ℝ) :
    IsSensor v ((e.eval v).strict t) :=
  of_tendsto ((e.eval v).tendsto_level_right t) (.of_forall (level v e))

lemma inf (hx : IsSensor v x) (hy : IsSensor v y) : IsSensor v (x ⊓ y) := by
  obtain ⟨_, hg, ht⟩ := hx.seq_gate
  obtain ⟨_, hg', ht'⟩ := hy.seq_gate
  exact of_tendsto (ht.inf_nhds ht') (.of_forall fun i => ((hg i).inf (hg' i)).isSensor)

lemma finset_inf {s : Finset β} {g : β → L}
    (h : ∀ i ∈ s, IsSensor v (g i)) : IsSensor v (s.inf g) :=
  Finset.inf_induction (top v) (fun _ h _ => inf h) h


lemma iInf {g : β → L} (h : ∀ i, IsSensor v (g i)) :
    IsSensor v (⨅ i, g i) :=
  of_tendsto (tendsto_finset_inf g) (.of_forall fun _ => finset_inf fun i _ => h i)

lemma transfer {w : β → Score L} (hx : IsSensor v x) (hw : ∀ a, Readable w (v a)) :
    IsSensor w x := by
  exact induction hx (fun _ h => (h.transfer hw).isSensor) (isClosed w)

lemma of_reindex (v : α → Score L) (f : β → α)
    (hx : IsSensor (fun b => v (f b)) x) : IsSensor v x :=
  hx.transfer fun b => .atom v (f b)

lemma map_of_gate {w : β → Score K} {φ : L → K} (hx : IsSensor v x)
    (hc : Continuous φ) (h : ∀ x, IsGate v x → IsSensor w (φ x)) :
    IsSensor w (φ x) := by
  exact induction hx h ((isClosed w).preimage hc)

lemma map {w : β → Score K} {φ : L → K} (hx : IsSensor v x)
    (hφ : Score.IsMap φ) (hc : Continuous φ)
    (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y)
    (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y)
    (hw : ∀ a, Readable w ((v a).map φ hφ)) :
    IsSensor w (φ x) :=
  hx.map_of_gate hc fun _ h => (h.map hφ hi hs hw).isSensor

end IsSensor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
