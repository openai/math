module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record

/-!
# Joining probes on shared tags

Say a probe holds a tag at a site if multiplying by the corresponding
record state doesn't change it. Selection by the tag is then free.
Thus joining two probes on tags held at the same site has cost
at most the independent product.

See `HasTag.join_le` for a pushforward version.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
variable (p : Scene C H good)
variable {L M I A B : Type} [Finite L] [Finite M] [Finite I] [Finite A] [Finite B]

def HasTag (x : H × ℝ) (P : Probe p.data L) (f : L → A) : Prop :=
  (p.record x f).val * P = P

namespace HasTag

variable {p} {x : H × ℝ} {P : Probe p.data L} {f : L → A}

lemma mul_right (h : p.HasTag x P f) (Q) : p.HasTag x (P * Q) f := by
  rw [HasTag, ← mul_assoc, h]

lemma mul_left (h : p.HasTag x P f) (Q) : p.HasTag x (Q * P) f := by
  rw [mul_comm]; exact h.mul_right Q

lemma pull (h : p.HasTag x P f) (l : I → L) : p.HasTag x (P.pull l) (f ∘ l) := by
  have := congrArg (Probe.pull l) h
  rwa [Probe.pull_mul, ← State.val_pull, pull_record] at this

lemma pair (h : p.HasTag x P f) {g : L → B} (k : p.HasTag x P g) :
    p.HasTag x P (fun i => (f i, g i)) := by
  rw [HasTag, record_prod, State.val_sup, mul_assoc, k, h]

lemma of_state {S : State p.data L} (h : p.record x f ≤ S) :
    p.HasTag x S.val f := by
  rw [HasTag, ← State.val_sup, sup_eq_right.mpr h]

lemma factor (h : p.HasTag x P f) {g : L → B}
    (k : ∀ i j, f i = f j → g i = g j) : p.HasTag x P g := by
  rw [← h]
  exact (of_state (p.record_le x k)).mul_right _

lemma score (x : H × ℝ) (f : L → A) (s) : p.HasTag x (p.score x f s) f :=
  p.record_mul_score ..

lemma select (h : p.HasTag x P f) {l : I → L}
    (inj : Function.Injective l)
    (hs : ∀ j i, f j = f (l i) → j ∈ Set.range l) :
    (P.pull l).push l ≤ P := by
  rw [← h, Probe.pull_mul, Probe.projection]
  exact mul_le_mul_left (p.score_select x f 0 inj hs) _

variable {Q : Probe p.data M} {g : M → A} {l : I → L} {r : I → M}

lemma join_le (h : p.HasTag x P f) (k : p.HasTag x Q g) (cart : Cartesian l r f g) :
    (P.pull l * Q.pull r).push l ≤ P.shift Q.price := by
  let e i := (l i, r i)
  have hprod : p.HasTag x (P.pull Prod.fst * Q.pull Prod.snd)
      (fun z => (f z.1, g z.2)) :=
    ((h.pull Prod.fst).mul_right _).pair ((k.pull Prod.snd).mul_left _)
  have inj : Function.Injective e := by
    intro i j eq
    exact (cart.lift _ _ (cart.comm j)).unique (Prod.mk.inj eq) ⟨rfl,rfl⟩
  have sat (z : L × M) (i)
      (he : (f z.1, g z.2) = (f (e i).1, g (e i).2)) : z ∈ Set.range e := by
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain ⟨a, ⟨h₁,h₂⟩, _⟩ := cart.lift _ _ (he1.trans ((cart.comm i).trans he2.symm))
    exact ⟨a, Prod.ext h₁ h₂⟩
  have := Probe.push_mono Prod.fst (hprod.select inj sat)
  rwa [← Probe.push_comp, Probe.pull_mul, ← Probe.pull_comp, ← Probe.pull_comp,
    Probe.push_fst_prod] at this

lemma price_join_le (h : p.HasTag x P f) (k : p.HasTag x Q g) (cart : Cartesian l r f g) :
    (P.pull l * Q.pull r).price ≤ P.price + Q.price := by
  simpa using Probe.price_mono (h.join_le k cart)

lemma join_id_le (h : p.HasTag x P id) {u : M → L} (k : p.HasTag x Q u) :
    (P.pull u * Q).push u ≤ P.shift Q.price := by
  have cart : Cartesian u id id u :=
    ⟨fun _ => rfl, fun _ m e => ⟨m, ⟨e.symm,rfl⟩, fun _ hm => hm.2⟩⟩
  simpa using h.join_le k cart

lemma records_le (h : p.HasTag x P f) {s : Finset (H × ℝ)} (hx : x ∈ s) :
    (p.records s f).val * P ≤ P.shift (p.width s * Real.log (Nat.card A) : ℝ) := by
  cases isEmpty_or_nonempty A
  · have : IsEmpty L := ⟨fun l => isEmptyElim (f l)⟩
    exact le_of_eq (Subsingleton.elim ..)
  · have := mul_le_mul_left (p.records_cost hx f) P
    rwa [Probe.shift_mul, h] at this

end HasTag
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
