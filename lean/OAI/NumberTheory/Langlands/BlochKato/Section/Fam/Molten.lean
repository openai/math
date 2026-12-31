module

public import OAI.NumberTheory.Langlands.BlochKato.Forge
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic

/-!
# Concavity of placed potential

Slot drifts on disjoint slots can be added independently.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open _root_.Filter _root_.Topology

variable {D : DivSys} {F : Fam D} {d e : D} {i : Bool}

@[expose] def Molten (F : Fam D) (i : Bool) (d : D) (f : Score2 F.Generic → ℝ) : Prop :=
  ∃ u : ℕ → F.Model, (∀ n, Near d F.free (u n)) ∧
  ∀ x ∈ (F.free.pot i).dom, Tendsto (fun n => (u n).drift i x) atTop (𝓝 (f x))

namespace Molten

lemma zero (F : Fam D) (i d) : F.Molten i d 0 :=
  ⟨fun _ => F.free, fun _ => .refl _, fun _ _ => by simp [Model.drift]⟩

variable [F.Sound] [OrdinaryAPI] {f g : Score2 F.Generic → ℝ}

lemma add (hf : F.Molten i d f) (hg : F.Molten i e g) (h : Separate d e) :
    F.Molten i (d+e) (fun x => f x + g x) := by
  obtain ⟨u,a,r⟩ := hf
  obtain ⟨v,b,s⟩ := hg
  have p n := (a n).glue_spec (b n) h.left h.right
  refine ⟨_, fun n => (p n).near h.left h.right (a n), ?_⟩
  intro x hx
  exact ((r x hx).add (s x hx)).congr (fun n =>
    (Model.drift_glue hx h (a n) (b n) (p n)).symm)

lemma sum {ι : Type*} {s : Finset ι} {d : ι → D} {f : ι → Score2 F.Generic → ℝ}
    (h : Split s d) (m : ∀ j ∈ s, F.Molten i (d j) (f j)) :
    F.Molten i (∑ j ∈ s, d j) (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero ..
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (m j (Finset.mem_insert_self ..)).add (ih h.tail (fun k hk =>
      m k (Finset.mem_insert_of_mem hk))) (h.head hj)

lemma local_J [Scope.RoomAPI] [Scope.SunAPI]
    (hd : 0 ≤ d) (y : (F.axisScope d F.free i).Room) :
    F.Molten i d (fun x => D.deg d i * (F.axisScope d F.free i).J x y) := by
  rcases (show 0 ≤ D.deg d i from D.deg_nonneg hd i).eq_or_lt with z|p
  · simp only [← z,zero_mul]; exact zero ..
  have h := F.valid_axisScope hd F.free p
  obtain ⟨v,m,l⟩ := mem_closure_iff_seq_limit.mp (h.fm.dense_pt y)
  choose u a b using m
  refine ⟨u,a,fun x hx => ?_⟩
  apply ((((h.sf.lip_J_right x).continuous.tendsto y).comp l).const_mul _).congr
  intro n
  rw [Model.drift_J hx hd (a n),b]
  rfl

omit [OrdinaryAPI] in
lemma concave_of_limit {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {g : X → ℝ} {u : ℕ → Concave X}
    (d : ∀ n, (u n).dom = s) (h : ∀ x ∈ s, Tendsto (fun n => u n x) atTop (𝓝 (g x))) :
    GeoConcaveOn s g := by
  have c n : GeoConcaveOn s (u n) := d n ▸ (u n).concave
  exact ⟨(c 0).1, fun x hx y hy _ p q =>
    le_of_tendsto_of_tendsto' (((h x hx).const_mul _).add ((h y hy).const_mul _))
      (h _ ((c 0).1 hx hy p q)) (fun n => (c n).2 hx hy p q)⟩

lemma concave (hf : F.Molten i d f) :
    GeoConcaveOn (F.free.pot i).dom (fun x => F.free.pot i x + f x) := by
  obtain ⟨u,_,l⟩ := hf
  refine concave_of_limit (fun n => F.ord.pot_dom (u n) F.free i) ?_
  intro x hx
  simpa [Model.drift] using (l x hx).const_add (F.free.pot i x)

end Molten
end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
