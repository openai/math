module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.ChartCaps

/-!
# From scalar formulas to sum on lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

namespace Arity

variable [Quartic] [Package]
variable {I W X R : Type} [AddCommMonoid W] [CommRing R] [Algebra K0 R]
  {G : Bridge W X R}

omit [Package] in
/-- Simultaneous bridge, by pairing as many as needed. -/
lemma reads_many {Q : I → Mat R} (h : ∀ i, Valid (Q i)) (s : Finset I) :
    ∃ (W : Type) (_inst : AddCommMonoid W) (X : Type) (G : Bridge W X R),
      ∀ i ∈ s, ∃ x, G.Reads x (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Unit, inferInstance, _, Bridge.free (fun _ : Unit => 0), by simp⟩
  | @insert i s _ ih =>
    obtain ⟨W, inst, X, G, hG⟩ := ih
    obtain ⟨Y, H, x, hr⟩ := (h i).reads
    refine ⟨W × Unit, inferInstance, _, G.pair H, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨_, hr.snd G⟩
    · obtain ⟨y, hy⟩ := hG j hj
      exact ⟨_, hy.fst H⟩

lemma reads_plus {x y : X → P} {A B : Mat R} (hA : G.Reads x A) (hB : G.Reads y B) :
    G.Reads (fun t => x t + y t) (plus A B) := by
  obtain ⟨a, ha, hr⟩ := hA
  obtain ⟨b, hb, hs⟩ := hB
  refine ⟨fun t => plus (a t) (b t), Bridge.Scans.op ?_ plusPoly, fun t => ?_⟩
  · intro i
    cases i
    · exact ha
    · exact hb
  · rw [← tor_iff_ref, map_add, map_add]
    exact ((tor_iff_ref ..).mpr (hr t)).plus ((tor_iff_ref ..).mpr (hs t))

lemma reads_sum {x : I → X → P} {z : I → Line R} {Q : I → Mat R}
    (hr : ∀ i, G.Reads (x i) (Q i)) (hc : ∀ i, Caps (Q i) (z i)) (s : Finset I) :
    ∃ A, G.Reads (fun t => ∑ i ∈ s, x i t) A ∧ Caps A (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := exists_ref 0
    simp only [Finset.sum_empty]
    exact ⟨_, G.reads_ref ha, by simpa using ha.caps R⟩
  | @insert i s hi ih =>
    obtain ⟨A, ha, h⟩ := ih
    simp only [Finset.sum_insert hi]
    exact ⟨_, reads_plus (hr i) ha, (hc i).plus h⟩

lemma transfer [Fintype I] (p : Mat (Poly I))
    (hp : ∀ (x : I → P) (q : I → Mat K0), (∀ i, IsRef (x i) (q i)) →
      IsRef (∑ i, x i) (op p q))
    {Q : I → Mat R} {z : I → Line R} (hc : ∀ i, Caps (Q i) (z i)) :
    Caps (op p Q) (∑ i, z i) := by
  obtain ⟨W, inst, X, G, hG⟩ := reads_many (fun i => (hc i).valid) .univ
  choose x hr using fun i => hG i (Finset.mem_univ i)
  obtain ⟨A, ha, h⟩ := reads_sum hr hc .univ
  choose q hq hs using hr
  have hb : G.Reads (fun t => ∑ i, x i t) (op p Q) :=
    ⟨fun t => op p (fun i => q i t), Bridge.Scans.op hq p,
      fun t => hp _ _ (fun i => hs i t)⟩
  exact (caps_iff h _).mpr (ha.same hb (fun _ => rfl))

end Arity

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
