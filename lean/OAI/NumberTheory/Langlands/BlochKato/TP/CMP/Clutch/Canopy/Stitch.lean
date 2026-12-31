module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Canopy
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.StarRay

/-!
# Canopy holes inferred from slot resolution

Trim cubes and supercritical insert cubes are both instances.
They have a closed joint Bunch fitting the slot resolution, valid
at all depths and root markings. A mismatch between horizontal
degree and number of exterior leaves (`Stitched`) implies horizontal
vanishing, both on marked H⁰ and on cold H¹.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


namespace Canopy

variable {E : Point} {F : Fabric E.R (Paint K)} {b : ℕ → ℝ} {ν : ℝ}
  {h : ℝ} {I : Finset ℕ} (C : Canopy h I) {n : ℤ}

variable (K) in
abbrev posts (d : Holes) (u : Stud) : Posts (Paint K) I :=
  fun s a => u.dot C.root ⟨(C.fan s a).1.cut K, -drip K C.root d⟩

lemma posts_eq (d : Holes) (u : Stud) (s) (a : s ⊆ I) :
    C.posts K d u s a =
      u.dot (C.fan s a).1.root (bite K (C.fan s a).1 0 d) := by
  rw [bite_zero, posts, ← C.rooted s a]

/-- A missing degree certification. The slot resolution identifies the
joint kernel in all root depths and pins. Its star profile misses `n`. -/
def Stitched (F : Fabric E.R (Paint K)) (b : ℕ → ℝ) (n : ℤ) :=
  ∃ B : Bunch K, B.Closed b ∧ (∀ j ∈ B.out, b j < (B.p j).mass) ∧
    n ≠ B.out.card ∧ ∀ d u, Sew F (C.posts K d u) (u.dot B.i (base B d))

variable {C}

lemma trim_stitched (reg : Regular F) (D : Fan) (hd : D.Short h) (v) (hv : v ≤ D.win) :
    (trim D hd v hv).Stitched F b 1 := by
  have g : Inside D v := fun j _ => hv j
  exact ⟨_, g.closed, by simp, by simp, sew_trim reg g⟩

lemma ins_stitched (reg : Regular F) (D : Fan) (hd : D.Short h)
    (hi : I ⊆ D.leaves) (hm : ∀ j ∈ I, b j < (D.win j).mass) (hn : n < I.card) :
    (ins D hd I).Stitched F b n := by
  have hm' : ∀ j ∈ (migrate K D I).out, b j < ((migrate K D I).p j).mass := by
    rw [migrate_out hi]
    intro j hj
    simpa [migrate,hj] using hm j hj
  refine ⟨_,?_,hm',by rw [migrate_out hi]; exact hn.ne, sew_ins reg hi⟩
  refine ⟨Finset.notMem_erase _ _, Finset.sdiff_subset, fun _ _ => run_bud _,
    fun j _ => ?_, fun j hj => (hm' j hj).le⟩
  change Bud (if _ then _ else _)
  split
  · exact run_bud _
  · simpa using run_bud (K := K) 0

namespace Stitched

lemma pin (g : C.Stitched F b n) (star : StarPower F b ν) (d) (x) (hx : 0 ≤ x) :
    ∃ S : Sheet F (C.posts K d (.pin x hx)), (layer S.cell 0).total.Van n := by
  obtain ⟨B,hB,-,hn,sew⟩ := g
  let p := sew d (.pin x hx)
  refine ⟨_, p.van ?_ _ ?_⟩
  · intro s a
    change ((C.posts _ _ _ _ _).slot F).Pure 0
    rw [posts_eq]
    have h := (star.tagged _ (inside_zero (C.fan s a)).closed d _ hx).1
    rw [jaw_out] at h
    exact h
  · exact (star.tagged B hB d _ hx).1 _ (by simpa)


lemma cold (g : C.Stitched F b n) (star : StarPower F b ν) :
    ∃ T, ∀ d, T ≤ charge d →
      ∃ S : Sheet F (C.posts K d .off), (layer S.cell 1).total.Van n := by
  obtain ⟨B,hB,hm,hn,sew⟩ := g
  obtain ⟨T,hT⟩ := star.frozen B hB hm
  have ht (s : {s : Finset ℕ // s ⊆ I}) :
      ∃ t, ∀ d, t ≤ charge d → ((C.posts K d .off s s.prop).slot F).Pure 1 := by
    obtain ⟨t,ht⟩ := star.frozen _ (inside_zero (C.fan _ s.prop)).closed (by simp)
    refine ⟨t, fun d hd => ?_⟩
    rw [posts_eq]
    rw [jaw_out, Finset.card_empty, Nat.cast_zero, add_zero] at ht
    exact ht d hd
  choose t ht using ht
  have := finite_faces I
  obtain ⟨U,hU⟩ := (Set.finite_range t).bddAbove
  refine ⟨max T U, ?_⟩
  intro d hd
  obtain ⟨h1,h2⟩ := max_le_iff.mp hd
  exact ⟨_, (sew d .off).van
    (fun s a => ht ⟨s,a⟩ d ((hU (Set.mem_range_self _)).trans h2)) _
    (hT d h1 _ (by omega))⟩

end Stitched
end Canopy
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
