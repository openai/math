module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Swap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Shuttle

/-!
# Propagating monicity with the shuttle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K : Set D} {a c d p q : D}

/-- No degree-zero cycle defects at any choice of last cut. -/
def PureLast (F : Fabric R D) (K : Set D) (d : D) : Prop :=
  ∀ L a, a ∉ L → insert a L = K → F.Clear L a d

private lemma clear_map (A : Op F F K p) (h : F.Clear K a (d+p))
    (ha : 0 ≤ a) {x : F.slot K (d-a)} (hx : x ∈ (F.slot K (d-a)).cycles 0)
    (hz : (F.up K (sub_le_self d ha)).f x = 0) :
    (A.map le_rfl).f x = 0 := by
  suffices ∀ e (i : d-a+p ≤ e), e = d+p-a → (A.map i).f x = 0 from
    this _ le_rfl (sub_add_eq_add_sub ..)
  rintro _ i rfl
  apply h ha
  · exact ((A.map i).cycles 0 ⟨x,hx⟩).property
  · rw [A.post_apply, ← A.pre_apply (sub_le_self d ha) le_rfl, hz, map_zero]

lemma PureLast.propagate (fin : K.Finite) (reg : ∀ L, L ⊂ K → F.Reg L)
    (hc : c ∈ K) (sh : F.Shuttle c p q)
    (hp : F.PureLast K (d+p)) (hq : F.PureLast K (d+q)) :
    F.PureLast K d := by
  have step (L : Set D) (a : D) (ha : a ∉ L) (he : insert a L = K) (hL : c ∈ L) :
      F.Clear L a d := by
    subst K
    have sub := Set.ssubset_insert ha
    obtain ⟨A,B,sq⟩ := sh.mv (fin.subset sub.1) (reg L sub) hL
    intro hn x hx hz
    exact (sq (d-a)).inj (clear_map A (hp L a ha rfl) hn hx hz)
      (clear_map B (hq L a ha rfl) hn hx hz)
  rintro L a ha rfl
  rcases hc with h | hc
  · subst a
    rcases Set.eq_empty_or_nonempty L with rfl|hL
    · exact fun hn => Clear.of_monic (F.monic_empty hn) d hn
    obtain ⟨b,M,hb,rfl⟩ : ∃ b M, b ∉ M ∧ insert b M = L := by
      obtain ⟨b,hb⟩ := hL
      exact ⟨b, L \ {b}, by simp, by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hb]⟩
    have hn : c ≠ b ∧ c ∉ M := by simpa using ha
    have hnb : b ∉ insert c M := by simp [Ne.symm hn.1, hb]
    have hm := (reg _ (Set.ssubset_insert ha)).monic hb
    have sub : insert c M ⊂ insert c (insert b M) := by
      rw [Set.insert_comm c b]
      exact Set.ssubset_insert hnb
    exact Clear.swap ((reg _ sub).monic hn.2) hm
      (step _ b hnb (Set.insert_comm ..) (Set.mem_insert ..))
  · exact step L a ha rfl hc

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
