module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.ChorusHom

/-!
# Nonempty finite sums of systems with their universal property
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
open Sheet Arr

variable {ι : Type} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

structure SumOf (q : ι → PacketRF W P E) (s : Set ι)
    (r : PacketRF W P E) (j : ι → HMat ℕ → (W.R P).Arr) : Prop where
  inc : ∀ i ∈ s, Arrow (q i) r (j i)
  desc {p} {f : ι → HMat ℕ → (W.R P).Arr} : (∀ i ∈ s, Arrow (q i) p (f i)) →
    ∃ g, Arrow r p g ∧ ∀ i ∈ s, ∀ A, g A ⊚ j i A = f i A
  ext {A} {a b : (W.R P).Arr} : a.src = r.X A → b.src = r.X A →
    (∀ i ∈ s, a ⊚ j i A = b ⊚ j i A) → a = b

namespace SumOf
variable {q : ι → PacketRF W P E}

theorem single {i} (h : WallTyped (q i)) :
    SumOf q {i} (q i) (fun _ A => ((q i).X A).id) where
  inc := by rintro _ rfl; exact .id h
  desc hh := by
    have hx := hh i rfl
    refine ⟨_, hx, ?_⟩
    rintro _ rfl A
    exact comp_id (hx.on A).src
  ext ha hb e := by simpa only [comp_id ha, comp_id hb] using e i rfl

theorem insert_one {s : Set ι} {i r j} (h : SumOf q s r j)
    (hr : WallTyped r) (hi : WallTyped (q i)) (ne : i ∉ s) :
    ∃ k, SumOf q (insert i s) ((q i).plus r) k := by
  classical
  let l A := ((q i).X A).inl (r.X A)
  let t A := ((q i).X A).inr (r.X A)
  let k a := if a = i then l else (fun A => t A ⊚ j a A)
  have ki : k i = l := ite_eq_left rfl
  have ks {a} (ha : a ∈ s) : k a = (fun A => t A ⊚ j a A) :=
    ite_eq_right (fun e : a = i => ne (e ▸ ha))
  refine ⟨k, ?_, ?_, ?_⟩
  · intro a ha
    rcases ha with e|m
    · rw [e, ki]; exact .inl hi hr
    · rw [ks m]; exact (h.inc a m).thenDo (.inr hi hr)
  · intro p f hf
    have hi' := hf i (.inl rfl)
    obtain ⟨g,hg,eg⟩ := h.desc (fun a m => hf a (.inr m))
    refine ⟨_, hi'.copair hg hi hr, ?_⟩
    intro a m A
    rcases m with e|m
    · rw [e, ki]
      exact copair_inl (hi'.on A).src (hg.on A).src
    · rw [ks m]
      dsimp only [t]
      rw [← comp_assoc, copair_inr (hi'.on A).src (hg.on A).src
        ((hi'.on A).tgt.trans (hg.on A).tgt.symm), eg a m]
  · intro A f g hf hg e
    have el : f ⊚ l A = g ⊚ l A := by rw [← ki]; exact e i (.inl rfl)
    have et : f ⊚ t A = g ⊚ t A := by
      apply h.ext (A := A) rfl rfl
      intro a ha
      rw [comp_assoc, comp_assoc, ← show k a A = _ from congrFun (ks ha) A]
      exact e a (.inr ha)
    change f.src = (q i).X A ⊞ r.X A at hf
    change g.src = (q i).X A ⊞ r.X A at hg
    exact (copair_eta hf).symm.trans ((congrArg₂ Arr.copair el et).trans (copair_eta hg))

end SumOf

theorem chorus_sum [PacketRF.Transport] {q : ι → PacketRF W P E} {c K : ℝ}
    (h : ∀ i, Chorus (q i) c K)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ r j, Chorus r (s.card * c) K ∧ SumOf q s r j := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    rw [Finset.coe_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
    exact ⟨_, _, h i, .single (h i).typed⟩
  | cons i s ne _ ih =>
    obtain ⟨r,j,hr,hj⟩ := ih
    obtain ⟨k,hk⟩ := hj.insert_one hr.typed (h i).typed ne
    rw [Finset.coe_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm _ c]
    exact ⟨_, k, (h i).plus hr, hk⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
