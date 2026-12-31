module

public import OAI.NumberTheory.Langlands.AbelConcrete
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Short exact sequence calculations

Tools for the effacement arguments in the section functor theorem.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Mor bip

variable {R : Ac} [Abel R] {A B C X Y Z : R}

lemma cok {i : Mor A B} (hi : i.Monic) :
    ∃ (C : R) (p : Mor B C), ShortExactA i p :=
  ⟨_, _, hi, i.exact_range, i.range.proj_epic⟩

lemma descend {i : Mor A B} {p : Mor B C} (s : ShortExactA i p)
    (f : Mor B X) (hf : i ≫ₐ f = 0) :
    ∃ g, p ≫ₐ g = f :=
  ⟨_, s.exact.seq_desc s.epic f hf⟩

/-- Concatenate two monics. -/
lemma join {i : Mor A B} {p : Mor B C} (s : ShortExactA i p)
    {j : Mor B X} {q : Mor X Y} (t : ShortExactA j q) :
    ∃ (D : R) (r : Mor X D) (f : Mor C D) (g : Mor D Y),
      ShortExactA (i ≫ₐ j) r ∧ ShortExactA f g ∧
      p ≫ₐ f = j ≫ₐ r ∧ r ≫ₐ g = q := by
  obtain ⟨D, r, u⟩ := cok (s.monic.seq t.monic)
  obtain ⟨f, hf⟩ := descend s (j ≫ₐ r) (by rw [← seq_assoc, u.exact.seq_eq_zero])
  obtain ⟨g, hg⟩ := descend u q (by rw [seq_assoc, t.exact.seq_eq_zero, seq_zero])
  have F (b) : f (p b) = r (j b) := by simpa using Mor.congr hf b
  have G (x) : g (r x) = q x := by simpa using Mor.congr hg x
  refine ⟨_,r,f,g,u,⟨?_,?_,(hg ▸ t.epic : (r ≫ₐ g).Epic).of_seq⟩,hf,hg⟩
  · rw [monic_iff]
    intro c hc
    obtain ⟨b, rfl⟩ := s.epic c
    rw [F] at hc
    obtain ⟨a, ha⟩ := u.exact.exists_of_eq_zero hc
    rw [seq_apply] at ha
    rw [← t.monic ha, s.exact.apply_eq_zero]
  · intro d
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := u.epic d
      rw [G] at h
      obtain ⟨b, rfl⟩ := t.exact.exists_of_eq_zero h
      exact ⟨_, F b⟩
    · rintro ⟨c,rfl⟩
      obtain ⟨b,rfl⟩ := s.epic c
      rw [F, G, t.exact.apply_eq_zero]

/-- Push forward a short exact sequence. -/
lemma push {i : Mor A B} {p : Mor B C} (s : ShortExactA i p)
    (f : Mor A X) :
    ∃ (Y : R) (j : Mor X Y) (q : Mor Y C) (g : Mor B Y),
      ShortExactA j q ∧ i ≫ₐ g = f ≫ₐ j ∧ g ≫ₐ q = p ∧
      ShortExactA (lift i (-f)) (desc g j) := by
  have hm : (lift i (-f)).Monic := by
    apply Monic.of_seq (g := fst)
    simpa using s.monic
  obtain ⟨Y, h, t⟩ := cok hm
  let j := inr ≫ₐ h
  let g := inl ≫ₐ h
  have E : desc g j = h := by apply bip.ext_out <;> simp [g, j]
  obtain ⟨q, hq⟩ := descend t (fst ≫ₐ p) (by simp [s.exact.seq_eq_zero])
  have comm := t.exact.seq_eq_zero
  rw [lift, add_seq, seq_assoc, seq_assoc, neg_seq, add_neg_eq_zero] at comm
  change i ≫ₐ g = f ≫ₐ j at comm
  have fac : g ≫ₐ q = p := by simp [g, hq]
  refine ⟨Y,j,q,g,⟨?_,?_,(fac ▸ s.epic : (g ≫ₐ q).Epic).of_seq⟩,comm,fac,E ▸ t⟩
  · rw [monic_iff]
    intro x hx
    simp only [j, seq_apply] at hx
    obtain ⟨a, ha⟩ := t.exact.exists_of_eq_zero hx
    have ia : i a = 0 := by simpa using congrArg (fst.act ·) ha
    have : a = 0 := s.monic.eq_zero.mp ia
    subst a
    simpa using congrArg (snd.act ·) ha.symm
  · intro y
    constructor
    · intro hy
      obtain ⟨z,rfl⟩ := t.epic y
      have h0 : p (fst.act z) = 0 := by rwa [← seq_apply, ← hq, seq_apply]
      obtain ⟨a, ha⟩ := s.exact.exists_of_eq_zero h0
      refine ⟨f a + snd.act z, ?_⟩
      have hx : j (f a) = g (fst.act z) := by simpa [ha] using Mor.congr comm.symm a
      rw [Mor.map_add, hx]
      simpa using Mor.congr E z
    · rintro ⟨x,rfl⟩
      have : j ≫ₐ q = 0 := by simp [j, hq]
      simpa using Mor.congr this x

lemma factor_push {i : Mor A B} {f : Mor A X} {g : Mor B Y} {j : Mor X Y}
    (h : ShortExactA (lift i (-f)) (desc g j))
    (u : Mor B Z) (v : Mor X Z) (e : i ≫ₐ u = f ≫ₐ v) :
    ∃ m, g ≫ₐ m = u ∧ j ≫ₐ m = v := by
  obtain ⟨m, hm⟩ := descend h (desc u v) (by simp [lift, add_seq, e])
  exact ⟨m, by simpa using congrArg (inl ≫ₐ ·) hm,
    by simpa using congrArg (inr ≫ₐ ·) hm⟩

/-- If `f` extends over the first SES, its pushout splits; the cokernel calculation. -/
lemma cross {i : Mor A B} {p : Mor B C} (s : ShortExactA i p)
    {f : Mor A X} {g : Mor X Y} (t : ShortExactA f g)
    (h : Mor B X) (e : i ≫ₐ h = f) :
    ∃ k : Mor (bip C X) Y, ShortExactA (lift p h) k ∧ inr ≫ₐ k = g := by
  obtain ⟨l, hl⟩ := descend s (h ≫ₐ g) (by rw [← seq_assoc, e, t.exact.seq_eq_zero])
  let k := desc (-l) g
  have r : inr ≫ₐ k = g := by simp [k]
  refine ⟨k, ⟨?_,?_,(r ▸ t.epic : (inr ≫ₐ k).Epic).of_seq⟩, r⟩
  · rw [monic_iff]
    intro b hb
    obtain ⟨hb, hb'⟩ : p b = 0 ∧ h b = 0 := by simpa using hb
    obtain ⟨a,rfl⟩ := s.exact.exists_of_eq_zero hb
    rw [← seq_apply, e] at hb'
    rw [t.monic.eq_zero.mp hb', Mor.map_zero]
  · intro z
    constructor
    · intro hz
      obtain ⟨b,hb⟩ := s.epic (fst.act z)
      have hg : g (snd.act z - h b) = 0 := by
        rw [Mor.map_sub, ← seq_apply h, ← hl, seq_apply, hb, sub_eq_add_neg, add_comm]
        simpa [k] using hz
      obtain ⟨a,ha⟩ := t.exact.exists_of_eq_zero hg
      refine ⟨i a + b, bip.el_ext ?_ ?_⟩
      · simp [s.exact.apply_eq_zero, hb]
      · rw [lift_apply, snd_pair, Mor.map_add, ← seq_apply, e, ha, sub_add_cancel]
    · rintro ⟨b, rfl⟩
      rw [← seq_apply]
      have : lift p h ≫ₐ k = 0 := by simp [lift, k, add_seq, hl]
      simp [this]

lemma retract_short {i : Mor A B} {p : Mor B C} (s : ShortExactA i p)
    (f : Mor A X) (r : Mor X A) (e : f ≫ₐ r = aid A) :
    ∃ (Y : R) (j : Mor X Y) (q : Mor Y C) (m : Mor Y B)
      (u : Mor Y (bip B X)) (v : Mor (bip B X) Y),
      ShortExactA j q ∧ m ≫ₐ p = q ∧ u ≫ₐ v = aid Y := by
  obtain ⟨Y,j,q,g,t,comm,fac,c⟩ := push s f
  obtain ⟨m,gm,jm⟩ := factor_push c (aid B) (r ≫ₐ i) (by rw [← seq_assoc, e]; simp)
  obtain ⟨n,gn,jn⟩ := factor_push c 0 (aid X - r ≫ₐ f)
    (by rw [seq_sub, ← seq_assoc, e]; simp)
  refine ⟨Y,j,q,m,lift m n, desc g j,t,?_,?_⟩
  · apply c.epic.cancel.mp
    apply ext_out <;> simp
    · rw [← seq_assoc, gm, aid_seq, fac]
    · rw [← seq_assoc, jm, seq_assoc, s.exact.seq_eq_zero, t.exact.seq_eq_zero, seq_zero]
  · apply c.epic.cancel.mp
    rw [lift, add_seq]
    apply ext_out <;> simp [seq_add]
    · rw [← seq_assoc, gm, ← seq_assoc, gn]; simp
    · rw [← seq_assoc, jm, ← seq_assoc, jn, sub_seq, seq_assoc, comm, seq_assoc]
      simp

end OAI.NumberTheory.Langlands.ED.Section
