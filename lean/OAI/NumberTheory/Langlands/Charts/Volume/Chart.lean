module

public import OAI.NumberTheory.Langlands.Charts.Volume.Realize
public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI
public import OAI.NumberTheory.Langlands.LMS.Hom
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Chart rigidity

Chart points generate an output. A continuous homomorphism preserving
their distances preserves rank everywhere by LMS determination.

In particular we verify here that grading of terms is grading
in the LMS: we grade on an interval, via lattice operations against
a block.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B : Row C} {T : LMS C}

private theorem interval (h : A.Same B) {z : T h.sum} {x p : T A} {y r : T B}
    (s : z ⊔ T.sum h x y = T.sum h p y)
    (i : z ⊓ T.sum h x y = T.sum h x r) :
    p = T.proj h z ∧ r = T.rest h z := by
  have l : T.sum h x r ≤ z := i ▸ inf_le_left
  have u : z ≤ T.sum h p y := s ▸ le_sup_left
  have hp : IsLeast {a | ∃ b, z ≤ T.sum h a b} p := by
    refine ⟨⟨_, u⟩, ?_⟩
    rintro a ⟨b, h₁⟩
    have xa := ((T.sum_le_sum h).mp (l.trans h₁)).1
    have h₂ : T.sum h p y ≤ T.sum h a (b ⊔ y) := by
      rw [← s]
      exact sup_le (h₁.trans (T.sum_mono h le_rfl le_sup_left))
        (T.sum_mono h xa le_sup_right)
    exact ((T.sum_le_sum h).mp h₂).1
  have hr : IsGreatest {b | ∃ a, T.sum h a b ≤ z} r := by
    refine ⟨⟨_, l⟩, ?_⟩
    rintro b ⟨a, h₁⟩
    have by' := ((T.sum_le_sum h).mp (h₁.trans u)).2
    have h₂ : T.sum h (a ⊓ x) b ≤ T.sum h x r := by
      rw [← i]
      exact le_inf ((T.sum_mono h inf_le_left le_rfl).trans h₁)
        (T.sum_mono h inf_le_right by')
    exact ((T.sum_le_sum h).mp h₂).2
  exact ⟨hp.unique (Classical.epsilon_spec ⟨_, hp⟩), hr.unique (Classical.epsilon_spec ⟨_, hr⟩)⟩

private theorem axes (h : A.Same B) (z : V.Term h.sum) :
    ∃ x y, z ⊔ block h x y = block h (proj (.fst h) z) y ∧
      z ⊓ block h x y = block h x (res h z) := by
  let w := act (.sumComm h) z
  refine ⟨res h.symm w, proj (.fst h.symm) w, ?_, ?_⟩ <;>
    simp only [w, rc_chase, pp_chase]
  · intro M x y
    constructor
    · rintro ⟨a,b,c,d,f,⟨g,_,e,t,rfl⟩,rfl,rfl⟩
      exact ⟨⟨_, b+0, M.pair_add_pair .. ▸ z.add_has f g, rfl⟩,
        ⟨_, a+e, M.pair_add_pair .. ▸ z.add_has f t, rfl⟩⟩
    · rintro ⟨⟨a,b,f,rfl⟩, d,c,g,rfl⟩
      refine ⟨a,b,0,d-b,f,⟨?_, _, c-a, ?_, rfl⟩, add_zero _, add_sub_cancel ..⟩
      · simp
      · simpa [M.pair_sub_pair] using z.sub_has g f
  · intro M x y
    constructor
    · rintro ⟨f,g,_⟩
      exact ⟨g, by simpa [M.pair_sub_pair] using z.sub_has f g⟩
    · rintro ⟨f,g⟩
      exact ⟨by simpa [M.pair_add_pair] using z.add_has f g, f, _, _, g, rfl⟩

namespace Output

variable (o : V.Output)

theorem hom_grade (f : o.S.Hom T) (h : A.Same B) (z : V.Term h.sum) :
    f (o.ev (proj (.fst h) z)) = T.proj h (f (o.ev z)) ∧
      f (o.ev (res h z)) = T.rest h (f (o.ev z)) := by
  obtain ⟨x,y,s,i⟩ := axes h z
  apply interval h (x := f (o.ev x)) (y := f (o.ev y))
  · simp only [← f.map_sum, ← o.ev_block, ← f.map_sup, ← o.ev_sup, s]
  · simp only [← f.map_sum, ← o.ev_block, ← f.map_inf, ← o.ev_inf, i]

theorem ev_grade (h : A.Same B) (z : V.Term h.sum) :
    o.ev (proj (.fst h) z) = o.S.proj h (o.ev z) ∧
      o.ev (res h z) = o.S.rest h (o.ev z) :=
  o.hom_grade (LMS.Embedding.refl o.S).toHom h z

theorem generates : o.S.Generates (fun x => ∃ a, o.pt a = x) := by
  intro F HF A x
  refine (o.dense A).induction_on x (F.closed A) ?_
  clear x
  intro t
  induction t using grade_induction with
  | base a => exact HF ⟨a, rfl⟩
  | grade h t ih =>
    rw [(o.ev_grade h t).1, (o.ev_grade h t).2]
    exact ⟨F.proj _ ih, F.rest _ ih⟩

theorem hom_agree (f g : o.S.Hom T)
    (hf : Continuous (f.toFun : o.S A → T A)) (hg : Continuous (g.toFun : o.S A → T A))
    (h : ∀ {B} (a : H B), f (o.pt a) = g (o.pt a))
    (x : o.S A) : f x = g x := by
  refine (o.dense A).induction_on x (isClosed_eq hf hg) ?_
  clear x hf hg
  intro t
  induction t using grade_induction with
  | base a => exact h a
  | grade h t ih =>
    rw [(o.hom_grade f h t).1, (o.hom_grade g h t).1,
        (o.hom_grade f h t).2, (o.hom_grade g h t).2, ih]
    exact ⟨rfl, rfl⟩

def graph (f : o.S.Hom T) : o.S.Rel T where
  has x y := (∃ a, o.pt a = x) ∧ f x = y
  zero A := ⟨⟨_, o.pt_origin A⟩, f.map_zero A⟩
  act := by rintro _ _ _ _ ⟨⟨a,rfl⟩,rfl⟩ e; exact ⟨⟨_,o.pt_act e a⟩, f.map_act ..⟩
  shift := by rintro _ _ _ ⟨⟨a,rfl⟩,rfl⟩ t; exact ⟨⟨_,o.pt_shift a t⟩, f.map_shift ..⟩
  sum := by
    rintro _ _ _ _ _ _ ⟨⟨a,rfl⟩,rfl⟩ ⟨⟨b,rfl⟩,rfl⟩ h
    exact ⟨⟨_, o.pt_sum h a b⟩, f.map_sum ..⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨⟨a,rfl⟩,rfl⟩ ⟨⟨b,rfl⟩,rfl⟩
    exact ⟨⟨_, o.pt_mul a b⟩, f.map_mul ..⟩

theorem rk_hom [LMS.RelTheory.{u}] (f : o.S.Hom T)
    (hf : Continuous (f.toFun : o.S A → T A))
    (dist_pt : ∀ {B} (x y : H B), dist (f (o.pt x)) (f (o.pt y)) = dist (o.pt x) (o.pt y))
    (x : o.S A) : rk (f x) = rk x := by
  have hi : (o.graph f).Isometric := by
    rintro _ _ _ _ _ ⟨⟨a,rfl⟩,rfl⟩ ⟨⟨b,rfl⟩,rfl⟩
    exact (dist_pt a b).symm
  have hg : o.S.Generates (fun x => ∃ y, (o.graph f).has x y) :=
    fun F h => o.generates F (fun _ _ a => h ⟨_, a, rfl⟩)
  obtain ⟨g, h, _⟩ := LMS.RelTheory.embedding _ hi hg
  rw [o.hom_agree f g.toHom hf (g.continuous A) (fun a => (h ⟨⟨a,rfl⟩,rfl⟩).symm)]
  exact g.rk_map x

end Output
end OAI.NumberTheory.Langlands.Charts.Volume
