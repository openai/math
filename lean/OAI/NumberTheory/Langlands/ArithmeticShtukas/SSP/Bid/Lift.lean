module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Braid
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Parts
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ULPlan.Map

/-!
# Lifting filtered pairs

Lift filtered pairs to **strictly** graded pairs upstairs.
Uses unit regularity from inner stock. See "Braid".
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

open scoped Ac
open Mor Probability.Langlands.Amal

variable {A : Ac.{0}} [Tensor A] {Ω : Store.{0}} {V : Stock A Ω}
  [V.Sound] {Λ : Type}

private lemma chop {X Y Z : V.C} {i : Mor X Y} {p : Mor Y Z}
    (h : ShortExactA i p) :
    ∃ e : IsoA (bip X Z) Y, bip.inl ≫ₐ e.hom = i ∧ e.inv ≫ₐ bip.snd = p := by
  obtain ⟨s, hs⟩ := Stock.Sound.split p h.epic
  obtain ⟨r, hr, eq⟩ := h.left_of_right_split s hs
  have sr : s ≫ₐ r = 0 := by
    simpa [seq_add, add_seq, hr, ←seq_assoc s p, hs] using pre s (post eq r)
  have law : bip.desc i s ≫ₐ bip.lift r p = aid _ := by
    apply bip.ext_out <;> apply bip.ext_in <;> simp [hr, hs, sr, h.exact.seq_eq_zero]
  let e := IsoA.mk _ _ law ((bip.lift_desc ..).trans eq)
  exact ⟨e, by simp [e], by simp [e]⟩

private lemma soft (W : V.C) : Soft (Mor W W) := by
  intro f
  have h := f.range.short
  have k := f.short_factor
  obtain ⟨e, i, _⟩ := chop h
  obtain ⟨d, _, p⟩ := chop k
  obtain ⟨a⟩ := Stock.Sound.rich (W := V) (add_left_cancel (((len _).add h).symm.trans
    (((len _).add k).trans (add_comm ..))))
  let u := e.symm.trans ((bip.swap _ _).trans ((bip.iso a (.refl _)).trans d))
  refine ⟨⟨u.hom, u.inv, u.inv_hom, u.hom_inv⟩, ?_⟩
  have t : f.range.incl ≫ₐ u.hom ≫ₐ f.factor = aid _ := by
    rw [←i, ←p]
    simp [u, bip.swap, bip.iso]
  change f ≫ₐ u.hom ≫ₐ f = f
  rw [←f.factor_incl, seq_assoc, ←seq_assoc u.hom, ←seq_assoc f.range.incl, t, aid_seq]

private lemma dress {x y : Tuple Λ V.C} (h : x.Filtered y) : Dressed x.op y.op := by
  induction h with
  | iso e =>
    obtain ⟨i, he⟩ := e
    -- Dressed.left requires iso y→x
    have rev : ∀ l, _ := fun l => pre i.inv (post (he l).symm i.inv)
    simp at rev
    exact (Dressed.refl _).left i.symm rev
  | @step t gr s g q _ _ _ ha hb h e ih =>
    obtain ⟨j, hi, hp⟩ := chop h
    obtain ⟨i, he⟩ := e
    exact (ih.grow (z := q.op) j (by rwa [hi]) (by rwa [hp])).right i he

omit [V.Sound] in
public lemma sameGraded {x y : Λ → Shelf V} (e : (wrap x).Same (wrap y)) :
    Graded x y ∧ Graded y x := by
  obtain ⟨i, h⟩ := e
  have s : Similar x y := by
    refine ⟨⟨i.hom, i.inv, i.inv_hom, i.hom_inv⟩, fun l => ?_⟩
    change (wrap y).op l = i.inv ≫ₐ (wrap x).op l ≫ₐ i.hom
    simpa using pre i.inv (h l).symm
  exact ⟨⟨_, .one .., s⟩, ⟨_, .one .., s.symm⟩⟩

public lemma filteredGraded {x y : Λ → Shelf V} (e : (wrap x).Filtered (wrap y)) :
    Graded x y :=
  Dressed.graded (dress e)

variable [Serre.Available.{0}] [Abel A] [Measured A] [TensorMeasured A]
  {v : V.F.Scales 1} {I : Type} {U : UFrame I}
  (t : Session U V v)

omit [V.Sound] in
public lemma onto : Function.Surjective (entry t) :=
  t.map_surjective _ _

public lemma liftGraded {x y : Λ → Shelf t.stock} (g : Graded x y) :
    ∃ a b, Graded a b ∧ entry t ∘ a = x ∧ entry t ∘ b = y := by
  let S := U.ranked (fun _ => V.C)
  let X := t.stock.F (tUnit _)
  let f : (I → Shelf V) →+* Shelf t.stock :=
    ⟨⟨⟨_, S.map_aid X⟩, fun _ _ => S.map_seq X X X ..⟩, S.map_zero .., S.map_add X X⟩
  have h : Soft (Shelf V) := soft _
  obtain ⟨a, b, x, y, j⟩ := (h.pi I).lift_graded f (onto t) g
  exact ⟨a, b, j, x, y⟩

private lemma liftWeak (x y : Λ → Shelf t.stock) :
    ∃ a b, entry t ∘ a = x ∧ entry t ∘ b = y ∧ (Graded x y → Graded a b) := by
  by_cases g : Graded x y
  · obtain ⟨a, b, h, e, k⟩ := liftGraded t g
    exact ⟨a, b, e, k, fun _ => h⟩
  exact ⟨_, _, funext fun l => (onto t (x l)).choose_spec,
    funext fun l => (onto t (y l)).choose_spec, fun h => (g h).elim⟩

@[expose] public section

omit [Serre.Available] in
lemma Graded.pull {J : Type} {R : Type} [Ring R] {a b : Λ → I → R}
    (h : Graded a b) (f : J → I) :
    Graded (fun l j => a l (f j)) (fun l j => b l (f j)) :=
  h.map {
    toFun := fun x => x ∘ f
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }

open Filter

variable {E : RaceFrames} {Δ : Type} {D : UFrame Δ}
  (t : Session (E.tableF D) V v) {r : Session E.fieldF V v}

def Rowed (x y : Λ → Shelf t.stock) : Prop :=
  ∃ a b, entry t ∘ a = x ∧ entry t ∘ b = y ∧
    ∀ᶠ i in (E.headF D).f,
      Graded (fun l j => a l ⟨i, j⟩) (fun l j => b l ⟨i, j⟩)

variable {x y : Λ → Shelf t.stock}

lemma rowGraded (h : Graded x y) : Rowed t x y := by
  obtain ⟨a, b, j, e, k⟩ := liftGraded t h
  exact ⟨a, b, e, k, Eventually.of_forall fun i => j.pull (fun q => ⟨i, q⟩)⟩

lemma rowStriped (h : Race.Striped t r x y) : Rowed t x y := by
  obtain ⟨m, n, M, N, s⟩ := h
  choose a b e k g using fun d => liftWeak r (m d) (n d)
  refine ⟨(fun l i => a i.1.2.1 l ⟨i.1.2.2, i.2⟩),
    (fun l i => b i.1.2.1 l ⟨i.1.2.2, i.2⟩),
    M a (fun d => congrFun (e d)), N b (fun d => congrFun (k d)), ?_⟩
  apply E.sF.eventually_bind.mpr
  refine Eventually.of_forall fun _ => D.eventually_bind.mpr ?_
  exact s.mono fun d hd => Eventually.of_forall fun p =>
    (g d (filteredGraded hd)).pull fun q => ⟨p, q⟩

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid
