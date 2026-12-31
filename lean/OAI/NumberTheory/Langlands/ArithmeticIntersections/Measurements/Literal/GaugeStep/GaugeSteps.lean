module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers

/-!
# Gauge preservation via cheap monomial matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal


open OC Filter

variable {s : Scale}
variable {F : Type} [CommRing F] {p : Budget s F}
variable {A B A' B' C : Bundle s}

open Classical

namespace GaugeStep

/-- Free reconfiguration from A to B via reading a row of A for each row of B,
multiplying by the indicated factor. -/
structure Move (p : Budget s F) (A B : Bundle s)
    (e : ∀ k, B.Row k ≃ A.Row k) (m : ∀ k, B.Row k → F) : Prop where
  input : Free p B A.opp (fun k a b => if a = e k b then m k b else 0)
  output : Free p A.opp B (fun k b a => if a = e k b then m k b else 0)

variable {e : ∀ k, B.Row k ≃ A.Row k} {m : ∀ k, B.Row k → F}

lemma Move.iso (e : Iso B A) : Move p A B e.row (fun _ _ => 1) where
  input := (Free.opp_delta A).rewire e (.refl _) fun _ _ _ => rfl
  output := (Free.delta A).rewire (.refl _) e fun _ _ _ =>
    if_congr eq_comm rfl rfl

lemma finsum_select {ι : Type} (g : ι → F) (i : ι) [DecidableEq ι] :
    (∑ᶠ j, if j = i then g j else 0) = g i := by
  rw [finsum_eq_single _ i fun _ h => ite_eq_right h, ite_eq_left rfl]

set_option backward.isDefEq.respectTransparency.types false in
lemma Move.trans (h : Move p A B e m) {f n} (h' : Move p B C f n) :
    Move p A C (fun k => (f k).trans (e k)) (fun k c => m k (f k c) * n k c) where
  input := by
    refine (h'.input.seqOpp h.input).rewire (.refl _) (.refl _) fun k a c => ?_
    simp [Iso.refl, mul_ite, finsum_select, ite_mul]
  output := by
    refine (h.output.seq h'.output).rewire (.refl _) (.refl _) fun k c a => ?_
    conv_rhs => arg 1; ext; rw [mul_comm]
    simp [Iso.refl, mul_ite, finsum_select, ite_mul]

private lemma pair_aux (P Q : Prop) [Decidable P] [Decidable Q]  (x y : F) :
    (@ite _ (P ∧ Q) (propDecidable _) (x*y) 0) = (if P then x else 0) * (if Q then y else 0) := by
  by_cases h : P <;> by_cases g : Q <;> simp [h,g]

lemma Move.pair (h : Move p A B e m) {f n} (h' : Move p A' B' f n) :
    Move p (A ⊗ᵦ A') (B ⊗ᵦ B') (fun k => (e k).prodCongr (f k))
      (fun k b => m k b.1 * n k b.2) where
  input := by
    refine (h.input.tensor h'.input).rewire (.refl _) (.oppPair ..) fun k a b => ?_
    rw [Prod.ext_iff]
    apply pair_aux
  output := by
    refine (h.output.tensor h'.output).rewire (.oppPair ..) (.refl _) fun k b a => ?_
    rw [Prod.ext_iff]
    apply pair_aux

variable {X : Space s} {c d : Scores X}

set_option backward.isDefEq.respectTransparency.types false in
lemma Move.leaf {m : ∀ k, X.basis k → F} (t : ℝ) (hadm : p.adm (fun k => Set.range (m k)))
    (bound : ∀ ε > 0, ∀ᶠ k in s.U, ∀ i, p.le k (m k i) (c.val k i - d.val k i + ε)) :
    Move p (.leaf X t c) (.leaf X t d) (fun _ => .refl _) m := by
  constructor <;>
    apply Free.instant (t := t) (fun _ => rfl) (fun _ => rfl)
  all_goals
    first
    | refine ⟨rfl,p.adm_mono (p.adm_union hadm p.adm_bool) (.of_forall fun k => ?_)⟩
      rintro _ ⟨b,a,rfl⟩
      split
      · exact .inl ⟨_,rfl⟩
      · exact .inr (.inl rfl)
    | intro ε he
      filter_upwards [bound ε he] with k h b a
      simp only [Equiv.refl_apply, Bundle.score_opp, Bundle.score_leaf]
      split
      · subst b
        apply p.le_mono (h a)
        linarith
      · exact p.le_zero ..

lemma moves (h : IsGauge p A B e m) : Move p A B e m ∧
    ∃ n, Move p B A (fun k => (e k).symm) n ∧ ∀ᶠ k in s.U, ∀ a, n k a * m k ((e k).symm a) = 1 := by
  induction h with
  | iso e =>
    exact ⟨.iso e, _, .iso e.symm, .of_forall fun _ _ => one_mul _⟩
  | @trans A B C e f m m' _ _ ih jh =>
    obtain ⟨i,n,q,h⟩ := ih; obtain ⟨j,n',q',h'⟩ := jh
    refine ⟨i.trans j, _, q'.trans q, ?_⟩
    filter_upwards [h,h'] with k g g' a
    simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rw [mul_assoc, ← mul_assoc (n k a), g, one_mul, g']
  | pair _ _ ih jh =>
    obtain ⟨i,n,q,h⟩ := ih; obtain ⟨j,n',q',h'⟩ := jh
    refine ⟨i.pair j, _, q.pair q', ?_⟩
    filter_upwards [h,h'] with k g g' a
    rw [mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) (g a.1) (g' a.2)).trans (one_mul _)
  | @clear X c m t h =>
    obtain ⟨⟨ha,hb⟩,n,⟨ha',hb'⟩,h⟩ := h
    refine ⟨.leaf t ha ?_,n,.leaf t ha' ?_,h.mono fun k g a => (mul_comm ..).trans (g a)⟩
    · simpa [show (0 : Scores X).val = fun _ _ => 0 from rfl] using hb
    · simpa [show (0 : Scores X).val = fun _ _ => 0 from rfl] using! hb'

variable {N L : Type} {T U : Tag N}
variable {f : Entries F L A B T}
variable {D : ProbeData.{1}} {r : Reader s F N D}
variable (l : r.Law p) [Finite L]

include l

set_option backward.isDefEq.respectTransparency.types false in
lemma move_le {i j mi mj} (hi : Move p A A' i mi) (hj : Move p B B' j mj)
    (hf : Valid p A B T f)
    {g} (hg : ∀ l t, ∀ᶠ k in s.U, ∀ b a,
      g l t k b a = mj k b * mi k a * f l t k (j k b) (i k a)) :
    Valid p A' B' T g ∧ r.read A' B' T g ≤ r.read A B T f := by
  obtain ⟨v,h⟩ := l.seqOpp hi.input.valid hf
  have v' := v.seq hj.output.valid
  have h' := (l.seq v hj.output.valid).trans (mul_le_mul'
    (h.trans (mul_le_mul' (hi.input.cheap l L) le_rfl)) (hj.output.cheap l L))
  rw [one_mul,mul_one] at h'
  let e : T.Val ≃ (Unit × T.Val) × Unit :=
    ⟨fun t => (((),t),()), fun x => x.1.2, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨w,q⟩ := l.squeeze_equiv v' (.refl _) (.refl _) e (U := T) (g := g)
    (fun _ _ _ h => h.1.2) (by
      intro l t
      filter_upwards [hg l t] with k h b a
      simp [h,e,Route.refl,ite_mul,mul_ite,finsum_select]
      ring) (by
      intro l t
      refine .of_forall fun k b a _ => add_le_add le_rfl ?_
      change T.score t ≤ 0 + T.score t + 0
      simp)
  exact ⟨w,q.trans h'⟩

lemma gauge (hf : Valid p A B T f) (i : Gauge p A A') (j : Gauge p B B')
    {g} (hg : ∀ l t, ∀ᶠ k in s.U, ∀ b a,
      g l t k b a = j.factor k b * i.factor k a * f l t k (j.row k b) (i.row k a)) :
    Valid p A' B' T g ∧ r.read A' B' T g = r.read A B T f := by
  obtain ⟨u,mi,u',pi⟩ := moves i.ok; obtain ⟨v,mj,v',pj⟩ := moves j.ok
  obtain ⟨w,h⟩ := move_le l u v hf hg
  refine ⟨w,le_antisymm h (move_le l u' v' w ?_).2⟩
  intro l t
  filter_upwards [hg l t,pi,pj] with k g p q b a
  rw [g,← mul_assoc,mul_mul_mul_comm (mj ..),q,p]
  simp

omit l

lemma exists_gauge (h : p.Scalable) (A : Bundle s) :
    ∃ X, Nonempty (Gauge p A (.ofSlots X)) := by
  induction A using Bundle.fold with
  | one => exact ⟨.one,⟨.refl _⟩⟩
  | leaf X t c =>
    obtain ⟨m,hm⟩ := h X c
    exact ⟨.leaf X t, ⟨⟨_, _, .clear t hm⟩⟩⟩
  | pair _ _ ih jh =>
    obtain ⟨X, ⟨i⟩⟩ := ih; obtain ⟨Y, ⟨j⟩⟩ := jh
    exact ⟨.pair X Y, ⟨i.pair j⟩⟩
  | iso A B e ih =>
    obtain ⟨X, ⟨i⟩⟩ := ih
    exact ⟨_, ⟨.trans (.iso e.symm) i⟩⟩

end GaugeStep
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
