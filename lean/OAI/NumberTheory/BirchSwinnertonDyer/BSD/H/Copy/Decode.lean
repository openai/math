module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy.Newton

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy

open Flat Bose
open scoped Classical

variable {P K Λ I : Type} [Field K] {p : TF P K}


/-!
Vandermonde decoding, then copying estimate.
-/

open Factor

section
variable [Finite Λ] (n : Nodes p) {D : ℕ} (f : Λ → Fin D)

lemma decode_one (A : Factor P K Λ) (y : P) :
    (A * record y f).price p ≤
      (A * Factor.of (leg 1 (y,-(D:ℝ)⁻¹)) (fun l k => n.z (f l) ^ k)).price p + ↑(1:ℝ) := by
  rw [record_def]
  refine Bose.kernel p A (fun i j => if h : i < D then n.w ⟨i,h⟩ j else 0) ?_ ?_ ?_
  · apply Format.Local.sep (p:=y)
    intro i j g; rw [Prod.ext (g.1 rfl) (g.2 rfl)]
  · intro i j; split
    · rename_i h
      refine le_trans (n.hw ..) (WithBot.coe_le_coe.mpr ?_)
      have d : (0:ℝ) < D := by exact_mod_cast Nat.zero_lt_of_lt h
      have := (inv_mul_lt_one₀ d).mpr (show (i:ℝ) < D by exact_mod_cast h)
      simp [leg]
      linarith
    · simp
  · intro l j
    refine ⟨Finset.range D, ?_, ?_⟩
    · intro i _ hi
      exact Finset.mem_range.mpr (by_contra fun g => hi (_root_.dite_eq_right g))
    · rw [←Fin.sum_univ_eq_sum_range]
      simp [n.eval]

lemma decode (A : Factor P K Λ) (ys : List P) :
    (A * (ys.map (fun y => record y f)).prod).price p ≤
      val p 1 Empty.elim A (bundle (Signal.C fun l => n.z (f l))
        (ys.map fun y => (y,-(D:ℝ)⁻¹))) + ↑(ys.length : ℝ) := by
  induction ys generalizing A with
  | nil => simp [bundle,val_nil]
  | cons y ys ih =>
    rw [List.map_cons,List.prod_cons,←mul_assoc]
    refine (ih _).trans ?_
    simp only [val,bundle,List.map_cons,fac_const,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_comm _ (1:ℝ),EReal.coe_add,←add_assoc]
    apply add_le_add_left
    rw [mul_right_comm,mul_comm (Factor.of ..),←mul_assoc A]
    exact decode_one n f _ _

end

lemma compare [Finite Λ] [DecidableEq P] (hl : p.Large) (A : Factor P K Λ)
    {D : ℕ} (f : Λ → Fin D) {x} (hx : A.Holds x f)
    (s t : Finset P) (hs : ∀ y ∈ s, A.Holds y f) :
    (A * ∏ y ∈ t, record y f).price p + rent p x s D ≤
      A.price p + rent p x (t ∪ s) D + ↑(t.card : ℝ) := by
  obtain ⟨n⟩ := nodes hl
  have d := decode n f A t.toList
  rw [Finset.prod_map_toList,Finset.length_toList] at d
  refine (add_le_add_left d _).trans ?_
  rw [add_right_comm]; apply add_le_add_left
  let z : Signal Empty K Λ := Signal.C fun l => n.z (f l)
  have own y (h : A.Holds y f) : Has p 1 Empty.elim A [] z (y,0) :=
    Has.held (fun _ _ g => by rw [h g]) (fun _ => by simpa using n.hz _)
  have avail : ∀ b ∈ ends s D, Has p 1 Empty.elim A [] z b := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact Has.lower one_pos (own y (hs _ (by simpa using hy)))
      (neg_nonpos.mpr (by positivity))
  have c := star_cmp p 1 Empty.elim A (own x hx) avail (ends t D)
  rw [List.append_nil,val_nil,star_ext _ (l:=_ ++ _) (m:=ends (t ∪ s) D)] at c
  · exact c
  · rintro ⟨_,_⟩
    simp [ends]; grind

lemma lower (hl : p.Large) {s : Finset P} {x : P} (hx : x ∈ s)
    {D : ℕ} (hD : 0 < D) :
    ↑(p.width s * Real.log D - s.card) ≤ rent p x s D := by
  have : NeZero D := ⟨hD.ne'⟩
  let f := id (α := Fin D)
  have c := compare hl _ f (holds_record x f) ∅ s (by simp)
  have g : (∏ y ∈ s, (record y f : Factor P K _)).Holds x f :=
    (holds_record x f).dvd (Finset.dvd_prod_of_mem _ hx)
  rw [mul_comm,g.mul_record,price_diag p s ⟨_,hx⟩,price_record_id,rent] at c
  simp [ends,star_nil] at c
  rw [EReal.coe_sub,EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))]
  simpa using c

lemma amplify (x y : EReal) (a C : ℝ) (h : ∀ n : ℕ, n • x ≤ n • y + ↑(n*a + C)) :
    x ≤ y + ↑a := by
  by_contra! g
  obtain ⟨r,hr,rx⟩ := EReal.exists_between_coe_real g
  obtain ⟨s,ys,sr⟩ := EReal.exists_between_coe_real hr
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (r-s))
  have gap := (div_lt_iff₀ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp sr))).mp hn
  have b : ↑(n • r) ≤ (↑(n • s + C) : EReal) := calc
    _ ≤ n • x := by rw [EReal.coe_nsmul]; exact nsmul_le_nsmul_right rx.le n
    _ ≤ _ := h n
    _ ≤ _ := by
      rw [EReal.coe_add,←add_assoc,EReal.coe_add,EReal.coe_nsmul,
        ←nsmul_eq_mul,EReal.coe_nsmul,←smul_add]
      exact add_le_add_left (nsmul_le_nsmul_right ys.le n) _
  simp only [EReal.coe_le_coe_iff,nsmul_eq_mul] at b
  linarith

def rep (n : ℕ) : Factor P K Λ →* Factor P K (Fin n → Λ) where
  toFun A := ∏ i, Factor.pull (· i) A
  map_mul' _ _ := by rw [←Finset.prod_mul_distrib]; simp
  map_one' := by simp

lemma price_rep [Finite Λ] (n : ℕ) (A : Factor P K Λ) :
    (rep n A).price p = n • A.price p := by
  simpa [rep] using Factor.price_pi p (fun _ : Fin n => A)

lemma record_rep (n : ℕ) (x : P) (f : Λ → I) {J : Type} (g : (Fin n → Λ) → J)
    (h : ∀ l m, g l = g m ↔ ∀ i, f (l i) = f (m i)) :
    rep n (record x f : Factor P K Λ) = record x g := by
  simp only [rep,MonoidHom.coe_mk,OneHom.coe_mk,pull_record]
  let R i : Factor P K _ := record x (fun l : Fin n → Λ => f (l i))
  have a : (∏ i, R i).Holds x g := by
    intro l m g
    refine (h ..).mpr (fun i => ?_)
    have : (∏ i, R i).Holds x (fun l => f (l i)) := (holds_record ..).dvd
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact this g
  have b (s : Finset (Fin n)) : record x g * ∏ i ∈ s, R i = record x g := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,mul_left_comm,ih,mul_comm]
      exact Holds.mul_record (fun _ _ e => (h ..).mp (holds_record x g e) i)
  exact a.mul_record.symm.trans ((mul_comm ..).trans (b _))

lemma price_copy_impl [Finite Λ] [DecidableEq P] {A : Factor P K Λ} {f : Λ → I}
    (hl : p.Large) (s t : Finset P) (hs : s.Nonempty) (h : ∀ x ∈ s, A.Holds x f) :
    (A * ∏ y ∈ t, record y f).price p ≤ A.price p +
      ↑((p.width (t ∪ s) - p.width s) * Real.log (Nat.card (Set.range f))) := by
  cases isEmpty_or_nonempty Λ
  · generalize A * _ = B
    suffices B.price p = ⊥ by rw [this]; exact bot_le
    cases B
    rw [price_of,TF.price_eq_bot]
    let := Fintype.ofFinite Λ
    ext; simp [finsum_eq_sum_of_fintype]
  obtain ⟨x,hx⟩ := hs
  apply amplify (C:=p.width (t ∪ s) * Real.log (1+p.width (t ∪ s)) + s.card + t.card)
  intro n
  let D := Nat.card (Fin n → Set.range f)
  have hD : 0 < D := Nat.card_pos
  let g (l : Fin n → Λ) : Fin D := Finite.equivFin _ (fun i => Set.rangeFactorization f (l i))
  have r y : rep n (record y f : Factor P K Λ) = record y g := by
    apply record_rep
    intro l m
    refine (Finite.equivFin (Fin n → Set.range f)).apply_eq_iff_eq.trans ?_
    simp [funext_iff, Subtype.ext_iff]
  have hh y (hy : y ∈ s) : (rep n A).Holds y g := by
    rw [←record_dvd_iff,←r]
    exact map_dvd _ (record_dvd_iff.mpr (h _ hy))
  rw [←price_rep,←price_rep,map_mul,map_prod]
  simp only [r]
  have c := (add_le_add_right (lower hl hx hD) _).trans (compare hl _ g (hh _ hx) s t hh)
  have c := c.trans (add_le_add_left (add_le_add_right
    (upper hl (Finset.mem_union_right t hx) hD) _) _)
  rw [←EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    add_assoc,←EReal.coe_add,sub_eq_add_neg,add_assoc,←EReal.coe_neg,←EReal.coe_add] at c
  refine c.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr ?_) _)
  rw [show D = Nat.card (Set.range f) ^ n by simp [D,Nat.card_fun],
    Nat.cast_pow,Real.log_pow]
  exact le_of_eq (by ring)

lemma width_submod_impl [DecidableEq P] (p : TF P K) (hl : p.Large)
    (s t : Finset P) (hn : (s ∩ t).Nonempty) :
    p.width (s ∩ t) + p.width (s ∪ t) ≤ p.width s + p.width t := by
  have hs := hn.mono Finset.inter_subset_left
  have c := price_copy_impl hl _ (t \ s) hn (f:=id (α:=Bool))
    (A:=∏ x ∈ s, record x id)
    (fun x hx => (holds_record ..).dvd (Finset.dvd_prod_of_mem _ (Finset.mem_inter.mp hx).1))
  rw [←Finset.prod_union Finset.disjoint_sdiff,Finset.union_sdiff_self_eq_union,
    show t \ s ∪ (s ∩ t) = t by ext; simp; tauto,
    price_diag _ _ (hs.mono Finset.subset_union_left),price_diag _ _ hs,
    ←EReal.coe_add,EReal.coe_le_coe_iff] at c
  simp at c
  apply le_of_mul_le_mul_right _ (Real.log_pos (show (1:ℝ) < 2 by norm_num))
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy
