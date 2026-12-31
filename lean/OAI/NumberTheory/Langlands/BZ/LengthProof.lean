module

public import OAI.NumberTheory.Langlands.BZ.GridTheory
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.JacquetExact
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.SmRep.ExactOp.ExactOpLength
import OAI.NumberTheory.Langlands.SmRep.Length

/-!
# Consequences of the geometric lemma: finite length and coproduct

Combined induction on rank for Jacquet modules and products.
The total length of proper Jacquet modules measures length in
a proper induction, by supercuspidality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n a b : ℕ}

private def FiniteProper (π : SmRep (MGL n K)) : Prop :=
  ∀ a b (h : a+b=n), 0 < a → 0 < b → (jacquet a b h π).FiniteLength

private lemma finiteCuts_of_proper {π : SmRep (MGL n K)}
    (h : π.FiniteLength) (hp : FiniteProper π) : FiniteCuts π := by
  intro a b e
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · rw [zero_add] at e
    subst b
    exact (jacquet_zero_left π).finiteLength_iff.mpr
      (finiteLength_outer (SmRep.irred_trivial _).finiteLength h)
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · rw [add_zero] at e
    subst a
    exact (jacquet_zero_right π).finiteLength_iff.mpr
      (finiteLength_outer h (SmRep.irred_trivial _).finiteLength)
  exact hp a b e ha hb

variable [BasicTheory K]

private lemma finite_ind_of_proper (ha : 0 < a) (hb : 0 < b) (h : a+b=n)
    {σ : SmRep (MGL a K × MGL b K)} (hp : FiniteProper (ind a b h σ)) :
    (ind a b h σ).FiniteLength := by
  classical
  let J (s : Split n) := jacquet (K := K) s.a s.b s.eqn
  let t := Finset.univ.filter (Split.proper (n := n))
  have ex (s : Split n) : SmRep.ExactOp (J s) := exactOp_jacquet ..
  have fl {π : SmRep (MGL n K)} (hx : π.IsSubquotient (ind a b h σ))
      (s : Split n) (hs : s ∈ t) : (J s π).FiniteLength := by
    obtain ⟨_,ha',hb'⟩ := Finset.mem_filter.mp hs
    exact ((ex s).subquotient hx).finiteLength (hp _ _ _ ha' hb')
  apply SmRep.FiniteLength.of_measure _ (fun π => ∑ s ∈ t, (J s π).factors.card)
  · intro π hx hn
    obtain ⟨τ,hi,hs⟩ := π.exists_irred_isSubquotient hn
    have hc : ¬ Cuspidal τ :=
      fun hc => BasicTheory.not_subquotient_ind hi hc h ha hb σ (hs.trans hx)
    rw [cuspidal_iff_jacquet] at hc
    push Not at hc
    obtain ⟨c,d,e,hc,hd,hj⟩ := hc
    let s : Split n := ⟨c,d,e⟩
    have hm : s ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hd⟩
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨s, hm, ((fl (hs.trans hx) s hm).card_factors_pos.mpr hj).trans_le
      (Multiset.card_le_card (((ex s).subquotient hs).factors_le (fl hx s hm)))⟩
  · intro π ρ τ i p he hx
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    rw [(ex s).ses_factors he (fl hx s hs), Multiset.card_add]

variable [GridTheory K]

private def GoodRank (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (n : ℕ) : Prop :=
  FiniteProducts K n ∧ ∀ {π : SmRep (MGL n K)}, π.Irred → FiniteCuts π

omit [BasicTheory K] in
private lemma proper_prod (ih : ∀ k < n, GoodRank K k) (ha : 0 < a) (hb : 0 < b)
    (h : a+b=n) {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} (hi : π.Irred) (ht : τ.Irred) :
    FiniteProper (prodAt h π τ) := by
  intro c d e hc hd
  subst n
  exact (pairs_grid e ((ih _ (by omega)).2 hi) ((ih _ (by omega)).2 ht)
    (ih _ (by omega)).1 (ih _ (by omega)).1).1

omit [LocalFld K] [IsUltrametricDist K] [BasicTheory K] [GridTheory K] in
private lemma iso_zero {π : SmRep (MGL 0 K)} (hi : π.Irred) :
    HIso π (1 : Irr K).rep :=
  (HIso.ofRep hi).symm.trans ((HIso.rep_rep ..).mpr (Irr.eq_one_of_rank_zero rfl))

private lemma good_rank (n : ℕ) : GoodRank K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro a b e π τ hi ht
      subst n
      rcases Nat.eq_zero_or_pos a with rfl|ha
      · exact (((iso_zero hi).prod (.refl _)).trans (prod_one_left τ)).finiteLength_iff.mpr
          ht.finiteLength
      rcases Nat.eq_zero_or_pos b with rfl|hb
      · exact ((HIso.prod (.refl _) (iso_zero ht)).trans (prod_one_right π)).finiteLength_iff.mpr
          hi.finiteLength
      exact finite_ind_of_proper ha hb rfl (proper_prod ih ha hb rfl hi ht)
    · intro π hi
      apply finiteCuts_of_proper hi.finiteLength
      intro c d e hc hd
      by_cases h : Cuspidal π
      · exact .of_subsingleton ((cuspidal_iff_jacquet.mp h) c d e hc hd)
      obtain ⟨a,b,h',ha,hb,σ,τ,hs,ht,f,hf⟩ := BasicTheory.embeds_prod hi h
      exact ((exactOp_jacquet _ _ e).subquotient (.of_injective hf)).finiteLength
        (proper_prod ih ha hb h' hs ht c d e hc hd)

private lemma finite_prod (h : a+b=n) {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
    (hp : π.FiniteLength) (ht : τ.FiniteLength) : (prodAt h π τ).FiniteLength :=
  SmRep.ExactOp.finiteLength₂ (exactOp_prodAt_right h) (exactOp_prodAt_left h)
    (fun _ _ => (good_rank n).1 h) hp ht

end

theorem length_of_grid {K : Type} [NontriviallyNormedField K] [BasicTheory K] [PairTheory K]
    [GridTheory K] : LengthTheory K where
  finiteLength_jacquet a b h _ hp :=
    (exactOp_jacquet ..).finiteLength (fun _ hi => (good_rank _).2 hi a b h) hp
  finiteLength_ind h _ hp :=
    (exactOp_ind h).finiteLength (fun σ hi =>
      ((exactOp_ind h).iso (isIso_pairOf hi)).finiteLength_iff.mpr
        ((good_rank _).1 h (pairOf σ).1.irred (pairOf σ).2.irred)) hp
  finiteLength_prodAt h _ _ hp ht := finite_prod h hp ht
  finiteLength_induce l := by
    induction l with
    | nil => exact (SmRep.irred_trivial _).finiteLength
    | cons x l ih => exact finite_prod rfl x.irred.finiteLength ih

/-! ## The coproduct identity -/


/-- Sum over output splittings and grids = independent splittings
of the two inputs. -/
def splitGridEquiv (a b : ℕ) :
    (Σ s : Split (a+b), Blocks.Grid a b s.a s.b) ≃ Split a × Split b where
  toFun := fun ⟨_,g⟩ => (⟨_,_,g.ab⟩, ⟨_,_,g.cd⟩)
  invFun := fun (s,t) =>
    ⟨⟨s.a+t.a, s.b+t.b, by rw [add_add_add_comm, s.eqn, t.eqn]⟩,
      ⟨_,_,_,_,s.eqn,t.eqn,rfl,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨_,_,_⟩, _,_,_,_,_,_,e,e'⟩
    dsimp only at e e'
    subst_vars
    rfl
  right_inv _ := rfl

lemma sum_grid {a b : ℕ} {M : Type*} [AddCommMonoid M] (f : Split a → Split b → M) :
    (∑ s : Split (a+b), ∑ g : Blocks.Grid a b s.a s.b, f ⟨_,_,g.ab⟩ ⟨_,_,g.cd⟩) =
      ∑ s, ∑ t, f s t := by
  rw [← Fintype.sum_prod_type (fun p => f p.1 p.2), ← (splitGridEquiv a b).sum_comp,
    Fintype.sum_sigma]
  rfl

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n a b : ℕ}

lemma box_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → Multiset (Irr K × Irr K)) (g : β → Multiset (Irr K × Irr K)) :
    box (∑ i ∈ s, f i) (∑ j ∈ t, g j) = ∑ i ∈ s, ∑ j ∈ t, box (f i) (g j) := by
  let B (m n : Multiset (Irr K × Irr K)) := box m n
  let Br (n) : Multiset (Irr K × Irr K) →+ _ := ⟨⟨(B · n), zero_box n⟩, fun _ _ => add_box ..⟩
  let Bl (m) : Multiset (Irr K × Irr K) →+ _ := ⟨⟨B m, box_zero m⟩, fun _ _ => box_add ..⟩
  exact (map_sum (Br _) _ _).trans (Finset.sum_congr rfl fun i _ => map_sum (Bl _) _ _)

variable [LengthTheory K]

lemma finiteCuts_of_finite {π : SmRep (MGL n K)} (h : π.FiniteLength) : FiniteCuts π :=
  fun a b e => finiteLength_jacquet a b e h

lemma finiteProducts (n : ℕ) : FiniteProducts K n :=
  fun h _ _ hp ht => finiteLength_prodAt h hp.finiteLength ht.finiteLength

lemma cutsRep_prod [GridTheory K] {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
    (hp : π.FiniteLength) (ht : τ.FiniteLength) :
    cutsRep (prod π τ) = box (cutsRep π) (cutsRep τ) := by
  rw [cutsRep, cutsRep, cutsRep, box_sum,
    ← sum_grid (fun s t => box (pairs (jacquet _ _ s.eqn π)) (pairs (jacquet _ _ t.eqn τ)))]
  exact Finset.sum_congr rfl fun s _ => (pairs_grid s.eqn (finiteCuts_of_finite hp)
    (finiteCuts_of_finite ht) (finiteProducts _) (finiteProducts _)).2

private lemma msBind_sum {α β γ : Type*} (m : Multiset α) (s : Finset γ)
    (f : α → γ → Multiset β) :
    (m.bind fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, m.bind fun x => f x i := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih, Finset.sum_add_distrib]

lemma coprod_constituents {π : SmRep (MGL n K)} (h : π.FiniteLength) :
    coprod (constituents π) = cutsRep π := by
  rw [coprod, constituents, Multiset.bind_map]
  change (π.factors.bind fun x => cutsRep x.out) = _
  simp only [cutsRep, msBind_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  symm
  rw [pairs, (exactOp_jacquet _ _ s.eqn).factors h (finiteLength_jacquet _ _ _ h),
    Multiset.map_bind]
  rfl

lemma grid_coprod [GridTheory K] (x y : Irr K) :
    coprod (x.cross y) = box x.cuts y.cuts := by
  rw [Irr.cross, coprod_constituents (finiteLength_prod x.irred.finiteLength y.irred.finiteLength)]
  exact cutsRep_prod x.irred.finiteLength y.irred.finiteLength

end OAI.NumberTheory.Langlands.BZ
