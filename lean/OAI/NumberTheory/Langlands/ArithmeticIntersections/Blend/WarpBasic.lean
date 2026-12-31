module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Warp
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Consequences of exact warp transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Filter
open scoped Ac

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {A B : Bundles R} {A' B' : S.Bundle} {L : ℝ}

open bip in
private lemma lift_iso {C : Ac} {X Y Z : C} (f : Mor X Y) (g : Mor X Z) :
    (lift f g).IsIso ↔ ∃ (a : Mor Y X) (b : Mor Z X),
      f ≫ₐ a + g ≫ₐ b = aid _ ∧ a ≫ₐ f = aid _ ∧ a ≫ₐ g = 0 ∧ b ≫ₐ f = 0 ∧ b ≫ₐ g = aid _ := by
  constructor
  · rintro ⟨h, hl, hr⟩
    refine ⟨inl ≫ₐ h, inr ≫ₐ h, ?_, ?_⟩
    · rwa [← lift_desc, desc_eta]
    · simpa using And.intro (congrArg (fun k => inl ≫ₐ k ≫ₐ fst) hr)
        (And.intro (congrArg (fun k => inl ≫ₐ k ≫ₐ snd) hr)
          (And.intro (congrArg (fun k => inr ≫ₐ k ≫ₐ fst) hr)
            (congrArg (fun k => inr ≫ₐ k ≫ₐ snd) hr)))
  · rintro ⟨a,b,h,h₁,h₂,h₃,h₄⟩
    refine ⟨desc a b, by rwa [lift_desc], ?_⟩
    apply ext_out <;> apply ext_in <;> simp [h₁,h₂,h₃,h₄]

lemma Loom.Rules.send_zero (h : M.Rules) (x : M.ticket A A') (y : M.ticket B B') :
    M.send x y (fun _ => 0) = 0 := by
  simpa using (h.add x y (fun _ => 0) (fun _ => 0)).symm

lemma Loom.Rules.pair_iso (h : M.Rules) {C C'}
    (x : M.ticket A A') (y : M.ticket B B') (z : M.ticket C C')
    (f : Arr A B) (g : Arr A C) (hp : ∀ i, (bip.lift (f i) (g i)).IsIso) :
    (bip.lift (M.send x y f) (M.send x z g)).IsIso := by
  simp only [lift_iso] at hp ⊢
  choose a b hs h₁ h₂ h₃ h₄ using hp
  refine ⟨M.send y x a, M.send z x b, ?_⟩
  simp only [h.seq, ← h.add, hs, h₁, h₂, h₃, h₄, h.aid, h.send_zero, and_self]

private lemma genIso (A B : S.Bundle) (f : Mor A.obj B.obj) :
    (S.η.map f).IsIso ↔
      (A.map B f).pull ⊥ = ⊥ ∧ (A.map B f).push ⊤ = ⊤ := by
  rw [Mor.pull_bot, Mor.push_top, ← Mor.monic_iff_ker, ← Mor.epic_iff_range,
    ← Mor.isIso_iff, Arith.Bundle.map]
  constructor
  · exact fun h => A.iso.inv_isIso.seq (h.seq B.iso.hom_isIso)
  · exact fun h => (h.of_seq_right A.iso.inv_isIso).of_seq_left B.iso.hom_isIso

namespace Warp.Exact

variable {w : Warp M} (h : w.Exact)
variable {x : M.ticket A A'} {r s : Cuts A} {r' s' : A'.Cut}

include h

lemma le (hr : w.cut x r r') (hs : w.cut x s s') (hrs : ∀ᶠ i in M.mix.support, r i ≤ s i) :
    r' ≤ s' := by
  refine inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left ?_)
  refine (h.rank hr).le (h.rank (h.inf hr hs)) ?_
  exact hrs.mono fun i hi => le_of_eq (congrArg rk (inf_eq_left.mpr hi).symm)

lemma eq (hr : w.cut x r r') (hs : w.cut x s s') (hrs : ∀ᶠ i in M.mix.support, r i = s i) :
    r' = s' :=
  (h.le hr hs (hrs.mono fun _ hi => hi.le)).antisymm
    (h.le hs hr (hrs.mono fun _ hi => hi.ge))

lemma unique (hr : w.cut x r r') (hs : w.cut x r s') : r' = s' :=
  h.eq hr hs (.of_forall fun _ => rfl)

lemma dist (hr : w.cut x r r') (hs : w.cut x s s') :
    M.mix.has (fun i => dist (r i) (s i)) (dist r' s') := by
  simp_rw [dist_eq_rdist, rdist_eq]
  exact (h.rank (h.sup hr hs)).sub (h.rank (h.inf hr hs))

lemma win_finset_sup {J : Type} (s : Finset J) (p) {a b} (hab : a ≤ b) (x : M.ticket A A')
    (u : J → M.Local p a b A) :
    w.win p a b x (fun i => s.sup fun j => u j i) = s.sup (fun j => w.win p a b x (u j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.win_bot p hab x
  | insert _ _ _ ih => simp only [Finset.sup_insert, h.win_sup p hab, ih]

lemma win_ker (p) {a b} (hab : a ≤ b) (x : M.ticket A A') (y : M.ticket B B')
    (f : Loc P M.lens p a b A B) :
    w.win p a b x (fun i => (f i).ker) = (M.loc p a b x y f).ker := by
  simpa only [h.win_bot p hab, Mor.pull_bot] using h.win_pull p hab x y f (fun _ => ⊥)

lemma win_range (p) {a b} (hab : a ≤ b) (x : M.ticket A A') (y : M.ticket B B')
    (f : Loc P M.lens p a b A B) :
    w.win p a b y (fun i => (f i).range) = (M.loc p a b x y f).range := by
  simpa only [h.win_top p hab, Mor.push_top] using h.win_push p hab x y f (fun _ => ⊤)

lemma laws : M.Laws where
  toRules := h.toRules
  rank x := by simpa only [Sb.rk_top] using! h.rank (h.top x)
  pair x y z := h.pair_iso x y z
  gen x y f hf := by
    simp only [genIso] at hf ⊢
    exact ⟨h.eq (h.pull x f (h.bot y)) (h.bot x) (.of_forall fun i => (hf i).1),
      h.eq (h.push y f (h.top x)) (h.top y) (.of_forall fun i => (hf i).2)⟩
  ker {A B A' B'} p {a b} x y f hab := by
    rw [← h.win_ker p hab]
    exact h.win_deg p hab x _
  span {J} s {A A' B B'} p {a b} x y f hab hs := by
    simp only [← h.win_range p hab, ← h.win_finset_sup _ p hab, hs, h.win_top p hab]

lemma win_congr (p) {a b} (hab : a ≤ b) (x : M.ticket A A')
    {r s : M.Local p a b A} (e : ∀ᶠ i in M.mix.support, r i = s i) :
    w.win p a b x r = w.win p a b x s := by
  have : Arith.IsTorsion (Q.reduce p a b A'.obj) :=
    ((Q.place p).isLocal_reduce ..).isTorsion
  suffices g : ∀ u v : M.Local p a b A, (∀ᶠ i in M.mix.support, u i = v i) →
      w.win p a b x u ≤ w.win p a b x v from
    (g r s e).antisymm (g s r (e.mono fun _ h' => h'.symm))
  intro u v he
  apply inf_eq_left.mp
  by_contra ne
  have lt := mul_lt_mul_of_pos_right (S.deg_strictMono (lt_of_le_of_ne inf_le_left ne)) M.lens.kpos
  rw [← h.win_inf p hab] at lt
  refine lt.ne ((h.win_deg p hab x _).eq (h.win_deg p hab x _) ?_)
  filter_upwards [he] with i hi
  rw [hi, inf_idem]

end Warp.Exact

lemma Loom.tight_of_d (M : Loom P Q) (r : Cuts A) {d : ℝ}
    (hr : ∀ᶠ i in M.mix.support, d ≤ (A i).d (r i)) : M.Tight r :=
  fun _ he => ⟨d, hr.mono fun i hi => ⟨r i, by simpa using he.le, hi⟩⟩

lemma Warp.Good.clear {w : Warp M} (h : w.Good) (x : M.ticket A A') (r : Cuts A)
    (hn : A'.Neutral) (hr : ∀ᶠ i in M.mix.support, (A i).Clear (r i)) :
    ∃ s, w.cut x r s ∧ A'.Clear s := by
  have hr' : ∀ᶠ i in M.mix.support, ((0 : ℝ) : EReal) ≤ (A i).d (r i) := by
    simpa using hr.mono fun _ hi => (show _ = (0 : EReal) from hi).ge
  obtain ⟨s, hs⟩ := h.tight x (M.tight_of_d r hr')
  refine ⟨s, hs, (hn.nonpos s).antisymm ?_⟩
  have := h.cut_le hs (d := 0) (f := fun _ => 0)
    (by rw [zero_mul]; exact M.mix.zero) hr'
  simpa using this

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
