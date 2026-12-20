module
public import OAI.NumberTheory.BSD.C13.Mixed.Spec
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.C13.CashRat

/-!
# Invariance over centers

For the conservation of cost in the BSD rank proof. If the mixed
leading coefficients vanish on the individual marker pairs and costs
are bounded, we have invariance. And invariance extends from individual
vanishing cuts to finite intersections.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C13

open scoped CashRat

private lemma constant_quad {x b a : ℝ} (f : ℚ → ℝ)
    (hf : ∀ q, f q = x + q * b + (q:ℝ)^2 * a)
    (hi : ∃ M, ∀ q, f q ≤ M)
    (lo : a = 0 ∨ ∃ m, ∀ q, m ≤ f q)
    (q : ℚ) : f q = x := by
  obtain ⟨M, hi⟩ := hi
  have ha : a = 0 := by
    rcases lo with h|⟨m, lo⟩
    · exact h
    rcases lt_trichotomy a 0 with h|h|h
    · obtain ⟨t, ht⟩ := exists_rat_gt (max 1 ((m-x)/a))
      cash only [ht, h, hf t, hf (-t), lo t, lo (-t)]
    · exact h
    · obtain ⟨t, ht⟩ := exists_rat_gt (max 1 ((M-x)/a))
      cash only [ht, h, hf t, hf (-t), hi t, hi (-t)]
  simp only [ha, mul_zero, add_zero] at hf
  have hb : b = 0 := by
    rcases lt_trichotomy b 0 with h|h|h
    · obtain ⟨t, ht⟩ := exists_rat_lt ((M-x)/b)
      cash only [h, ht, hf t, hi t]
    · exact h
    · obtain ⟨t, ht⟩ := exists_rat_gt ((M-x)/b)
      cash only [h, ht, hf t, hi t]
  rw [hf, hb, mul_zero, add_zero]

namespace Pairs

variable {J : Scope} {S : Split J} {ι : Type*}
  {P : Pairs S ι} {a c : ι → ℚ} {d : Width → ℝ}

public theorem Conserved.leading (h : P.Conserved a c d) (t : ι → ℚ) :
    S.leading d (P.center a c t) = 0 := by
  rw [Split.leading, mm_center, ← center_zero, scale_center, h t, h ((-1 : ℚ) • t),
    add_self_div_two, sub_self]

private theorem conserved_of [DecidableEq ι]
    (hd : S.HasLeading d) (ha : S.Positive (P.coef a c))
    (hi : ∃ M, ∀ t, d (P.center a c t) ≤ M)
    (lo : (∀ i, S.leading d (P.center a c (Pi.single i 1)) = 0)
      ∨ ∃ m, ∀ t, m ≤ d (P.center a c t)) :
    P.Conserved a c d := by
  apply P.conserved_of_update
  intro t i ht q
  obtain ⟨b, eq⟩ := hd.scale_shift (P.pos_center ha t)
    (P.pos_center ha (Pi.single i 1)) (by rw [mm_center, mm_center])
  refine constant_quad (b := b) (a := S.leading d (P.center a c (Pi.single i 1)))
    (fun q => d (P.center a c (Function.update t i q))) ?_
    (hi.imp fun _ h _ => h _) ?_ q
  · intro q
    rw [P.center_update_of_zero _ _ ht, ← eq, P.scale_center, ← Pi.single_smul,
      smul_eq_mul, mul_one, mm_center, center_zero]
  · exact lo.imp (fun h => h i) (fun h => h.imp fun _ g _ => g _)

open RankCircuits.EC (Geo)

variable {A : AC} {E : Geo} {F : BLex (widthChart E J) A} {X Y : F.RCut}

private theorem upper {B : A.Bundle} {x : B.Cut} (h : B.Good x) : B.price x ≤ B.call 0 := by
  simpa only [zero_mul, sub_zero] using B.le_call h 0

private theorem lower (X Y : F.RCut) (W : Width) :
    X.degree W + Y.degree W ≤ (F.eval W).call 0 + (X ⊓ Y).degree W :=
  have hx := X.rational_eval W
  have hy := Y.rational_eval W
  ((F.eval W).price_super hx hy).trans (add_le_add_left (upper (hx.sup hy)) _)

public theorem conserved_top (mass : P.Conserved a c (fun W => (F.eval W).mass)) :
    P.Conserved a c (⊤ : F.RCut).degree :=
  fun t => by rw [BLex.RCut.degree_top, BLex.RCut.degree_top]; exact mass t

private theorem bounded
    (bound : ∃ M, ∀ t, (F.eval (P.center a c t)).call 0 ≤ M)
    (X : F.RCut) : ∃ M, ∀ t, X.degree (P.center a c t) ≤ M :=
  bound.imp fun _ h t => (upper (X.rational_eval _)).trans (h t)

variable [MixedAPI] (L : Light S F)
  (good : ∀ W, S.pos W → F.Good W) (pos : S.Positive (P.coef a c))
  (bound : ∃ M, ∀ t, (F.eval (P.center a c t)).call 0 ≤ M)
include L good pos bound

/-- Conservation in all centers from vanishing of the leading coefficients in
each pair separately. -/
public theorem conserved_of_leading [DecidableEq ι]
    (zero : ∀ i, S.leading X.degree (P.center a c (Pi.single i 1)) = 0) :
    P.Conserved a c X.degree :=
  conserved_of (MixedAPI.hasLeading L (fun W h => (good W h).gen) X) pos
    (bounded bound X) (.inl zero)

/-- Conservation persists under intersection. -/
public theorem conserved_inf (hx : P.Conserved a c X.degree) (hy : P.Conserved a c Y.degree) :
    P.Conserved a c (X ⊓ Y).degree := by
  classical
  refine conserved_of (MixedAPI.hasLeading L (fun W h => (good W h).gen) _) pos
    (bounded bound _) (.inr ?_)
  obtain ⟨M, hi⟩ := bound
  refine ⟨X.degree (P.center a c 0) + Y.degree (P.center a c 0) - M, fun t => ?_⟩
  rw [sub_le_iff_le_add', ← hx t, ← hy t]
  exact (lower X Y _).trans (add_le_add_left (hi t) _)

public theorem conserved_finset_inf
    (mass : P.Conserved a c (fun W => (F.eval W).mass))
    {κ : Type*} {s : Finset κ} {f : κ → F.RCut}
    (h : ∀ k ∈ s, P.Conserved a c (f k).degree) :
    P.Conserved a c (s.inf f).degree :=
  Finset.inf_induction (p := fun x : F.RCut => P.Conserved a c x.degree) (conserved_top mass)
    (fun _ hx _ hy => conserved_inf L good pos bound hx hy) h

public theorem conserved_meet
    (mass : P.Conserved a c (fun W => (F.eval W).mass))
    {κ : Type*} [Finite κ] {f : κ → F.RCut}
    (h : ∀ k, P.Conserved a c (f k).degree) :
    P.Conserved a c (BLex.RCut.meet f).degree := by
  let _ := Fintype.ofFinite κ
  have e : BLex.RCut.meet f = Finset.univ.inf f :=
    le_antisymm (Finset.le_inf_iff.mpr fun i _ => BLex.RCut.meet_le f i)
      (BLex.RCut.le_meet fun i => Finset.inf_le (Finset.mem_univ i))
  rw [e]
  exact conserved_finset_inf L good pos bound mass (fun k _ => h k)

end Pairs
end OAI.NumberTheory.BSD.C13
