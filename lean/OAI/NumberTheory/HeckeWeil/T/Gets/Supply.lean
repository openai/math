module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Concat

/-!
# Conditional shared labels by embezzlement
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter Topology
open scoped Classical

namespace Parcel

variable (I : Type) [Fintype I]

/-- Stack of shared labels of varying height. -/
abbrev Pile (n : ℕ) := Σ i : Fin n, Fin i.val → I

variable {I} {n : ℕ}

/-- Push onto stack, conditionally. -/
def pack (l : Option I) (p : Pile I n) : Pile I (n + 1) :=
  l.elim ⟨p.1.castSucc, p.2⟩ fun i => ⟨p.1.succ, Fin.cons i p.2⟩

omit [Fintype I] in
lemma inj {l k : Option I} (e : l.isSome = k.isSome) (p q : Pile I n) :
    pack l p = pack k q ↔ l = k ∧ p = q := by
  refine ⟨?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨i, p⟩ := p; obtain ⟨j, q⟩ := q
  cases l <;> cases k <;> try contradiction
  · intro h
    have he : i = j := Fin.castSucc_inj.mp (Sigma.mk.inj h).1
    subst j
    have : p = q := eq_of_heq (Sigma.mk.inj h).2
    subst q; exact ⟨rfl, rfl⟩
  · intro h
    have he : i = j := Fin.succ_inj.mp (Sigma.mk.inj h).1
    subst j
    have := eq_of_heq (Sigma.mk.inj h).2
    simp at this
    grind

/-- Refund the cost of the labels, so all height levels are equipriced. -/
def wt (w : ℝ) (p : Pile I n) :=
  -(p.1.val : ℝ) * (w * Real.log (Nat.card I))

lemma value [Nonempty I] (hn : 0 < n) (w : ℝ) :
    soft w (fun p : Pile I n => (wt w p : WithBot ℝ)) = ↑(w * Real.log n) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_sigma]
  trans soft w (fun _ : Fin n => 0)
  · refine soft_congr fun i => ?_
    simp only [wt, Nat.card_eq_fintype_card]
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, ← WithBot.coe_add, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, Real.log_pow, ← WithBot.coe_zero]
    congr 1; ring
  · simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const]

lemma trim {w : ℝ} {x y : WithBot ℝ}
    (h : ∀ n : ℕ, 0 < n → x + ↑(w * Real.log n) ≤ y + ↑(w * Real.log ↑(n + 1 : ℕ))) :
    x ≤ y := by
  cases x with
  | bot => exact bot_le
  | coe x =>
    cases y with
    | bot => simpa using h 1 (by decide)
    | coe y =>
      have lim : Tendsto (fun n : ℕ => w * Real.log ((n + 1 : ℝ) / n)) atTop (𝓝 0) := by
        have e : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        have := (e.log (by norm_num)).const_mul w
        simp only [add_zero, Real.log_one, mul_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [add_div, div_self (by positivity), one_div]
      rw [WithBot.coe_le_coe, ← sub_nonpos]
      refine ge_of_tendsto lim ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      specialize h n hn
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe,
        Nat.cast_add, Nat.cast_one] at h
      rw [Real.log_div (by positivity) (by positivity)]
      linarith

end Parcel

section

open Parcel
variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y I : Type} [Finite X] [Finite Y] [Finite I]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
variable {T : X → K} {U : Y → K}

lemma sc_offer [Nonempty I] {u : Finset E} (hu : u.Nonempty)
    (hv : V.Separates) (hw : W.Separates) (hs : V.Score s) (ht : W.Score t)
    (f : X → Y) (l : X → Option I)
    (flag : ∀ a ∈ u, ∀ x y, W.rel a (f x) (f y) → (l x).isSome = (l y).isSome)
    (cover : ∀ y, ∃ x, f x = y)
    (fill : ∀ x (k : Option I), (l x).isSome = k.isSome → ∃ x', f x' = f x ∧ l x' = k)
    (rel : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y) ∧ (a ∈ u → l x = l y))
    (cost : ∀ x, s x = t (f x) -
      (l x).elim 0 (fun _ => (width u + C.c) * Real.log (Nat.card I)))
    (get : ∀ x, T x = U (f x)) :
    P.score V s T ≤ P.score W t U := by
  let := Fintype.ofFinite I
  obtain ⟨a, ha⟩ := hu
  let w := width u + C.c
  let G n := ghzView u (Pile I n)
  have sep (n) : (G n).Separates := fun _ _ h => h a ha
  have mark (n) : (G n).Score (wt w) :=
    .site a fun _ _ h => congrArg _ (show _ = _ from h ha)
  have prize (n) (hn : 0 < n) : P.score (G n) (wt w) 1 = ↑(w * Real.log n) := by
    unfold G
    rw [P.ghz_score ⟨a, ha⟩]
    simpa using value (I := I) hn w
  refine trim (w := w) fun n hn => ?_
  rw [← prize n hn, ← prize (n + 1) (by omega),
    ← P.sc_prod hs (mark _), ← P.sc_prod ht (mark _)]
  refine P.sc_submatch (hv.prod (sep _)) (hw.prod (sep _))
    (hs.prod (mark _)) (ht.prod (mark _))
    id (fun i => (f i.1, pack (l i.1) i.2)) ?_ ?_ ?_
    (fun i _ => ⟨i, rfl⟩) ?_
  · rintro b ⟨x, p⟩ ⟨y, q⟩
    change (V.rel b x y ∧ (b ∈ u → p = q)) ↔
      W.rel b (f x) (f y) ∧ (b ∈ u → pack (l x) p = pack (l y) q)
    rw [rel, and_assoc]
    refine and_congr_right fun h => ?_
    rw [← forall_and]
    exact forall_congr' fun hb => (inj (flag b hb x y h) p q).symm
  · rintro ⟨x, p⟩ _
    simp only [id_eq, cost]; apply le_of_eq
    cases l x <;> simp [pack, wt, w]
    ring
  · simp [get]
  · rintro ⟨y, q⟩ _ k
    obtain ⟨x, rfl⟩ := cover y
    obtain ⟨⟨z, p⟩, r, h⟩ := k a
    obtain ⟨x', e, e'⟩ := fill x (l z) (flag a ha x z r)
    exact ⟨(x', p), Prod.ext e ((congrArg (fun i => pack i p) e').trans (h ha).symm)⟩

end Price
end

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g : Gen K R}

open Ctx

/-- Sites of a zone of temperatures. -/
def Ctx.zone (r : ℝ) (s : Finset Plane) := (insert 0 s).image (cloud r)

lemma Ctx.zone_ne (r : ℝ) (s : Finset Plane) : (zone r s).Nonempty :=
  (Finset.insert_nonempty _ _).image _

namespace Gets

lemma k_supply (hg : g.In s) (I : Type) [Finite I] :
    Gets C r s ((width (zone r s) + C.c) * Real.log (Nat.card I))
      (concat s (fun _ : I => g)) g := by
  let H := fun _ : I => g
  have k := in_concat (g := H) (fun _ => hg) (t := s) le_rfl
  rcases isEmpty_or_nonempty I with hem | hne
  · refine k_zero k hg ?_ _
    ext j x; exact isEmptyElim x.1
  refine ⟨k, hg, ?_⟩
  intro P X _ V u hv hu A B t ht a
  let f := Option.map (show (concat s H).X → g.X from fun i => i.2)
  let l := Option.map (fun i : (concat s H).X => i.1)
  have here (b x y) :
      (opt t (concat s H).view).rel b x y ↔
        (opt t g.view).rel b (f x) (f y) ∧ (b ∈ insert 0 s → l x = l y) := by
    cases x <;> cases y
    · simp
    · exact ⟨fun n => ⟨n, fun hb =>
        False.elim (n (Finset.insert_subset_insert _ ht hb))⟩, fun h => h.1⟩
    · exact ⟨fun n => ⟨n, fun hb =>
        False.elim (n (Finset.insert_subset_insert _ ht hb))⟩, fun h => h.1⟩
    · rename_i x y
      obtain ⟨i, x⟩ := x
      obtain ⟨j, y⟩ := y
      simp only [f, l, Option.map_some, Option.some.injEq]
      rw [some_rel (k.mono ht), some_rel (hg.mono ht)]
      simp only [Finset.mem_insert]
      change _ ↔ _ ∧ (b ∈ live s → i = j)
      by_cases hb : b ∈ live s
      · constructor
        · intro e
          have z : i = j := hasConcat (g := H) (fun _ => hg) hb e
          subst j; exact ⟨(rel_sumView ..).mp e, fun _ => rfl⟩
        · rintro ⟨e, z⟩; cases z hb; exact (rel_sumView ..).mpr e
      · exact iff_of_true (by_contra fun n => hb (k ⟨_, _, n⟩))
          ⟨by_contra (fun n => hb (hg ⟨_, _, n⟩)), fun z => (hb z).elim⟩
  rw [test_eq, test_eq]
  refine P.sc_offer (zone_ne r s) (Ctx.sep hv (k.mono ht) _) (Ctx.sep hv (hg.mono ht) _)
    (hwgt hu (k.mono ht) ..) (hwgt hu (hg.mono ht) ..)
    (fun i => (i.1, f i.2)) (fun i => l i.2) ?_ ?_ ?_ ?_ ?_ ?_
  · intro b hb i j h
    obtain ⟨b, hbs, rfl⟩ := Finset.mem_image.mp hb
    have z := h.2 b rfl (Finset.insert_subset_insert _ ht hbs)
    rcases i with ⟨_, _ | _⟩ <;> rcases j with ⟨_, _ | _⟩ <;> first | rfl | contradiction
  · rintro ⟨z, _ | x⟩
    · exact ⟨(z, none), rfl⟩
    · exact ⟨(z, some ⟨hne.some, x⟩), rfl⟩
  · rintro ⟨z, _ | ⟨_, x⟩⟩ (_ | j) e <;> try contradiction
    · exact ⟨(z, none), rfl, rfl⟩
    · exact ⟨(z, some ⟨j, x⟩), rfl, rfl⟩
  · simp [H, vw, here, zone, forall_and, and_assoc, -Finset.image_insert, -Finset.mem_insert]
    grind
  · rintro ⟨z, _ | ⟨i, x⟩⟩ <;> simp [wgt, H, f, l, concat]
    ring
  · rintro ⟨z, _ | ⟨i, x⟩⟩ <;> rfl

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T
