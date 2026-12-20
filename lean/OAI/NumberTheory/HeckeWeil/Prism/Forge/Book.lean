module
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Limits

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-! Operations on volumes. -/
namespace Forge

open Feature Bell
open T Filter Topology
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}
variable [Finite R] [Nonempty R] [Quiet T] [SaleAPI] [Price.ScoreRules] [WidthAPI]

lemma book_fair (h : F.Stock T) : F.book P (fair R) = F.vol P := by
  unfold book vol
  congr 1
  funext J
  change F.fee P _ _ = F.fee P _ 0 - _
  rw [sub_eq_add_neg, ← fee_const h]
  simp [fair]

lemma book_shift (h : F.Stock T) (hm : Gibbs m) (c : ℝ) :
    (F.shift c).book P m = F.book P m + c :=
  tendsto_nhds_unique_of_eventuallyEq (book_limit (h.shift _) hm)
    ((book_limit h hm).add_const _) (Eventually.of_forall fun _ => fee_shift h ..)

lemma book_mono (h : F.Stock T) (k : G.Stock T) (hm : Gibbs m)
    (l : bell P F ≤ bell P G) : F.book P m ≤ G.book P m :=
  le_of_tendsto_of_tendsto' (book_limit h hm) (book_limit k hm)
    (fun _ => fee_mono h k l ..)

lemma book_congr (h : F.Stock T) (k : G.Stock T) (hm : Gibbs m)
    (l : bell P F = bell P G) : F.book P m = G.book P m :=
  (book_mono h k hm l.le).antisymm (book_mono k h hm l.ge)

lemma book_cash (h : F.Stock T) (k : G.Stock T) (hm : Gibbs m)
    {c} (l : bell P F ≤ bell P G * cash c) : F.book P m ≤ G.book P m + c :=
  le_of_tendsto_of_tendsto' (book_limit h hm) ((book_limit k hm).add_const _)
    (fun _ => fee_cash h k l ..)

lemma book_chord {F : ℝ → Packet K R} (p : Moves F) {t} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (a : (F 0).Stock T) (b : (F 1).Stock T) (c : (F t).Stock T) (hm : Gibbs m) :
    (F t).book P m ≤ (1 - t) * (F 0).book P m + t * (F 1).book P m := by
  refine le_of_tendsto_of_tendsto' (book_limit c hm)
    (((book_limit a hm).const_mul _).add ((book_limit b hm).const_mul _)) fun J => ?_
  let w i := J * Real.log (m i)
  simpa only [normFee, show (1 - t) * J + t * J = J by ring] using
    fee_chord (P := P) p ht a b c J J (u := w) (v := w) (w := w) (fun _ => by ring)

lemma book_rows (h : F.Stock T) (hm : Gibbs m) (e : S ≃ R) :
    (F.rows e).book P (m ∘ e) = F.book P m := by
  have := Finite.of_equiv R e.symm
  have := e.nonempty
  have k := h.rows e.injective
  refine tendsto_nhds_unique_of_eventuallyEq (book_limit k (hm.rows e)) (book_limit h hm)
    (Eventually.of_forall fun J => ?_)
  rw [normFee, normFee, ← EReal.coe_eq_coe_iff, ← sale_post k, ← sale_post h]
  refine sale_congr P (Prod.map e id) (e.surjective.prodMap Function.surjective_id)
    (fun _ _ _ => and_congr ?_ Iff.rfl) (fun _ => rfl) (fun _ => rfl)
  exact imp_congr_ctx Iff.rfl fun _ => e.injective.eq_iff.symm

lemma book_tensor [Finite S] [Nonempty S] {G : Packet K S}
    (h : F.Stock T) (k : G.Stock T) (hm : Gibbs m) (hn : Gibbs n) :
    (F.tensor G).book P (fun i => m i.1 * n i.2) = F.book P m + G.book P n := by
  refine tendsto_nhds_unique_of_eventuallyEq (book_limit (h.tensor k) (hm.prod hn))
    ((book_limit h hm).add (book_limit k hn)) (Eventually.of_forall fun J => ?_)
  dsimp only [normFee]
  rw [← EReal.coe_eq_coe_iff, EReal.coe_add, ← sale_post (h.tensor k), ← sale_post h,
    ← sale_post k, ← sale_mul]
  refine sale_congr P (fun x => ((x.1.1, x.2.1), x.1.2, x.2.2))
    (fun x => ⟨((x.1.1, x.2.1), x.1.2, x.2.2), rfl⟩) ?_ ?_ (fun _ => rfl)
  · exact fun _ x y =>
      ⟨fun h => ⟨⟨fun a => (Prod.mk.inj (h.1 a)).1, h.2.1⟩,
        fun a => (Prod.mk.inj (h.1 a)).2, h.2.2⟩, fun h =>
        ⟨fun a => Prod.ext (h.1.1 a) (h.2.1 a), h.1.2, h.2.2⟩⟩
  · intro x
    change J * Real.log (_ * _) + (_ + _) = _
    rw [Real.log_mul (hm.pos _).ne' (hn.pos _).ne', mul_add, add_add_add_comm]
    rfl

lemma fee_stretch (h : F.Stock T) (I : Type) [Fintype I] (J) (w : R → ℝ) :
    (F.stretch I).fee P J (fun i => ∑ x, w (i x)) = Fintype.card I * F.fee P J w := by
  have e := sale_prod (P := P) (fun _ : I => post F J w)
  rw [Finset.sum_const, Finset.card_univ, sale_post h, ← EReal.coe_nsmul, nsmul_eq_mul] at e
  rw [← EReal.coe_eq_coe_iff, ← e, ← sale_post (h.stretch _)]
  refine sale_congr P (fun x i => (x.1 i, x.2 i))
    (fun x => ⟨(fun i => (x i).1, fun i => (x i).2), rfl⟩)
    (fun _ _ _ => ⟨fun h i => ⟨fun a => congrFun (h.1 a) i, h.2 i⟩, fun h =>
      ⟨fun a => funext fun i => (h i).1 a, fun i => (h i).2⟩⟩)
    (fun _ => Finset.sum_add_distrib.symm) (fun _ => rfl)

lemma book_stretch (h : F.Stock T) (hm : Gibbs m) (I : Type) [Fintype I] :
    (F.stretch I).book P (fun i => ∏ x, m (i x)) = Fintype.card I * F.book P m := by
  refine tendsto_nhds_unique_of_eventuallyEq (book_limit (h.stretch _) (.pi fun _ => hm))
    ((book_limit h hm).const_mul _) (Eventually.of_forall fun J => ?_)
  dsimp only [normFee]
  rw [← fee_stretch h]; congr 1; ext
  rw [Real.log_prod (by intros; exact (hm.pos _).ne'), Finset.mul_sum]

omit [Finite R] [Nonempty R] in
theorem bookRules : BookRules P R where
  run_fee := run_fee
  book_le h _ hm := book_le h hm
  book_limit h _ hm := book_limit h hm
  book_score h _ hm := book_score h hm
  book_fair := book_fair
  fee_const := fee_const
  fee_shift := fee_shift
  book_shift h _ hm := book_shift h hm
  book_mono h k _ hm := book_mono h k hm
  book_chord p _ ht a b c _ hm := book_chord p ht a b c hm
  book_tensor h k _ hm _ hn := book_tensor h k hm hn
  book_rows h _ hm _ e := book_rows h hm e
  fee_stretch := fee_stretch
  book_stretch h _ hm := book_stretch h hm

end Forge
end OAI.NumberTheory.HeckeWeil.Prism
