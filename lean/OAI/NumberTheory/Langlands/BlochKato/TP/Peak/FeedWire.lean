module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Feed
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! Feeding an array through a wire. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Analysis.Langlands

open Tensor Classical

variable {X I J A R : Type} [Ring A] [Algebra ℚ A]
  {x y : X} {F : Table X I} {G : Table X J} {f : I → A} {g : J → A} {δ : ℝ}

namespace FeedWire

variable (w : Wire x y F f G g δ R) (l : Feed x y F f)

private def keep : Set ((J × R) × l.K) :=
  {z | z.1.2 ∈ w.menu z.1.1 ∧ l.u z.2 = w.pick z.1.1 z.1.2}

private abbrev tile : Table X (J × R) :=
  { G.prod (.single w.site 0) with
    s := fun _ => δ
    valid := .const _ }

private theorem box : ((tile w).prod l.H).fmt.IsBox (keep w l) := by
  rintro ⟨⟨j,r⟩,k⟩ h
  have hr : r ∈ w.menu j := by
    obtain ⟨⟨⟨j',r'⟩,_⟩,hi,he⟩ := h w.site
    have : r = r' := he.1.2 (by simp)
    rw [w.local_menu j j' he.1.1, this]
    exact hi.1
  refine ⟨hr, F.fmt.sep (fun z => ?_)⟩
  obtain ⟨⟨⟨j',r'⟩,k'⟩,⟨hr',e⟩,he⟩ := h z
  have e' : l.u k' = w.pick j' r' := e
  have hp := w.local_pick j j' r r' hr hr' z he.1.1 ((Format.single_eqAt ..).mp he.1.2)
  rw [← e'] at hp
  exact Format.eqAt_trans (l.loc z k k' he.2) (Format.eqAt_symm hp)

private theorem sep : (tile w).fmt.Sep (fun i => w.coeff i.2) := by
  intro z i j i' j' ei ej
  dsimp only
  by_cases hz : z = w.site
  · subst z
    rw [ei.1.2 (by simp), ej.1.2 (by simp)]
  · rw [(ei.2 _ (Ne.symm hz)).2 (by simp), (ej.2 _ (Ne.symm hz)).2 (by simp),
      mul_comm]

variable [Fintype J] [Fintype R]

private def through : Feed x y G g where
  K := (J × R) × l.K
  H := (tile w).prod l.H
  u z := z.1.1
  b z := w.left z.1.2 * l.b z.2
  a z := l.a z.2 * w.right z.1.2
  c := (keep w l).indicator (fun z => w.coeff z.1.2 * l.c z.2)
  loc _ _ _ h := h.1.1
  left i j h := by
    rw [l.left _ _ h.2]
    by_cases hx : w.site = x
    · rw [h.1.2 (by simp [hx])]
    · rw [w.left_one hx,w.left_one hx]
  right i j h := by
    rw [l.right _ _ h.2]
    by_cases hy : w.site = y
    · rw [h.1.2 (by simp [hy])]
    · rw [w.right_one hy,w.right_one hy]
  fair z hz := by
    simp only [Set.indicator, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    refine (w.fee z.1.1 z.1.2 hz.1.1).trans ?_
    rw [← hz.1.2, add_comm]
    exact add_le_add le_rfl (l.fair _ (right_ne_zero_of_mul hz.2))
  emit j := by
    rw [w.signal, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [↓reduceIte, keep, Set.indicator, Set.mem_ofPred_eq]
      conv_lhs =>
        rw [← Finset.univ_inter (w.menu j), ← Finset.filter_mem_eq_inter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr : r ∈ w.menu j
      · rw [ite_eq_left hr,l.emit, Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hk : l.u k = w.pick j r
        · erw [ite_eq_left hk, ite_eq_left ⟨hr,hk⟩, mul_smul_comm, smul_mul_assoc, mul_smul]
          simp [mul_assoc]
        · simp [hk]
      · simp [hr]
    · intro i _ ne; simp [ne]

end FeedWire

open FeedWire

public theorem Fed.wire [ScoreAPI] [Finite J] [Finite R] {d : EReal} {p : Price X ℚ}
    (hp : p.Law .trivial) (w : Wire x y F f G g δ R)
    (h : Fed x y p F f d) :
    Fed x y p G g (d + δ) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite R
  obtain ⟨l,hl⟩ := h
  refine ⟨through w l, ?_⟩
  have base : (tile w).quote p (fun i => w.coeff i.2) ≤ δ := by
    unfold Table.quote
    rw [hp.score.sep rfl (tile w).full (sep w) (tile w).valid]
    refine ciSup_le' fun i => add_le_of_nonpos_left ?_
    rcases eq_or_ne (w.coeff i.2) 0 with e|e
    · rw [e,Tariff.charge_zero]; exact bot_le
    · exact (Tariff.charge_trivial e).le
  have p₀ := hp.score.prod (fun i => w.coeff i.2) l.c (tile w).valid l.H.valid
  refine (wExtend_mono ((hp.score.mask_le (box w l) _ _).trans_eq p₀)).trans ?_
  rw [wExtend_add, add_comm]
  exact add_le_add hl (wExtend_mono base)

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
