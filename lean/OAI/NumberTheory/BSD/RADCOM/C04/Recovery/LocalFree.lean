module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Anchor
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec
public import OAI.NumberTheory.BSD.RADCOM.Rank.FMeet

/-!
# Independence on reductions

For inner approximations, the kernels are independent by transport
along the anchor. Let the slope increase. Inner kernels are larger
than petal kernels, and for vanishing of a petal intersection we
need only that the charge of the approximating intersection goes to
zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Verdant
open Sheet Arr

variable {S : Sheet} {A B : S.Ob} {ι : Type*} {x y : ι → S.Cut}

lemma transfer (hv : Verdant A.full x)
    {f : S.Arr} (hf : f :ₒ A ⟶ B) (e : f.Epi) (hy : ∀ i, y i ≤ B.full)
    (le : ∀ i, f.map (x i) ≤ y i) :
    Verdant B.full y := by
  intro i
  obtain ⟨z,hz,l⟩ := hv i
  refine ⟨f.map z, le_antisymm (sup_le (hy i) (by wt)) ?_,
    fun j hj => le_trans (map_mono f (l j hj)) (le j)⟩
  have h : f.map (x i) ⊔ f.map z = B.full := by
    rwₒ [← map_sup, hz, map_full, e.im, hf.tgt]
  exact h.ge.trans (sup_le_sup (le i) le_rfl)

lemma codim (hv : Verdant A.full x) (q : S.Charge) (s : Finset ι) :
    q.codim A (fmeet A.full s x) = ∑ i ∈ s, q.codim A (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q.codim_full]
  | @insert i s hi ih =>
    obtain ⟨z,hz,l⟩ := hv i
    have xm : x i ⊔ fmeet A.full s x = A.full := by
      apply le_antisymm (sup_le (le_sup_left.trans_eq hz) (fmeet_le_self ..))
      exact hz.ge.trans (sup_le_sup le_rfl (le_fmeet
        (le_sup_right.trans_eq hz) (fun j hj => l j (by rintro rfl; contradiction))))
    have h := q.codim_val A (x i) (fmeet A.full s x)
    rw [xm, q.codim_full, add_zero, ih] at h
    rw [fmeet_insert, Finset.sum_insert hi, h]

end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Verdant

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}
  {p : Nat.Primes} {z d : ℝ}
variable [W.Zonal]

lemma strict_window (D : Deck W E) (p : Nat.Primes) (hz : 0 ≤ z) (B : Box) (w : ℝ) :
    W.charge.Strict (D.window p z B w).full :=
  ((W.place p).tor_red hz _).strict

attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a) (hp : p ∈ Ps) (hz : 0 ≤ z)
include h hz

lemma charge_window (p : Nat.Primes) (B : Box) (w : ℝ) :
    W.charge (D.window p z B w).full = z * D.rank B := by
  rw [window, W.charge_full, (W.place p).d_red hz (h.rf.bundle_S ..),
    h.rf.rank_S, W.place_weight, one_mul]

lemma stain_codim (p : Nat.Primes) (hP : P ∈ E.labels) (hβ : 0 < β) (ht : 0 ≤ t)
    (B : Box) (w : ℝ) :
    W.charge.codim (D.window p z B w) (D.stain Ps v p z P β t B w) =
      z * (D.rank B * fraction a B.h β t) := by
  rw [window, stain, spec, (((h.rib_thread hP hβ t B).reg w).dom _).codim_spec hz,
    W.place_weight, one_mul]
  exact congrArg _ (h.rib_codim hP hβ ht B w)

lemma tint_codim (p : Nat.Primes) (hP : P ∈ E.labels) (d : ℝ) (B : Box) (w : ℝ) :
    W.charge.codim (D.window p z B w) (D.tint Ps v p z P d B w) =
      z * D.rank B * clip01 (d/a) := by
  rw [window, tint, spec, ((h.petal_reg hP d B w).dom _).codim_spec hz,
    W.place_weight, one_mul, mul_assoc]
  exact congrArg _ (h.petal_codim hP d B w)

include hp
variable {ι : Type} [Fintype ι] {L : ι → E.Point KB} {r : ι → ℝ}
  (lab : ∀ i, L i ∈ E.labels)
  (sep : Pairwise (fun i j => Separate E p (L i) (L j)))
  (nonneg : ∀ i, 0 ≤ r i) (total : ∑ i, r i = a)
include lab sep nonneg total

omit hz in
lemma stain_free (pos : 0 < z) (hβ : 0 < β) (B : Box) (w : ℝ) :
    Verdant (D.window p z B w).full (fun i => D.stain Ps v p z (L i) β (β*r i) B w) := by
  let T (i : ι) := B.band.box (β * r i)
  have sum : ∑ i, (T i).h / β ≤ a := by
    apply le_of_eq
    rw [← total]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (T i).h = β * r i from
         Band.h_box_of_nonneg _ (mul_nonneg hβ.le (nonneg i))]
    field_simp
  have v := (h.prime hp).free (B := T) lab sep (fun i => rfl) hβ sum pos
  obtain ⟨u,ver,e,m⟩ := (v.and ((h.rf.anchor_epi hp pos.le w B).and
    (eventually_all.mpr fun i => h.anchor_stain hp pos.le (lab i) hβ (β*r i) B w))).exists
  exact ver.transfer (h.rf.anchor_on ..) e (fun i => h.stain_le pos.le (lab i) hβ ..) m

lemma tint_vanish (B : Box) (w : ℝ) {U} (hi : U ≤ (D.window p z B w).full)
    (le : ∀ i, U ≤ D.tint Ps v p z (L i) (r i) B w) : U = ⊥ := by
  have st : StrictMonoOn W.charge (Set.Iic (D.window p z B w).full) :=
    D.strict_window p hz B w
  suffices z * D.rank B ≤ W.charge.codim (D.window p z B w) U by
    by_contra ne
    have lt := st (Set.mem_Iic.mpr bot_le) hi (bot_lt_iff_ne_bot.mpr ne)
    change z * D.rank B ≤ W.charge (D.window p z B w).full - W.charge U at this
    rw [h.charge_window hz] at this
    rw [W.charge.zero] at lt
    linarith
  rcases hz.eq_or_lt with rfl|pos
  · rw [zero_mul]
    exact sub_nonneg.mpr (st.monotoneOn hi (Set.mem_Iic.mpr le_rfl) hi)
  have t (i : ι) :
      Tendsto (fun β => z * (D.rank B * fraction a B.h β (β*r i))) atTop
        (nhds (z * D.rank B * (r i / a))) := by
    have ra : r i ≤ a := (Finset.single_le_sum (fun j _ => nonneg j)
      (Finset.mem_univ i)).trans_eq total
    have c := clip01_eq (div_nonneg (nonneg i) h.pos.le) ((div_le_one h.pos).mpr ra)
    rw [mul_assoc]
    apply Tendsto.const_mul
    apply Tendsto.const_mul
    simpa only [zero_add, c] using fraction_limit h.pos B.h_nonneg (r i) 0
  have lim := tendsto_finsetSum Finset.univ (fun i _ => t i)
  rw [← Finset.mul_sum, ← Finset.sum_div, total, div_self h.pos.ne', mul_one] at lim
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have v := h.stain_free hp lab sep nonneg total pos hβ B w
  rw [← Finset.sum_congr rfl (fun i _ =>
      h.stain_codim hz p (lab i) hβ (mul_nonneg hβ.le (nonneg i)) B w), ← v.codim]
  exact sub_le_sub_left (st.monotoneOn hi (Set.mem_Iic.mpr (fmeet_le_self ..))
    (le_fmeet hi fun i _ =>
    (le i).trans (h.tint_le_stain hz (lab i) hβ (nonneg i) B w))) _

end Ordinary
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
