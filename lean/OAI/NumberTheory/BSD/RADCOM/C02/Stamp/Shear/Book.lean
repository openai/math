module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear.Stage
import OAI.NumberTheory.HeckeWeil.T.Score.Joint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Billing and interpolation -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Shear
open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K : Type} [Field K] {C : Tariff K} (P : Price Site C)
variable {R X Z S : Type}

def rail (V : View Site X) (p : Site) : View Site (R × X × Z) :=
  (View.atom p R).prod (V.prod (View.atom 0 Z))

def base (s : X → ℝ) (t : Z → ℝ) (x : R × X × Z) := s x.2.1 + t x.2.2

lemma base_ok {V : View Site X} {s} (hs : V.Score s) (t : Z → ℝ) (p : Site) :
    (rail V p).Score (base (R := R) s t) :=
  snd_fee (hs.prod (atom_fee ..)) _


def wire (p : Site) (R : Type) := ghzView {p,(0 : Site)} R

lemma wire_rel (p r : Site) (i j : R) :
    (wire p R).rel r i j ↔ ((r = p → i = j) ∧ (r = 0 → i = j)) := by
  simp [wire, ghzView, or_imp]

lemma wire_ok (p : Site) (s : R → ℝ) : (wire p R).Score s :=
  .site p (fun _ _ h => congrArg s (((wire_rel ..).mp h).1 rfl))

open Real in
def excess (J u : ℝ) := J * log (cosh (u / J))

open Real in
lemma excess_nonneg {J : ℝ} (hJ : 0 < J) (u : ℝ) : 0 ≤ excess J u :=
  mul_nonneg hJ.le (log_nonneg (one_le_cosh _))

open Real in
lemma excess_le {J : ℝ} (hJ : 0 < J) (u : ℝ) :
    excess J u ≤ u^2 / (2*J) := by
  rw [show u^2 / (2*J) = J * ((u/J)^2 / 2) by field_simp]
  exact mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp (cosh_pos _)).mpr (cosh_le_exp_half_sq _)) hJ.le

open Real in
lemma soft_half {J : ℝ} (hJ : 0 < J) (u : ℝ) :
    OAI.NumberTheory.ExtendedRiemannHypothesis.soft J (fun b => ↑(half u b)) = ↑(J * log 2 + excess J u) := by
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero hJ.ne')
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hJ.ne', Fintype.sum_bool]
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, excess, ← mul_add, inv_mul_cancel_left₀ hJ.ne']
  rw [exp_add, exp_log (by norm_num : (0:ℝ) < 2), exp_log (cosh_pos _), cosh_eq]
  simp [half, div_eq_inv_mul]
  ring

lemma ray_norm {e : Site} (he : ‖e‖ = 1) {J : ℝ} (hJ : 0 < J) :
    ‖J • e‖ = J := by simp [norm_smul, he, abs_of_pos hJ]

lemma row_wire (na : ¬C.arch) (R : Type) [Finite R] [Nonempty R]
    {e : Site} (he : ‖e‖ = 1) {J : ℝ} (hJ : 0 < J) :
    P.score (wire (J • e) R) (fun _ => 0) (fun _ => 1) =
      ↑(J * Real.log (Nat.card R)) := by
  let := Fintype.ofFinite R
  unfold wire
  rw [P.ghz_score (Finset.insert_nonempty ..), width_pair, dist_zero_right,
    ray_norm he hJ, C.c_nonarch na]
  simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]

lemma half_wire (na : ¬C.arch) {e : Site} (he : ‖e‖ = 1) {J : ℝ} (hJ : 0 < J) (u : ℝ) :
    P.score (wire (J • e) Bool) (half u) (fun _ => 1) =
      ↑(J * Real.log 2 + excess J u) := by
  unfold wire
  rw [P.ghz_score (Finset.insert_nonempty ..), width_pair, dist_zero_right,
    ray_norm he hJ, C.c_nonarch na]
  simpa using soft_half hJ u

section Factor

variable [Finite R] [Finite X] [Finite Z]

def total (V : View Site X) (s : X → ℝ) (t : Z → ℝ) (a b c : Site) (u : ℝ)
    (T : R × X × Z → K) :=
  P.score ((rail V a).prod ((wire b R).prod (wire c Bool)))
    (pairScore (base s t) (pairScore (fun _ => 0) (half u)))
    (tmul T (tmul (fun _ => 1) (fun _ => 1)))

lemma embed_start (V : View Site X) (s : X → ℝ) (t : Z → ℝ)
    (p q : Site) (u : ℝ) (T : R × X × Z → K) :
    bill P V s t p q u (start T) = total P V s t p q q u T := by
  symm; unfold total bill
  refine P.sc_embed (fun ((i,x,z),k,b) => (((b,i,k),x),b,k,z)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,x,z⟩,k,b⟩ ⟨⟨j,y,w⟩,l,c⟩
    simp only [Prod.mk.injEq]
    tauto
  · rintro r ⟨⟨i,x,z⟩,k,b⟩ ⟨⟨j,y,w⟩,l,c⟩
    simp [rail, room, far, wire_rel, imp_and]
    tauto
  · simp [pairScore, base, fee, central, add_assoc]
  · simp [tmul, start, dia]
  · rintro ⟨⟨⟨a,i,j⟩,x⟩,b,k,z⟩ h
    simp [start, dia] at h
    rcases h with ⟨rfl,rfl,_⟩
    exact ⟨((i,x,z),j,a), rfl⟩

lemma embed_finish (V : View Site X) (s : X → ℝ) (t : Z → ℝ)
    (p q : Site) (u : ℝ) (T : R × X × Z → K) :
    bill P V s t p q u (finish T) = total P V s t q p q u T := by
  symm; unfold total bill
  refine P.sc_embed (fun ((i,x,z),k,b) => (((!b,k,i),x),b,k,z)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,x,z⟩,k,b⟩ ⟨⟨j,y,w⟩,l,c⟩
    simp only [Prod.mk.injEq]
    tauto
  · rintro r ⟨⟨i,x,z⟩,k,b⟩ ⟨⟨j,y,w⟩,l,c⟩
    simp [rail, room, far, wire_rel, imp_and]
    tauto
  · simp [pairScore, base, fee, central, add_assoc]
  · simp [tmul, finish, dia]
  · rintro ⟨⟨⟨a,i,j⟩,x⟩,b,k,z⟩ h
    simp [finish, dia] at h
    rcases h with ⟨hne,rfl,_⟩
    refine ⟨((j,x,z),i,b), ?_⟩
    cases a <;> cases b <;> first | rfl | contradiction

lemma total_eq (na : ¬C.arch) [Nonempty R] {V : View Site X} {s} (hs : V.Score s)
    (t : Z → ℝ) {e : Site} (he : ‖e‖ = 1)
    (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (u : ℝ)
    (T : R × X × Z → K) :
    total P V s t (a • e) (b • e) (c • e) u T =
      q P V s t T e a +
        ↑((a+b) * Real.log (Nat.card R) + c * Real.log 2 + excess c u) := by
  unfold total pairScore
  rw [P.sc_prod (base_ok hs t (a • e))
       ((wire_ok _ (fun _ => 0)).prod (wire_ok _ (half u))) T,
      P.sc_prod (wire_ok _ (fun _ => 0)) (wire_ok _ (half u)),
      row_wire P na R he hb, half_wire P na he hc]
  unfold q
  rw [add_assoc, ← WithBot.coe_add, ← WithBot.coe_add]
  exact congrArg (_ + ·) (congrArg _ (by ring))

end Factor


lemma map_room {S' : Type} (V : View S X) (p q c : S) (f : S → S') :
    (room (R := R) (Z := Z) V p q c).map f =
      room (V.map f) (f p) (f q) (f c) := by
  simp [room, far, View.map_prod, View.map_atom]


lemma bill_interp [Finite R] [Finite X] [Finite Z]
    (na : ¬C.arch) {V : View Site X} {s} (hs : V.Score s) (t : Z → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (p q q' : Site) (u u' : ℝ) (W : All R X Z → K) :
    bill P V s t p (a • q + b • q') (a*u + b*u') W ≤
      Price.mix a b (bill P V s t p q u W) (bill P V s t p q' u' W) := by
  let d (x : Site) := (x,x)
  have h := P.sc_interpolation (fee_ok (hs.map d) t u (p,p) (q,q') (0,0))
    (fee_ok (hs.map d) t u' _ _ _) Prod.fst Prod.snd (a • Prod.fst + b • Prod.snd) W
    ha hb (fun _ T => P.vval_joint na _ _ _ T ha hb hab)
  have eq : (a • Prod.fst + b • Prod.snd) ∘ d = id := by
    funext x; simp [d, ← add_smul, hab]
  have fees : a • fee s t u + b • fee s t u' = fee (R := R) s t (a*u + b*u') := by
    have : b = 1 - a := by linarith
    funext i
    simp [fee, central, half, this]
    split <;> ring
  simpa only [bill, map_room, View.map_map, eq, show Prod.fst ∘ d = id from rfl,
    show Prod.snd ∘ d = id from rfl, View.map_id, fees, Pi.add_apply, Pi.smul_apply,
    ← add_smul, hab, one_smul] using h

open Real Price

/-- Charging the two interpolation endpoints. -/
private lemma charge {x y : WithBot ℝ} (d B : ℝ) {J : ℝ} (hJ : 0 < J)
    (h : x + ↑((J+2*J)*d + J*log 2 + excess J (-B)) ≤ mix (3/4) (1/4)
      (y + ↑((2*J+2*J/3)*d + 2*J/3*log 2 + excess (2*J/3) B))
      (y + ↑((2*J+2*J)*d + 2*J*log 2 + excess (2*J) (-7*B)))) :
    x ≤ y + ↑(4*B^2/J : ℝ) := by
  rw [mix_add, mix_self (by norm_num), mix_pair] at h
  generalize hleft : ((J+2*J)*d + J*log 2 + excess J (-B)) = c at h
  have k := add_le_add h (le_refl (↑(-c) : WithBot ℝ))
  rw [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero,
    add_assoc, ← WithBot.coe_add] at k
  refine k.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  rw [← hleft]
  have h1 := excess_le (by positivity : 0 < 2*J/3) B
  have h2 := excess_le (by positivity : 0 < 2*J) (-7*B)
  ring_nf at h1 h2 ⊢
  linarith [excess_nonneg hJ (-B), show 0 ≤ J⁻¹ * B^2 by positivity]

variable [Finite R] [Finite X] [Finite Z]

lemma doubling [Nonempty R] (na : ¬C.arch) {V : View Site X} (hV : V.Separates) {s}
    (hs : V.Score s) {t : Z → ℝ} {T : R × X × Z → K} {B : ℝ} (mob : Mobile C t T (2*B))
    {e : Site} (he : ‖e‖ = 1) {J : ℝ} (hJ : 0 < J) :
    q P V s t T e J ≤ q P V s t T e (2*J) + ↑(4*B^2/J : ℝ) := by
  have ha : (0 : ℝ) ≤ 3/4 := by norm_num
  have hb : (0 : ℝ) ≤ 1/4 := by norm_num
  have hd : 0 < 2*J := by positivity
  have hd' : 0 < 2*J/3 := by positivity
  have h := bill_interp P na hs t ha hb (by norm_num)
    ((2*J) • e) ((2*J/3) • e) ((2*J) • e) B (-7*B) (cross T)
  rw [smul_smul, smul_smul, ← add_smul,
    show 3/4*(2*J/3)+1/4*(2*J) = J by ring,
    show 3/4*B+1/4*(-7*B) = -B by ring] at h
  have k := (((finish_face P hs _ _ _).trans (turn_center P na hV hs mob _ _)).trans h).trans
    (mix_mono ha hb (cross_center P na hV hs mob _ _) (cross_far P na hV hs _ _))
  rw [embed_finish, embed_start, embed_start, total_eq P na hs t he _ hd hJ,
    total_eq P na hs t he _ hd' hd',
    total_eq P na hs t he _ hd hd] at k
  exact charge _ B hJ k

lemma movement {V : View Site X} {s} (hs : V.Score s)
    (t : Z → ℝ) (T : R × X × Z → K) {e : Site} (he : ‖e‖ = 1) :
    Antitone (q P V s t T e) := by
  intro J H h
  have k := ((P.flux_atom (J • e) (H • e)).prod_right (V.prod (View.atom 0 Z))).score
    (base_ok hs t (J • e)) T
  rw [dist_comm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he,
    mul_one, abs_of_nonneg (sub_nonneg.mpr h)] at k
  unfold q
  refine (add_le_add k le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add, show (H-J)*log (Nat.card R) + -(H*log (Nat.card R)) =
    -(J*log (Nat.card R)) by ring]
  exact le_rfl

lemma extend (f : ℝ → WithBot ℝ) (hf : Antitone f) (B : ℝ)
    (h : ∀ J > 0, f J ≤ f (2*J) + ↑(4*B^2/J : ℝ))
    {J H : ℝ} (hJ : 0 < J) :
    f J ≤ f H + ↑(8*B^2/J : ℝ) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (H/J) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hJ] at hn
  induction n generalizing J with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (hf hn.le).trans (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (by positivity)))
  | succ n ih =>
    rw [pow_succ, mul_assoc] at hn
    refine (h J hJ).trans ((add_le_add (ih (by positivity) hn) le_rfl).trans ?_)

    rw [add_assoc, ← WithBot.coe_add, show 8*B^2/(2*J) + 4*B^2/J = 8*B^2/J by ring]

public theorem estimate : Estimate := by
  constructor
  intro K _ _ C na P R X Z _ _ _ _ V s hV hs t T B _ mob e he J H hJ h
  have m := movement P hs t T he
  exact ⟨m h, extend _ m B (fun _ => doubling P na hV hs mob he) hJ⟩

end OAI.NumberTheory.BSD.RADCOM.Stamp.Shear
