module

public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Script
import OAI.Geometry.Langlands.EF.Shrink.Estimate.Charge
import OAI.Geometry.Langlands.EF.Shrink.Estimate.Stats
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The optimization cycle

Compose spectral progress. Four steps give a strict contraction in
the product of arc-count and energy allowances. Reset returns to a
fixed degree with bounded product multiplier. Start with repacking,
creating the tail penalty strength needed by the rest of the path.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

section
/-!
## Resource bounds and making stages

Product of record counts charges bits linear in volume *with coefficient
independent of the polynomial degrees*. Larger fixed costs are absorbed
by waiting for large enough scale.
-/

variable {d k d' s : ℕ} (S : Shape d k d' s) {G : Base d k}

theorem events_bound (G : Base d k) :
    Fintype.card (S.pat.events.Obj G) ≤ s * Fintype.card G.OldArc := by
  classical
  have : Fintype.card (S.pat.events.Obj G) ≤ Fintype.card (S.pat.Dem G) :=
    Fintype.card_le_of_surjective Sigma.fst (fun t => ⟨⟨t, Classical.ofNonempty⟩,rfl⟩)
  rwa [Fintype.card_congr (S.chain G), Fintype.card_prod, Fintype.card_fin, mul_comm] at this

private theorem growth (n B : ℕ) : (n+2)^B ≤ 2^(n+(B+1)^2) := by
  rcases Nat.eq_zero_or_pos B with rfl | hb
  · rw [pow_zero]
    exact Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ ((n/B + 1)*(B+1))^B := by
      apply Nat.pow_le_pow_left
      rw [mul_add, mul_one, add_mul, one_mul, mul_comm _ B]
      have := Nat.mod_add_div n B
      have := Nat.mod_lt n hb
      generalize n / B = q at *
      omega
    _ ≤ (2^(n/B)*2^B)^B := Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.lt_two_pow_self) (Nat.lt_two_pow_self)) _
    _ ≤ _ := by
      rw [← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by linarith [Nat.div_mul_le_self n B])

open Finset

private theorem resources {r : S.Rules} {C B N : ℕ}
    (hok : S.RulesOK r C B) (x : G.OldArc → ℕ)
    (hb : (s+1+C*s)*(∑ a, x a) + Fintype.card (S.pat.events.Obj G)*(B+1)^2 ≤ N) :
    Nat.card (S.Recs r x) ≤ 2^N ∧
      ∀ i : S.Recs r x, (s+1)*(∑ a, x a) + S.width i ≤ N := by
  classical
  let m := fun t => ∑ e, S.demand x t e
  have hm : ∑ t, m t = s * ∑ a, x a :=
    (S.demand_sum x id).trans (smul_eq_mul ..)
  constructor
  · rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    calc
      _ ≤ ∏ t, 2 ^ (m t + (B+1)^2) := by
        refine prod_le_prod fun t _ => ?_
        rw [Fintype.card_fin]
        exact ((hok _).card _).trans (growth _ _)
      _ ≤ _ := by
        rw [prod_pow_eq_pow_sum, sum_add_distrib, hm, sum_const, card_univ, smul_eq_mul]
        exact Nat.pow_le_pow_right (by decide) ((Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (show s ≤ s+1+C*s by omega)) _).trans hb)
  · intro i
    have hw : S.width i ≤ ∑ t, (C * m t + (B+1)^2) := by
      unfold Shape.width
      rw [Fintype.sum_sigma]
      exact sum_le_sum (fun t _ => ((hok _).width _ (i t)).trans
        (Nat.add_le_add le_rfl (by linarith [Nat.zero_le (B*B)])))
    rw [sum_add_distrib, ← mul_sum, hm, sum_const, card_univ, smul_eq_mul] at hw
    exact le_trans (Nat.add_le_add le_rfl hw) (le_trans (le_of_eq (by ring)) hb)

/-- Introduce a single stage path from rules satisfying improvement. -/
theorem stage (hd : 0 < d) (hd' : 0 < d')
    {src tgt : Box} {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (C : ℕ)
    (h : ∀ M : ℕ, 0 < M → ∃ (B : ℕ) (r : S.Rules),
        S.RulesOK r C B ∧ Improves src tgt S θ r (η*M) B) :
    Path d d' src tgt := by
  let R := max (max src.a src.e) 0
  have ha : src.a ≤ R := le_trans (le_max_left ..) (le_max_left ..)
  have he : src.e ≤ R := le_trans (le_max_right ..) (le_max_left ..)
  have hr : 0 ≤ R := le_max_right ..
  let Z : ℕ := s+1+C*s
  obtain ⟨D, hD⟩ := exists_nat_gt (max ((Z+s:ℝ)*R) (max η⁻¹ C))
  rw [max_lt_iff, max_lt_iff] at hD
  obtain ⟨hDR,hDη,hDC⟩ := hD
  have hDC' : C < D := by exact_mod_cast hDC
  have hd0 : 0 < D := by omega
  refine .single ⟨hd, hd', k, s, S, θ, hθ, D, hd0, fun M hM => ?_⟩
  obtain ⟨B,r,hok,himp⟩ := h M hM
  let B' := (B+1)^2
  have hBB : B < B' := by dsimp [B']; linarith [Nat.zero_le (B*B)]
  have hb0 : (0:ℝ) < B' := by exact_mod_cast (show 0 < B' by omega)
  refine ⟨B', by omega, r, hok.mono hDC'.le hBB.le, ?_, ?_⟩
  · intro A U hA hU G x hx
    have hu := hb0.trans_le hU
    apply resources S hok
    apply Nat.le_floor
    have hevents : (Fintype.card (S.pat.events.Obj G) : ℝ) ≤ s*(R*A) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx.card hA.le ha) (by positivity))
      exact_mod_cast events_bound S G
    change ((↑(Z*(∑ a, x a)+_ * B') : ℝ)) ≤ _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum]
    calc
      _ ≤ Z*(R*A*U) + s*(R*A)*U := add_le_add
        (mul_le_mul_of_nonneg_left (hx.volume hA.le hu ha he) (by positivity))
        (mul_le_mul hevents hU hb0.le (by positivity))
      _ = (((Z:ℝ)+s)*R)*A*U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDR.le hA.le) hu.le
  · intro A U hA hU G x hx hw i hi
    apply himp A U hA ((Nat.cast_le.mpr hBB.le).trans hU) G x hx hw i
    refine hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      hA.le) (hb0.le.trans hU))
    rw [div_eq_mul_inv, mul_comm η]
    exact mul_le_mul_of_nonneg_left
      (by simpa using one_div_le_one_div_of_le (by positivity) hDη.le)
      (by positivity)

end

section
/-!
## Repacking stage

Energy controlled by number of copies. Obtain stronger estimate
for spill, via unmarked copy-sum lemma for shear and the geometry that
marked events don't bundle multiple demands.
-/

open Finset
open scoped Classical

variable {d k d' : ℕ} (S : Shape d k d' 1) {G : Base d k}

private theorem old_sum (f : G.OldArc → ℝ) :
    ∑ p, f p = ∑ a : G.Arc, ∑ c, f (G.copy a c) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem fiber (x : G.OldArc → ℕ)
    (g : S.pat.events.Obj G → G.Arc)
    (along : ∀ t e, G.base (S.chain G ⟨t,e⟩).1 = g t)
    (a : G.Arc) (f : ℕ → ℝ) :
    ∑ t with g t = a, ∑ e, f (S.demand x t e) = ∑ c, f (x (G.copy a c)) := by
  let F : G.OldArc × Fin 1 → ℝ := fun p =>
    if G.base p.1 = a then f (x p.1) else 0
  calc
    _ = ∑ e, F (S.chain G e) := by
      rw [Fintype.sum_sigma, sum_filter]
      refine sum_congr rfl fun t _ => ?_
      simp only [F, along]
      split_ifs <;> simp [Shape.demand]
    _ = ∑ p, F p := (S.chain G).sum_comp _
    _ = _ := by
      rw [Fintype.sum_prod_type, old_sum, sum_eq_single a]
      · simp [F]
      · intro a' _ ha
        simp [F, ha]
      · simp

private theorem cells (hs : S.Repacking) (x : G.OldArc → ℕ)
    {h T : ℝ} (ht : 2*(h*2^k)^2 ≤ T)
    (hw : Warm h G.mark (fun v i c => x ((v,c),i))) :
    (∑ t, volume (S.demand x t) ^ 2) ≤ 2^k * energy x ∧
    (∑ t, excess T (volume (S.demand x t) ^ 2)) ≤ 5 * energy x := by
  choose g along marked using hs.along G
  have ht0 : 0 ≤ T := le_trans (by positivity) ht
  let z := fun t => volume (S.demand x t) ^ 2
  let xc := fun a c => x (G.copy a c)
  have hx : energy x = ∑ a, energy (xc a) :=
    old_sum (fun p => (x p : ℝ)^2)
  have hcoarse (a) : ∑ t with g t = a, z t ≤ volume (xc a)^2 := by
    change _ ≤ (∑ c, (x (G.copy a c) : ℝ))^2
    rw [← fiber S x g along a Nat.cast]
    exact sum_sq_le_sq_sum_of_nonneg (fun _ _ => volume_nonneg _)
  constructor
  · change ∑ t, z t ≤ _
    rw [← sum_fiberwise univ g z, hx, mul_sum]
    refine sum_le_sum fun a _ => (hcoarse a).trans ?_
    simpa only [card_copies, Nat.cast_pow, Nat.cast_ofNat] using volume_sq_le (xc a)
  · let f := fun a => if G.mark a.1 then 0 else excess T (volume (xc a)^2)
    have hf : ∑ a, f a ≤ 4 * energy x := by
      rw [hx, Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact hw.spill ht
    calc
      _ ≤ ∑ a, (energy (xc a) + f a) := by
        change ∑ t, excess T (z t) ≤ _
        rw [← sum_fiberwise univ g]
        refine sum_le_sum fun a _ => ?_
        unfold f
        split
        · rename_i ha
          rw [add_zero]
          change _ ≤ ∑ c, (x (G.copy a c) : ℝ)^2
          rw [← fiber S x g along a (fun n => (n:ℝ)^2)]
          refine sum_le_sum fun t ht' => ?_
          obtain rfl := (mem_filter.mp ht').2
          have := marked t ha
          let : Unique (S.pat.kind t).Dem :=
            ⟨⟨Classical.ofNonempty⟩, fun _ => Subsingleton.elim ..⟩
          simp only [z, volume, Fintype.sum_unique]
          exact excess_le_iff.mpr ⟨le_add_of_nonneg_right ht0, sq_nonneg _⟩
        · refine le_trans ?_ (le_add_of_nonneg_left (energy_nonneg _))
          exact sum_excess_le _ _ (fun _ => sq_nonneg _) ht0 (excess_nonneg ..)
            ((hcoarse a).trans (le_excess ..))
      _ ≤ _ := by
        rw [sum_add_distrib, ← hx]
        linarith only [hf]

private theorem few (hs : S.Repacking) (hd' : d' = 8*d) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {A U : ℝ}, 0 < A → 0 < U →
      ∀ (G : Base d k) (x : G.OldArc → ℕ), Box.base.Good A U x →
        Warm (θ*U) G.mark (fun v i c => x ((v,c),i)) →
        (Fintype.card (S.NewArc G) : ℝ) ≤ (16/2^k)*A := by
  obtain ⟨C,hC⟩ := hs.bound
  let θ : ℝ := C*d+1
  refine ⟨θ, by unfold θ; positivity, ?_⟩
  intro A U hA hU G x hx hw
  let m := (Fintype.card {v // G.mark v = true} : ℝ)
  let old := (Fintype.card G.V : ℝ)
  let new := (Fintype.card (S.New G) : ℝ)
  have hmarked : m*(θ*U*2^k) ≤ volume x := by
    unfold m volume
    rw [Fintype.card_subtype, old_sum, Fintype.sum_prod_type]
    exact hw.marked
  have hm : C*m*2^k*d ≤ A := by
    apply le_of_mul_le_mul_right _ hU
    calc
      _ = m*((C*d)*U*2^k) := by ring
      _ ≤ m*(θ*U*2^k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) hU.le) (by positivity))
        (by unfold m; positivity)
      _ ≤ _ := hmarked.trans (hx.volume_base hA.le hU)
  have ho : old*2^k*d ≤ A := by
    have := (Box.base_good.mp hx).1
    rwa [Fintype.card_prod, Fintype.card_prod, card_copies, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have hn : new ≤ old + C*m := by
    unfold new old m
    exact_mod_cast hC G
  have hn' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
    (by positivity : (0:ℝ) ≤ 2^k)) (Nat.cast_nonneg d)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  change new*d'*2^k ≤ _
  have : (d' : ℝ) = 8*d := by exact_mod_cast hd'
  rw [this]
  linarith only [ho,hm,hn']

private theorem repack_rules (hs : S.Repacking) :
    ∃ r : S.Rules, S.RulesOK r 1 0 ∧
      ∀ {G : Base d k} {x : G.OldArc → ℕ} (i : S.Recs r x) (b : Bool)
        (f : ℝ → ℝ), f 0 = 0 →
        ∑ a, f (S.outWidth i b a) = ∑ t, f (volume (S.demand x t)) := by
  choose r hok hw using fun j =>
    Tile.Rule.bundle (t := S.pat.tile j) Classical.ofNonempty
      (fun _ => (hs.bundle j).single.allEq ..)
      (fun d b => (hs.bundle j).parallel d _ b)
  refine ⟨r, hok, ?_⟩
  intro G x i b f hf
  rw [S.outWidth_sum i b (fun n => f n) (by simpa using hf)]
  refine sum_congr rfl fun t _ => ?_
  have ht : (S.pat.kind t).Bundle := hs.bundle _
  have := ht.single
  have : Nonempty ((S.pat.kind t).Kept b) := ⟨⟨Classical.ofNonempty, ht.retain ..⟩⟩
  let : Unique ((S.pat.kind t).Kept b) := ⟨⟨Classical.ofNonempty⟩, fun _ => Subsingleton.elim ..⟩
  rw [Fintype.sum_unique, volume, ← Nat.cast_sum]
  exact congrArg (fun n : ℕ => f n) (hw _ _ (i t) _)

private theorem repack (hs : S.Repacking) (hd : 0 < d) (hd' : d' = 8*d)
    {c : ℝ} (hc : 0 ≤ c) (hk : c*5 ≤ 2^k) :
    ∃ T : ℝ, 0 < T ∧ Path d d' Box.base ⟨16/2^k,2*2^k,T,c,hc⟩ := by
  obtain ⟨θ,hθ,hfew⟩ := few S hs hd'
  obtain ⟨r, hok, hr⟩ := repack_rules S hs
  let T := 2*(θ*2^k)^2
  have ht : 0 < T := by unfold T; positivity
  refine ⟨T, ht, stage S hd (by omega) hθ zero_lt_one 1
    (fun _ _ => ⟨1, r, hok.mono le_rfl zero_le_one, ?_⟩)⟩
  intro A U hA hU G x hx hw i _ b _
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  refine ⟨hfew hA hu G x hx hw, ?_⟩
  obtain ⟨he,hs'⟩ := cells S hs x (T := T*U^2) (by unfold T; exact le_of_eq (by ring)) hw
  change score T c U (S.outWidth i b) ≤ 2*2^k*A*U^2
  have hz : excess (T*U^2) (0^2) = 0 := by
    rw [excess, max_eq_right (sub_nonpos.mpr _)]
    norm_num; positivity
  unfold score energy spill
  rw [hr i b (· ^ 2) (by norm_num), hr i b (fun z => excess _ (z^2)) hz]
  calc
    _ ≤ 2^k * energy x + c*(5 * energy x) :=
      add_le_add he (mul_le_mul_of_nonneg_left hs' hc)
    _ ≤ 2^k * energy x + 2^k * energy x := by
      rw [← mul_assoc c]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (energy_nonneg _))
    _ ≤ _ := by
      rw [← two_mul, ← mul_assoc, mul_assoc (2 * _) A]
      exact mul_le_mul_of_nonneg_left (Box.base_good.mp hx).2 (by positivity)

end

section
/-! ## Spectral stages

Apply the charge estimate to fine-energy rules. -/

open Finset

variable (t : Tile)

@[expose] public def held (y : t.Sup → ℕ) : ℝ := ∑ e, t.prob e * (y e : ℝ)^2

public theorem held_le (y : t.Sup → ℕ) : held t y ≤ energy y :=
  sum_le_sum fun _ _ => mul_le_of_le_one_left (sq_nonneg _) (t.prob_le_one _)

private theorem kept_sum (b : Bool) (f : t.Sup → ℝ) :
    ∑ e : t.Kept b, f e.val = ∑ e, if t.keep b e then f e else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (fun _ => by simp) _).symm

theorem held_eq (y : t.Sup → ℕ) :
    held t y = (∑ b : Bool, ∑ e : t.Kept b, (y e.val : ℝ)^2) / 2 := by
  rw [sum_congr rfl (fun b _ => kept_sum t b (fun e => (y e : ℝ)^2))]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun e _ => ?_
  unfold Tile.prob
  rw [div_mul_eq_mul_div, sum_mul]
  simp

variable {t}

@[expose] public def cost (M : ℕ) {x} (s : t.Stamp x) : ℝ := ((s.p:ℝ) + s.n)/M

@[expose] public def Fine (ρ : ℝ) (C M B : ℕ) {x} (s : t.Stamp x) : Prop :=
  held t s.y ≤ 1.0004 * (ρ * energy x) + C * cost M s ^ 2 + B

public theorem Fine.mono {ρ : ℝ} {C C' M B B' : ℕ} {x} {s : t.Stamp x}
    (h : Fine ρ C M B s) (hc : C ≤ C') (hb : B ≤ B') :
    Fine ρ C' M B' s :=
  le_trans h (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc) (sq_nonneg _))) (Nat.cast_le.mpr hb))

theorem charge_rule {ρ : ℝ} {C M B : ℕ} {r : t.Rule} {x i}
    (hcard : Fintype.card t.Dem ≤ C) (hok : r.OK C B)
    (hf : Fine ρ C M B (r.stamp x i)) :
    Charge ρ C B x (r.stamp x i).y (held t (r.stamp x i).y) (cost M (r.stamp x i)) where
  cost := by unfold Estimate.cost; positivity
  card := by exact_mod_cast hcard
  coarse := held_le ..
  volume := by unfold volume; exact_mod_cast hok.width x i
  fine := hf

/-- Spectral tile rule. Structural width and energy coefficients uniform
in rule precision. -/
@[expose] public def BlockAPI (W : Distances) : Prop :=
  ∀ (t : Tile) (ρ : ℝ), 0 < ρ → t.Spectral W ρ →
  ∃ C : ℕ, ∀ M : ℕ, 0 < M →
    ∃ (B : ℕ) (r : t.Rule), r.OK C B ∧ ∀ x i, Fine ρ C M B (r.stamp x i)

variable {d k d' s : ℕ} (S : Shape d k d' s) {G : Base d k}
  {r : S.Rules} {x : G.OldArc → ℕ} (i : S.Recs r x)

private theorem demand_score (x : G.OldArc → ℕ) (T c U : ℝ) :
    ∑ t, score T c U (S.demand x t) = s * score T c U x := by
  unfold score energy spill
  rw [sum_add_distrib, ← mul_sum, S.demand_sum x (fun n => (n:ℝ)^2),
    S.demand_sum x (fun n => excess _ ((n:ℝ)^2)), nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem out_energy (b : Bool) (hb : ∀ b', S.saved i b ≤ S.saved i b') :
    energy (S.outWidth i b) ≤ ∑ t, held _ (S.stamp i t).y := by
  have he : energy (S.outWidth i b) = S.saved i b := by
    rw [energy, ← S.outWidth_sum_sq]
    push_cast; rfl
  simp_rw [held_eq]
  rw [← sum_div, sum_comm, le_div_iff₀ (by norm_num), he]
  calc
    _ = ∑ _ : Bool, (S.saved i b : ℝ) := by rw [mul_comm]; simp
    _ ≤ _ := sum_le_sum fun b' _ => by
      refine (Nat.cast_le.mpr (hb b')).trans ?_
      simp [Shape.saved]

private theorem out_spill (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    spill t (S.outWidth i b) ≤ ∑ e, spill t (S.stamp i e).y := by
  rw [spill, S.outWidth_sum i b (fun n => excess t ((n:ℝ)^2)) (by simp [excess, ht])]
  refine sum_le_sum fun e _ => ?_
  rw [kept_sum _ b (fun a => excess t (((S.stamp i e).y a:ℝ)^2))]
  refine sum_le_sum fun _ _ => ?_
  split
  · exact le_rfl
  · exact excess_nonneg ..

private theorem cost_le {M : ℕ} (hM : 0 < M) {η A U : ℝ}
    (hi : (S.p i : ℝ) + S.n i ≤ η*M*A*U) :
    ∑ t, cost M (S.stamp i t) ≤ η*A*U := by
  unfold cost
  rw [← sum_div, sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    div_le_iff₀ (by positivity)]
  exact hi.trans (le_of_eq (by ring))

variable {W : Distances} {σ ρ : ℝ}

private theorem finite_max {ι : Type} [Fintype ι] (f : ι → ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ j, f j ≤ C :=
  ⟨univ.sup f + 1, Nat.succ_pos _, fun j => (le_sup (f := f) (mem_univ j)).trans
    (Nat.le_succ _)⟩

private theorem rules (h : BlockAPI W) (hr : 0 < ρ) (hs : S.Spectral W ρ) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, 0 < M →
      ∃ (B : ℕ) (r : S.Rules), S.RulesOK r C B ∧
      ∀ (G : Base d k) (x : G.OldArc → ℕ) (i : S.Recs r x) t,
        Charge ρ C B (S.demand x t) (S.stamp i t).y (held _ (S.stamp i t).y)
          (cost M (S.stamp i t)) := by
  choose c hc using fun j => h _ _ hr (hs j)
  obtain ⟨C,hC,hcc⟩ := finite_max (fun j => max (c j) (Fintype.card (S.pat.tile j).Dem))
  simp only [max_le_iff] at hcc
  refine ⟨C,hC,fun M hM => ?_⟩
  choose b r hok hf using fun j => hc j M hM
  obtain ⟨B,_,hb⟩ := finite_max b
  have hr : S.RulesOK r C B := fun j => (hok j).mono (hcc j).1 (hb j)
  exact ⟨B,r,hr,fun _ _ i t => charge_rule (hcc _).2 (hr _)
    ((hf _ _ (i t)).mono (hcc _).1 (hb _))⟩

/-- A path with specified multiplicative changes in arc count and score,
accepting an arbitrary final spill penalty. -/
structure Progress (d d' : ℕ) (σ β : ℝ) : Prop where
  pos : 0 < σ
  pos' : 0 < β
  path (c' : ℝ) (hc' : 0 ≤ c') :
    ∃ (c : ℝ) (hc : 0 ≤ c), ∀ (a e T : ℝ), 0 < a → 0 < e → 0 < T →
      ∃ T' : ℝ, 0 < T' ∧ Path d d' ⟨a,e,T,c,hc⟩ ⟨σ*a,β*e,T',c',hc'⟩

theorem spectral (h : BlockAPI W) (hd : 0 < d) (hd' : 0 < d')
    (hσ : 0 < σ) (hr : 0 < ρ) (hs : S.Spectral W ρ)
    (cards : ∀ G, (Fintype.card (S.NewArc G) : ℝ) ≤ σ * Fintype.card G.OldArc) :
    Progress d d' σ (1.001*ρ*s) := by
  obtain ⟨C,hC,h⟩ := rules S h hr hs
  have := S.s_pos
  refine ⟨hσ, by positivity, fun c' hc' => ?_⟩
  obtain ⟨c,hc,hf⟩ := charges hr (Nat.cast_pos.mpr hC) hc'
  refine ⟨c,hc,fun a e T ha he ht => ?_⟩
  obtain ⟨T',η,ht',hη,hf⟩ := hf T (s*e) (s*a) ht (by positivity) (by positivity)
  refine ⟨T',ht', stage S hd hd' zero_lt_one hη C (fun M hM => ?_)⟩
  obtain ⟨B,r,hok,hr⟩ := h M hM
  obtain ⟨U₀,hf⟩ := hf B (by positivity)
  refine ⟨max B ⌈U₀⌉₊, r, hok.mono le_rfl (le_max_left ..), ?_⟩
  intro A U hA hU G x hx _ i hi b hb
  constructor
  · change _ ≤ σ*a*A
    rw [mul_assoc]
    exact (cards G).trans (mul_le_mul_of_nonneg_left hx.1 hσ.le)
  · change score T' c' U _ ≤ 1.001*ρ*s*e*A*U^2
    refine le_trans (add_le_add (out_energy S i b hb)
      (mul_le_mul_of_nonneg_left (out_spill S i b (by positivity)) hc')) ?_
    have hu := (Nat.le_ceil U₀).trans ((Nat.cast_le.mpr (le_max_right ..)).trans hU)
    rw [mul_assoc _ (s:ℝ) e]
    refine hf A U hA hu _ _ _ _ (hr G x i) ?_ (cost_le S i hM hi) ?_
    · rw [mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.1 (by positivity))
      exact_mod_cast events_bound S G
    · rw [demand_score, mul_assoc (s:ℝ) e, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx.2 (by positivity)

end

/-! ## The cycle -/

private theorem progress_trans {d d' d'' : ℕ} {σ β σ' β' : ℝ}
    (h : Progress d d' σ β) (h' : Progress d' d'' σ' β') :
    Progress d d'' (σ'*σ) (β'*β) := by
  refine ⟨mul_pos h'.pos h.pos, mul_pos h'.pos' h.pos', fun c'' hc'' => ?_⟩
  obtain ⟨c',hc',f'⟩ := h'.path c'' hc''
  obtain ⟨c,hc,f⟩ := h.path c' hc'
  refine ⟨c,hc,fun a e T ha he ht => ?_⟩
  obtain ⟨T',ht',p⟩ := f _ _ _ ha he ht
  obtain ⟨T'',ht'',q⟩ := f' _ _ _ (mul_pos h.pos ha) (mul_pos h.pos' he) ht'
  refine ⟨T'',ht'',?_⟩
  rw [mul_assoc, mul_assoc]
  exact p.trans q

variable {W : Distances}

private theorem contraction (h : ShapeAPI W) (w : BlockAPI W) (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ σ β : ℝ, Progress (2^n) (2^m) σ β ∧
      σ*β = 1.001*0.998 := by
  obtain ⟨S,hs,hg⟩ := h.four n
  refine ⟨20+n+(n+4), by omega, 2^20, _,
    spectral S w (by positivity) (by positivity) (by positivity) (by positivity) hs ?_,
    by norm_num⟩
  intro G
  rw [Fintype.card_prod, Fintype.card_fin, hg, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, card_copies]
  push_cast
  rw [pow_add, pow_add]
  exact le_of_eq (by ring)

private theorem resetting (h : ShapeAPI W) (w : BlockAPI W) :
    ∃ N : ℕ, 4 ≤ N ∧ ∃ Z : ℝ, 0 < Z ∧
      ∀ n : ℕ, 1 ≤ n → ∃ σ β : ℝ, Progress (2^n) (2^N) σ β ∧ σ*β = Z := by
  obtain ⟨N,hN,C,hC,f⟩ := h.reset
  have : 0 < C := zero_lt_one.trans_le hC
  refine ⟨N,hN,2^N * 1.001 * C * 3, by positivity, fun n hn => ?_⟩
  obtain ⟨S,hs,hg⟩ := f n hn
  refine ⟨2^N/2^n, _, spectral S w (by positivity) (by positivity) (by positivity)
    (by positivity) hs ?_, ?_⟩
  · intro G
    rw [Fintype.card_prod, Fintype.card_fin, hg]
    conv_rhs => rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    apply le_of_eq
    field_simp
  · push_cast
    field_simp

private theorem amplify (h : ShapeAPI W) (w : BlockAPI W) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, 4 ≤ N ∧ ∃ σ β : ℝ, Progress (2^(3+N)) (2^N) σ β ∧
      σ*β ≤ δ := by
  obtain ⟨N,hN,Z,hZ,f⟩ := resetting h w
  have iterate (i : ℕ) (n : ℕ) (hn : 1 ≤ n) :
      ∃ σ β : ℝ, Progress (2^n) (2^N) σ β ∧ σ*β = Z*(1.001*0.998)^i := by
    induction i generalizing n with
    | zero => simpa using f n hn
    | succ i ih =>
      obtain ⟨m,hm,σ,β,p,hp⟩ := contraction h w n
      obtain ⟨σ',β',q,hq⟩ := ih m hm
      refine ⟨_,_,progress_trans p q, ?_⟩
      rw [mul_mul_mul_comm, hp, hq, pow_succ, mul_assoc]
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (div_pos hδ hZ)
    (show (1.001:ℝ)*0.998 < 1 by norm_num)
  obtain ⟨σ,β,p,hp⟩ := iterate i (3+N) (by omega)
  exact ⟨N,hN,σ,β,p, hp.trans_le ((lt_div_iff₀' hZ).mp hi).le⟩

private theorem close {D : ℕ} (hd : 16 ≤ D)
    {b : Box} (p : Path D D Box.base b)
    (ha : 0 < b.a) (ha' : b.a ≤ 1/2^21) (he : b.a*b.e ≤ (1/2^21)^2) :
    Nonempty Script := by
  let u := (1/2^21)/b.a
  have hu : 1 ≤ u := (le_div_iff₀ ha).mpr (by simpa using ha')
  have hf : b.a*u = 1/2^21 := mul_div_cancel₀ _ ha.ne'
  have he' : b.e ≤ b.a*u^2 := by
    apply le_of_mul_le_mul_left _ ha
    rwa [← mul_assoc, ← sq, ← mul_pow, hf]
  refine ⟨D,hd,b.a,u,ha,hu,hf,b,p,?_⟩
  intro ι _ A U hA _ x hx
  rw [Box.base_good]
  refine ⟨hx.1, hx.energy.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' hA.le) (sq_nonneg U)).trans
    (le_of_eq (by ring))

/-- Optimization script exists given shapes and spectral blocks. -/
public theorem script (h : ShapeAPI W) (w : BlockAPI W) : Nonempty Script := by
  let r : ℝ := 1/2^21
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨N,hN,σ,β,p,hsmall⟩ := amplify h w (r^2/32) (by positivity)
  obtain ⟨c,hc,f⟩ := p.path 0 le_rfl
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max (c*5) (σ*16/r))
    (show (1:ℝ) < 2 by norm_num)
  obtain ⟨hc',hk'⟩ := max_le_iff.mp hk.le
  obtain ⟨S,hs⟩ := h.repack N k
  obtain ⟨T,ht,p₀⟩ := repack S hs (by positivity) (by rw [pow_add]; rfl) hc hc'
  obtain ⟨T',_,q⟩ := f (16/2^k) (2*2^k) T (by positivity) (by positivity) ht
  have hd : 16 ≤ 2^N := Nat.pow_le_pow_right (by decide : 0 < 2) hN
  refine close hd (p₀.trans q) (mul_pos p.pos (by positivity)) ?_ ?_
  · change σ*(16/2^k) ≤ r
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' hr).mp hk'
  · change σ*(16/2^k)*(β*(2*2^k)) ≤ r^2
    have : (16/(2:ℝ)^k)*(2*2^k) = 32 := by field_simp; norm_num
    rw [mul_mul_mul_comm, this]
    exact (le_div_iff₀ (by norm_num)).mp hsmall

end OAI.Geometry.Langlands.EF.Shrink.Estimate
