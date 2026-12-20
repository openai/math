module

public import OAI.NumberTheory.BSD.C02.Entropy.PageOps
public import OAI.NumberTheory.BSD.C02.Base

public section

namespace OAI.NumberTheory.BSD.C02.Pages

open ShaFiniteness ShaFiniteness.Stage.Obj HeckeWeil.Ent HeckeWeil.AR

variable {s : HeckeWeil.Ent.Scale}

section

variable {ι : Type} {ν : ι → ℝ} (P : Pages s ν) {A B : Reg s}

lemma cost_biSup_le {α : Type*} (S : Finset α) (X : α → P.G.Cut A) :
    P.cost (⨆ i ∈ S, X i) ≤ ∑ i ∈ S, P.cost (X i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [P.cost_bot]
  | insert i S hi ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hi]
    exact (P.cost_sup_le ..).trans (add_le_add le_rfl ih)

lemma cost_iSup_le {α : Type*} [Fintype α] (X : α → P.G.Cut A) :
    P.cost (⨆ i, X i) ≤ ∑ i, P.cost (X i) := by
  simpa using P.cost_biSup_le Finset.univ X

lemma loss_of_cover (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A)
    {v : ι} {d : ℝ}
    (h : ((P.L v d).map f).map (P.spec v d X) ≤ P.spec v d Y) :
    P.loss v d f X Y = max d 0 * gap ((P.G.map f).map X) Y := by
  rw [loss_eval, gap_eq_zero.mpr h, sub_zero]

lemma loss_lower (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A)
    (S : Finset ι) (d : ι → ℝ) (b : ℝ)
    (h : b ≤ ∑ v ∈ S, ν v * P.loss v (d v) f X Y) :
    P.cost (X ⊓ (P.G.map f).comap Y) + P.cost (Y ⊔ (P.G.map f).map X) + ↑b ≤
      P.cost X + P.cost Y :=
  (add_le_add le_rfl (WithTop.coe_le_coe.mpr h)).trans (P.loss_le ..)

lemma loss_cover (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A)
    (S : Finset ι) (d : ι → ℝ)
    (h : ∀ v ∈ S,
      ((P.L v (d v)).map f).map (P.spec v (d v) X) ≤ P.spec v (d v) Y) :
    P.cost (X ⊓ (P.G.map f).comap Y) + P.cost (Y ⊔ (P.G.map f).map X) +
        ↑(((∑ v ∈ S, ν v * d v) * gap ((P.G.map f).map X) Y : ℝ)) ≤
      P.cost X + P.cost Y := by
  apply P.loss_lower _ _ _ S d
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [P.loss_of_cover _ _ _ (h v hv), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left ..)
    (gap_nonneg ..)) (P.nonneg_ν v)

lemma cost_inf_cover (X Y : P.G.Cut A) (S : Finset ι) (d : ι → ℝ)
    (h : ∀ v ∈ S, P.spec v (d v) X ≤ P.spec v (d v) Y) :
    P.cost (X ⊓ Y) + ↑(((∑ v ∈ S, ν v * d v) * gap X Y : ℝ)) ≤ P.cost X + P.cost Y := by
  have H := P.loss_cover (Value.id _) X Y S d (fun v hv => by
    simpa [Book.map_id] using h v hv)
  simp [Book.map_id, -WithTop.coe_mul] at H
  exact le_trans (add_le_add (le_add_of_nonneg_right (P.cost_nonneg _)) le_rfl) H

lemma loss_of_bot (f : Value A B) (X : P.G.Cut B) (v d)
    (h : len ((P.G.map f).map X) = len X) :
    P.loss v d f X ⊥ = len (P.spec v d X ⊓ ((P.L v d).map f).ker) := by
  rw [Hom.len_map, gap_eq, sub_eq_self] at h
  rw [loss, spec_bot]
  change len (P.spec v d X ⊓ ((P.L v d).map f).ker) -
    max d 0 * len (X ⊓ (P.G.map f).ker) = _
  rw [h, mul_zero, sub_zero]

end

variable {K : NF} (P : Pages s K.wt) {A B : Reg s}

private lemma fiber (p : Nat.Primes) :
    ∃ S : Finset K.Pl, (∀ v ∈ S, v.1 = p) ∧ ∑ v ∈ S, K.wt v = 1 := by
  refine ⟨Finset.univ.map (Function.Embedding.sigmaMk p), ?_, ?_⟩
  · intro v hv
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hv
    rfl
  · rw [Finset.sum_map]
    exact K.sum_wt p

private lemma on_fiber (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A)
    (p : Nat.Primes) (d b : ℝ)
    (h : ∀ v : K.Pl, v.1 = p → b ≤ P.loss v d f X Y) :
    ∃ S : Finset K.Pl, (∀ v ∈ S, v.1 = p) ∧
      b ≤ ∑ v ∈ S, K.wt v * P.loss v d f X Y := by
  obtain ⟨S, hs, hw⟩ := fiber (K := K) p
  refine ⟨S, hs, ?_⟩
  rw [← one_mul b, ← hw, Finset.sum_mul]
  exact Finset.sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (h v (hs v hv)) (K.wt_pos v).le

lemma loss_prime (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A)
    (p : Nat.Primes) (d b : ℝ)
    (h : ∀ v : K.Pl, v.1 = p → b ≤ P.loss v d f X Y) :
    P.cost (X ⊓ (P.G.map f).comap Y) + P.cost (Y ⊔ (P.G.map f).map X) + ↑b ≤
      P.cost X + P.cost Y := by
  obtain ⟨S, -, hS⟩ := P.on_fiber _ _ _ _ _ _ h
  exact P.loss_lower _ _ _ S (fun _ => d) _ hS

lemma loss_prime_cover (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A)
    (p : Nat.Primes) (d : ℝ)
    (h : ∀ v : K.Pl, v.1 = p →
      ((P.L v d).map f).map (P.spec v d X) ≤ P.spec v d Y) :
    P.cost (X ⊓ (P.G.map f).comap Y) + P.cost (Y ⊔ (P.G.map f).map X) +
      ↑(max d 0 * gap ((P.G.map f).map X) Y : ℝ) ≤ P.cost X + P.cost Y :=
  P.loss_prime _ _ _ p d _ (fun v hv => (P.loss_of_cover f X Y (h v hv)).ge)

lemma cost_map_loss_prime (f : Value A B) (X : P.G.Cut B)
    (p : Nat.Primes) (d b : ℝ)
    (h : ∀ v : K.Pl, v.1 = p → b ≤ P.loss v d f X ⊥) :
    P.cost ((P.G.map f).map X) + ↑b ≤ P.cost X := by
  have h' := P.loss_prime _ _ _ _ _ _ h
  rw [bot_sup_eq, cost_bot, add_zero] at h'
  exact le_trans (add_le_add (le_add_of_nonneg_left (P.cost_nonneg _)) le_rfl) h'

lemma loss_prime_add (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A)
    (p : Nat.Primes) (d b : ℝ)
    (h : ∀ v : K.Pl, v.1 = p → b ≤ P.loss v d f X Y)
    {v : K.Pl} (hv : v.1 ≠ p) (d' : ℝ) :
    ↑(K.wt v * P.loss v d' f X Y + b : ℝ) ≤ P.cost X + P.cost Y := by
  classical
  obtain ⟨S, hS, hb⟩ := P.on_fiber _ _ _ _ _ _ h
  refine le_trans
    (le_add_of_nonneg_left (add_nonneg (P.cost_nonneg _) (P.cost_nonneg _)))
    (P.loss_lower f X Y (insert v S) (fun z => if z.1 = p then d else d') _ ?_)
  rw [Finset.sum_insert (fun h => hv (hS v h)), ite_eq_right hv]
  refine add_le_add le_rfl (hb.trans_eq ?_)
  exact Finset.sum_congr rfl (fun z hz => by rw [ite_eq_left (hS z hz)])

lemma reflect_map_eq (v : K.Pl) (f : Value A B) {X : P.G.Cut B} {Y : P.G.Cut A}
    (hx : P.cost X ≠ ⊤) (hy : P.cost Y ≠ ⊤)
    (h : ∀ d, 0 < d →
      ((P.L v d).map f).map (P.spec v d X) = P.spec v d Y) :
    (P.G.map f).map X = Y := by
  refine eq_of_len
    (P.reflect_map_le (K.wt_pos v) _ hx hy (fun d hd => (h d hd).le)) ?_
  have hm := len_mono (P.map_spec_le v 1 f X)
  simpa [h 1 one_pos, len_spec] using hm

open Filter

private lemma slope {r r' b : ℝ} (h : ∀ᶠ d in atTop, d * r ≤ d * r' + b) : r ≤ r' := by
  by_contra! hnr
  obtain ⟨d, hd, hd'⟩ := (h.and (eventually_gt_atTop (b / (r-r')))).exists
  rw [div_lt_iff₀ (sub_pos.mpr hnr), mul_sub, lt_sub_iff_add_lt'] at hd'
  exact hd.not_gt hd'

lemma reflect_len_map_lower (v : K.Pl) (f : Value A B) (X : P.G.Cut B) {r : ℝ} (b : ℝ)
    (h : ∀ᶠ d in atTop, d * r ≤ len (((P.L v d).map f).map (P.spec v d X)) + b) :
    r ≤ len ((P.G.map f).map X) := by
  apply slope (b := b)
  filter_upwards [h, eventually_ge_atTop 0] with d hd hd'
  have hm := len_mono (P.map_spec_le v d f X)
  rw [len_spec, max_eq_left hd'] at hm
  exact hd.trans (add_le_add hm le_rfl)

lemma reflect_len_map_upper (v : K.Pl) (f : Value A B) {X : P.G.Cut B} (hx : P.cost X ≠ ⊤) {r : ℝ}
    (h : ∀ᶠ d in atTop, len (((P.L v d).map f).map (P.spec v d X)) ≤ d * r) :
    len ((P.G.map f).map X) ≤ r := by
  lift P.cost X to ℝ using hx with x hx'
  apply slope (b := x / K.wt v)
  filter_upwards [h, eventually_ge_atTop 0] with d hd hd'
  refine le_trans ?_ (add_le_add hd le_rfl)
  simpa [gap_eq, max_eq_left hd'] using P.map_gap d (K.wt_pos v) f hx'.ge
    (show P.cost (⊥ : P.G.Cut A) ≤ (↑(0 : ℝ) : WithTop ℝ) by simp [cost_bot])

end OAI.NumberTheory.BSD.C02.Pages
