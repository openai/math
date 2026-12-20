module
public import OAI.NumberTheory.BSD.C02.Rot.Inside.Spec
import OAI.NumberTheory.BSD.C02.Rot.Extract.Power
import Mathlib.Combinatorics.Hall.Finite

/-!
# Rotation invariance by finite concentration
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Extract
open Inside Transcendence.Tensor RankCircuits HeckeWeil.T Function
open scoped Classical BigOperators

/-! ## A finite net, coupling with right multiplication -/

abbrev Turn := Base ≃ₗᵢ[ℝ] Base

def Near (ε : ℝ) (u v : Turn) : Prop :=
  ∀ x, dist (u x) (v x) ≤ ε * ‖x‖

def Packing (ε : ℝ) {A : Type} (p : A → Turn) : Prop :=
  ∀ a b, Near ε (p a) (p b) → a = b

def sizes (ε : ℝ) : Set ℕ :=
  {k | ∃ (A : Type) (_ : Fintype A) (p : A → Turn), Packing ε p ∧ k = Fintype.card A}

lemma sizes_bound {ε : ℝ} (he : 0 < ε) : BddAbove (sizes ε) := by
  let op (p : Turn) : Base →L[ℝ] Base := p.toContinuousLinearEquiv
  obtain ⟨s,-,sf,hs⟩ :=
    (isCompact_closedBall (0 : Base →L[ℝ] Base) 1).finite_cover_balls (half_pos he)
  let := sf.fintype
  refine ⟨Fintype.card s, ?_⟩
  rintro k ⟨A, _, p, hp, rfl⟩
  have ball a : op (p a) ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    change ‖p a x‖ ≤ _
    simp
  choose f hf using show ∀ a, ∃ y : s, dist (op (p a)) y < ε/2 by
    intro a
    obtain ⟨y,h⟩ := Set.mem_iUnion.mp (hs (ball a))
    obtain ⟨ys,hy⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨y,ys⟩,hy⟩
  refine Fintype.card_le_of_injective f (fun a b h => hp a b (fun x => ?_))
  rw [dist_eq_norm]
  have t : ‖op (p a) - op (p b)‖ ≤ ε := by
    rw [← dist_eq_norm]
    have hb := hf b
    rw [← h] at hb
    linarith only [dist_triangle_right (op (p a)) (op (p b)) (f a), hf a, hb]
  exact ((op (p a) - op (p b)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right t (norm_nonneg _))

structure Net (ε : ℝ) where
  A : Type
  [finite : Fintype A]
  [ne : Nonempty A]
  turn : A → Turn
  couple (r : Turn) : ∃ e : Equiv.Perm A,
    ∀ a, Near ε (r.trans (turn a)) (turn (e a))

attribute [instance] Net.finite Net.ne

lemma net {ε : ℝ} (he : 0 < ε) : Nonempty (Net ε) := by
  have h₁ : 1 ∈ sizes ε :=
    ⟨Unit, inferInstance, fun _ => .refl .., fun _ _ _ => rfl, by simp⟩
  obtain ⟨A,_,p,hp,max⟩ := Nat.sSup_mem ⟨_,h₁⟩ (sizes_bound he)
  have mx {n} (hn : n ∈ sizes ε) : n ≤ Fintype.card A :=
    max ▸ le_csSup (sizes_bound he) hn
  have : Nonempty A := Fintype.card_pos_iff.mp (mx h₁)
  refine ⟨⟨A,p, fun r => ?_⟩⟩
  let q a := r.trans (p a)
  let t a := Finset.univ.filter (fun b => Near ε (q a) (p b))
  suffices ∀ s : Finset A, s.card ≤ (s.biUnion t).card by
    obtain ⟨f,hf,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp this
    exact ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩,
      fun a => (Finset.mem_filter.mp (mem a)).2⟩
  intro s
  let c := (s.biUnion t)ᶜ
  have bad (a : s) (b : c) (h : Near ε (q a) (p b)) : False :=
    (Finset.mem_compl.mp b.property)
      (Finset.mem_biUnion.mpr ⟨_,a.property, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  suffices Fintype.card (↥s ⊕ ↥c) ∈ sizes ε by
    have h := mx this
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at h
    exact Nat.le_of_add_le_add_right (h.trans_eq (Finset.card_add_card_compl _).symm)
  refine ⟨_, inferInstance,
    Sum.elim (fun a : s => q a) (fun b : c => p b), ?_,rfl⟩
  rintro (a|a) (b|b) h
  · refine congrArg Sum.inl (Subtype.ext (hp a b (fun x => ?_)))
    simpa [q] using h (r.symm x)
  · exact (bad a b h).elim
  · exact (bad b a (fun x => (dist_comm ..).trans_le (h x))).elim
  · exact congrArg Sum.inr (Subtype.ext (hp a b h))

/-! ## Finite concentration -/

section
variable {J A : Type} [Fintype J] [Fintype A]

def hamming (x y : J → A) : ℝ :=
  ∑ j, if x j = y j then 0 else 1

omit [Fintype A] in
lemma hamming_nonneg (x y : J → A) : 0 ≤ hamming x y :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

omit [Fintype A] in
lemma hamming_triangle (x y z : J → A) :
    hamming x z ≤ hamming x y + hamming y z := by
  unfold hamming
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : x j = y j
  · simp [h]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

omit [Fintype A] in
lemma hamming_symm (x y : J → A) : hamming x y = hamming y x := by
  simp [hamming, eq_comm]

variable [Nonempty A] [DecidableEq J]

lemma concentrate_lip (g : (J → A) → ℝ) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hg : ∀ x y, |g x - g y| ≤ L * hamming x y) (h : Fintype.card J * L^2 ≤ B^2) :
    ∃ m, (𝔼 x, |g x - m|) ≤ B := by
  let f x y := (g x - g y)^2
  have hq : Quad f := by
    intro a b c d; unfold f
    linarith only [sq_nonneg (g a + g d - g b - g c)]
  have each i : part f i ≤ L^2 := by
    refine Finset.expect_le Finset.univ_nonempty fun x _ =>
      Finset.expect_le Finset.univ_nonempty fun y _ => ?_
    unfold f
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((hg ..).trans ?_) _
    refine mul_le_of_le_one_right hL ?_
    rw [hamming, Finset.sum_eq_single i]
    · split <;> norm_num
    · intro j _ hj; simp [hj]
    · simp
  have all : full f ≤ B^2 :=
    (resample f hq (by simp [f])).trans
      ((Finset.sum_le_sum fun i _ => each i).trans (by simpa using h))
  obtain ⟨z,_,hz⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty all
  have cs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => |g x - g z|) (fun _ => 1)
  simp only [mul_one, one_pow, Fintype.expect_const, sq_abs] at cs
  refine ⟨g z, le_of_sq_le_sq (cs.trans (le_trans ?_ hz)) hB⟩
  exact le_of_eq (Finset.expect_congr rfl (fun _ _ => sub_sq_comm ..))

lemma concentrate (f : (J → A) → ℝ) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hf : ∀ x y, f x - f y ≤ B + L * hamming x y)
    (h : Fintype.card J * L^2 ≤ B^2) (e : Equiv.Perm (J → A)) :
    (𝔼 x, |f x - f (e x)|) ≤ 4 * B := by
  choose z _ hz using fun x => Finset.exists_min_image Finset.univ
    (fun y => f y + L * hamming x y) Finset.univ_nonempty
  let g x := f (z x) + L * hamming x (z x)
  have gl x y : g x - g y ≤ L * hamming x y := by
    linarith only [hz x (z y) (Finset.mem_univ _),
      mul_le_mul_of_nonneg_left (hamming_triangle x y (z y)) hL]
  have gb x : |f x - g x| ≤ B := by
    have : g x ≤ f x := by
      simpa [hamming,g] using hz x x (Finset.mem_univ _)
    rw [abs_of_nonneg (sub_nonneg.mpr this)]
    unfold g
    linarith only [hf x (z x)]
  obtain ⟨m,hm⟩ := concentrate_lip g hL hB (fun x y => abs_le.mpr
    ⟨by rw [hamming_symm]; linarith only [gl y x], gl x y⟩) h
  have ha : (𝔼 x, |f x - m|) ≤ B + B := by
    apply le_trans (Finset.expect_le_expect (fun x _ => (abs_sub_le _ (g x) _).trans
      (add_le_add (gb x) le_rfl)))
    simpa [Finset.expect_add_distrib]
  apply le_trans (Finset.expect_le_expect (fun x _ => abs_sub_le _ m _))
  rw [Finset.expect_add_distrib, expect_comp (fun x => |m - f x|)]
  simp_rw [abs_sub_comm m]
  linarith only [ha]

end

/-! ## Many planes -/

abbrev Block (n : ℕ+) := Fin ((n : ℕ)^4)
abbrev Room (n : ℕ+) := Board (PiLp 2 (fun _ : Block n => Base)) Site.Ax

def step (n : ℕ+) : ℝ := (n : ℝ)⁻¹

lemma step_pos (n : ℕ+) : 0 < step n := by unfold step; positivity

lemma block_count (n : ℕ+) :
    Fintype.card (Block n) * (step n)^4 = 1 := by
  rw [Fintype.card_fin, Nat.cast_pow, step, ← mul_pow,
    mul_inv_cancel₀ (by positivity), one_pow]

variable {n : ℕ+}

def spread (u : Block n → Turn) (x : Site) : Room n :=
  WithLp.toLp _ (WithLp.toLp _ (fun j => (step n)^2 • (u j) x.base), x.rays)

lemma spread_smul (u : Block n → Turn) (r : ℝ) (x : Site) :
    spread u (r • x) = r • spread u x := by
  apply WithLp.ofLp_injective
  refine Prod.ext (PiLp.ext fun j => ?_) rfl
  change (step n)^2 • u j (r • x.base) = r • (step n)^2 • u j x.base
  rw [map_smul, smul_comm]

lemma spread_sq (u v : Block n → Turn) (x y : Site) :
    dist (spread u x) (spread v y) ^ 2 =
      (∑ j, (step n ^ 2 * dist (u j x.base) (v j y.base)) ^ 2) +
      dist x.rays y.rays ^ 2 := by
  rw [Site.dist_prod₂, Real.sq_sqrt (by positivity), Site.dist_pi₂, Real.sq_sqrt (by positivity)]
  simp [spread,dist_smul₀,Real.norm_eq_abs]

lemma spread_iso (u : Block n → Turn) (x y : Site) :
    dist (spread u x) (spread u y) = rho x y := by
  rw [← sq_eq_sq₀ dist_nonneg (rho_nonneg ..), spread_sq, rho_eq, Real.sq_sqrt (by positivity)]
  simp only [LinearIsometryEquiv.dist_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_pow, ← pow_mul, ← mul_assoc, show 2*2=4 from rfl, block_count, one_mul]

variable (m : Net (step n))

abbrev Word := Block n → m.A
abbrev seq (w : Word m) := m.turn ∘ w

lemma spread_hamming (u v : Word m) (x : Site) :
    dist (spread (seq m u) x) (spread (seq m v) x) ≤
      (step n + step n ^ 3 * hamming u v) * (2 * ‖x.base‖) := by
  have hp := step_pos n
  have h := hamming_nonneg u v
  apply le_of_sq_le_sq _ (by positivity)
  rw [spread_sq,dist_self,zero_pow (by decide),add_zero]
  calc
    _ ≤ hamming u v * (step n ^ 2 * (2 * ‖x.base‖)) ^ 2 := by
      rw [hamming, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      split
      next e => simp [seq,e]
      rw [one_mul]
      gcongr
      simpa [two_mul] using (dist_triangle (seq m u j x.base) 0 (seq m v j x.base))
    _ ≤ _ := by
      apply sub_nonneg.mp
      linarith only [mul_nonneg
        (show 0 ≤ step n ^ 2 + step n ^ 4 * hamming u v + (step n ^ 3 * hamming u v)^2
          by positivity)
        (sq_nonneg (2 * ‖x.base‖))]

lemma spread_couple (r : Turn) :
    ∃ e : Equiv.Perm (Word m), ∀ w x,
    dist (spread (seq m w) (rot r x)) (spread (seq m (e w)) x) ≤ step n * (2 * ‖x.base‖) := by
  obtain ⟨p,hp⟩ := m.couple r
  let e : Equiv.Perm (Word m) := Equiv.piCongrRight fun _ => p
  have hs := step_pos n
  refine ⟨e, fun w x => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [spread_sq,rays_rot,dist_self,zero_pow (by decide),add_zero,base_rot]
  have each j : dist (seq m w j (r x.base)) (seq m (e w) j x.base) ≤ step n * (2 * ‖x.base‖) :=
    (hp (w j) x.base).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x.base]) hs.le)
  apply le_trans (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (each j) (sq_nonneg _)) 2))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
    ← pow_mul, ← mul_assoc, show 2*2=4 from rfl, block_count, one_mul]

/-! ## Concentration applied to rotational defects -/

structure Query (K : Type) where
  I : Type
  [fin : Finite I]
  r : Turn
  layout : Layout Site I
  tensor : I → K

attribute [instance] Query.fin

namespace Query
variable {K : Type} (q : Query K)

def weight : ℝ :=
  ∑ x ∈ q.layout.view.finite_supp.toFinset, 2 * ‖x.base‖ * |logLeg q.layout.view x|

lemma weight_nonneg : 0 ≤ q.weight :=
  Finset.sum_nonneg fun _ _ => by positivity

def turned := q.layout.map (rot q.r)

def defect (p : Book Site K) : ℝ :=
  |p.real q.layout q.tensor - p.real q.turned q.tensor|

variable [Field K] {C : Tariff K}

lemma invariant {p : Book Site K} (hp : Perfect rho C p) (h : ∀ q : Query K, q.defect p = 0) :
    Invariant p := by
  intro I _ r L T
  by_cases ht : T = 0
  · rw [ht, hp.val_zero, hp.val_zero]
  rw [← hp.coe_real _ ht, ← hp.coe_real _ ht]
  exact congrArg _ (sub_eq_zero.mp (abs_eq_zero.mp (h ⟨I,r,L,T⟩))).symm

lemma bounded {A : Type} {p : A → Book Site K} (hp : ∀ i, Perfect rho C (p i)) :
    Mean.Bounded (fun i => q.defect (p i)) := by
  have b (L : Layout Site q.I) := General.bounded (fun i => (hp i).toGeneral) 0 L q.tensor
  obtain ⟨d,hd⟩ := (b q.layout).sub (b q.turned)
  exact ⟨d, fun i => by simpa [defect] using hd i⟩

open Filter Topology

lemma tendsto {A : Type*} {l : Filter A} [l.NeBot] {P : A → Book Site K} {p : Book Site K}
    (hp : Tendsto P l (𝓝 p)) (hg : ∀ᶠ i in l, General rho C (P i)) :
    Tendsto (fun i => q.defect (P i)) l (𝓝 (q.defect p)) :=
  ((tendsto_book_real hp hg _ _).sub (tendsto_book_real hp hg _ _)).abs

variable {p : Book (Room n) K}

lemma move (hp : Perfect dist C p) (a : ℝ) (ha : 0 ≤ a)
    (f g : Site → Room n)
    (hd : ∀ x, dist (f x) (g x) ≤ a * (2 * ‖x.base‖)) :
    p.real (q.layout.map g) q.tensor - p.real (q.layout.map f) q.tensor ≤ a * q.weight := by
  by_cases ht : q.tensor = 0
  · rw [ht,hp.real_zero,hp.real_zero,sub_self]
    exact mul_nonneg ha q.weight_nonneg
  rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add,
    hp.coe_real _ ht, hp.coe_real _ ht]
  refine (hp.map_move ..).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  rw [weight, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) dist_nonneg |>.trans
    (mul_le_mul_of_nonneg_right (hd x) (abs_nonneg _))

lemma mean_defect (hp : Perfect dist C p) :
    (𝔼 w, q.defect (p.map (spread (seq m w)))) ≤ 5 * (step n * q.weight) := by
  let f (w : Word m) := p.real (q.layout.map (spread (seq m w))) q.tensor
  obtain ⟨e,he⟩ := spread_couple m q.r
  have hw := q.weight_nonneg
  have hs := step_pos n
  have diff : (𝔼 w, |f w - f (e w)|) ≤ 4 * (step n * q.weight) := by
    apply concentrate (L := step n ^ 3 * q.weight) f (by positivity) (by positivity)
    · intro u v
      have h := hamming_nonneg v u
      exact le_trans (q.move hp _ (by positivity : 0 ≤ step n + step n ^ 3 * hamming v u)
        _ _ (spread_hamming m v u))
        (le_of_eq (by rw [hamming_symm]; ring))
    · apply le_of_eq
      conv => rhs; rw [← one_mul ((step n * q.weight) ^ 2), ← block_count n]
      ring
  have each w : q.defect (p.map (spread (seq m w))) ≤ |f w - f (e w)| + step n * q.weight := by
    change |f w - p.real (q.turned.map _) q.tensor| ≤ _
    rw [turned, ← Layout.map_comp]
    refine (abs_sub_le _ (f (e w)) _).trans (add_le_add le_rfl (abs_sub_le_iff.mpr ⟨?_,?_⟩))
    · exact q.move hp _ hs.le _ _ (he w)
    · exact q.move hp _ hs.le _ _ (fun x => (dist_comm ..).trans_le (he w x))
  apply le_trans (Finset.expect_le_expect fun w _ => each w)
  rw [Finset.expect_add_distrib, Fintype.expect_const]
  linarith only [diff]

end Query

/-! ## Selection and limit -/

abbrev schedule (F : NF) : Schedule F Site :=
  Stronger (fun x y => x.rays = y.rays)

inductive Audit (F : NF)
  | global (q : Query F)
  | localAt (v : Spot F) (q : Query v.K)

variable {F : NF}

def Audit.weight : Audit F → ℝ
  | .global q => q.weight
  | .localAt _ q => q.weight

def defects (F : NF) : Defects rho (schedule F) (Audit F) where
  cost
    | .global q, h, _ => q.defect h
    | .localAt v q, _, p => q.defect (p v)
  nonneg := by rintro (_|_) _ _ _ <;> exact abs_nonneg _
  bounded := by
    rintro (_|_) b t
    · exact .const _
    · exact Query.bounded _ fun i => ((b.market t).thermal _ i).perfect
  continuous := by
    intro k _ _ _ _ _ _ _ _ hh hp gh gp
    cases k with
    | global q => exact q.tendsto hh gh
    | localAt v q => exact q.tendsto (hp v) (gp v)

def pull
    (b : Trial dist (Stronger (F := F) (X := Room n) parallel)) (w : Word m) :
    Trial rho (schedule F) :=
  b.map (spread (seq m w)) (spread_iso _) (fun _ _ _ _ h => h)
    (b.hg.map (spread_iso _) (fun _ _ => spread_smul _ _))

lemma pull_cost (b : Trial dist (Stronger (F := F) (X := Room n) parallel))
    (t : ℕ+) (k : Audit F) :
    (𝔼 w, (defects F).loss (pull m b w) t k) ≤ 5 * (step n * k.weight) := by
  let g w (i : (b.market t).Ω) :=
    (defects F).cost k (pull m b w).h ((pull m b w).quotes t i)
  have hb i : (𝔼 w, g w i) ≤ 5 * (step n * k.weight) := by
    cases k with
    | global q => exact Query.mean_defect m q b.hg.perfect
    | localAt v q => exact Query.mean_defect m q ((b.market t).thermal v i).perfect
  change (𝔼 w, (b.market t).mean.avg (g w)) ≤ _
  rw [← avg_expect]
  apply Mean.le_const _ _ hb
  exact .sandwich (.const _) (.const _) (fun i =>
    Finset.expect_nonneg (fun w _ => (defects F).nonneg k (pull m b w) t i)) hb

variable [BoardPF]

lemma smallLoss (F : NF) : (defects F).SmallLoss := by
  intro s ε he
  obtain ⟨M,hM⟩ := (s.finite_toSet.image Audit.weight).bddAbove
  obtain ⟨j,hj⟩ := exists_nat_gt (5*M/ε)
  let n : ℕ+ := ⟨j+1, Nat.succ_pos j⟩
  obtain ⟨m⟩ := net (step_pos n)
  obtain ⟨b⟩ : Nonempty (Trial dist (Stronger (F := F) (X := Room n) parallel)) :=
    exact_trial
  refine ⟨Word m, inferInstance, inferInstance, pull m b, fun k hk t => ?_⟩
  apply (pull_cost m b t k).trans
  have : k.weight ≤ M := hM ⟨k,hk,rfl⟩
  rw [step, inv_mul_eq_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  change 5 * k.weight ≤ ε * ↑(j+1 : ℕ)
  push_cast
  linarith [(div_lt_iff₀ he).mp hj]

public theorem extracted : Extracted where
  prices F := by
    obtain ⟨h,hg,hc⟩ := (defects F).close 0 (smallLoss F)
    refine ⟨h,hg,?_,?_⟩
    · obtain ⟨p,_,_,zero⟩ := hc 1 _ (enough_infinities F)
        (Layout.atom 0 Unit) 1 one_ne_zero (Integral.one _ _)
      exact Query.invariant hg.perfect (fun q => zero (.global q))
    intro t s hs _ _ L T ht hi ε he
    obtain ⟨p,hp,g,zero⟩ := hc t s hs L T ht hi
    exact ⟨p, fun v => ⟨(hp v).1,
      Query.invariant (hp v).1.perfect (fun q => zero (.localAt v q)),
      (hp v).2⟩, (neg_nonpos.mpr he.le).trans g⟩

end OAI.NumberTheory.BSD.C02.Rot.Extract
