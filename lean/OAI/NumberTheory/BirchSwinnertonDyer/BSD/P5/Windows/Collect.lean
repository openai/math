module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Tariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Fare.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Box

/-!
# Packed cost estimates
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol
open Fare Real

namespace Fare

private def depth (x : Point) (P : Growth) : ℝ := 2*x.p.M + 12*x.lam P

private lemma depth_nonneg (x : Point) (P : Growth) : 0 ≤ depth x P :=
  add_nonneg (mul_nonneg (by norm_num) x.p.nonneg)
    (mul_nonneg (by norm_num) (x.lam_nonneg P))

private lemma boundary (x : Point) (P : Growth) {K : ℝ} (hk : 0 < K) :
    slope K x.p.M (K * depth x P) / 12 = x.lam P := by
  rw [slope, mul_div_cancel_left₀ _ hk.ne', depth, add_sub_cancel_left, max_eq_left]
  · ring
  · exact mul_nonneg (by norm_num) (x.lam_nonneg P)

private lemma upper {I : Type*} {u f : I → ℝ} (h : ExpLin u f) (hu : ∀ i, 1 ≤ u i) :
    ∃ B > 0, ∀ i, f i ≤ exp (B * u i) := by
  obtain ⟨A, hA, h⟩ := h.bound
  refine ⟨2*A+1, by positivity, fun i => (le_abs_self _).trans ((h i).trans (exp_le_exp.mpr ?_))⟩
  rw [abs_of_nonneg (zero_le_one.trans (hu i))]
  linarith [hu i, mul_le_mul_of_nonneg_left (hu i) hA]

private def factor (s : Rate) (T N : ℝ) : ℝ :=
  exp (s.R*(T + ell N) - 5*s.ε*N)

private lemma rescale {T N K A B δ v : ℝ} (s : Rate) (hr : s.R = A+B) (he : s.ε = δ/5)
    (hv : 0 ≤ v) (hk : 1 ≤ K) (hk' : K ≤ exp (B*(T+ell N))) :
    exp (A*(T+ell N)-δ*N) * (1+K*v) ≤ factor s T N * (1+v) := by
  have h : 1 + K*v ≤ exp (B*(T+ell N)) * (1+v) := by
    rw [mul_add, mul_one]
    exact add_le_add (hk.trans hk') (mul_le_mul_of_nonneg_right hk' hv)
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← exp_add, factor, hr, he]
  ring_nf

end Fare

section
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [HasTower C] [TowerCost C]

namespace Fare

/-- Pay at a single point and target log precision. -/
private lemma payment [ShrinkRank C] (x : Point) (X : DSeq C) (f : X.tower ⟶ X.tower)
    {K : ℝ} {s : Rate} {P : Growth} {d : Tariff} {E : ℝ} {J : Growth}
    (hk : 0 < K)
    (hb : Paid f (x.base P) (s.tol x))
    (ho : ∀ m, Paid (f - rect X f m) (x.base P - slope K x.p.M m / 12) (s.tol x))
    (hr : ∀ v, 0 ≤ v →
      ShrinkRank.rk (rect X f (K*v)) ≤ ENNReal.ofReal (factor s x.T x.N * (1+v)))
    (hg : s.Reach P d E J x)
    (he : x.Visit E J → Paid (rect X f (K * depth x P)) (-x.t-1) (s.tol x)) :
    Paid f (-x.t) (d.plane x.T x.N x.p x.z x.t) ∧
      (d.Sunny x.T x.p x.z → Paid f (-x.t) (d.lit s.a x.T x.N x.z x.t)) := by
  specialize ho (K * depth x P)
  rw [boundary x P hk] at ho
  have combine {c} (h : Paid (rect X f (K * depth x P)) (-x.t-1) c) :
      Paid f (-x.t) (s.tol x + c) := by
    simpa using (ho.mono (sub_le_iff_le_add.mpr (x.base_le P)) le_rfl).add h
  have paid : Paid f (-x.t) (s.bill P x) := by
    have hv := depth_nonneg x P
    -- The unique rectangle shrinkage
    have h := ((hb.rectangle X (K * depth x P)).mono (x.base_le P) le_rfl).shrink
      (x.lam_nonneg P) (by unfold factor; positivity) (hr _ hv)
    rw [Rate.bill, two_mul, add_assoc (s.tol x), add_assoc 1 (2*x.p.M)]
    exact combine h
  refine ⟨paid.mono le_rfl hg.plane, fun hs => ?_⟩
  rcases hg.lit hs with hok | hbase | hvisit
  · exact paid.mono le_rfl hok
  · exact hb.mono hbase (le_trans (by linarith only [hb.nonneg]) hg.floor)
  · exact (combine (he hvisit)).mono le_rfl (by rw [← two_mul]; exact hg.floor)
end Fare
end

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable [Linear ℂ C] [CostLinear ℂ C] [Linear ℝ C] [CostLinear ℝ C]
  [HasTower C] [TowerCost C] [ShrinkRank C]
  {I : Type*} {r : C → ℝ≥0∞} {T N : I → ℝ} {X : I → EntCat C}
  {W : ∀ i, X i ⟶ X i}

namespace Fare

private def spot (h : Coach r T N W) (i : I) (p : Loft) (z : ℂ) (t : ℝ)
    (ht : 0 ≤ t) : Point :=
  ⟨T i, N i, p, z, t, h.horizon i, h.degree i, ht⟩

/-- Extra estimate, only called at ground. -/
private def Extra (h : Coach r T N W) (s : Rate) (P : Growth) (E : ℝ) (J : Growth)
    (i : I) (p : Loft) : Prop :=
  ∀ z t ht,
    let x := spot h i p z t ht
    let f := packed (W i) (h.K i) p (p.iy + z)
    x.Visit E J →
    Paid (rect (X i).seq.base f (h.K i * depth x P)) (-t-1) (s.tol x)

private theorem course (h : Coach r T N W) (hr : h.Rectangle) {a : ℝ} (ha : 0 < a) :
    ∃ E ≥ 1, ∃ d s P J t₀, ∀ i p, t₀ ≤ T i →
      Extra h s P E J i p →
      Seal a d (T i) (N i) p (packed (W i) (h.K i) p) := by
  obtain ⟨A, hA, δ, hδ, hr⟩ := hr
  obtain ⟨B, hB, hk⟩ := upper h.budget
    (fun i => (h.horizon i).trans (le_add_of_nonneg_right (ell_nonneg _)))
  let s : Rate := ⟨A+B, δ/5, a, by positivity, by positivity, ha⟩
  obtain ⟨P, hP⟩ := initial h s.L_pos
  obtain ⟨d, E, hE, J, t₀, h₀⟩ := s.reach P
  refine ⟨E, hE, d, s, P, J, t₀, ?_⟩
  intro i p hi ex
  have hk₁ := h.one_le i
  have hk₀ := zero_lt_one.trans_le hk₁
  have pay (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :=
    let w : Sit I := ⟨i, p, z⟩
    payment (spot h i p z t ht) (X i).seq.base (packed (W i) (h.K i) p (p.iy + z))
      (s := s) (P := P) hk₀ (hP.all w) (hP w)
      (fun v hv => (hr w _ (mul_nonneg hk₀.le hv)).trans
        (ENNReal.ofReal_le_ofReal (rescale s rfl rfl hv hk₁ (hk i))))
      (h₀ _ hi) (ex z t ht)
  exact ⟨fun z t ht => (pay z t ht).1.le,
    fun z t ht hz => ((pay z t ht).2 hz).le⟩

private lemma card_gap (S : Shape) {m : ℝ}
    (h : ∀ i ∈ S.shortSet m, S.d i = 0) :
    ((S.shortSet m).card : ℝ)^2 ≤ (Nat.card (S.Ball 0) : ℝ)^2 := by
  let f : (S.shortSet m) → S.Ball 0 := fun i => ⟨i.1, by simp [h i.1 i.2]⟩
  have hh := Nat.card_le_card_of_injective f
    (fun i j e => Subtype.ext (congrArg (fun x : S.Ball 0 => x.val) e))
  gcongr
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hh

omit [ShrinkRank C] in
private lemma extra (h : Premium r T N W) (s : Rate) (P : Growth) {E : ℝ}
    (hE : 1 ≤ E) (J : Growth) :
    ∃ t₀, ∀ i, t₀ ≤ T i → Extra h.toCoach s P E J i .ground := by
  obtain ⟨B, hB, hcard⟩ := upper (h.card.pow 2) h.horizon
  obtain ⟨δ, hδ, hsharp⟩ := h.sharp
  obtain ⟨A, hA, t₀, h₀⟩ := s.square P hE J hB hδ
  obtain ⟨t₁, h₁⟩ := hsharp A hA J
  refine ⟨max t₀ t₁, ?_⟩
  intro i hi z t ht x f hx
  obtain ⟨hi₀, hi₁⟩ := max_le_iff.mp hi
  obtain ⟨hdepth, hrad, hcost⟩ := h₀ x hi₀ hx
  have sharp := h₁ i hi₁ z hx.sun hx.disk
  have hm : h.K i * depth x P ≤ exp (2*T i) * h.K i := by
    rw [depth, hx.ground, Loft.M_ground, mul_zero, zero_add, mul_comm]
    exact mul_le_mul_of_nonneg_right hdepth (zero_le_one.trans (h.one_le i))
  have gap (j) (hj : j ∈ (X i).seq.shortSet (h.K i * depth x P)) :
      (X i).seq.d j = 0 := by
    rcases (h.nonneg i j).eq_or_lt with e | p
    · exact e.symm
    · exact False.elim (((Shape.mem_shortSet ..).mp hj).not_ge
        (hm.trans ((h.gap i j p).trans (le_abs_self _))))
  let q := gauge (X i).seq.toShape (h.K i) .ground
  have hem : Emits ((W i).mat.eval z) q q f := by
    have := packed_emits h.toCoach ⟨i, .ground, z⟩
    simpa only [f, q, Loft.iy_ground, zero_add] using this
  refine (paid_rect_sum hem ?_ ((card_gap _ gap).trans (hcard i)) ?_).mono hrad hcost
  · intro j hj
    change clip (h.K i) Loft.ground.M ((X i).seq.d j) = 0
    simp [clip, gap j hj]
  · intro j hj k hk
    exact ⟨(exp_pos _).le, sharp k j (gap k hk) (gap j hj)⟩

omit [CostLinear ℝ C] [TowerCost C] in
private lemma ambient (h : Premium r T N W)
    (hr : ∀ Y : C, ShrinkRank.rk (𝟙 Y) ≤ r Y) :
    h.toCoach.Rectangle := by
  obtain ⟨A, hA, δ, hδ, k⟩ := h.ranked
  refine ⟨A, hA, δ, hδ, fun w m hm => ?_⟩
  rw [rect, ← Category.assoc]
  exact (ShrinkRank.comp_right ..).trans
    (((X w.i).seq.base.rk_tCut r hr m).trans (k w.i m hm))
end Fare

/-- Coarse estimates suffice at every vertical shift, and at high degrees
also for ground (unshifted, sharper sector). -/
public theorem Coach.collect (h : Coach r T N W)
    (hr : h.Rectangle)
    {a : ℝ} (ha : 0 < a) :
    ∃ B ≥ 1, ∃ d t₀, ∀ i, t₀ ≤ T i →
      ∀ p, (p = Loft.ground → B * T i - 1 ≤ N i) →
        Seal a d (T i) (N i) p (packed (W i) (h.K i) p) := by
  obtain ⟨E, hE, d, s, P, J, t₀, H⟩ := course h hr ha
  refine ⟨E+2, by linarith only [hE], d, t₀, fun i hi p hp => H i p hi ?_⟩
  intro z t ht x f hx
  have hn : (E+2) * x.T - 1 ≤ x.N := hp hx.ground
  exfalso
  linarith only [hn, hx.small, x.prec, x.hor]

/-- Fine estimates suffice for ground (used in low degrees). -/
public theorem Premium.collect (h : Premium r T N W)
    (hr : ∀ Y : C, ShrinkRank.rk (𝟙 Y) ≤ r Y)
    {a : ℝ} (ha : 0 < a) :
    ∃ d t₀, ∀ i, t₀ ≤ T i →
      Seal a d (T i) (N i) .ground (packed (W i) (h.K i) .ground) := by
  obtain ⟨E, hE, d, s, P, J, t₀, H⟩ := course h.toCoach (ambient h hr) ha
  obtain ⟨t₁, k⟩ := extra h s P hE J
  refine ⟨d, max t₀ t₁, fun i hi => ?_⟩
  obtain ⟨h₀, h₁⟩ := max_le_iff.mp hi
  exact H i .ground h₀ (k i h₁)

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
