module
public import OAI.NumberTheory.BSD.C05.Energy.Domain
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Optimization and regular charges

We first show Lipschitz continuity in charges at fixed test, and use
this with graph density to promote the energy inequalities to arbitrary
regular charges. Optimizer-payment behavior follows from perturbation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR Filter Topology

variable {P : Paint} {L : Type*} [RankLat L] {D : MatrixDegree P L}
  {q r m : Request P L} {e : P.Euler}

/-! ## Continuity in charges -/

namespace OK
variable (hq : D.OK q) (hr : D.OK r) (ex : q.1 = r.1)
include hq hr ex

lemma toll_le :
    size (D.opt q)^2 - pair (D.opt r) (D.opt q) ≤
      q.toll (D.opt q) - r.toll (D.opt q) := by
  obtain ⟨f,hs,ht,hu⟩ := hq.approx_opt
  apply le_of_tendsto_of_tendsto' (hu.sub (tendsto_const_nhds.pair ht))
    (((q.continuous_toll.tendsto _).comp ht).sub ((r.continuous_toll.tendsto _).comp ht))
  intro n
  have h := hr.eval_le_pair (hs n).regular
  rw [eval] at h
  rw [eval, ex]
  simp only [Function.comp_apply]
  cash only [h]

lemma dist_sq_le :
    dist (D.opt q) (D.opt r)^2 ≤
      q.toll (D.opt q) + r.toll (D.opt r) - r.toll (D.opt q) - q.toll (D.opt r) := by
  rw [dist_sq_eq]
  cash only [hq.toll_le hr ex, hr.toll_le hq ex.symm, pair_comm (D.opt q) (D.opt r)]

lemma dist_le {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ F G, q.toll F + r.toll G - r.toll F - q.toll G ≤ C * dist F G) :
    dist (D.opt q) (D.opt r) ≤ C := by
  rcases (dist_nonneg (x := D.opt q) (y := D.opt r)).eq_or_lt with hd|hd
  · exact hd.symm.trans_le hc
  apply le_of_mul_le_mul_right _ hd
  rw [← sq]
  exact (hq.dist_sq_le hr ex).trans (h ..)

end OK

variable {ι α : Type*} [Fintype ι] {X Y Z : P.Swatch}

/-- Lipschitz estimate at fixed test. -/
lemma dist_opt_ask
    (hx : 0 ≤ X) (hf : (D.view X).Finite)
    (u v : ι → ShaFiniteness.F L) {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (D.opt (ask X u a)) (D.opt (ask X v b)) ≤
      ∑ i, dist (dil (a i) (u i)) (dil (b i) (v i)) := by
  apply (D.ok_of_view (ask_nonneg u hx ha) hf).dist_le
    (D.ok_of_view (ask_nonneg v hx hb) hf) rfl (Finset.sum_nonneg fun _ _ => dist_nonneg)
  intro F G
  simp only [Request.ask_toll, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simpa only [pair_dil_left (ha i), pair_dil_left (hb i)]
    using four_point (dil (a i) (u i)) (dil (b i) (v i)) F G

variable {l : Filter α}

lemma OK.energy_eq (hq : D.OK q) : D.energy q = size (D.opt q)^2 / 2 := by
  cash only [hq.size_sq]

lemma OK.tendsto_energy_of_opt (hq : D.OK q) {f : α → Request P L}
    (hf : ∀ᶠ t in l, D.OK (f t))
    (ht : Tendsto (fun t => D.opt (f t)) l (𝓝 (D.opt q))) :
    Tendsto (fun t => D.energy (f t)) l (𝓝 (D.energy q)) := by
  rw [hq.energy_eq]
  exact ((((continuous_size.tendsto _).comp ht).pow 2).div_const 2).congr'
    (hf.mono fun _ h => h.energy_eq.symm)

lemma tendsto_opt_moving
    {x : α → P.Swatch}
    (hf : ∀ᶠ t in l, 0 ≤ x t ∧ (D.view (x t)).Finite)
    {U : α → ι → ShaFiniteness.F L} {u} (hu : ∀ i, Tendsto (fun t => U t i) l (𝓝 (u i)))
    {A : α → ι → ℝ} {a} (hta : ∀ i, Tendsto (fun t => A t i) l (𝓝 (a i)))
    (hA : ∀ᶠ t in l, 0 ≤ A t) (ha : 0 ≤ a)
    {F} (ht : Tendsto (fun t => D.opt (ask (x t) u a)) l (𝓝 F)) :
    Tendsto (fun t => D.opt (ask (x t) (U t) (A t))) l (𝓝 F) := by
  apply ht.congr_dist
  have lim := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_const_nhds (x := dil (a i) (u i))).dist ((hta i).dil (hu i))
  simp only [dist_self, Finset.sum_const_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun _ => dist_nonneg)
  filter_upwards [hf, hA] with t h hA
  exact dist_opt_ask h.1 h.2 _ _ ha hA

section
variable {U : α → ι → ShaFiniteness.F L} {u : ι → ShaFiniteness.F L}
  (hu : ∀ i, Tendsto (fun t => U t i) l (𝓝 (u i)))
include hu

lemma Finite.tendsto_energy_charges (hf : D.Finite) (hX : 0 ≤ X) {a : ι → ℝ} (ha : 0 ≤ a) :
    Tendsto (fun t => D.energy (ask X (U t) a)) l (𝓝 (D.energy (ask X u a))) :=
  (hf.ok (ask_nonneg u hX ha)).tendsto_energy_of_opt (f := fun t => ask X (U t) a)
    (.of_forall fun _ => hf.ok (ask_nonneg _ hX ha)) <|
    tendsto_opt_moving (x := fun _ => X) (A := fun _ => a) (a := a)
      (.of_forall fun _ => ⟨hX, hf hX⟩) hu (fun _ => tendsto_const_nhds)
      (.of_forall fun _ => ha) ha tendsto_const_nhds

variable (D)
  (hs : ∀ i, Tendsto (fun t => D.spread (U t i)) l (𝓝 (D.spread (u i))))
  (e : P.Euler) (X Y : P.Swatch) (a b : ι → ℝ)
include hs

lemma tendsto_pay_charges :
    Tendsto (fun t => D.pay e (ask X (U t) a) (ask Y (U t) b)) l
      (𝓝 (D.pay e (ask X u a) (ask Y u b))) := by
  simp only [pay_ask]
  refine Tendsto.add (Tendsto.add (Tendsto.add tendsto_const_nhds ?_) ?_) ?_
  · exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (P.tendsto_dot tendsto_const_nhds (hs i)))
  · exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (P.tendsto_dot tendsto_const_nhds (hs i)))
  · apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact tendsto_const_nhds.mul ((hu i).pair (hu j))

end

/-! ## Promotion to regular -/

private lemma pays_ask {k : ℝ} (h : D.Pays D.Simple e k X Y Z)
    (hc : D.Closed) (hf : D.Finite) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    {u : ι → ShaFiniteness.F L} (hu : ∀ i, D.Regular (u i)) {a b c : ι → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : ∀ i, c i ^ 2 ≤ a i * b i) :
    D.Earn (ask X u a) (ask Y u b)
      (D.pay e (ask X u a) (ask Y u b) - k * D.tax (ask Z u c)) := by
  choose f hs ht hr using fun i => (hu i).approx hc hf
  let U (n : ℕ) (i : ι) := f i n
  change ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i)) at ht
  intro t hpos
  rw [← ask_smul, ← ask_add]
  have hab : 0 ≤ a + t • b := fun i => add_nonneg (ha i) (mul_nonneg hpos.le (hb i))
  apply le_of_tendsto_of_tendsto'
    ((hf.tendsto_energy_charges ht hx ha).add <|
      tendsto_const_nhds.mul <| (D.tendsto_pay_charges ht hr e X Y a b).sub <|
        tendsto_const_nhds.mul (D.tendsto_pay_charges ht hr 0 Z Z c c))
    (hf.tendsto_energy_charges ht (add_nonneg hx (P.smul_nonneg hpos.le hy)) hab)
  intro n
  rw [ask_add, ask_smul]
  exact h (Request.joint_ask hx hy Z (U := U n) (fun i => hs i n) ha hb hm) rfl rfl rfl t hpos

lemma Pays.regular {k : ℝ} (h : D.Pays D.Simple e k X Y Z)
    (hc : D.Closed) (hf : D.Finite) : D.Pays D.Regular e k X Y Z := by
  intro q r m j ex ey ez
  subst X; subst Y; subst Z
  obtain ⟨_,_,_,_,_,hu,ha,hb,hm,eq,er,em⟩ := j.repr
  have k := pays_ask h hc hf j.left.nonneg.1 j.right.nonneg.1 hu ha hb hm
  rwa [eq, er, em] at k

namespace Basic

variable (h : D.Basic e) (hc : D.Closed) (hq : q.On D.Regular) (hr : r.On D.Regular)
include h hc hq hr

lemma earn : D.Earn q r (D.pay e q r) :=
  ((h.pays_simple hq.nonneg.1 _).regular hc h.finite).earn hq hr rfl rfl

lemma paid_of_earn {k : ℝ} (hk : D.Earn q r k) : D.Paid q r k := by
  apply paid_of_perturb hc h.finite hq.nonneg hr.nonneg (D.pay e q (bare 1))
  intro ε he
  rw [← pay_smul_right]
  have hm := (Request.on_bare (p := D.Regular) P.one_nonneg).smul he.le
  apply hk.telescope (h.finite.ok hq.nonneg) (h.finite.ok (hr.add hm).nonneg)
    (D.pay e r (ε • bare 1))
  intro t ht
  rw [← pay_smul_left, ← pay_add_left]
  exact h.earn hc (hq.add (hr.smul ht.le)) hm

lemma paid : D.Paid q r (D.pay e q r) :=
  h.paid_of_earn hc hq hr (h.earn hc hq hr)

lemma pay_le_eval : D.pay e q r ≤ D.eval r (D.opt q) := (h.paid hc hq hr).2

omit hr in
lemma attains : D.Attains q := (h.paid hc hq hq).1

lemma dec_regular : D.energy q + D.pay e q r ≤ D.energy (q+r) :=
  (h.earn hc hq hr).at_one

lemma pay_le : D.pay e q r ≤ size (D.opt q) * size (D.opt r) :=
  (h.earn hc hq hr).le (h.finite.ok hq.nonneg) (h.finite.ok hr.nonneg)

lemma earn_iff (k : ℝ) : D.Earn q r k ↔ k ≤ D.eval r (D.opt q) :=
  ⟨fun hk => (h.paid_of_earn hc hq hr hk).2,
    fun hk => ((h.attains hc hq).earn (h.finite.ok hr.nonneg)).mono hk⟩

omit hq hr in
lemma bare_attains (hx : 0 ≤ X) : D.Attains (bare X) :=
  h.attains hc (Request.on_bare hx)

omit hq hr in
lemma euler_le_eval (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    e X Y ≤ Y ⬝ₘ D.spread (D.opt (bare X)) := by
  simpa only [pay_bare_bare, eval_bare] using
    h.pay_le_eval hc (Request.on_bare hx) (Request.on_bare hy)

end Basic

namespace EI
variable {i : P.I} {x y : P.axis i → ℝ}
variable (h : D.EI e) (hc : D.Closed) (j : q.Joint D.Regular r m)
  (hx : P.probe i x ≤ q.1) (hy : P.probe i y ≤ r.1) (ez : m.1 = P.mix i x y)
include h hc j hx hy ez

lemma earn_mix : D.Earn q r (D.pay e q r - P.k i * D.tax m) :=
  (h.pays_mix_simple hx hy).regular hc h.finite j rfl rfl ez

lemma paid_mix : D.Paid q r (D.pay e q r - P.k i * D.tax m) :=
  h.toBasic.paid_of_earn hc j.left j.right (h.earn_mix hc j hx hy ez)

lemma pay_mix_le_eval : D.pay e q r - P.k i * D.tax m ≤ D.eval r (D.opt q) :=
  (h.paid_mix hc j hx hy ez).2

lemma mix_regular : D.energy q + (D.pay e q r - P.k i * D.tax m) ≤ D.energy (q+r) :=
  (h.earn_mix hc j hx hy ez).at_one

lemma pay_mix_le : D.pay e q r - P.k i * D.tax m ≤ size (D.opt q) * size (D.opt r) :=
  (h.earn_mix hc j hx hy ez).le (h.finite.ok j.left.nonneg) (h.finite.ok j.right.nonneg)

end EI

end OAI.NumberTheory.BSD.Paints.MatrixDegree
