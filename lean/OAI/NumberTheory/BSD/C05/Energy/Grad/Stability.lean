module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Offsets
public import OAI.NumberTheory.BSD.C05.Energy.Promotion
import OAI.NumberTheory.RankCircuits.Cash

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

open HeckeWeil.AR ShaFiniteness LatPi Filter Topology

variable {P : Paint} {L : Type*} [RankLat L] {D : MatrixDegree P L} {e : P.Euler}

/-- Remove a quadratic-cost error in an inequality of EI type,
assuming finiteness just at the sum. -/
lemma ok_of_lower {q r : Request P L} {B : ℝ} (hq : 0 ≤ q) (hqr : D.OK (q+r)) (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → D.OK (q+t • r) → ∀ x, D.Simple x →
      D.obj q x + t*B - t^2*C ≤ D.energy (q+t • r)) :
    D.OK q ∧ D.energy q + B ≤ D.energy (q+r) := by
  have h1 (t : ℝ) (ht : 0 < t) (hf : D.OK (q+t • r)) :
      D.OK q ∧ D.energy q + t*B - t^2*C ≤ D.energy (q+t • r) := by
    rw [sub_le_iff_le_add, ← le_sub_iff_add_le, ok_energy_le_iff _ hq]
    intro x hx
    rw [le_sub_iff_add_le, ← sub_le_iff_le_add]
    exact h t ht hf x hx
  have hf := (h1 1 zero_lt_one (by rwa [one_smul])).1
  refine ⟨hf,hf.energy_add_ge hqr C ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  refine (h1 t ht.1 ?_).2
  have hf' := (hf.smul (sub_nonneg.mpr ht.2)).add (hqr.smul ht.1.le)
  rwa [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at hf'

variable {g : Grading L} {hg : D.GradingRegular g}

private lemma lower_of_lift {q r m : Request P g.Gr} {q' r' m' : Request P L}
    {s v : g.I → ℝ} (hq : D.Lifted hg q s q') (hr : D.Lifted hg r v r')
    (hm : D.Lifted hg m 0 m') (h1 : 0 ≤ q) (h2 : D.OK q') (h3 : 0 ≤ r')
    {t : ℝ} (ht : 0 ≤ t) (hf : (D.graded hg).OK (q+t • r))
    {x : F g.Gr} (hx : (D.graded hg).Simple x) (ho : g.OrderedF (slide s x))
    {k : ℝ} (he : D.energy q' + t * (D.pay e q' r' - k * D.tax m') ≤ D.energy (q'+t • r')) :
    let G := D.graded hg
    G.obj q x + t * (G.pay e q r - k * G.tax m) - t^2 * cost (D.cell hg) r v ≤
      G.energy (q+t • r) := by
  have hp := hq.pay (hr.smul t) e
  rw [pay_smul_right, pay_smul_right, cost_smul] at hp
  rw [hm.tax] at he
  dsimp only
  cash only [he, hp, hq.obj_le h1 h2 hx ho,
    hq.energy_add_le (hr.smul t) hf (add_nonneg h2.nonneg (Request.smul_nonneg ht h3))]

variable {q r m : Request P g.Gr}

/-- Graded joint energy comparison, assuming only finiteness at the
sum. Uses the ungraded slope comparison for simple charges. -/
lemma Pays.compare_graded {k : ℝ}
    (h : D.Pays D.Simple e k q.1 r.1 m.1) (hf : D.Finite)
    (hj : q.Joint (D.graded hg).Simple r m) (ho : (D.graded hg).OK (q+r)) :
    let G := D.graded hg
    G.OK q ∧ G.energy q + (G.pay e q r - k * G.tax m) ≤ G.energy (q+r) := by
  obtain ⟨_,U,a,b,c,hu,ha,hb,hc,e1,e2,e3⟩ := hj.repr
  obtain ⟨o⟩ := exists_overcast hu
  let z := -∑ i, c i
  refine ok_of_lower hj.left.nonneg ho
    (cost (D.cell hg) r ((1 + ∑ i, b i) • o.steep)) ?_
  intro t ht hqr x hx
  -- Choose a sufficient first charge; second and mixed charges independent.
  have he : ∀ᶠ n : ℝ in atTop, g.OrderedF (slide ((n + ∑ i, a i) • o.steep) x) :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).eventually
      (g.eventually_orderedF_slide o.anti hx.simple)
  obtain ⟨n,hn,hx'⟩ := ((eventually_ge_atTop (z^2)).and he).exists
  have hc' (j) : padLift c z j ^ 2 ≤ padLift a n j * padLift b 1 j := by
    cases j with
    | none => exact hn.trans_eq (mul_one _).symm
    | some i => exact hc i
  have hj' := Request.joint_ask hj.left.nonneg.1 hj.right.nonneg.1 m.1 o.simple
    (padLift_nonneg ha ((sq_nonneg _).trans hn)) (padLift_nonneg hb zero_le_one) hc'
  have hq := o.lifted q.1 a n
  have hr := o.lifted r.1 b 1
  have hm := o.lifted m.1 c z
  rw [e1] at hq
  rw [e2] at hr
  rw [e3, show z + ∑ i, c i = 0 from neg_add_cancel _, zero_smul] at hm
  exact lower_of_lift hq hr hm hj.left.nonneg (hf.ok hj'.left.nonneg)
    hj'.right.nonneg ht.le hqr hx hx' (h hj' rfl rfl rfl t ht)

/-! ## EI stability -/

lemma Basic.compare_graded (h : D.Basic e)
    (hq : q.On (D.graded hg).Simple) (hr : r.On (D.graded hg).Simple)
    (ho : (D.graded hg).OK (q+r)) :
    let G := D.graded hg
    G.OK q ∧ G.energy q + G.pay e q r ≤ G.energy (q+r) := by
  simpa only [zero_mul, sub_zero] using Pays.compare_graded
    (h.pays_simple hq.nonneg.1 r.1) h.finite (hq.joint hr) ho

lemma Basic.finite_graded (h : D.Basic e) (hu : (D.graded hg).Usable) :
    (D.graded hg).Finite := by
  obtain ⟨Y,hy,hf⟩ := hu
  intro X hx
  obtain ⟨c,hc,hxy⟩ := hy.le_smul X
  have hs : (D.graded hg).OK (bare X + bare (c • Y - X)) := by
    rw [← bare_add, add_sub_cancel, bare_smul]
    exact (((D.graded hg).ok_bare hy.nonneg).mpr hf).smul hc.le
  exact (h.compare_graded (Request.on_bare hx)
    (Request.on_bare (sub_nonneg.mpr hxy)) hs).1.view

lemma basic_graded (h : D.Basic e) (hu : (D.graded hg).Usable) :
    (D.graded hg).Basic e := by
  have hf := h.finite_graded hu
  refine ⟨hf, h.symm, ?_⟩
  intro ι _ U hU X Y hX hY a b ha hb
  have h1 := ((D.graded hg).on_bid hU hX ha).simple
  have h2 := ((D.graded hg).on_bid hU hY hb).simple
  exact (h.compare_graded h1 h2 (hf.ok (add_nonneg h1.nonneg h2.nonneg))).2

variable {i : P.I} {x y : P.axis i → ℝ}

lemma EI.mix_graded (h : D.EI e) (hj : q.Joint (D.graded hg).Simple r m)
    (hx : P.probe i x ≤ q.1) (hy : P.probe i y ≤ r.1) (hm : m.1 = P.mix i x y)
    (ho : (D.graded hg).OK (q+r)) :
    let G := D.graded hg
    G.OK q ∧ G.energy q + (G.pay e q r - P.k i * G.tax m) ≤ G.energy (q+r) :=
  Pays.compare_graded (by rw [hm]; exact h.pays_mix_simple hx hy) h.finite hj ho

theorem ei_graded (h : D.EI e) (hu : (D.graded hg).Usable) :
    (D.graded hg).EI e := by
  have hb := basic_graded h.toBasic hu
  refine ⟨hb, ?_⟩
  intro ι _ U hU j x y a b c ha hb' hc
  have hj := ((D.graded hg).joint_bid hU (P.probe_nonneg j x) (P.probe_nonneg j y)
    (P.mix j x y) ha hb' hc).simple
  exact (h.mix_graded hj le_rfl le_rfl rfl
    (hb.finite.ok (add_nonneg hj.left.nonneg hj.right.nonneg))).2

/-! ## Bonus via central offsets -/

section
variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ j, RankLat (M j)]
variable (E : ∀ j, MatrixDegree P (M j))

lemma cost_neg_means (a : Request P (LatPi M)) :
    cost E a (-piMeans E a) = -(piCov E a a / 2) := by
  rw [cost, eval_central_neg, eval_means, size_central_sq_neg, size_means_sq]
  ring

/-- Install arbitrary independent offsets on a joint triple. -/
lemma joint_offset {a b c : Request P (LatPi M)}
    (hj : a.Joint (pi E).Simple b c) (s t u : ι → ℝ) :
    ∃ a' b' c', Request.Joint (pi E).Simple a' b' c' ∧
      Offset E a s a' ∧ Offset E b t b' ∧ Offset E c u c' := by
  have h (v : ι → ℝ) : Request.On (P := P) (pi E).Simple (atom (central v) 1) :=
    Request.on_atom (simple_central E v) zero_le_one
  have hoff (d : Request P (LatPi M)) (v : ι → ℝ) :
      Offset E d v (d + atom (central u) 1 + atom (central (v-u)) 1) := by
    refine ⟨by simp, fun w => ?_⟩
    simp only [pay_add_left, pay_atom_left, one_mul]
    rw [add_assoc, ← eval_central_add, add_sub_cancel]
  have hj' := hj.add (Request.joint_atom (simple_central E u) zero_le_one zero_le_one
    (c := 1) (by simp))
  exact ⟨_, _, _, (hj'.add_left (h (s-u))).add_right (h (t-u)), hoff a s, hoff b t,
    ⟨by simp, fun _ => by rw [pay_add_left, pay_atom_left, one_mul]⟩⟩

end

/-- Bonus for mean mixed component and mean second component. -/
lemma EI.mix_gain_graded (h : D.EI e) (hj : q.Joint (D.graded hg).Simple r m)
    (hx : P.probe i x ≤ q.1) (hy : P.probe i y ≤ r.1) (hm : m.1 = P.mix i x y)
    (ho : (D.graded hg).OK (q+r)) :
    let G := D.graded hg
    let C := piCov (D.cell hg)
    G.OK q ∧
      G.energy q + G.pay e q r - P.k i * (G.tax m - C m m) + C r r / 2 ≤ G.energy (q+r) := by
  have hq := (h.mix_graded hj hx hy hm ho).1
  dsimp only
  refine ⟨hq,?_⟩
  obtain ⟨q',r',m',hj',h1,h2,h3⟩ := joint_offset (D.cell hg) hj 0
    (-piMeans (D.cell hg) r) (-piMeans (D.cell hg) m)
  have hqr := add_nonneg hj'.left.nonneg hj'.right.nonneg
  have ho' : (D.graded hg).OK (q'+r') := ((h1.add h2).ok_iff ho.nonneg hqr).mpr ho
  have hb := (h.mix_graded (hg := hg) hj' (hx.trans_eq h1.fst.symm)
    (hy.trans_eq h2.fst.symm) (h3.fst.trans hm) ho').2
  unfold graded at hb ⊢
  rw [h1.energy hq hj'.left.nonneg, h3.tax, (h1.add h2).energy ho hqr, cost_neg_means] at hb
  have hp := h1.pay h2 e
  rw [cost_neg_means] at hp
  cash only [hb, hp]

theorem ei_pair_graded (he : D.EI e) (i : P.I) (x y : P.axis i → ℝ) :
    let X := P.probe i x
    let Y := P.probe i y
    let M := P.mix i x y
    let G := D.graded hg
    (G.view (X+Y)).Finite →
    ((G.view X).Finite ∧
      (G.view X).energy + e X Y + P.k i * D.squareMean g M ≤ (G.view (X+Y)).energy) ∧
    e X Y - D.cellCov g X Y + P.k i * D.squareMean g M ≤
      (G.view (X+Y)).energy - D.squareMean g (X+Y) / 2 := by
  intro X Y M G h
  have hx : 0 ≤ X := P.probe_nonneg _ _
  have hy : 0 ≤ Y := P.probe_nonneg _ _
  have ho : G.OK (bare X + bare Y) := by
    rwa [← bare_add, G.ok_bare (add_nonneg hx hy)]
  obtain ⟨hf,hb⟩ := he.mix_gain_graded (Request.joint_bare hx hy M) le_rfl le_rfl rfl ho
  have hr := piResidual_nonneg (D.cell hg) hf
  rw [piResidual_bare_cell] at hr
  simp only [← bare_add, energy_bare, pay_bare_bare, tax_bare, piCov_bare_cell, cellCov_self] at hb
  refine ⟨⟨hf.view, ?_⟩, ?_⟩
  · cash only [hb, D.squareMean_nonneg g Y]
  rw [← cellCov_self _ _ (X+Y), map_add (D.cellCov g), LinearMap.add_apply, map_add, map_add,
    cellCov_comm _ _ Y X, cellCov_self, cellCov_self]
  cash only [hb, hr]

end OAI.NumberTheory.BSD.Paints.MatrixDegree
