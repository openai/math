module

public import OAI.NumberTheory.BSD.C14.Signed.Gauge

/-!
# Positive and negative partition rules in the bank

Assume opposing flags P and M on every finite page of bits, with
Gaussian laws, satisfying invariance under supported permutations,
the disjoint union sum rule and one controlled invariance property.
Then

* a gate sending the coordinate partition of s to that of t sends
  P(s) to P(t);
* a gate sending the coordinate partition of the complement of s to
  that of the complement of t sends M(s) to M(t).

These give the chamber relations needed in `OAI.NumberTheory.ShaFiniteness.Meter`. To actually
construct a gauge, we build its real dials from P and M on singleton
bits (the two directions of each axis); the Gaussian law and
isometry follow from independence on the bank.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness HeckeWeil.AR ProbabilityTheory

/-- Sends the coordinate partition of I to that of J. -/
@[expose] def Recodes (g : Gate) (I J : Set ℕ) : Prop :=
  ∀ x y, Agree I x y ↔ Agree J (g x) (g y)

namespace Recodes

variable {g k : Gate} {p : Equiv.Perm ℕ} {I J K : Set ℕ}
variable {s t : Finset ℕ}

lemma inv (h : Recodes g I J) : Recodes g⁻¹ J I :=
  fun _ _ => by rw [h, Gate.apply_inv_apply, Gate.apply_inv_apply]

lemma mul (h : Recodes g J K) (h' : Recodes k I J) : Recodes (g*k) I K :=
  fun x y => (h' x y).trans (h _ _)

lemma of_on (h : g.On I) : Recodes g I I := h.agree_iff

private lemma raw_eq : ∀ x y, Reg.raw s x = Reg.raw s y ↔ Agree s x y :=
  fun _ _ => (Reg.raw s).eq_iff

private lemma cube_exists (h : Recodes g s t) :
    ∃ e : (s → Bool) ≃ (t → Bool), ∀ x, e (Reg.raw s x) = Reg.raw t (g x) := by
  obtain ⟨r, hr⟩ := (Reg.raw s).surjective.hasRightInverse
  let f w := Reg.raw t (g (r w))
  have eq (x) : f (Reg.raw s x) = Reg.raw t (g x) := by
    rw [raw_eq, ← h, ← raw_eq]
    exact hr _
  have inj : Function.Injective f := by
    intro w v he
    change Reg.raw t _ = _ at he
    rwa [raw_eq, ← h, ← raw_eq, hr, hr] at he
  have sur : Function.Surjective f := by
    intro w
    obtain ⟨x, rfl⟩ := (Reg.raw t).surjective w
    exact ⟨Reg.raw s (g⁻¹ x), by rw [eq, Gate.apply_inv_apply]⟩
  exact ⟨Equiv.ofBijective f ⟨inj, sur⟩, eq⟩

/-- The resulting isomorphism of word cubes. -/
def cube (h : Recodes g s t) : (s → Bool) ≃ (t → Bool) := h.cube_exists.choose

lemma cube_raw (h : Recodes g s t) (x) :
    h.cube (Reg.raw s x) = Reg.raw t (g x) :=
  h.cube_exists.choose_spec x

lemma card_eq (h : Recodes g s t) : s.card = t.card := by
  apply (pow_right_strictMono₀ (show 1 < (2 : ℕ) from by decide)).injective
  simpa [Nat.card_fun] using Nat.card_congr h.cube

private lemma exists_addr (h : Recodes g s t) :
    ∃ k : Gate, ∃ p : Equiv.Perm ℕ,
      k.Addr p ∧ k.On (s ∪ t : Finset ℕ) ∧
      (∀ i, i ∈ s ↔ p i ∈ t) ∧
      (∀ i, i ∈ (s ∪ t) ↔ p i ∈ (s ∪ t)) := by
  let u := s ∪ t
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa using h.card_eq)
  let L : s → u := Set.inclusion Finset.subset_union_left
  let R : t → u := Set.inclusion Finset.subset_union_right
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair L (R ∘ e)
    (Set.inclusion_injective _) ((Set.inclusion_injective _).comp e.injective)
  let q := Equiv.Perm.ofSubtype p
  obtain ⟨k, hk, ha⟩ := Gate.exists_addr q
    (fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem _ hi) u.finite_toSet
  have eq (i : s) : q i = (e i : ℕ) := by
    change q (L i) = _
    simp [q, hp, R]
  refine ⟨k, q, ha, hk, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, fun i => ?_⟩
  · exact (eq ⟨i, hi⟩).symm ▸ (e _).property
  · obtain ⟨j, hj⟩ := e.surjective ⟨q i, hi⟩
    exact q.injective ((eq j).trans (congrArg Subtype.val hj)) ▸ j.property
  · change i ∈ u ↔ Equiv.Perm.ofSubtype p i ∈ u
    by_cases hi : i ∈ u
    · rw [Equiv.Perm.ofSubtype_apply_of_mem p hi]
      exact iff_of_true hi (p ⟨_, hi⟩).property
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem p hi]

private lemma agree_inter (x y : TapeBits) :
    Agree (I ∩ J) x y ↔ ∃ z, Agree I x z ∧ Agree J z y := by
  classical
  refine ⟨fun h => ⟨fun i => if i ∈ I then x i else y i,
    fun _ hi => (ite_eq_left hi).symm, fun i hi => ?_⟩,
    fun ⟨_, a, b⟩ _ hi => (a _ hi.1).trans (b _ hi.2)⟩
  dsimp
  split
  · exact h i ⟨by assumption, hi⟩
  · rfl

lemma inter {K'} (h : Recodes g I J) (k : Recodes g K K') :
    Recodes g (I ∩ K) (J ∩ K') := by
  intro x y
  rw [agree_inter, agree_inter]
  unfold Recodes at h k
  simp_rw [h, k]
  symm
  exact g.perm.surjective.exists

end Recodes

variable {σ : Type*}

/-- Opposing flags P, M on every page of bits. -/
structure Needle (B : Bank σ) where
  P : Finset ℕ → B.X
  M : Finset ℕ → B.X
  P_on (s) : B.On (bits s) (P s)
  M_on (s) : B.On (bits s) (M s)
  P_neutral (s) : B.Neutral (P s)
  M_neutral (s) : B.Neutral (M s)
  P_plus {s t} : Disjoint s t → cadd (P s) (P t) = P (s ∪ t)
  M_plus {s t} : Disjoint s t → cadd (M s) (M t) = M (s ∪ t)
  antipode (s) : cadd (P s) (M s) = 0
  P_law (s) : displ 0 (P s) = gaussianReal 0 (Real.log 2 * s.card).toNNReal
  P_act {s : Finset ℕ} {g : Gate} : g.On s → B.act g (P s) = P s
  M_act {s : Finset ℕ} {g : Gate} : g.On s → B.act g (M s) = M s
  P_fix {s : Finset ℕ} {g : Gate} : (∀ x, Agree s (g x) x) → B.act g (P s) = P s
  P_displ (s g) :
    displ (P s) (B.act g (P s)) =
      gaussianReal 0 (dist (P s) (B.act g (P s)) ^ 2).toNNReal

namespace Needle
variable {B : Bank σ} (n : Needle B) {s t u : Finset ℕ} {g : Gate}

lemma len_P (s) : len (n.P s) = 0 := by
  simpa only [n.P_law, integral_id_gaussianReal, len_zero, sub_zero] using
    (displ_mean 0 (n.P s)).symm

private lemma act_on {p} (ha : g.Addr p) (hst : ∀ i, i ∈ s ↔ p i ∈ t) :
    B.On (bits t) (B.act g (n.P s)) := by
  have h := (n.P_on s).move (.ofBit p)
  rw [Rename.map_bits, Rename.bit_ofBit, show s.map p.toEmbedding = t from
    Finset.ext fun i => by
      obtain ⟨j, rfl⟩ := p.surjective i
      change p.toEmbedding j ∈ _ ↔ _
      rw [Finset.mem_map', hst]] at h
  rw [B.act_addr ha]
  exact h

private lemma P_gap (h : s ⊆ u) : cadd (n.P s) (n.P (u \ s)) = n.P u := by
  rw [n.P_plus Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

private lemma addr {p} (hs : s ⊆ u) (ht : t ⊆ u)
    (hg : g.On u) (ha : g.Addr p) (hst : ∀ i, i ∈ s ↔ p i ∈ t)
    (hu : ∀ i, i ∈ u ↔ p i ∈ u) :
    B.act g (n.P s) = n.P t := by
  -- The two total flags agree by invariance; compare their decompositions.
  have hst' : ∀ i, i ∈ u \ s ↔ p i ∈ u \ t := fun i => by
    rw [Finset.mem_sdiff, Finset.mem_sdiff, hu i, hst]
  have eq := B.dist_sq_add (disjoint_bits.mpr Finset.disjoint_sdiff)
    (n.act_on ha hst) (n.act_on ha hst') (n.P_on _) (n.P_on _)
    (by rw [B.len_act, n.len_P, n.len_P])
  rw [← B.act_cadd, n.P_gap hs, n.P_gap ht, n.P_act hg, dist_self, sq, zero_mul] at eq
  apply dist_eq_zero.mp
  exact sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp eq.symm).1

private lemma pos_same (h : Recodes g s s) : B.act g (n.P s) = n.P s := by
  -- Factor as a gate supported on s, times a gate fixing s pointwise.
  let k := (Reg.raw s).gate h.cube
  have hk : k.On s := (Reg.raw s).gate_on _
  have he (x) : Agree s ((k⁻¹*g) x) x := by
    rw [Gate.mul_apply, ← Recodes.raw_eq, Reg.gate_inv_apply, ← h.cube_raw]
    exact h.cube.symm_apply_apply _
  rw [show g = k * (k⁻¹*g) from (mul_inv_cancel_left ..).symm,
    B.act_mul, n.P_fix he, n.P_act hk]

/-- Positive partition rule. -/
lemma pos (h : Recodes g s t) : B.act g (n.P s) = n.P t := by
  obtain ⟨k, p, ha, hk, hst, hu⟩ := h.exists_addr
  have hk' : Recodes k s t := ha.agree hst
  rw [show g = k * (k⁻¹*g) from (mul_inv_cancel_left ..).symm, B.act_mul,
    n.pos_same (hk'.inv.mul h)]
  exact n.addr Finset.subset_union_left Finset.subset_union_right hk ha hst hu

private lemma M_gap (h : s ⊆ u) : cadd (n.P (u \ s)) (n.M u) = n.M s := by
  have eq := B.interchange (disjoint_bits.mpr Finset.disjoint_sdiff)
    (B.on_zero _) (n.P_on (u \ s)) (n.M_on s) (n.M_on (u \ s))
  rwa [zero_cadd, n.M_plus Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h,
    n.antipode, zero_cadd, cadd_zero] at eq

/-- Negative partition rule (note complements). -/
lemma neg (h : Recodes g (s : Set ℕ)ᶜ (t : Set ℕ)ᶜ) :
    B.act g (n.M s) = n.M t := by
  obtain ⟨a, ha⟩ := g.finite
  let u := a ∪ (s ∪ t)
  have hu : g.On u := ha.mono (show a ⊆ u from Finset.subset_union_left)
  have hs : s ⊆ u := Finset.subset_union_left.trans Finset.subset_union_right
  have ht : t ⊆ u := Finset.subset_union_right.trans Finset.subset_union_right
  have hc : Recodes g (↑(u \ s)) (↑(u \ t)) := by
    rw [Finset.coe_sdiff, Finset.coe_sdiff]
    exact (Recodes.of_on hu).inter h
  rw [← n.M_gap hs, B.act_cadd, n.M_act hu, n.pos hc, n.M_gap ht]

/-! ### Extending the two flags to dials -/

open MeasureTheory

private def point (i : ℕ) (a : ℝ) : B.X :=
  if 0 ≤ a then dil a (n.P {i}) else dil (-a) (n.M {i})

private lemma point_on (i a) : B.On (bits {i}) (n.point i a) := by
  rw [point]
  split
  · exact (n.P_on _).dil _
  · exact (n.M_on _).dil _

private lemma point_neutral (i a) : B.Neutral (n.point i a) := by
  rw [point]
  split
  · exact (n.P_neutral _).dil _
  · exact (n.M_neutral _).dil _

private lemma point_zero (i) : n.point i 0 = 0 := by simp [point]

private lemma point_law (i a b) :
    displ (n.point i b) (n.point i a) =
      gaussianReal 0 (Real.log 2 * (a-b)^2).toNNReal := by
  obtain ⟨S, h, hp, hm⟩ := exists_maxFlat_pair (n.P {i}) (n.M {i})
  obtain ⟨μ, m⟩ := h.scores
  have all (c) : n.point i c ∈ S ∧ ∀ᵐ ω ∂μ, ω (n.point i c) = c * ω (n.P {i}) := by
    rw [point]
    split
    · exact ⟨h.flat.dil_mem hp _, m.ae_dil hp (by assumption)⟩
    · rename_i hc
      refine ⟨h.flat.dil_mem hm _, ?_⟩
      filter_upwards [m.ae_dil hm (neg_nonneg.mpr (le_of_not_ge hc)),
        m.ae_cadd hp hm, m.ae_zero] with ω hd he hz
      rw [n.antipode, hz] at he
      rw [hd, eq_neg_of_add_eq_zero_right he.symm, neg_mul_neg]
  have q := m.map_diff (all b).1 (all a).1
  have p := m.map_eval hp
  rw [ENNReal.ofReal_one, one_smul] at q p
  rw [n.P_law, Finset.card_singleton, Nat.cast_one, mul_one] at p
  rw [← q]
  refine Eq.trans (b := μ.map ((fun x => (a-b)*x) ∘ (fun ω => ω (n.P {i})))) (Measure.map_congr ?_) ?_
  · filter_upwards [(all a).2, (all b).2] with ω ha hb
    simp only [Function.comp_apply, sub_mul, ha, hb]
  · rw [← Measure.map_map (by fun_prop) (by fun_prop), p, gaussianReal_map_const_mul, mul_zero,
      mul_comm (Real.log 2), Real.toNNReal_mul (sq_nonneg _), Real.toNNReal_of_nonneg (sq_nonneg _)]

private def partialDial (a : Vec) : ℕ → B.X
| 0 => 0
| i+1 => cadd (n.point i (a i)) (partialDial a i)

private lemma partial_on (a i) : B.On (bits (Finset.range i)) (n.partialDial a i) := by
  induction i with
  | zero => exact B.on_zero _
  | succ i ih =>
    rw [partialDial, Finset.range_add_one]
    exact ((n.point_on _ _).mono (bits_mono (by simp))).cadd
      (ih.mono (bits_mono (Finset.subset_insert ..)))

private lemma partial_law (a b i) :
    displ (n.partialDial b i) (n.partialDial a i) =
      gaussianReal 0 (Real.log 2 * ∑ j ∈ Finset.range i, ((a-b) j)^2).toNNReal := by
  have l := Real.log_nonneg (show 1 ≤ (2 : ℝ) from by norm_num)
  induction i with
  | zero => simp [partialDial, displ_self, B.rate_eq]
  | succ i ih =>
    rw [partialDial, partialDial,
      B.displ_add (disjoint_bits.mpr (Finset.disjoint_singleton_left.mpr
        Finset.notMem_range_self))
        (n.point_on _ _) (n.partial_on _ _) (n.point_on _ _) (n.partial_on _ _),
      ih, point_law, gaussianReal_conv_gaussianReal,
      Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self, mul_add,
      Real.toNNReal_add (by positivity) (by positivity), add_zero, Finsupp.sub_apply]

private lemma partial_neutral (a i) : B.Neutral (n.partialDial a i) := by
  induction i with
  | zero => exact B.neutral_zero
  | succ _ ih => exact (n.point_neutral _ _).cadd ih

private lemma partial_supp (a i) :
    B.On (bits a.support) (n.partialDial a i) := by
  induction i with
  | zero => exact B.on_zero _
  | succ i ih =>
    rw [partialDial]
    by_cases h : a i = 0
    · rwa [h, point_zero, zero_cadd]
    · exact ((n.point_on _ _).mono (bits_mono (by simpa using h))).cadd ih

open Filter

private def stop (a : Vec) : ℕ := a.support.sup id + 1

private lemma stop_ev (a : Vec) {i} (hi : stop a ≤ i) :
    a.support ⊆ Finset.range i :=
  fun _ hj => Finset.mem_range.mpr
    (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) hi)

private def dial (a : Vec) : B.X := n.partialDial a (stop a)

private lemma partial_ev (a : Vec) :
    ∀ᶠ i in atTop, n.partialDial a i = n.dial a := by
  refine (eventually_ge_atTop (stop a)).mono fun i hi => ?_
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have he : a i = 0 := Finsupp.notMem_support_iff.mp
      (fun h => Finset.notMem_range_self (stop_ev a hi h))
    rwa [partialDial, he, point_zero, zero_cadd]

private lemma dial_total {a : Vec} {p : Finset ℕ → B.X}
    (hp : ∀ {v w}, Disjoint v w → cadd (p v) (p w) = p (v ∪ w))
    (ha : ∀ i ∈ a.support, n.point i (a i) = p {i}) :
    n.dial a = p a.support := by
  have eq (i) : n.partialDial a i = p (Finset.range i ∩ a.support) := by
    induction i with
    | zero =>
      have e := dist_cadd_left (p ∅) (p ∅)
      rw [hp (by simp), Finset.empty_union, dist_self, size] at e
      simp [partialDial, dist_eq_zero.mp e.symm]
    | succ i ih =>
      rw [partialDial, ih, Finset.range_add_one, Finset.inter_insert]
      split
      · rw [ha i (by assumption), hp (by simp), Finset.singleton_union]
      · rw [Finsupp.notMem_support_iff.mp (by assumption), point_zero, zero_cadd]
  rw [dial, eq, Finset.inter_eq_right.mpr (stop_ev _ le_rfl)]

private lemma dial_P (s) : n.dial (ones s) = n.P s := by
  rw [n.dial_total n.P_plus, support_ones]
  rw [support_ones]
  intro i hi
  simp [point, ones_apply, hi]

private lemma dial_M (s) : n.dial (-ones s) = n.M s := by
  rw [n.dial_total n.M_plus, Finsupp.support_neg, support_ones]
  rw [Finsupp.support_neg, support_ones]
  intro i hi
  simp [point, ones_apply, hi]

private lemma dial_zero : n.dial 0 = 0 := by
  have e (i) : n.partialDial 0 i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [partialDial, ih, Finsupp.zero_apply, point_zero, cadd_zero]
  exact e _

private lemma dial_joint (a b) :
    displ (n.dial b) (n.dial a) = gaussianReal 0 (varianceBits (a-b)).toNNReal := by
  obtain ⟨i, ⟨ha, hb⟩, hi⟩ :=
    (((n.partial_ev a).and (n.partial_ev b)).and (eventually_ge_atTop (stop (a-b)))).exists
  rw [← ha, ← hb, partial_law, varianceBits_eq (stop_ev _ hi)]

/-- Extend to a full gauge. -/
def gauge (n : Needle B) : Gauge B where
  action := B.gate
  dial := n.dial
  dial_zero := n.dial_zero
  dial_dist_sq a b := by
    rw [B.rate_eq, one_mul, dist_comm, ← displ_second (bt_tight _) (bt_tight _),
      n.dial_joint]
    have h := variance_id_gaussianReal (μ := 0) (v := (varianceBits (a-b)).toNNReal)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa only [id_eq, integral_id_gaussianReal, sub_zero,
      Real.coe_toNNReal _ (varianceBits_nonneg _)] using h
  dial_law a := by
    rw [B.rate_eq, ENNReal.ofReal_one, one_smul]
    simpa only [dial_zero, sub_zero] using n.dial_joint a 0
  pos s t g h := by rw [dial_P, dial_P]; exact n.pos h
  neg s t g h := by rw [dial_M, dial_M]; exact n.neg h
  action_eq := rfl
  dial_on a := n.partial_supp a _
  dial_neutral a := n.partial_neutral a _
  dial_displ s g := by
    rw [dial_P]
    exact n.P_displ s g

end Needle
end OAI.NumberTheory.BSD.C14
