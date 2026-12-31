module

public import OAI.NumberTheory.Langlands.BlochKato.StabilizeAPI
import OAI.NumberTheory.Langlands.BlochKato.Ambient.StableLocus
import OAI.NumberTheory.Langlands.BlochKato.Ambient.Sheet
import OAI.NumberTheory.Langlands.Mark.Carries
import OAI.Geometry.Langlands.CAT0Products
import OAI.NumberTheory.Langlands.CAT0Projection
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination

/-!
# Swap descent by fresh midpoints

Use approximate split candidates on enlarged registers,
of the form `dist (x ⊗ u) (y ⊗ z) ≤ δ`: here u is on spare registers,
y and z use respective factors of the original label and **disjoint**
spares. Approximate candidates with disjoint spares are midpoint closed.
Thus minimizing norm gives convergence even with a freshness
constraint on spares: comparing any two candidates via a third one.
The limits of y and z are finally supported, as one can escape
each finitary circuit test.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Mark ArithmeticIntersections.Packet WithLp

/-- Minimization with fresh witnesses. -/
theorem freshMin {I X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    [SemilatticeSup I] [Nonempty I]
    (S : I → Set X) (hs : Antitone S) (o : X) (b : ℝ)
    (hi : ∀ i, ∃ x ∈ S i, dist x o ^ 2 ≤ b)
    (hm : ∀ i, ∀ x ∈ S i, ∃ j, ∀ y ∈ S j, interp x y (1/2) ∈ S i) :
    ∃ z, ∀ i, z ∈ closure (S i) := by
  let T := {c : ℝ | ∃ i, ∀ x ∈ S i, c ≤ dist x o ^ 2}

  have tn : T.Nonempty := ⟨0, Classical.ofNonempty, fun _ _ => sq_nonneg _⟩
  have tb : BddAbove T := by
    refine ⟨b, ?_⟩
    rintro _ ⟨i, h⟩
    obtain ⟨x, hx, k⟩ := hi i
    exact (h x hx).trans k
  let L := sSup T
  obtain ⟨a, ha, hL, ht⟩ := exists_seq_strictAnti_tendsto L
  have picks (p : I × ℕ) : ∃ x ∈ S p.1, dist x o ^ 2 < a p.2 := by
    by_contra! h
    exact (hL p.2).not_ge (le_csSup tb ⟨_, h⟩)
  choose f hf hfa using picks
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨c, ⟨i, hi⟩, hic⟩ := exists_lt_of_lt_csSup tn
      (show L - (ε/2)^2 / 4 < L from sub_lt_self _ (by positivity))
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show L < c + (ε/2)^2/4 by linarith))).exists
    have d (p q : I × ℕ) (hp : n ≤ p.2) (hq : n ≤ q.2)
        (h : interp (f p) (f q) (1/2) ∈ S i) : dist (f p) (f q) < ε/2 := by

      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      linarith [hi _ h, dist_interp_sq_le (f p) (f q) o
        (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num),
        (hfa p).trans_le (ha.antitone hp), (hfa q).trans_le (ha.antitone hq)]
    refine ⟨(i,n), fun p hp q hq => ?_⟩
    obtain ⟨j, hj⟩ := hm i _ (hs hp.1 (hf p))
    obtain ⟨k, hk⟩ := hm i _ (hs hq.1 (hf q))
    let r := (j ⊔ k, n)
    exact (dist_triangle_right _ _ (f r)).trans_lt
      ((add_lt_add (d p r hp.2 le_rfl (hj _ (hs le_sup_left (hf r))))
        (d q r hq.2 le_rfl (hk _ (hs le_sup_right (hf r))))).trans_eq (add_halves _))
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨z, fun i => isClosed_closure.mem_of_tendsto hz
    ((Filter.eventually_ge_atTop (i,0)).mono fun p hp => subset_closure (hs hp.1 (hf p)))⟩

namespace Ambient.Law

open Geometry.Langlands Langlands

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]
  [CAT0 X]
variable {M : Ambient X} (h : M.Law) {s t : Set Wire} {x x' y y' : X}

include h

theorem interp_on (hx : On s x) (hx' : On s x') (a) : On s (interp x x' a) :=
  ⟨hx.1,
    fun g hg => ((h.isometry_sym g).interp _ _ _).trans
      (congrArg₂ (fun u v => interp u v a) (hx.2.1 g hg) (hx'.2.1 g hg)),
    fun c hc => ((h.isometry_circuit c).interp _ _ _).trans
      (congrArg₂ (fun u v => interp u v a) (hx.2.2 c hc) (hx'.2.2 c hc))⟩

theorem tensor_interp (d : Disjoint s t) (hx : On s x) (hx' : On s x')
    (hy : On t y) (hy' : On t y') {a} (lo : 0 ≤ a) (hi : a ≤ 1) :
    M.tensor (interp x x' a) (interp y y' a) = interp (M.tensor x y) (M.tensor x' y') a := by
  have i := h.interp_on hx hx' a
  have j := h.interp_on hy hy' a

  apply eq_interp lo hi
  · apply le_of_sq_le_sq _ (by positivity)
    rw [h.dist_tensor i hx j hy d, dist_interp_left _ _ lo hi, dist_interp_left _ _ lo hi,
      mul_pow a (dist (M.tensor _ _) _), h.dist_tensor hx hx' hy hy' d]
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hi) dist_nonneg)
    rw [h.dist_tensor i hx' j hy' d, dist_interp_right _ _ lo hi, dist_interp_right _ _ lo hi,
      mul_pow (1-a) (dist (M.tensor _ _) _), h.dist_tensor hx hx' hy hy' d]
    exact le_of_eq (by ring)

omit [CAT0 X] in
theorem escape [Compatible X] (hs : IsReg s)
    (ha : ∀ w : Finset Wire, ∀ ε > (0:ℝ),
      ∃ y t, On (s ∪ t) y ∧ Disjoint (w : Set Wire) t ∧ dist x y < ε) :
    On s x := by
  have fixed (c : Circuit) (hc : Moves sᶜ c) : c • x = x := by
    apply dist_eq_zero.mp
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
    obtain ⟨w, hw, hm⟩ := c.exists_moves
    obtain ⟨y, t, hy, d, l⟩ := ha hw.toFinset _ (half_pos hε)
    rw [Set.Finite.coe_toFinset] at d
    have p := hy.2.2 c ((hm.inter hc).mono (by
      rw [Set.compl_union]
      exact Set.subset_inter Set.inter_subset_right (Set.inter_subset_left.trans d.subset_compl_right)))
    have q := h.dist_circuit c x y
    rw [p] at q
    linarith [dist_triangle_right (c • x) x y]

  refine ⟨hs, fun g hg => dist_eq_zero.mp ?_, fixed⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
  obtain ⟨y, t, hy, -, l⟩ := ha ∅ _ (half_pos hε)
  obtain ⟨c, hc, -, k, -⟩ := exists_simulates X hy.1 g hg
  have q := h.dist_sym g x y
  have r := h.dist_circuit c x y
  rw [fixed c hc, ← k y hy.2.1] at r
  linarith [dist_triangle_right (g • x) x (g • y)]

omit h in
def trial (M : Ambient X) (s t : Set Wire) (x : X) (δ : ℝ)
    (w : Finset Wire) (p : WithLp 2 (X × X)) : Prop :=
  ∃ (a b : Set Wire) (u : X),
    Disjoint (w : Set Wire) (a ∪ b) ∧
    Disjoint (s ∪ t) (a ∪ b) ∧ Disjoint (s ∪ a) (t ∪ b) ∧
    On (a ∪ b) u ∧ On (s ∪ a) p.fst ∧ On (t ∪ b) p.snd ∧
    dist (M.tensor x u) (M.tensor p.fst p.snd) ≤ δ

variable {δ : ℝ}

theorem midpoint_trial (hx : On (s ∪ t) x) (w) (p) (hp : trial M s t x δ w p) :
    ∃ w', ∀ q, trial M s t x δ w' q → trial M s t x δ w (interp p q (1/2)) := by
  classical
  obtain ⟨a, b, u, dw, d, e, hu, hp, kp, dp⟩ := hp
  refine ⟨w ∪ hu.1.finite.toFinset, ?_⟩
  rintro q ⟨a', b', v, dw', d', e', hv, hq, kq, dq⟩
  rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.disjoint_union_left] at dw'
  have ds : Disjoint ((s ∪ a) ∪ (s ∪ a')) ((t ∪ b) ∪ (t ∪ b')) := by
    have cross {a b a' b' : Set Wire} (e : Disjoint (s ∪ a) (t ∪ b))
        (e' : Disjoint (s ∪ a') (t ∪ b')) (k : Disjoint (a ∪ b) (a' ∪ b')) :
        Disjoint (s ∪ a) (t ∪ b') :=
      Set.disjoint_union_left.mpr ⟨e'.mono_left Set.subset_union_left,
        Set.disjoint_union_right.mpr
          ⟨e.mono Set.subset_union_right Set.subset_union_left,
           k.mono Set.subset_union_left Set.subset_union_right⟩⟩
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨e, cross e e' dw'.2⟩,
      Set.disjoint_union_right.mpr ⟨cross e' e dw'.2.symm, e'⟩⟩

  refine ⟨a ∪ a', b ∪ b', interp u v (1/2), ?_⟩
  rw [show (a ∪ a') ∪ (b ∪ b') = (a ∪ b) ∪ (a' ∪ b') by ac_rfl,
    show s ∪ (a ∪ a') = (s ∪ a) ∪ (s ∪ a') by ext; simp; tauto,
    show t ∪ (b ∪ b') = (t ∪ b) ∪ (t ∪ b') by ext; simp; tauto, interp_prodLp]
  have d₀ := Set.disjoint_union_right.mpr ⟨d,d'⟩
  have uu := hu.mono (hu.1.union hv.1) Set.subset_union_left
  have vv := hv.mono (hu.1.union hv.1) Set.subset_union_right

  have p₁ := hp.mono (hp.1.union hq.1) Set.subset_union_left
  have q₁ := hq.mono (hp.1.union hq.1) Set.subset_union_right
  have p₂ := kp.mono (kp.1.union kq.1) Set.subset_union_left
  have q₂ := kq.mono (kp.1.union kq.1) Set.subset_union_right
  refine ⟨Set.disjoint_union_right.mpr ⟨dw,dw'.1⟩, d₀, ds,
    h.interp_on uu vv _, h.interp_on p₁ q₁ _, h.interp_on p₂ q₂ _, ?_⟩
  have lo : (0 : ℝ) ≤ 1/2 := by norm_num
  have hi : (1 : ℝ)/2 ≤ 1 := by norm_num
  change dist _ (M.tensor (interp _ _ _) (interp _ _ _)) ≤ _
  rw [← interp_self x (1/2), h.tensor_interp d₀ hx hx uu vv lo hi,
    h.tensor_interp ds p₁ q₁ p₂ q₂ lo hi]
  exact (dist_interp_interp_le _ _ _ _ lo hi).trans (by linarith)

def targets (s t : Set Wire) : Set (WithLp 2 (X × X)) := {z | On s z.fst ∧ On t z.snd}

omit [CAT0 X] in
theorem dist_target (d : Disjoint s t) {p q : WithLp 2 (X × X)}
    (hp : p ∈ targets s t) (hq : q ∈ targets s t) :
    dist (M.tensor p.fst p.snd) (M.tensor q.fst q.snd) = dist p q := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_prodLp, h.dist_tensor hp.1 hq.1 hp.2 hq.2 d]

theorem descended [CompleteSpace X] [Compatible X]
    (hs : IsReg s) (ht : IsReg t) (d : Disjoint s t) (hx : On (s ∪ t) x) {b : ℝ}
    (hi : ∀ w, ∃ p, trial M s t x δ w p ∧ dist p (toLp 2 (0,0)) ^ 2 ≤ b) :
    ∃ p : WithLp 2 (X × X), p ∈ targets s t ∧ dist x (M.tensor p.fst p.snd) ≤ δ := by
  classical
  let S (w : Finset Wire) := {p | trial M s t x δ w p}
  have anti : Antitone S := by
    rintro _ _ l _ ⟨a, b, u, d, q⟩
    exact ⟨a, b, u, d.mono_left l, q⟩
  obtain ⟨p, hp⟩ := freshMin S anti (toLp 2 (0,0)) b hi (h.midpoint_trial hx)

  have pf : On s p.fst := by
    refine h.escape hs (fun w ε hε => ?_)
    obtain ⟨q, ⟨a,b,u,d,_,_,_,m,_⟩, l⟩ := Metric.mem_closure_iff.mp (hp w) ε hε
    refine ⟨q.fst, a, m, d.mono_right Set.subset_union_left, lt_of_le_of_lt ?_ l⟩
    apply le_of_sq_le_sq _ dist_nonneg
    rw [dist_sq_prodLp]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have ps : On t p.snd := by
    refine h.escape ht (fun w ε hε => ?_)
    obtain ⟨q, ⟨a,b,u,d,_,_,_,_,m,_⟩, l⟩ := Metric.mem_closure_iff.mp (hp w) ε hε
    refine ⟨q.snd, b, m, d.mono_right Set.subset_union_right, lt_of_le_of_lt ?_ l⟩
    apply le_of_sq_le_sq _ dist_nonneg
    rw [dist_sq_prodLp]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨p, ⟨pf, ps⟩, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨q, ⟨a,b,u,_,d',e,hu,f,g,hδ⟩, l⟩ := Metric.mem_closure_iff.mp (hp ∅) ε hε
  have r : p ∈ targets (s ∪ a) (t ∪ b) :=
    ⟨pf.mono f.1 Set.subset_union_left, ps.mono g.1 Set.subset_union_left⟩

  have py := h.tensor_on pf ps d
  have close := (dist_triangle_right (M.tensor x u) (M.tensor p.fst p.snd)
    (M.tensor q.fst q.snd)).trans (add_le_add hδ
      ((h.dist_target e r (q := q) ⟨f, g⟩).trans_le l.le))
  refine le_trans ?_ close
  apply le_of_sq_le_sq _ dist_nonneg
  have eq := h.dist_tensor hx py hu (h.zero_on hu.1) d'
  rw [h.tensor_zero py] at eq
  rw [eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem pair_nonpos (hs : IsReg s) (x) (a) :
    pairing x (M.line s a) + pairing x (M.line s (-a)) ≤ 0 := by
  have e : dist (M.line s a) 0 = dist (M.line s (-a)) 0 := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [h.line_sq hs, h.line_sq hs (-a), neg_sq]
  have d : dist (M.line s a) (M.line s (-a)) = 2 * dist (M.line s a) 0 := by
    conv_rhs => rw [← h.line_zero hs, h.dist_line _ _ hs]
    rw [h.dist_line _ _ hs, show a - -a = 2*a by ring, sub_zero, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
  have lo : (0 : ℝ) ≤ 1/2 := by norm_num
  have hi : (1 : ℝ)/2 ≤ 1 := by norm_num
  have m : 0 = interp (M.line s a) (M.line s (-a)) (1/2) :=
    eq_interp lo hi (by rw [d, dist_comm]; linarith)
      (by rw [d, dist_comm (0:X), e]; linarith)
  have l := dist_interp_sq_le (M.line s a) (M.line s (-a)) x lo hi
  rw [← m, d, e, dist_comm, dist_comm (M.line s a) x, dist_comm (M.line s (-a)) x] at l
  rw [pairing, pairing, e]
  linear_combination l

omit [CAT0 X] in
theorem closed_on (hs : IsReg s) : IsClosed {x : X | On s x} := by
  simpa only [On, hs, true_and] using h.isClosed_holds s

theorem projected [CompleteSpace X] (hs : IsReg s) (ht : IsReg t) (d : Disjoint s t)
    (hx : M.Parallel (s ∪ t) x)
    (candidate : ∃ p : WithLp 2 (X × X), p ∈ targets s t ∧ dist x (M.tensor p.fst p.snd) ≤ δ) :
    ∃ y ∈ M.locus s, ∃ z ∈ M.locus t, dist x (M.tensor y z) ≤ δ := by
  let T : Set (WithLp 2 (X × X)) := targets s t
  have hc : IsClosed T :=
    ((h.closed_on hs).preimage (WithLp.continuous_fst ..)).inter
      ((h.closed_on ht).preimage (WithLp.continuous_snd ..))
  let : CompleteSpace T := hc.completeSpace_coe
  let f (p : T) := M.tensor p.val.fst p.val.snd
  have hf : Isometry f :=
    Isometry.of_dist_eq fun p q => h.dist_target d p.property q.property
  have line r : M.line (s ∪ t) r ∈ Set.range f :=
    ⟨⟨toLp 2 (_, _), h.line_on r hs, h.line_on r ht⟩, (h.line_tensor r hs ht d).symm⟩

  have cv : GeoConvex (Set.range f) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ r lo hi
    exact ⟨⟨toLp 2 (_, _), h.interp_on p.property.1 q.property.1 r,
      h.interp_on p.property.2 q.property.2 r⟩,
      h.tensor_interp d p.property.1 q.property.1 p.property.2 q.property.2 lo hi⟩
  have hp := cv.isGeoProj hf.isClosedEmbedding.isClosed_range.isComplete ⟨_,line 0⟩ x
  obtain ⟨p, he⟩ := hp.mem
  rw [← he] at hp
  have pp : M.Parallel (s ∪ t) (M.tensor p.val.fst p.val.snd) := by
    apply h.parallel_of_sq_le (hs.union ht) hx 0
    intro a
    change dist (f p) _ ^ 2 + dist (f p) _ ^ 2 ≤ _
    linarith [hp.obtuse _ (line a), hp.obtuse _ (line (-a)), sq_nonneg (dist x (f p))]
  obtain ⟨q, qt, qδ⟩ := candidate
  refine ⟨_, ⟨p.property.1, ?_⟩, _, ⟨p.property.2, ?_⟩,
    (hp.min (Set.mem_range_self (⟨q,qt⟩ : T))).trans qδ⟩
  all_goals
    intro a
    have k := pp a
    rw [h.pairing_tensor_line d p.property.1 p.property.2,
      h.pairing_tensor_line d p.property.1 p.property.2] at k
    linarith [h.pair_nonpos hs p.val.fst a, h.pair_nonpos ht p.val.snd a]

theorem swap_pf [CompleteSpace X] [Compatible X]
    (hs : M.StabSpec) : Swap M.stab := by
  intro A B x
  obtain ⟨p, -⟩ := Place.exists_disjoint A (Local.of_finite Set.finite_empty)
  obtain ⟨q, k⟩ := Place.exists_disjoint B (Local.of_finite p.finite)
  have d := k.symm
  let R : Place (A.prod B) := p.prod q d
  let z := M.eval R x
  let δ := dist (x ⊗ₑ x) (push (swapFirst A B) (x ⊗ₑ x))
  suffices hi : ∀ w, ∃ l, trial M p.wires q.wires z δ w l ∧
      dist l (toLp 2 (0,0)) ^ 2 ≤ dist x 0 ^ 2 + dist x 0 ^ 2 by
    obtain ⟨u, hu, v, hv, e⟩ := h.projected (x := z) p.isReg q.isReg d (hs.parallel R x)
      (h.descended (x := z) p.isReg q.isReg d (hs.on R x) hi)
    obtain ⟨a, rfl⟩ := hs.surj A p u hu.1.2 hu.2
    obtain ⟨b, rfl⟩ := hs.surj B q v hv.1.2 hv.2
    refine ⟨a, b, ?_⟩
    rw [← hs.dist_eval (p.prod q d), hs.tens]
    exact e
  intro w
  obtain ⟨r, dr⟩ := Place.exists_disjoint A
    (Local.of_finite ((p.finite.union q.finite).union w.finite_toSet))
  obtain ⟨s, ds⟩ := Place.exists_disjoint B
    (Local.of_finite (((p.finite.union q.finite).union w.finite_toSet).union r.finite))

  obtain ⟨ds, sr⟩ := Set.disjoint_union_right.mp ds
  obtain ⟨ds, sw⟩ := Set.disjoint_union_right.mp ds
  obtain ⟨dr, rw'⟩ := Set.disjoint_union_right.mp dr
  obtain ⟨sp,sq⟩ := Set.disjoint_union_right.mp ds
  obtain ⟨rp,rq⟩ := Set.disjoint_union_right.mp dr
  let S : Place (A.prod B) := r.prod s sr.symm
  let L : Place (A.prod B) := p.prod s sp.symm
  let U : Place (A.prod B) := r.prod q rq
  have d0 : Disjoint R.wires S.wires :=
    Set.disjoint_union_right.mpr ⟨dr.symm, ds.symm⟩
  have d1 : Disjoint L.wires U.wires :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨rp.symm,d⟩, Set.disjoint_union_right.mpr ⟨sr,sq⟩⟩
  refine ⟨toLp 2 (M.eval L x, M.eval U x), ?_, ?_⟩
  · refine ⟨s.wires, r.wires, M.eval S x, Set.disjoint_union_right.mpr ⟨sw.symm,rw'.symm⟩, ?_⟩
    rw [Set.union_comm s.wires, Set.union_comm q.wires r.wires]
    refine ⟨d0, d1, hs.on S x, hs.on L x, hs.on U x, ?_⟩
    have tr : (R.prod S d0).trans (swapFirst A B).toEquiv.symm = U.prod L d1.symm :=
      Place.ext (by simp only [R,U,L,S,Place.wires_prod,Place.wires_trans]; ac_rfl) rfl

    unfold δ
    rw [← hs.dist_eval (R.prod S d0), hs.push, tr, hs.tens, hs.tens,
      h.tensor_comm (hs.on U x) (hs.on L x) d1.symm]
    exact le_rfl
  · have e (p : Place (A.prod B)) : dist (M.eval p x) 0 = dist x 0 := by
      rw [← hs.zero _ p, hs.dist_eval]
    rw [dist_sq_toLp]
    dsimp only
    rw [e, e]

end Ambient.Law

public theorem stabilize_pf : StabilizeAPI where
  stabilize _ h :=
    have k := Ambient.stabilize_spec h
    ⟨k, h.swap_pf k, fun _ => k.isCone h⟩

end OAI.NumberTheory.Langlands.BlochKato
