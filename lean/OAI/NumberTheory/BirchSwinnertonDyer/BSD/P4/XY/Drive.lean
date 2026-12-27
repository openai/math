module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Begins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.YStamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Codec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Close
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellStamp

/-!
# Transfer

Vary the cutoff and the fees. Assemble packets simultaneously marking a basis,
compare, transfer.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
open _root_.CategoryTheory CategoryTheory Filter P2 Log Bead Y P5.Lie

variable {C : Context}

/-! ## Exact formulas -/

lemma unary_val (b : ℝ) (p : Nat.Primes) (w : Wrd Unit) (P : Width) :
    GM.val b (Letter.mean p) w (LegTwist.unary () (totalPole P)) =
      Fintype.card w.ι * (span P + w.margin (Letter.mean p) ()) / b := by
  rw [GM.val_eq, Matrix.det_unique]
  simp [GM.diag, span_width]

lemma eval_twist (P : Width) (x : (hub C).α) :
    ((Scroll.master C).twist P).eval x = LegTwist.unary () (totalPole P) :=
  LegTwist.eval_unary ..

lemma unary_acyclic (G : SimpleGraph Unit) : G.IsAcyclic := by
  have : G = ⊥ := by ext ⟨⟩ ⟨⟩; simp
  simp [this]

lemma rank_book (B : Bead C) {w : Wrd Unit} (A : Book C B.toSpec w)
    {P : Width} (hp : eaves C B.toSpec w ≤ P) (p : Nat.Primes) :
    C.R.rankA.raw (𝟙 ((A.vp P).raw B.x)) =
      Fintype.card w.ι * (span P + w.margin (Letter.mean p) ()) / C.R.b := by
  refine (WX.Box.rank_formula (eaves_sound hp) rfl B.x (unary_acyclic _)
    ((A.rep hp).change (VP.eval B.x)) p).trans ?_
  change GM.val _ _ w (((Scroll.master C).twist P).eval B.x) = _
  rw [eval_twist, unary_val]

lemma rank_wire (B : Bead C) {P : Width} (hp : B.roofS ≤ P) :
    C.R.rankA.raw (𝟙 (B.wireSec P)) = span P / C.R.b := by
  refine (rank_book B B.bookS hp default).trans ?_
  have : Fintype.card (1 : Wrd Unit).ι = 1 := rfl
  simp [this]

lemma rank_page (B : Bead C) (V : Primary) {P : Width} (hp : B.roof V ≤ P) (p : Nat.Primes) :
    C.R.rankA.raw (𝟙 (B.sec V P)) =
      Fintype.card V.obj.ι * (span P + Real.exp B.lo * V.mean p) / C.R.b := by
  refine (rank_book B (B.book V) hp p).trans ?_
  simp [plus]
  rw [mul_comm (V.mean p)]
  rfl

/-! ## Cutoff and width

Choose an auxiliary bead with low cutoff by vanishing mean correction.
Then, given an input width high enough for that auxiliary bead, fixed,
we may absorb any O(1/d) fee into a small positive width increment.
The resulting fixed (!) output width has rank within any prescribed tolerance
(modelled below against a general sequence tending to zero).
-/

open scoped Topology

lemma span_smul (c : ℝ) (P : Width) : span (c • P) = c * span P := by
  simp [span_width, totalPole]

lemma low (B : Bead C) (V : Primary) {η : ℝ} (hη : 0 < η) (p : Nat.Primes) :
    ∃ s : Spec, s.lo ≤ B.lo ∧
      Fintype.card V.obj.ι * (Real.exp s.lo * V.mean p) / C.R.b < η := by
  have tend := ((Real.tendsto_exp_atBot.mul_const (V.mean p)).const_mul
    (Fintype.card V.obj.ι : ℝ)).div_const C.R.b
  simp only [zero_mul, mul_zero, zero_div] at tend
  obtain ⟨a, ha, ha'⟩ := ((eventually_le_atBot B.lo).and (tend.eventually (gt_mem_nhds hη))).exists
  refine ⟨⟨a, a + Real.log 2, lt_add_of_pos_right _ (Real.log_pos ?_), le_rfl⟩, ha, ha'⟩
  norm_num

theorem close_ranks (B : Bead C) (V : Primary) {η : ℝ} (hη : 0 < η)
    {fee : ℕ → ℝ} (small : Tendsto fee atTop (𝓝 0)) :
    ∃ s : Spec, s.lo ≤ B.lo ∧
      ∀ {P : Width}, B.roofS ≤ P → (s.on C B.x).roof V ≤ P →
      ∀ {h : ℝ}, P infinity < h →
      ∀ F : V.obj.ι → Width, (∀ i, 0 ≤ F i) →
      ∃ Q ≥ P, Q infinity ≤ h ∧
        (∀ i, ∀ᶠ n in atTop, P + fee n • F i ≤ Q) ∧
        C.R.rankA.raw (𝟙 ((s.on C B.x).sec V Q)) ≤
          Fintype.card V.obj.ι * C.R.rankA.raw (𝟙 (B.wireSec P)) + η := by
  let p : Nat.Primes := default
  obtain ⟨s, hs, hμ⟩ := low B V hη p
  refine ⟨s, hs, ?_⟩
  intro P hp hp' h hh F hF
  let G := ∑ i, F i
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => hF _
  let μ := Real.exp s.lo * V.mean p
  let r (t : ℝ) := Fintype.card V.obj.ι * (t * span G + μ) / C.R.b
  have hr : r 0 < η := by simpa only [r, zero_mul, zero_add] using hμ
  let q (t : ℝ) := P infinity + t * G infinity
  have hq : q 0 < h := by simpa only [q, zero_mul, add_zero] using hh
  have rc : Continuous r := by unfold r; fun_prop
  have qc : Continuous q := by unfold q; fun_prop
  have tpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hrt, hqt⟩ := (tpos.and (eventually_nhdsWithin_of_eventually_nhds
    ((rc.continuousAt.eventually (gt_mem_nhds hr)).and
      (qc.continuousAt.eventually (gt_mem_nhds hq)))) :
        ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ r t < η ∧ q t < h).exists
  have le : P ≤ P + t • G := le_add_of_nonneg_right (smul_nonneg ht.le hG)
  refine ⟨P + t • G, le, hqt.le, fun i => ?_, ?_⟩
  · have hFG : F i ≤ G := Finset.single_le_sum (fun j _ => hF j) (Finset.mem_univ _)
    filter_upwards [small.eventually (ge_mem_nhds ht)] with n hn
    exact add_le_add le_rfl ((smul_le_smul_of_nonneg_right hn (hF i)).trans
      (smul_le_smul_of_nonneg_left hFG ht.le))
  · rw [rank_wire B hp, rank_page _ V (hp'.trans le) p, map_add, span_smul]
    apply le_trans _ (add_le_add le_rfl hrt.le)
    change _ * (_ + μ) / _ ≤ _
    exact le_of_eq (by unfold r; ring)

/-! ## Starting a packet at zero -/

section

abbrev tail (k : ℕ) := {n : ℕ // k ≤ n}

variable {k : ℕ}

lemma eventually_tail {p : ℕ → Prop}
    (h : ∀ᶠ i : tail k in comap Subtype.val atTop, p i) :
    ∀ᶠ n in comap id atTop, p n := by
  rw [comap_id]
  filter_upwards [eventually_comap.mp h, eventually_ge_atTop k] with n hn ge
  exact hn ⟨n,ge⟩ rfl

lemma negligible_tail {a : ℕ → ENNReal}
    (h : Negligible Subtype.val (fun i : tail k => a i)) :
    Negligible id a := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,eventually_tail h⟩

lemma cheap_tail {p : Nat.Primes} {O : Ops p}
    {a b : ℕ → Type} [∀ n, Finite (a n)] [∀ n, Finite (b n)]
    {X : ∀ n, Matrix (a n) (b n) O.R}
    (h : O.Cheap Subtype.val (fun i : tail k => X i)) :
    O.Cheap id X := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,negligible_tail h⟩

lemma packet_start {B : Bead C} {V : Primary} {r : V.obj.ι → ℂ}
    {w : V.obj.ι → ℤ} {P : Width} {h : ℝ}
    (p : Packet B V r w P h (Subtype.val : tail k → ℕ)) :
    Nonempty (Packet B V r w P h id) := by
  let x (n : ℕ) : V.obj.ι → (B.wireSec P ⟶ B.paneObj h (g n)) :=
    if h : k ≤ n then p.x ⟨n,h⟩ else 0
  let y (n : ℕ) : letter.obj.ι → (B.wireSec P ⟶ B.paneObj h (g n)) :=
    if h : k ≤ n then p.y ⟨n,h⟩ else 0
  have hx (i : tail k) : x i = p.x i := dite_eq_left i.property
  have hy (i : tail k) : y i = p.y i := dite_eq_left i.property
  refine ⟨⟨x, y, p.F, p.F_nonneg, p.U, p.U_inf, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply eventually_tail (k := k)
    simp_rw [id_eq, hx]
    exact p.marks
  · apply eventually_tail (k := k)
    simp_rw [id_eq, hy]
    exact p.records
  · intro i
    apply cheap_tail (k := k)
    simp_rw [hx]
    exact p.cheapX i
  · intro j
    obtain ⟨q,hq⟩ := p.tameY j
    refine ⟨q, fun n => ?_⟩
    simp only [id_eq]
    by_cases h : k ≤ n
    · rw [show y n = _ from hy ⟨n,h⟩]
      exact hq ⟨n,h⟩
    · simp [y, h, Ops.Laws.cost_zero]
  · intro j
    apply cheap_tail (k := k)
    simp_rw [hy]
    exact p.cheapY j
  · intro j l
    apply negligible_tail (k := k)
    simp_rw [hx, hy]
    exact p.discrepancy j l

end

/-! ## Assembling codes -/

variable {B : Bead C} {V : Primary}

/-- Inscription sees the wire and panes, so is independent of bead endpoints. -/
lemma Inscribed.change {Q : Width} {h : ℝ} {k : ℕ} {L} {T : Raw C.R.A}
    {u : T ⟶ B.wireSec Q} {x : V.obj.ι → (T ⟶ B.paneObj h k)}
    (hx : Inscribed B V Q h k L u x) (s : Spec) :
    Inscribed (s.on C B.x) V Q h k L u x := by
  induction hx with
  | single u v hv φ code => exact .single (B := s.on C B.x) (h := h) u v hv φ code
  | sum _ ih => exact .sum ih

lemma Recorded.change {Q : Width} {h : ℝ} {k : ℕ} {T : Raw C.R.A}
    {x : V.obj.ι → (T ⟶ B.paneObj h k)}
    (hx : Recorded B V Q h k x) (s : Spec) :
    Recorded (s.on C B.x) V Q h k x := by
  obtain ⟨_,hx⟩ := hx
  exact ⟨_,hx.change s⟩

section

variable {r : V.obj.ι → ℂ} {s : Spec}
variable {P Q : Width} {h : ℝ} {v : B.Evaluation 1 h}

/-- Apply a growing codec to the y column. -/
lemma apply_growing {u : Width} {w : V.obj.ι → ℤ}
    (p : Packet B V r w P h id)
    (codecs : Codecs letter s u v)
    (hs : (s.on C B.x).roofS ≤ P)
    (hy : (s.on C B.x).roof letter ≤ P)
    (hu : u ≤ P) (hh : P infinity ≤ h) :
    ∃ A z, ∃ cy : Codec letter v A z,
      (∀ i, SubG (C.R.lie dyad) (fun n => am (cy.ℓ n i))) ∧
      ∀ᶠ n in atTop, OnCode (g n) (cy.e n) (cy.ℓ n) (p.y n) := by
  let W := P ⊔ p.U
  have le : P ≤ W := le_sup_left
  have ht : W infinity = h := by simp [W, p.U_inf, hh]
  obtain ⟨A,z,cy,read,small⟩ := codecs.growing W (hy.trans le) (hu.trans le) ht
  refine ⟨A, z, cy, small, ?_⟩
  have recs := p.records
  simp only [comap_id, id_eq] at recs
  filter_upwards [recs, cy.retract] with n record retract
  have le' : P ≤ W + yFee n := le.trans (le_add_of_nonneg_right (yFee_nonneg _))
  have ht' : (W + yFee n) infinity = h := by simp [ht]
  have code := (record _ ht' (add_le_add (show p.U ≤ W from le_sup_right) le_rfl)).change s
  exact code.onCode (hs.trans le') (hy.trans le') ht'.le (read n) retract

/-- Decode packets marking all basis directions in a common x-page. -/
lemma assemble {u : Primary → Width}
    (p : ∀ j : V.obj.ι, Packet B V r (Pi.single j 1) P h id)
    (hv : v.Good) (codecs : ∀ V, Codecs V s (u V) v)
    (hs : (s.on C B.x).roofS ≤ P)
    (hy : (s.on C B.x).roof letter ≤ P) (uy : u letter ≤ P)
    (le : P ≤ Q)
    (hq : (s.on C B.x).roof V ≤ Q) (uq : u V ≤ Q)
    (hh : Q infinity ≤ h)
    (pay : ∀ j, ∀ᶠ n in atTop, P + (d n : ℝ)⁻¹ • (p j).F ≤ Q) :
    let A := (s.on C B.x).sec V Q
    ∃ (z : A.real ⟶ (B.F V).real) (x : ℕ → V.obj.ι → (B.wireSec P ⟶ A)),
      IsSplitEpi z ∧
      (∀ᶠ n in atTop, TwoSplit (x n)) ∧
      (∀ j, (C.R.lie dyad).Cheap id (fun n => am (x n j)) ∧
        (C.R.lie dyad).Tiny id (fun n => ((x n j).real ≫ z ≫ B.rowY V r).matrix)) := by
  obtain ⟨z,cx,epi,he,cheap⟩ := (codecs V).fixed Q hq uq hh
  have read (n) : IsPageRead (s.on C B.x) V Q hq h (g n) (cx.e n) :=
    ⟨Iso.refl _, fun i => by rw [he, Iso.refl_hom, Category.id_comp]⟩
  have mark (j) : ∀ᶠ n in atTop,
      Marked (s.on C B.x) V le h (g n) (Pi.single j 1) ((p j).x n) := by
    have m := (p j).marks
    simp only [comap_id, id_eq] at m
    filter_upwards [pay j, m] with n pay mark
    exact (mark Q le hh pay).change s
  refine ⟨z, fun n j => decode (cx.ℓ n) ((p j).x n), epi, ?_, fun j => ?_⟩
  · filter_upwards [eventually_all.mpr mark, cx.retract,
      tendsto_g.eventually (wire_split (s.on C B.x) le hh),
      tendsto_g.eventually (eventually_gt_atTop 0)] with n hx retract ws pos
    exact marked_split (B := s.on C B.x) le pos hx (hs.trans le) hq hh (read n) retract ws
  · obtain ⟨_,_,cy,small,y⟩ := apply_growing (p j) (codecs letter)
      hs hy uy ((le _).trans hh)
    refine (p j).decode_estimates hv cx cy cheap small ?_ y
    filter_upwards [mark j, cx.retract] with n hx retract
    exact hx.recorded.onCode (hs.trans le) hq hh (read n) retract

end

/-! ## Transfer -/

lemma height (B : Bead C) (W : Width) (m : ℝ) :
    ∃ (rail : B.Rail 1) (P : Width),
      W ≤ P ∧ P infinity = rail.height 0 ∧ P infinity < rail.height 10 ∧ m ≤ rail.height 10 := by
  obtain ⟨a,⟨r,e⟩,ha,hm⟩ := ((B.rail_at (.inl rfl)).and
    ((eventually_ge_atTop (W infinity)).and (eventually_ge_atTop m))).exists
  refine ⟨r, atHeight W a, le_atHeight _ _, ?_⟩
  rw [atHeight_inf ha, Rail.height, Rail.height, e]
  norm_num
  linarith

/-- Column tunings force vanishing of the real period row. -/
public theorem transfer {C : Context} (B : Bead C) (V : Primary) (r : V.obj.ι → ℂ)
    (tune : ∀ j, Hol.Tune V r (Pi.single j 1)) :
    B.rowY V r = 0 := by
  apply shear V.obj.ι
  intro η hη
  -- Set cutoff
  have small : Tendsto (fun n => (d n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_d).inv_tendsto_atTop
  obtain ⟨s,hs,close⟩ := close_ranks B V hη small
  -- Set rail and input width
  obtain ⟨u,high⟩ := codecs B s hs
  obtain ⟨m,high⟩ := eventually_atTop.mp high
  let L := s.on C B.x
  obtain ⟨rail,P,hP,hp,hlt,hm⟩ := height B
    ((B.roofS ⊔ L.roofS) ⊔ (L.roof V ⊔ u V) ⊔ (L.roof letter ⊔ u letter)) m
  simp only [sup_le_iff] at hP
  obtain ⟨⟨⟨base,hs⟩,hx,ux⟩,hy,uy⟩ := hP
  obtain ⟨v,hv,codecs⟩ := high _ hm
  -- Packets constructed for these parameters; set the x output width
  have who (j) : Nonempty (Packet B V r (Pi.single j 1) P (rail.height 10) id) := by
    obtain ⟨_,⟨p⟩⟩ := supply B V r _ (tune j) rail P hp
    exact packet_start p
  let p j := (who j).some
  obtain ⟨Q,le,hh,pay,rk⟩ := close base hx hlt (fun j => (p j).F) (fun j => (p j).F_nonneg)
  -- Decode the packets
  obtain ⟨z,x,ok⟩ := assemble p hv codecs hs hy uy le (hx.trans le) (ux.trans le) hh pay
  exact ⟨B.wireSec P, L.sec V Q, z, x, rk, ok⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
