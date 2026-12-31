module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Wheel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.PolyRoom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stock
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.TrayFinite

/-!
# Stock calculation of star thresholds

Hot threshold: upper bound on cohomological degree. Cold: lower bound.
These orientations need full control of the root along the star.
In both cases we assemble a stock of half-edges quantitatively.
Complementary bounds come from omitted-root inertia (separate).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-! ## Single-edge budgeting for stars -/

section

open Fabric

variable {E : Point}

section
variable (F : Fabric E.R (Paint K)) (P : Packets K) (b : ℕ → ℝ)

/-- All half-edge bids are accounted with credit -b, so a negative leaf
width is exactly what is needed for an unpaid leaf in cold orientation. -/
abbrev purchased (hot U i j) (p c : Seam K) (z : ℝ) :=
  F.Stock (P.bed b) (shortRoad K) hot U (-b) i {seam j i c}
    (-seam j i p) {j} {j} z

abbrev wild (hot U i j) (p : Seam K) (z : ℝ) :=
  F.Stock (P.bed b) (shortRoad K) hot U (-b) i ∅
    (-seam j i p) {j} ∅ z

abbrev sack (hot U) (B : Bunch K) (z : ℝ) :=
  F.Stock (P.bed b) (shortRoad K) hot U (-b) B.i B.cut
    (-pricks B.i B.leaves B.p) B.leaves B.paid z

structure Sale (C : Set (Seam K)) (m z : ℝ) : Prop where
  nn : 0 ≤ z
  buy (hot U) {i j : ℕ} {p c : Seam K} : i ≠ j → b j ≤ m →
    p ∈ C → c ∈ C → Bud c → purchased F P b hot U i j p c z
  free {U i j} {p : Seam K} :
    i ≠ j → j ∉ U → p ∈ C → wild F P b true U i j p z

end

variable {F : Fabric E.R (Paint K)} {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}
  (g : Wheel F P b ν)

include g

lemma wild_cold (U) {i j} (ne : i ≠ j) {p : Seam K} (hp : b j < p.mass) :
    ∃ z, wild F P b false U i j p z := by
  obtain ⟨u,w⟩ := P.allows (-p) (sub_pos.mpr hp)
  let t := (turn (-p)).mass
  have bid : Bid (P.bed b) false U j i (-p) (-b j) (u+t) :=
    ⟨_,_,w.nonneg,w.flip.nonneg, fun _ _ => ⟨w,w.flip⟩,
      by simp, by simp [t]⟩
  refine ⟨u+t, ?_⟩
  unfold wild
  rw [← map_neg, ← seam_turn i j]
  exact Stock.free g.loom.ok ne bid.flip (fun _ => le_rfl)

lemma sale (L : ℝ) (hL : 1 ≤ L) (U : OpenNormalSubgroup K) :
    ∃ (k : ℕ) (a : ℝ), 0 ≤ a ∧
      ∀ M : ℝ, 1 ≤ M → Sale F P b (tray U L k M) M (a*M) := by
  obtain ⟨k,q,hq,pad⟩ := P.quantitative U
  obtain ⟨r,hr,str⟩ := g.strum L hL
  let t := 2 * q + 2
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨k,t+r*(t+2), by positivity, ?_⟩
  intro M hm
  let u := t*M
  have budget (s : Seam K) (hs : s.Level U) (sw : s.weight k ≤ 2*M) (hot A i j) :
      Bid (P.bed b) hot A i j s u u := by
    have w := pad 1 le_rfl s hs
    simp only [div_one, one_pow, one_mul] at w
    have le (x : Seam K) (hx : |x.mass| ≤ s.weight k) :
        q * s.size (1/4) k ≤ u + polarity hot ((P.bed b).mass x) := by
      have less := mul_le_mul_of_nonneg_left
        ((s.size_le_weight (show (1/4 : ℝ) ≤ 4 by norm_num) k).trans sw) hq
      obtain ⟨lo,hi⟩ := abs_le.mp (hx.trans sw)
      unfold u t
      cases hot <;> simp <;> linarith
    exact ⟨_,_,w.nonneg,w.nonneg, fun _ _ => ⟨w,w.flip⟩,
      le _ (s.abs_mass_le k), le _ (s.abs_flip_mass_le k)⟩
  have bid {p} (hp : p ∈ tray U L k M) (hot A i j) :
      Bid (P.bed b) hot A i j (turn (-p)) u u :=
    (budget (-p) hp.2.1.neg (by rw [p.weight_neg]; linarith [hp.2.2])
      hot A j i).flip
  have hu : 0 ≤ u := by unfold u; positivity
  constructor
  · positivity
  · intro hot A i j p c ne mj hp hc ok
    have d := str j i ne.symm c ok.1 hc.1 M (by positivity)
      (fun z => (le_abs_self _).trans ((c.bound_apply z k).trans
        (le_trans (mul_le_of_le_one_left (c.weight_nonneg k)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold cone; positivity))))
         hc.2.2))) (u+M) (by positivity)
    rw [← seam_turn i j, add_comm (Finsupp.single j _)] at d
    have bid' : Bid (P.bed b) hot A i j (turn (-p) - turn c) u u := by
      rw [← map_sub]
      refine (budget _ (hp.2.1.neg.sub hc.2.1) ((Seam.weight_sub_le ..).trans ?_)
        hot A j i).flip
      rw [p.weight_neg]
      linarith [hp.2.2,hc.2.2]
    unfold purchased
    rw [← map_neg, ← seam_turn i j c, ← seam_turn i j (-p)]
    refine (Stock.edge g.loom.ok ne (turn_nonneg.mpr ok.1)
      hc.1.flip.compact (by rw [turn_turn]; exact ok.2)
      (bid hp hot A i j) bid' d (fun _ => show _ ≤ -b j by linarith)).raise ?_
    unfold u
    exact le_of_eq (by ring)
  · intro A i j p ne nj hp
    unfold wild
    rw [← map_neg, ← seam_turn i j]
    refine (Stock.free g.loom.ok ne (bid hp true A i j)
      (fun hj => (nj hj).elim)).raise ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity)

end

/-! ## Add edges independently -/

section

variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

open Fabric

variable (g : Wheel F P b ν)
include g

lemma sack_assemble {hot U} (B : Bunch K) (sub : B.paid ⊆ B.leaves)
    (f : ℕ → ℝ)
    (paid : ∀ j ∈ B.paid,
      purchased F P b hot U B.i j (B.p j) (B.c j) (f j))
    (free : ∀ j ∈ B.out,
      wild F P b hot U B.i j (B.p j) (f j)) :
    sack F P b hot U B (∑ j ∈ B.leaves, f j) := by
  suffices aux : ∀ T, T ⊆ B.leaves →
      F.Stock (P.bed b) (shortRoad K) hot U (-b) B.i (arcs B.i (T ∩ B.paid) B.c)
      (-pricks B.i T B.p) T (T ∩ B.paid) (∑ j ∈ T, f j) by
    simpa only [Finset.inter_eq_right.mpr sub] using aux B.leaves le_rfl
  intro T
  induction T using Finset.induction_on with
  | empty => intro; simp; exact Stock.nil g.loom.ok
  | @insert j T nj ih =>
    intro h
    rw [Finset.sum_insert nj, add_comm (f j), pricks_insert nj, neg_add_rev]
    have r := ih ((Finset.subset_insert ..).trans h)
    by_cases hj : j ∈ B.paid
    · rw [show insert j T ∩ B.paid = insert j (T ∩ B.paid) by grind, arcs_insert]
      exact r.add_leaf (paid j hj) nj
    · rw [show insert j T ∩ B.paid = T ∩ B.paid by grind]
      exact r.add_free (free j (Finset.mem_sdiff.mpr ⟨h (by simp),hj⟩)) nj

variable {B : Bunch K} {C : Set (Seam K)} {m z : ℝ}
  (sale : Sale F P b C m z) (hc : B.Closed b) (hs : B.Small b C m)
include sale hc hs

lemma sack_small (hot U) (out : ∀ j ∈ B.out, hot = true ∧ j ∉ U) :
    sack F P b hot U B (m*z) := by
  have ne j (hj : j ∈ B.leaves) : B.i ≠ j := fun e => hc.root (e ▸ hj)
  refine (sack_assemble g B hc.sub (fun _ => z) ?_ ?_).raise ?_
  · intro j hj
    have l := hc.sub hj
    exact sale.buy hot U (ne _ l) (hs.2.1 _ (Finset.mem_insert_of_mem l))
      (hs.2.2.2 _ l) (hs.2.2.1 _ hj) (hc.c _ hj)
  · intro j hj
    have l := (Finset.mem_sdiff.mp hj).1
    obtain ⟨rfl,n⟩ := out j hj
    exact sale.free (ne _ l) n (hs.2.2.2 _ l)
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs.1 sale.nn

lemma sack_cold (strict : ∀ j ∈ B.out, b j < (B.p j).mass) :
    ∃ price, sack F P b false Set.univ B price := by
  have ne j (hj : j ∈ B.leaves) : B.i ≠ j := fun e => hc.root (e ▸ hj)
  have wild j (hj : j ∈ B.out) :=
    wild_cold g Set.univ (ne _ (Finset.mem_sdiff.mp hj).1) (strict j hj)
  refine ⟨_, sack_assemble g B hc.sub
    (fun j => if h : j ∈ B.out then (wild j h).choose else z) ?_ ?_⟩
  · intro j hj
    have l := hc.sub hj
    rw [dite_eq_right (by simp [Bunch.out,hj])]
    exact sale.buy _ _ (ne _ l) (hs.2.1 _ (Finset.mem_insert_of_mem l))
      (hs.2.2.2 _ l) (hs.2.2.1 _ hj) (hc.c _ hj)
  · intro j hj
    rw [dite_eq_left hj]
    exact (wild j hj).choose_spec

end

/-! ## Root depth thresholds -/

section

variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

open Fabric

lemma headroom_depth (hot i j d) :
    headroom (P.bed b) hot (-drip K i d) j =
      polarity hot (b j - if i = j then charge d else 0) := by
  rw [show drip K i d = mark i (Pole.pin K (jet d)) from rfl]
  simp [headroom, Bed.w, Bed.shift_mark, Finsupp.single_apply, sub_eq_add_neg]

lemma rect_depth (i d) : (-drip K i d).2 = 0 := neg_zero

variable (g : Wheel F P b ν)
    {B : Bunch K} (hc : B.Closed b) {z : ℝ}
include g hc

lemma stock_cold (s : sack F P b false Set.univ B z)
    (d : Holes) (hd : z + b B.i ≤ charge d) :
    (B.sx F d).AtLeast (1+B.out.card) := by
  unfold Bunch.sx Bunch.twist
  rw [sub_eq_add_neg]
  refine Stock.lower s g.bounds _ (rect_depth ..) B.axes (Set.subset_univ _) _ ?_ ?_ ?_ ?_
  · have := Finset.card_le_card hc.sub
    simp only [Bunch.out,Bunch.axes,Finset.card_sdiff_of_subset hc.sub,
      Finset.card_insert_of_notMem hc.root]
    omega
  · rw [headroom_depth, ite_eq_left rfl, polarity_false]; linarith
  · intro i _ hi
    have ne : B.i ≠ i := fun e => hc.root (e ▸ hi)
    rw [headroom_depth, ite_eq_right ne, sub_zero]; exact le_rfl
  · intro i hi ne h
    exact (h ((Finset.mem_insert.mp hi).resolve_left ne)).elim

lemma stock_hot (s : sack F P b true (B.out : Set ℕ)ᶜ B z)
    (d : Holes) (hd : charge d ≤ -z) :
    (B.sx F d).AtMost B.out.card := by
  unfold Bunch.sx Bunch.twist
  rw [sub_eq_add_neg]
  refine Stock.upper s g.bounds _ (rect_depth ..) _ le_rfl ?_ ?_ ?_
  · rw [headroom_depth, ite_eq_left rfl, polarity_true]
    linarith [g.pos B.i]
  · intro i _ hi
    have ne : B.i ≠ i := fun e => hc.root (e ▸ hi)
    rw [headroom_depth, ite_eq_right ne, sub_zero]
    exact (neg_nonpos.mpr (g.pos i).le).trans (g.pos i).le
  · intro i _ ne _
    rw [headroom_depth, ite_eq_right (Ne.symm ne), sub_zero]
    exact (g.pos i).le

end

/-! ## Uniform outside degree bounds -/

public section

variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

structure Half (F : Fabric E.R (Paint K)) (b : ℕ → ℝ) (C : Set (Seam K)) (m T : ℝ) :
    Prop where
  hot (B : Bunch K) : B.Closed b → B.Small b C m →
    ∀ d, charge d ≤ -T → (B.sx F d).AtMost B.out.card
  cold (B : Bunch K) : B.Closed b → B.Small b C m → B.out = ∅ →
    ∀ d, T ≤ charge d → (B.sx F d).AtLeast 1

lemma half (g : Wheel F P b ν)
    (U : OpenNormalSubgroup K) (L : ℝ) (hL : 1 ≤ L) :
    ∃ (k : ℕ) (a : ℝ), 1 ≤ a ∧ ∀ M, 1 ≤ M →
      Half F b (tray U L k M) M (a*M^2) := by
  obtain ⟨k,a,ha,h⟩ := sale g L hL U
  refine ⟨k, a+1, by linarith, fun M hm => ?_⟩
  have r := h M hm
  constructor
  · intro B hc hs d hd
    exact stock_hot g hc (sack_small g r hc hs true _ (fun _ hj => ⟨rfl,by simpa⟩))
      d (by nlinarith)
  · intro B hc hs e d hd
    have bm := hs.2.1 B.i (Finset.mem_insert_self ..)
    simpa [e] using stock_cold g hc
      (sack_small g r hc hs false _ (by simp [e])) d (by nlinarith)

lemma cold_exists (g : Wheel F P b ν) {B : Bunch K} (hc : B.Closed b)
    (strict : ∀ j ∈ B.out, b j < (B.p j).mass) :
    ∃ T, ∀ d, T ≤ charge d → (B.sx F d).AtLeast (1+B.out.card) := by
  obtain ⟨U,L,hL,H⟩ := tray_single hc
  obtain ⟨k,a,_,r⟩ := sale g L hL U
  obtain ⟨M,hm,s⟩ := H k
  obtain ⟨z,stock⟩ := sack_cold g (r M hm) hc s strict
  exact ⟨_,stock_cold g hc stock⟩

end

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
