module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Rules


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat LegTwist QSlot
open scoped Cut

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}

def port (l : ℝ) : Pole := l • Pole.H

lemma mass_port (l : ℝ) : mass (port l) = l := by simp [port]

def wd : Cut Pole →+ ℝ where
  toFun p := mass p.val
  map_zero' := map_zero mass
  map_add' _ _ := map_add mass ..

lemma wd_nonneg (p : Cut Pole) : 0 ≤ wd p := map_nonneg mass p.2

def Away (p : Cut Pole) : Prop := apart p.val Pole.H

lemma Away.outside {p : Cut Pole} (h : Away p) (l : ℝ) {z} (hz : p.val z ≠ 0) :
    port l z = 0 := by simp [port, (h z).resolve_left hz]

structure Regatta (g : Seam) (L fee : ℝ) (m : ℕ) where
  n : ℕ
  F : Cut Pole
  G : Cut Pole
  I : ℕ → Cut Pole
  J : Cut Pole
  K : ℕ → Cut Pole
  detect : L ≤ wd F
  mark : L + wd F ≤ wd (batch I n)
  costI : wd (batch I n) ≤ fee
  costK : ∀ i < n, m • wd (K i) ≤ fee
  guard : costPin g F.val G.val
  transfer : g.Side (batch I n).val J.val
  small : ∀ i < n, g.Side (I i).val (K i).val
  awayF : Away F
  awayG : Away G
  awayI : Away (batch I n)
  awayJ : Away J
  split : apart G.val J.val
  slice : ∀ i < n, ∀ z, (K i).val z ≠ 0 → (K i).val z = J.val z

lemma batch_mono (I : ℕ → Cut Pole) : Monotone (batch I) :=
  monotone_nat_of_le_succ fun _ => by rw [batch_succ]; exact self_le_add_right ..

attribute [local instance] Abelian.hasFiniteBiproducts

variable {hw : W.Valid w} {e : Crossing W} {d : W.T}

private lemma pmdeck (hw : W.Valid w) (e : Crossing W) :
    IsPMat W.rays (deck e w) :=
  (pm hw).qslot (regular_singleton.mpr (reg_deck hw e))

private lemma tiers {X : Sh W.I W.T (Obj W.vp)} (p : IsPMat W.rays X)
    (x : W.I) (r : ∀ t, Reg X (tie x t))
    (I : ℕ → Cut Pole) (n : ℕ)
    (h : ∀ i ≤ n, Concentrated X (d - tie x (batch I i))) :
    berth (QSlot X [tie x (batch I n)]) d =
      ∑ i ∈ Finset.range n, berth (QSlot X [tie x (I i)]) (d - tie x (batch I i)) := by
  have eq (m) : tie x (batch I m) = batch (tie x ∘ I) m := by simp [batch]
  have k := r (batch I n)
  simp_rw [eq] at h k ⊢
  exact layers p _ _ k h

private lemma tiers_fit {X : Sh W.I W.T (Obj W.vp)} (p : IsPMat W.rays X)
    (x : W.I) (r : ∀ t, Reg X (tie x t))
    (I : ℕ → Cut Pole) (n : ℕ)
    (h : ∀ i ≤ n, Concentrated X (d - tie x (batch I i))) :
    ∑ i ∈ Finset.range n, berth (QSlot X [tie x (I i)]) (d - tie x (batch I i)) ≤ berth X d := by
  rw [← tiers p x r I n h]
  exact discard_cut p (r _) (by simpa [batch] using h 0 (Nat.zero_le _)) (h n le_rfl)

private lemma layer_conc (x : W.I) (I : ℕ → Cut Pole) (n : ℕ) {i} (hi : i < n)
    (h : ∀ j ≤ n, Big hw (d - tie x (batch I j))) :
    Concentrated (cabin W w [tie x (I i)]) (d - tie x (batch I i)) := by
  refine (reg hw _ _).concentrated (h i hi.le).conc ?_
  have k := (h (i + 1) hi).conc
  rw [batch_succ, map_add] at k
  rw [sub_sub]
  exact k

private lemma project (I K : ℕ → Cut Pole) (n : ℕ)
    (cov : ∀ i < n, Covers e w (I i) (K i))
    (h : ∀ i ≤ n, Big hw (d - tie e.x (batch I i)))
    (h' : ∀ i ≤ n, Big hw (d - tie e.x (batch I i) - e.cut)) :
    berth (cabin W w [tie e.x (batch I n), e.cut]) d ≤
      ∑ i ∈ Finset.range n,
        berth (cabin W w [tie e.y (K i), tie e.x (I i)]) (d - tie e.x (batch I i)) := by
  refine le_of_eq_of_le (tiers (pmdeck hw e) e.x (fun t => (edge_against hw _ _ t).head) I n
    (fun i hi => (room_of_wide (h i hi) (h' i hi)).conc)) ?_
  apply Finset.sum_le_sum
  intro i hi
  replace hi := Finset.mem_range.mp hi
  refine le_of_eq_of_le (swap (ship W w) (tie e.x (I i)) e.cut _) ?_
  have r := edge_against hw e e.x (I i)
  have r := r.subperm (List.Perm.swap _ _ []).subperm
  refine factor_cut ((pm hw).qslot r.tail) r.head (layer_conc _ I _ hi h) ?_ (cov i hi)
  simp_rw [sub_right_comm _ _ e.cut.val] at h' ⊢
  exact layer_conc _ I _ hi h'

private lemma merge (I K : ℕ → Cut Pole) (n m : ℕ)
    (h : ∀ i ≤ n, Big hw (d - tie e.x (batch I i)))
    (h' : ∀ i < n, ∀ k ≤ m, ∀ j ≤ n, Big hw (d - tie e.y (k • K i) - tie e.x (batch I j))) :
    ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range m,
      berth (cabin W w [tie e.y (K i), tie e.x (I i)])
        (d - tie e.x (batch I i) - tie e.y (k • K i)) ≤ berth (ship W w) d := by
  refine le_trans (Finset.sum_le_sum ?_) (tiers_fit (pm hw) e.x (reg hw _) I n
    (fun i hi => (h i hi).conc))
  intro i hi
  replace hi := Finset.mem_range.mp hi
  have s := (pm hw).qslot (regular_singleton.mpr (reg hw e.x (I i)))
  have r (q) := (unary_against hw e (I i) q).head
  have l := tiers_fit (d := d - (tie e.x (batch I i)).val) s _ r (fun _ => K i) m (by
    intro k hk
    rw [sub_right_comm, show batch (fun _ => K i) k = k • K i by simp [batch]]
    exact layer_conc _ I _ hi (h' i hi k hk))
  simp_rw [show ∀ k, batch (fun _ => K i) k = k • K i by simp [batch]] at l
  exact l

namespace Regatta
variable {L fee : ℝ} {g : Seam} {m : ℕ} (s : Regatta g L fee m)

include s
lemma fee_nonneg : 0 ≤ fee := (wd_nonneg _).trans s.costI

private lemma width (i) (hi : i ≤ s.n) : mass (batch s.I i).val ≤ fee :=
  (mass.monotone' (show _ ≤ (batch s.I s.n).val from batch_mono s.I hi)).trans s.costI

private lemma away (i) (hi : i < s.n) : Away (s.I i) := by
  have le : s.I i ≤ batch s.I s.n := le_trans
    (by rw [batch_succ]; exact self_le_add_left ..) (batch_mono s.I hi)
  intro z
  exact (s.awayI z).imp_left (fun eq => le_antisymm ((le z).trans eq.le) ((s.I i).2 z))

variable (he : ∀ i, e.p i = g) (room : Room hw e d) (pilot : Pilot e w d L)
include he room pilot

/-- Move the twist over the detecting pin, detect at I, widen.
The width of b can be boosted at-port after detection. -/
private lemma move {b : Pole} (hb : mass b = 0) (miss : apart s.G.val b) (a r : ℝ) :
    berth (deck e w) d ≤
    berth (cabin W w [tie e.x (batch s.I s.n), e.cut])
      (ride e d (port a) (b + port r)) := by
  let f := port (wd s.F)
  let d' := ride e d f b
  have mf : mass f = mass s.F.val := mass_port _
  have hr : Room hw e d' := room.ride (mf.ge.trans' (wd_nonneg _)) hb.ge
  have p := pmdeck hw e
  have t := edge_against hw e e.x
  calc
    _ ≤ berth (cabin W w [tie e.x s.F, e.cut]) d := by
      refine detect_cut p (t s.F).head room.conc ?_
      rw [← ride₀ e d, ride_x]
      exact pilot _ _
        (by rw [map_sub, _root_.map_zero, zero_sub]; exact neg_le_neg s.detect) (map_zero _)
    _ = berth (cabin W w [tie e.x s.F, e.cut]) d' := by
      have c : Covers e w s.F s.G := covers_cost hw fun i => (he i).symm ▸ s.guard
      rewrite [← ride₀ e d]
      exact local_ride hw (t s.F) (p := s.F) (killed _ (by simp)) c.swapped _
        (fun _ hz => (s.awayF.outside _ hz).symm)
        (fun z hz => ((miss z).resolve_left hz).symm)
    _ ≤ berth (deck e w) d' := by
      refine discard_cut p (t s.F).head hr.conc ?_
      rw [ride_x]
      exact (room.ride (by rw [map_sub, mf, sub_self]) hb.ge).conc
    _ ≤ berth (cabin W w [tie e.x (batch s.I s.n), e.cut]) d' := by
      refine detect_cut p (t (batch s.I s.n)).head hr.conc ?_
      rw [ride_x]
      have hm : L + mass s.F.val ≤ mass (batch s.I s.n).val := s.mark
      exact pilot _ _
        (by rw [map_sub, mf]; linarith) hb
    _ = _ := by
      let I := batch s.I s.n
      have c : Covers e w I s.J := covers_side hw fun i => (he i).symm ▸ s.transfer
      exact local_ride hw (t I) (p := I) (killed _ (by simp)) c.swapped _
        (fun _ hz => (s.awayI.outside _ hz).trans (s.awayI.outside _ hz).symm)
        (fun z hz => by simp [s.awayJ.outside _ hz])

variable [Finite W.α]

/-- Fit one copy: widen, project to slices, change twist on slices. -/
private lemma project_one (k : ℕ) :
    berth (deck e w) d ≤
      ∑ i ∈ Finset.range s.n, berth (cabin W w [tie e.y (s.K i), tie e.x (s.I i)])
        (ride e d (port fee) (port fee) - tie e.x (batch s.I i) - tie e.y (k • s.K i)) := by
  obtain ⟨M, hM, full⟩ := full_room room.big e
  let b := port (mass (k • s.J.val)) - k • s.J.val
  have hb : mass b = 0 := by rw [map_sub, mass_port, sub_self]
  have miss : apart s.G.val b := fun z => or_iff_not_imp_left.mpr fun hz => by
    simp [b, s.awayG.outside _ hz, (s.split z).resolve_left hz]
  refine (s.move he room pilot hb miss (M + fee) M).trans ?_
  have hx (i) (hi : i ≤ s.n) : M ≤ mass (port (M + fee) - (batch s.I i).val) := by
    rw [map_sub, mass_port]
    linarith [s.width i hi]
  have hy : M ≤ mass (b + port M) := by rw [map_add, hb, mass_port, zero_add]
  have cov (i) (hi : i < s.n) : Covers e w (s.I i) (s.K i) :=
    covers_side hw fun j => (he j).symm ▸ s.small i hi
  refine le_of_le_of_eq (project (hw := hw) _ _ _ cov
    (fun i hi => by rw [ride_x]; exact room.big.ride e (hM.trans (hx i hi)) (hM.trans hy))
    (fun i hi => by rw [ride_x]; exact full _ _ (hx i hi) hy)) ?_
  apply Finset.sum_congr rfl
  intro i hi
  replace hi := Finset.mem_range.mp hi
  rewrite [ride_x, ride_x, ride_y]
  exact local_ride hw (unary_against hw e (s.I i) (s.K i))
    (p := s.I i) (q := s.K i) (killed _ (by simp)) (killed _ (by simp)) d
    (fun z hz => by simp [(s.away i hi).outside _ hz])
    (fun z hz => by
      have hz' : s.J.val z ≠ 0 := (s.slice i hi z hz) ▸ hz
      change _ = (port fee - k • (s.K i).val) z
      simp [b, s.slice i hi z hz, s.awayJ.outside _ hz'])

theorem pack :
    m • berth (deck e w) d ≤ berth (ship W w) (ride e d (port fee) (port fee)) := by
  have hx (i) (hi : i ≤ s.n) : 0 ≤ mass (port fee - (batch s.I i).val) := by
    rw [map_sub, mass_port]
    exact sub_nonneg.mpr (s.width i hi)
  have hy (i) (hi : i < s.n) (k) (hk : k ≤ m) : 0 ≤ mass (port fee - (k • s.K i).val) := by
    rw [map_sub, mass_port]
    apply sub_nonneg.mpr
    change wd (k • s.K i) ≤ _
    rw [map_nsmul]
    exact (nsmul_le_nsmul_left (wd_nonneg _) hk).trans (s.costK i hi)
  refine le_trans ?_ (merge (hw := hw) (e := e) s.I s.K s.n m
    (fun i hi => by
      rw [ride_x]
      exact room.big.ride e (hx i hi) (by rw [mass_port]; exact s.fee_nonneg))
    (fun i hi k hk j hj => by
      rw [ride_y, ride_x]
      exact room.big.ride e (hx j hj) (hy i hi k hk)))
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const, Finset.card_range] using
    Finset.sum_le_sum (s := Finset.range m) (fun k _ => s.project_one he room pilot k)

end Regatta

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing
