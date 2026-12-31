module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler
public import OAI.NumberTheory.Langlands.BlochKato.Price.PathAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Chain
import OAI.NumberTheory.Langlands.BlochKato.Price.PairRank
import OAI.NumberTheory.Langlands.BlochKato.Price.Charge.Quartet
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire

/-!
# Compatible realizations give chains: composition and swaps; chain extension via paths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal

variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K]
  {C : Venue O} {T : Set ℝ} {P : Pre O K T}
  {i m j : T} {X Y Z : C}

namespace Route

variable (R : Route C P) (q : Charge P)

theorem contract_mor (h : i < m) (g : m < j) (u : Mor X Y) (v : Mor Y Z) :
    P.act m (R.cap m ⟨_, h⟩ ⟨_, g⟩ Y)
      (P.t ((R.pair h).val u) ((R.pair g).val v)) =
    P.pads i j (spot (R.B i ⟨_, h⟩ X.op)) (spot (R.A j ⟨_, g⟩ Z))
      ((R.pair (h.trans g)).val (u ≫ₐ v)) := by
  have p := (R.pair h).pre u (aid Y)
  have s := (R.pair g).post (aid Y) v
  have t := (R.pair (h.trans g)).around u (aid Y) v
  rw [Mor.seq_aid] at p
  rw [Mor.aid_seq] at s t
  rw [p, s, t]
  have hj : (j : ℝ) ≠ i := Subtype.coe_injective.ne (h.trans g).ne'
  refine P.pads_extend (h.trans g).ne h.ne g.ne
    (stamp_spot _) (spot_stamp _) (stamp_spot _) (spot_stamp _)
    ((R.pair h).lives _ j (by simp [hj, Subtype.coe_injective.ne g.ne']))
    ((R.pair g).lives _ i (by simp [hj.symm, Subtype.coe_injective.ne h.ne]))
    (R.contract h g Y)


lemma hit (h : i < m) (g : m < j) (u : Mor X Y) (v : Mor Y Z) :
    q.h (P.act m (R.cap m ⟨_, h⟩ ⟨_, g⟩ Y)
      (P.t ((R.pair h).val u) ((R.pair g).val v))) =
    q.h ((R.pair (h.trans g)).val (u ≫ₐ v)) := by
  rw [R.contract_mor]
  exact P.pads_price q (h.trans g).ne (spot_obj _) (spot_obj _)
    ((R.pair _).input _) ((R.pair _).output _)

end Route

namespace PairMap

variable {B : TFun C.ac.op (P.venue i)} {A : TFun C (P.venue j)}
  (M : PairMap P i j B A) (q : Charge P)

private lemma untensor {Z W : C} (f : Mor X Y) (g : Mor Z W) :
    P.gate i j (stamp (B.mul X.op Z.op).inv) (stamp (A.mul Y W).inv)
      (M.val (f ⊗ₐ g)) = P.t (M.val f) (M.val g) := by
  rw [M.tensor, P.gate_mul M.ne, ← stamp_seq, ← stamp_seq, IsoA.hom_inv, IsoA.hom_inv,
    stamp_aid, stamp_aid, spot_tObj, spot_tObj, P.gate_t, M.fit, M.fit]

private lemma untensor_out {Z W D : C} (f : Mor X Y) (g : Mor Z W)
    (s : Mor (X ⊗ₒ Z) D) (b : Mor D (Y ⊗ₒ W)) (e : s ≫ₐ b = f ⊗ₐ g) :
    P.act i (stamp (B.mul X.op Z.op).inv)
      (P.act j (stamp (A.mul Y W).inv * stamp (A.map b)) (M.val s)) =
    P.t (M.val f) (M.val g) := by
  rw [← P.act_act, ← M.post, e]
  exact M.untensor f g

private lemma untensor_in {Z W D : C} (f : Mor X Y) (g : Mor Z W)
    (b : Mor (X ⊗ₒ Z) D) (s : Mor D (Y ⊗ₒ W)) (e : b ≫ₐ s = f ⊗ₐ g) :
    P.act j (stamp (A.mul Y W).inv)
      (P.act i (stamp (B.mul X.op Z.op).inv * stamp (B.map b.op)) (M.val s)) =
    P.t (M.val f) (M.val g) := by
  rw [← P.act_act, ← M.pre, e, P.act_comm M.ne.symm]
  exact M.untensor f g

private lemma col_right (f : Mor X Y) :
    q.h (P.pair {j.val} (P.t (M.val f) (M.val (aid X))) (P.t (M.val (aid X)) (M.val f))) ≤
    q.h (M.val (Trim.vertical f)) :=
  q.pair_extract_le i j (q.width_singleton j.2) _ _ _ _
    (M.untensor_out _ _ _ bip.fst (bip.lift_fst ..))
    (M.untensor_out _ _ _ bip.snd (bip.lift_snd ..))

private lemma col_left (f : Mor X Y) :
    q.h (P.pair {i.val} (P.t (M.val f) (M.val (aid Y))) (P.t (M.val (aid Y)) (M.val f))) ≤
    q.h (M.val (Trim.horizontal f)) :=
  q.pair_extract_le j i (q.width_singleton i.2) _ _ _ _
    (M.untensor_in _ _ bip.inl _ (bip.inl_desc ..))
    (M.untensor_in _ _ bip.inr _ (bip.inr_desc ..))

private lemma drop_unit {D : P.venue i} (u : IsoA (tUnit _) D) (d : i ≠ j)
    (a b : (P.S j).R) :
    q.h (P.act j a (P.gate i j (stamp u.hom) b P.u)) =
      q.h (P.act j (a * b) P.u) := by
  rw [P.gate_apply, P.act_comm d.symm, P.act_act]
  refine le_antisymm (q.act ..) (le_trans ?_ (q.act i (stamp u.inv) _))
  rw [P.act_act, ← stamp_seq, IsoA.hom_inv, stamp_aid, spot_unit, P.act_comm d, P.valid.eu]

private lemma scalar_out (a : Mor (tUnit C) (tUnit C)) :
    q.h (M.val a) = q.h (P.act j (stamp (A.map a) * stamp A.unit.hom) P.u) := by
  have h := M.post (aid _) a
  rw [Mor.aid_seq, M.unit] at h
  exact (congrArg q.h h).trans (drop_unit q B.unit M.ne _ _)

private lemma scalar_in (a : Mor (tUnit C) (tUnit C)) :
    q.h (M.val a) = q.h (P.act i (stamp (B.map a.op) * stamp B.unit.hom) P.u) := by
  have h := M.pre a (aid _)
  rw [Mor.seq_aid, M.unit, P.gate_swap M.ne] at h
  exact (congrArg q.h h).trans (drop_unit q A.unit M.ne.symm _ _)

end PairMap

namespace Charge

private lemma neg_le (q : Charge P) (i : T) (x) : q.h (-x) ≤ q.h x := by
  obtain ⟨a, _, e⟩ := P.valid.support i x
  have h := q.act i (-a) x
  rwa [map_neg, LinearMap.neg_apply, e] at h

private lemma tri (q : Charge P) {p} (hp : Active T p) {d} (hd : 0 < d)
    (w : q.width p = d) (i : T)
    (x y) (hx : P.Lives p x) (hy : P.Lives p y) :
    q.cash d (x - y) ≤ q.cash d x + q.cash d y := by
  have l : P.Lives p (-y) := fun j hj => by rw [map_neg, hy j hj]
  have h := Real.rpow_le_rpow (q.nn _) (q.add_le_soft hp hx l) (inv_pos.mpr hd).le
  rw [w, soft, ite_eq_right hd.ne', Real.rpow_rpow_inv _ hd.ne'] at h
  · rw [sub_eq_add_neg]
    exact h.trans (add_le_add le_rfl (Real.rpow_le_rpow (q.nn _) (neg_le q i y) (by positivity)))
  · exact add_nonneg (Real.rpow_nonneg (q.nn _) _) (Real.rpow_nonneg (q.nn _) _)

private lemma patch (i j : T) : Active T {i.val, j.val} := by
  simp [Active, Set.insert_subset_iff]

private lemma face (q : Charge P) {d a b : ℝ} (hd : 0 < d) (sum : a + b = 1)
    (l : q.width {i.val, m.val} = a * d)
    (r : q.width {m.val, j.val} = b * d)
    (w : q.width {i.val, j.val} = d) : q.Face i m j d a b := by
  have hm := q.width_union (patch i m) (patch m j) ⟨m.val, by simp⟩
  rw [l, r, ← add_mul, sum, one_mul, Finset.insert_union, Finset.singleton_union,
    Finset.insert_idem] at hm
  have p : Active T {i.val, m.val, j.val} := by simp [Active, Set.insert_subset_iff]
  have e := hm.antisymm (w ▸ q.width_mono (patch i j) p (by simp))
  exact ⟨hd, sum, e, l, tri q p hd e m⟩

end Charge

namespace Route

variable (R : Route C P) (q : Charge P)


lemma width (h : i < j) (r : Rank C) {d : ℝ}
    (price : ∀ X, q.h ((R.pair h).val (aid X)) = (r.dim X : ℝ) ^ d) :
    q.width {i.val, j.val} = d := by
  have e := price (bip (tUnit C) (tUnit C))
  rw [(R.pair h).bin, r.dim_bip, show r.dim (tUnit C) = 1 from r.unit,
    NNReal.coe_add, NNReal.coe_one, one_add_one_eq_two] at e
  exact (Real.rpow_right_inj (by norm_num) (by norm_num)).mp e

variable {R q}

lemma Shows.dim {h : i < j} {t : Rank C} {d} (H : R.Shows q h t d) (r : Rank C)
    (e : t.dim = r.dim) (X) :
    q.h ((R.pair h).val (aid X)) = (r.dim X : ℝ) ^ d := by
  rw [← e, H]

lemma Shows.w {h : i < j} {r : Rank C} {d} (H : R.Shows q h r d) :
    q.width {i.val, j.val} = d :=
  R.width q h r (fun _ => H _)


theorem triple {h : i < m} {g : m < j} {d a b : ℝ} {r l t : Rank C}
    (hd : 0 < d) (sum : a + b = 1)
    (L : R.Shows q h l (a * d)) (T : R.Shows q g t (b * d))
    (W : R.Shows q (h.trans g) r d)
    (dl : l.dim = r.dim) (dt : t.dim = r.dim) :
    Trim.Triple a b r l t where
  compose f v := by
    rw [← NNReal.coe_le_coe, ← Real.rpow_le_rpow_iff (by positivity) (by positivity) hd]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← L, ← T, ← q.prod, ← W, ← R.hit q h g]
    exact q.act ..
  scalar_left s := by
    apply NNReal.eq
    rw [← Real.rpow_left_inj (by positivity) (by positivity) hd.ne', NNReal.coe_rpow,
      ← Real.rpow_mul (by positivity), ← L, ← W, PairMap.scalar_in, PairMap.scalar_in]
  scalar_right s := by
    apply NNReal.eq
    rw [← Real.rpow_left_inj (by positivity) (by positivity) hd.ne', NNReal.coe_rpow,
      ← Real.rpow_mul (by positivity), ← T, ← W, PairMap.scalar_out, PairMap.scalar_out]
  swap_right {X Y} f dX := by
    rw [add_comm, ← NNReal.coe_le_coe, sq]
    push_cast
    have face := Charge.face q hd sum L.w T.w W.w
    refine face.swap (by positivity) (by positivity) (by positivity) (by positivity)
      ?_ ?_ ?_ (L.dim r dl X) (T f) (T.dim r dt X) ?_ ?_
    · exact ((R.pair h).lives _).mono (by simp [Set.insert_subset_iff])
    · exact ((R.pair g).lives _).mono (by simp)
    · exact ((R.pair g).lives _).mono (by simp)
    · refine ⟨R.cap m ⟨_, h⟩ ⟨_, g⟩ X, fun k => ?_⟩
      cases k <;> simp only [Bool.cond_false, Bool.cond_true, R.hit q h g, Mor.aid_seq]
      all_goals exact W _
    · rw [← T]
      exact (R.pair g).col_right q f
  swap_left {X Y} f dY := by
    rw [add_comm, ← NNReal.coe_le_coe, sq]
    push_cast
    have face : q.Face j m i d b a :=
      Charge.face q hd ((add_comm ..).trans sum) (by rw [Finset.pair_comm, T.w])
        (by rw [Finset.pair_comm, L.w]) (by rw [Finset.pair_comm, W.w])
    refine face.swap (by positivity) (by positivity) (by positivity) (by positivity)
      ?_ ?_ ?_ (T.dim r dt Y) (L f) (L.dim r dl Y) ?_ ?_
    · exact ((R.pair g).lives _).mono (by simp [Set.insert_subset_iff])
    · exact ((R.pair h).lives _).mono (by simp [Set.insert_subset_iff])
    · exact ((R.pair h).lives _).mono (by simp [Set.insert_subset_iff])
    · rw [q.bench_braid]
      refine ⟨R.cap m ⟨_, h⟩ ⟨_, g⟩ Y, fun k => ?_⟩
      cases k <;> simp only [Bool.cond_false, Bool.cond_true, R.hit q h g, Mor.seq_aid]
      all_goals exact W _
    · rw [← L]
      exact (R.pair h).col_left q f

end Route
end OAI.NumberTheory.Langlands.BlochKato.Price

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal

variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K]
  {C : Venue O} {T : Set ℝ} {P : Pre O K T}
  {i m j : T} {X Y Z : C}

namespace Route

variable {R : Route C P} {q : Charge P} {r : Rank C} {s : ℝ} {t : ℝ → ℝ → Rank C}

lemma Prices.chain (H : R.Prices q t s) (k : Knots T) (hs : 0 < s)
    (dims : ∀ ⦃i j : T⦄, i < j → (t i j).dim = (t 0 1).dim) :
    Trim.Chain T t where
  sub := k.sub
  zero := k.zero
  one := k.one
  dim hi hj h := dims (i := ⟨_, hi⟩) (j := ⟨_, hj⟩) h
  triple {i m j} hi hm hj h g := by
    have h' : (⟨i, hi⟩ : T) < ⟨m, hm⟩ := h
    have g' : (⟨m, hm⟩ : T) < ⟨j, hj⟩ := g
    have p : 0 < j - i := sub_pos.mpr (h.trans g)
    have e (a : ℝ) : (a / (j - i)) * (s * (j - i)) = s * a := by
      field_simp
    apply triple (h := h') (g := g') (d := s * (j - i)) (by positivity)
      ?_ ?_ ?_ (H (h'.trans g'))
      ((dims h').trans (dims (h'.trans g')).symm)
      ((dims g').trans (dims (h'.trans g')).symm)
    · rw [← add_div, div_eq_one_iff_eq p.ne']; ring
    · rw [e]
      exact H h'
    · rw [e]
      exact H g'

lemma Extends.chain (H : R.Extends q r s) (k : Knots T) (hs : 0 < s) :
    ∃ t : ℝ → ℝ → Rank C, R.Prices q t s ∧ t 0 1 = r ∧ Trim.Chain T t := by
  classical
  have pos (i j : T) (h : i < j) : 0 < s * ((j : ℝ) - i) :=
    mul_pos hs (sub_pos.mpr h)
  let v (i j : T) (h : i < j) :=
    (R.pair h).rate q (pos i j h) (R.width q h r (H.dim h))
  let t (i j : ℝ) :=
    if h : i ∈ T ∧ j ∈ T ∧ i < j then v ⟨_, h.1⟩ ⟨_, h.2.1⟩ h.2.2 else r
  have tv (i j : T) (h : i < j) : t i j = v i j h := dite_eq_left ⟨i.2, j.2, h⟩
  have price : R.Prices q t s := by
    intro i j h
    rw [tv i j h]
    exact fun _ _ f => (R.pair h).h_rate q _ _ f
  have long : t 0 1 = r := by
    ext X Y f
    apply (Real.rpow_left_inj (by positivity) (by positivity) hs.ne').mp
    have p := price (i := ⟨_, k.zero⟩) (j := ⟨_, k.one⟩)
      (Subtype.mk_lt_mk.mpr zero_lt_one) f
    rw [H.long] at p
    simpa using p.symm
  refine ⟨t, price, long, price.chain k hs ?_⟩
  intro i j h
  rw [long]
  funext X
  apply NNReal.eq
  apply (Real.rpow_left_inj (by positivity) (by positivity) (pos i j h).ne').mp
  exact (price h _).symm.trans (H.dim h X)

lemma Extends.prices [Trim.TrimAPI] (H : R.Extends q r s)
    (k : Knots T) (hs : 0 < s) :
    R.Prices q r.trim s := by
  obtain ⟨t, price, long, chain⟩ := H.chain k hs
  intro i j h
  rw [← long, ← Trim.TrimAPI.eq_trim chain i.2 j.2 h]
  exact price h

end Route

theorem chain_of_path [PathAPI] : Trim.ChainExtension where
  exists_chain {C} _ r T fin sub zero one := by
    obtain ⟨P, q, R, e⟩ := PathAPI.finite (Venue.plain C) r sub zero one fin
    obtain ⟨t, -, long, chain⟩ := e.chain ⟨sub, zero, one⟩ zero_lt_one
    exact ⟨t, chain, long⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
