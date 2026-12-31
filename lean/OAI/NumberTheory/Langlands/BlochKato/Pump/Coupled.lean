module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Spray
import Mathlib.Tactic.LinearCombination

/-!
# Coupled emissions

Putting together two pressure activations. A nozzle has a lower
bound on mixed area in terms of overlap; we will recover the
integrated contact pairing as mixed-area credit. Furthermore this
is almost a pairing rebate in the left aperture; the shortfall
`loss` is measured in contact geometry, so we can eventually
control it using movement tickets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

open FinLaw

lemma expect_add_const {ι : Type*} (p : FinLaw ι) (f) (c) :
    p.expect (fun i => f i + c) = p.expect f + c := by rw [expect_add, expect_const]

namespace Patch
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {b a : Band B} {w : Belt b a} (P : Patch w L)

abbrev cross (s : Scale) (X Y : Sky G → Score2 L) :=
  P.pair (s 2) (fun k => X k) (fun k => Y k)

abbrev motion (s : Scale) (X Y : Sky G → Score2 L) :=
  P.sq (s 2) (fun k => X k) (fun k => Y k)

def loss (s : Scale) (Y : Score2 L) (f : b.Cell → Score2 L) (g : a.Cell → Score2 L) :=
  P.cross s (f ∘ w.l) (fun _ => Y) - P.cross s (f ∘ w.l) (g ∘ w.r)

end Patch

namespace Deck

variable {D : Deck F} {s : Scale} {b a : Band B}
  {X Y : Score2 F.Generic}
  {f : b.Cell → Score2 F.Generic} {g : a.Cell → Score2 F.Generic}
  {w : Belt b a} {P : Patch w F.Generic}

lemma Shower.cross (P : Patch w F.Generic) {F₁ F₂}
    (hf : D.Shower s X F₁) (hg : D.Shower s Y F₂) :
    P.cross s F₁ F₂ =
      s 2 ^ 2 * (survey (s 2) X.toScore).expect (fun i =>
        (survey (s 2) Y.toScore).expect (fun j => gleams w P (bits F₁ i) (bits F₂ j))) :=
  P.pair_at hf.samples hg.samples

variable [F.Sound] [ChargeAPI]

lemma pot_samples (D : Deck F) (M i) {p K} (h : Samples p K X.toScore)
    (hr : ∀ t, F.Regular (X.ge t)) :
    D.g M i X = K * p.expect (fun t => D.charge M i (X.ge t)) := by
  rw [g_eq, ((M.axis i).pf (M.axis_l2 i)).val,
    h.lovasz _ (fun t => (F.rr.axis_regular M i (hr t)).1), EReal.toReal_coe]
  simp_rw [F.rr.axis_charge M i (hr _), charge]
  rw [expect_const_mul, mul_left_comm]

variable [Scope.SunAPI]

lemma Shower.view_samples {ι : Type} {F₁} (h : D.Shower s X F₁) (j : ι) (i d) :
    Samples (survey (s 2) X.toScore) (s 2) (D.view i d (F₁ j)).toScore :=
  (h.samples j).push _ (D.view_ge i d _)

lemma Nozzle.anchor (n : D.Nozzle s w P) (hf : D.Shower s X f) (hy : D.Kindled s Y) :
    D.gleam b Y f ≤ P.cross s (f ∘ w.l) (fun _ => Y) + s (-1000) := by
  have eq : D.gleam b Y f =
      s 2 ^ 2 * (survey (s 2) X.toScore).expect (fun i =>
        (survey (s 2) Y.toScore).expect (fun j => D.dots b (bits f i) (fun _ => Y.ge j))) := by
    unfold Deck.dots
    simp_rw [expect_comm _ b.p, ← expect_const_mul]
    refine expect_congr _ fun c _ => ?_
    rw [matchlit, pairing_comm, Score2.pairing_eq,
      (hf.view_samples c ..).pair (hy.shower.view_samples c ..)]
    simp only [D.view_ge, bits, expect_const_mul]
  rw [eq, (hf.along w.l).cross P hy.shower]
  have e := ((s.cap 2).sq.mul (s.cap (-2000))).atMost (-1000)
  refine le_trans ?_ (add_le_add le_rfl e)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← expect_add_const]
  refine expect_mono _ fun i _ => ?_
  rw [← expect_add_const]
  exact expect_mono _ fun j _ => n.dots (hf.coals i) (hy.shower.coals j)

variable [Scope.RoomAPI] {t u : ℝ}

lemma Port.single {i} (p : D.Port s t b i X f) (h : D.Valid) :
    t * D.g F.free (!i) X ≤
      (lottery s t b X).expect (fun j => D.pay (D.fuse b (bits f j))) + s (-1000) := by
  let r := rate s t b
  have k : r * b.T = t * s 2 := div_mul_cancel₀ _ p.pos.ne'
  have low := (survey (s 2) X.toScore).expect_mono fun j _ =>
    (h.dues_hot p.toHot (p.coals j)).trans (add_le_add (p.fused h j).pay le_rfl)
  rw [expect_const_mul, expect_add_const] at low
  have z : D.pay (D.fuse b (bits f (idle s))) = 0 := by rw [D.fuse_free p.idle, D.pay_free]
  have l := mul_le_mul_of_nonneg_left low p.dose.1
  rw [mul_add, ← mul_assoc, ← mul_assoc _ b.T (s _), k] at l
  have e : t * s 2 * s (-4000) ≤ s (-1000) := by
    have tk : s.Cap 0 t := ⟨p.lo, p.hi.trans_eq s.zero.symm⟩
    exact ((tk.mul (s.cap _)).mul (s.cap _)).atMost _
  rw [p.thin _ z, D.pot_samples _ _ p.root.brief p.root.fit.regular, ← p.side, ← mul_assoc]
  exact l.trans (add_le_add le_rfl e)

section

private def bonus (D : Deck F) (M N : F.Model) :=
  D.pay (M ⊔ N) - D.pay M - D.pay N

variable (p : D.Port s t b false X f) (q : D.Port s u a true Y g)
variable (n : D.Nozzle s w P) (hi : w.low = false) (h : D.Valid)
include p q n hi h

private lemma joint_bonus :
    t * u * P.cross s (f ∘ w.l) (g ∘ w.r) ≤
      (lottery s t b X).expect (fun i => (lottery s u a Y).expect (fun j =>
        D.bonus (D.fuse b (bits f i)) (D.fuse a (bits g j)))) + s (-1000) := by
  let V i := D.fuse b (bits f i)
  let W j := D.fuse a (bits g j)
  have l i j :
      b.T * a.T * (gleams w P (bits (f ∘ w.l) i) (bits (g ∘ w.r) j) - s (-2000)) ≤
      D.bonus (V i) (W j) := by
    have l' := n.mixed hi (p.coals i) (q.coals j) (p.fused h i).toStores (q.fused h j).toStores
    exact l'
  have bnd := (survey (s 2) X.toScore).expect_mono fun i _ =>
    (survey (s 2) Y.toScore).expect_mono fun j _ => l i j
  simp only [expect_const_mul, expect_sub, expect_const] at bnd
  have v0 : V (idle s) = F.free := D.fuse_free p.idle
  have w0 : W (idle s) = F.free := D.fuse_free q.idle
  have zl j : D.bonus (V (idle s)) (W j) = 0 := by
    have le : F.free ≤ W j := (q.fused h j).filled.lo
    simp [bonus, v0, sup_eq_right.mpr le, pay_free]
  have zr i : D.bonus (V i) (W (idle s)) = 0 := by
    have le : F.free ≤ V i := (p.fused h i).filled.lo
    simp [bonus, w0, sup_eq_left.mpr le, pay_free]
  change _ ≤ ((lottery ..).expect (fun i =>
    (lottery ..).expect (fun j => D.bonus (V i) (W j)))) + _
  rw [(p.along w.l).cross P (q.along w.r), p.thin _ (by simp [zl])]
  simp_rw [q.thin (fun j => D.bonus (V _) (W j)) (zr _)]
  rw [expect_const_mul, ← mul_assoc (t * u), ← mul_assoc (rate ..)]
  have k : rate s t b * rate s u a * (b.T * a.T) = t * u * s 2 ^ 2 := by
    rw [mul_mul_mul_comm, rate, rate, div_mul_cancel₀ _ p.pos.ne', div_mul_cancel₀ _ q.pos.ne']
    ring
  have r := mul_le_mul_of_nonneg_left bnd (mul_nonneg p.dose.1 q.dose.1)
  rw [← mul_assoc, k, mul_sub, sub_le_iff_le_add] at r
  have tc : s.Cap 0 t := ⟨p.lo, p.hi.trans_eq s.zero.symm⟩
  have uc : s.Cap 0 u := ⟨q.lo, q.hi.trans_eq s.zero.symm⟩
  exact r.trans (add_le_add le_rfl ((((tc.mul uc).mul (s.cap _).sq).mul (s.cap _)).atMost _))

lemma coupled (sep : b.D ⊓ a.D = 0) :
    Pulse.Cross (D.spray s t b X f) (D.spray s u a Y g)
      (D.g F.free false) (D.g F.free true)
      (t * D.g F.free true X + u * D.g F.free false Y +
        t * u * (D.gleam b Y f - P.loss s Y f g) - s (-600)) := by
  refine ⟨fun j i => D.pay (D.fuse b (bits f i) ⊔ D.fuse a (bits g j)), ?_, ?_⟩
  · have l := joint_bonus p q n hi h
    simp only [bonus, expect_sub, expect_const] at l
    rw [Patch.loss, spray, spray]
    dsimp only
    rw [expect_comm]
    have e : s (-1000) + s (-1000) + s (-1000) + t * u * s (-1000) ≤ s (-600) := by
      have c := s.cap (-1000)
      have tc : s.Cap 0 t := ⟨p.lo, p.hi.trans_eq s.zero.symm⟩
      have uc : s.Cap 0 u := ⟨q.lo, q.hi.trans_eq s.zero.symm⟩
      exact (((c.add c).add c).add ((tc.mul uc).mul c)).atMost _
    have lx := p.single h
    have ly := q.single h
    simp only [Bool.not_false, Bool.not_true] at lx ly
    linear_combination l + lx + ly + (mul_le_mul_of_nonneg_left
      (n.anchor p.toShower q.root) (mul_nonneg p.lo q.lo)) + e
  · intro j i
    have x := p.fused h i
    have y := q.fused h j
    refine ⟨_, D.reserve (h.sup x.tame y.tame).adm.finite, ⟨D.g_dom .., ?_⟩, ⟨D.g_dom .., ?_⟩⟩
    · intro Z m
      rw [p.main, q.spill]
      rw [pair_h] at m ⊢
      rw [D.g_dom _ F.free] at m
      have l := x.filled.g_join y.filled sep m
      rw [x.exact_gain m, y.exact_gain m] at l
      rw [Bool.not_true]
      linear_combination l
    · intro Z m
      rw [q.main, p.spill]
      rw [pair_v] at m ⊢
      rw [D.g_dom _ F.free] at m
      have l := x.filled.g_join y.filled sep m
      rw [x.exact_gain m, y.exact_gain m] at l
      rw [Bool.not_false]
      linear_combination l

end
end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
