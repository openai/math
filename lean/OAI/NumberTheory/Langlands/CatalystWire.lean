module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Available
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.Tensor.Calc

/-!
# A charged diagonal

Cost of a pair of trays sharing a finite summation index. This will
let us convert approximate reading into *literal* record transfer.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

noncomputable section

open Oscillator OC Literal Filter

namespace Catalyst

open Analysis.Langlands

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {c : LocalScene p N} {K : Kit c.s p N L} {P : Probe c.D.data L}
variable {x y : Book N} {I J : Type} [Finite I] [Finite J]

section

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)


private theorem diag_price (c : LocalScene p N) (s : Finset (Book N))
    (hs : s.Nonempty) (w : I → ℝ) :
    (c.D.tag (.diag s hs) w id).price = wExtend (Tensor.soft (c.D.width s) (fun i => ↑(w i))) := by
  obtain ⟨x,hx⟩ := hs
  have hs : s.Nonempty := ⟨x,hx⟩
  erw [c.D.price_tag_id (.diag ..)]
  congr 1
  have g : Ports.one.Good c.good := fun i => by cases i
  have onS : (Ports.one (X := c.C)).On s := fun i => by cases i
  let F (_ : I) : Format (Book N) Unit := .single x
  have hw : ∀ i, (F i).On s := fun _ z hz a b => by
    simp [F]
  have a : Directed.Allowed c.good .one .one (.diag s hs) w (fun _ => aid _) :=
    ⟨g,g,.diag ..,(Runnable.scalar c.good _).runs⟩
  let e : I ≃ ((i : I) × Unit) :=
    ⟨fun i => ⟨i,()⟩, Sigma.fst, fun _ => rfl, fun _ => rfl⟩
  rw [← c.D.law.reindex a e (G := .direct s hs F hw)
    (t := fun z => w z.1) (g := fun _ => aid _) _ (fun _ => rfl) (fun _ => rfl)]
  · rw [c.D.law.direct s hs (s := fun i _ => w i) (f := fun _ _ => aid _) hw g g onS onS
      (fun _ => ⟨g,g,.single ..,(Runnable.scalar c.good _).runs⟩)]
    simp [F, c.D.law.single, c.D.law.unit]
  · intro z i j
    rw [Format.diag_eqAt]
    exact ⟨fun h hz => Format.direct_eqAt_tag _ _ _ _ z _ _ hz h,
      by
        intro h
        by_cases hz : z ∈ s
        · rw [h hz]
        exact Format.on_direct _ _ _ _ hz _ _⟩

private theorem diag_pair (c : LocalScene p N) (x y : Book N) (a b : I → ℝ) :
    (c.D.score x id a * c.D.score y id b).price =
      wExtend (Tensor.soft (Book.distE x y) (fun i => ↑(a i + b i))) := by
  classical
  rw [Scene.score, Scene.score, c.D.tag_mul (.single ..) (.single ..), ← c.bookLaw.width_pair,
    ← diag_price c _ (Finset.insert_nonempty ..) (fun i => a i + b i)]
  refine congrArg Probe.price (c.D.tag_eq ((Format.LocalSum.single ..).prod (.single ..))
    (.diag ..) ?_ (fun _ => rfl))
  simp [or_imp]

end

variable [Process] [Helpers]

private abbrev chosen {s : Scale} (u : I → J → Waves s p L) : Tray s p (L × I) where
  I := J
  score _ := 0
  val j li := u li.2 j li.1

private theorem choose_ticket (hK : K.Good)
    (w : I → ℝ) (u : I → J → Waves c.s p L)
    (h : ∀ i j, Available c P K ⟨x,-w i,u i j⟩) :
    let f := @Prod.fst L I
    let g := @Prod.snd L I
    let Q := total c (P.pull f) (K.pull f)
    let S := (chosen u).stamp x
    S.Legal (K.pull f).osc ∧ ∀ T : Stamp c.s p N (L × I), T.Legal (K.pull f).osc →
      Q (S.pair T) ≤ c.D.score x g w * Q T := by
  intro f g Q S
  let A : Tray c.s p L := ⟨I × J, fun i => -w i.1, fun i => u i.1 i.2⟩
  have ready : ReadyTray c P K x A := ⟨hK,fun i => h i.1 i.2⟩
  have r := ready.context f (hK.pull f) (.refl _)
  have leg : (chosen u).Legal (K.pull f).osc := fun j l => r.legal (l.2,j) l
  refine ⟨leg.stamp _, fun T ht => ?_⟩
  let B : Tray c.s p (L × I) := ⟨I,w,fun i l => (Stamp.ticket x g w).val l i⟩
  have lb : B.Legal (K.pull f).osc := (Tray.legal_stamp (x := x) ..).mp
    (Stamp.legal_ticket x g w)
  let C := B.pair (A.pull f)
  have makes (j : (chosen u).I) : C.Makes c.frame 0 ((chosen u).val j) := by
    let := Fintype.ofFinite I
    have eq : (chosen u).val j = ∑ i, C.val (i,i,j) := by
      funext l k
      classical
      rw [Finset.sum_apply, Finset.sum_apply]
      change u l.2 j l.1 k = ∑ i : I,
        MvPolynomial.C (if l.2 = i then 1 else 0) * u i j l.1 k
      simp
    rw [eq]
    refine Tray.makes_sum fun i _ => (Tray.makes_item _).mono ?_
    exact le_of_eq (add_neg_cancel _).symm
  calc
    Q (S.pair T) ≤ Q ((C.stamp x).pair T) :=
      total_makes r.good (lb.pair r.legal) leg ht makes
    _ = Q ((Stamp.ticket x g w).pair (((A.pull f).stamp x).pair T)) :=
      total_tray_pair r.good lb r.legal ht
    _ = c.D.score x g w * Q (((A.pull f).stamp x).pair T) :=
      total_ticket r.good ((r.legal.stamp _).pair ht) ..
    _ ≤ _ := mul_le_mul_right (r.paid.le ht) _

/-- Charged diagonal restriction. An output tray at the destination
is obtained by summing products over an auxiliary finite type.
Source and destination coefficients must each be available, paying
for the corresponding row weight. -/
theorem wire (hK : K.Good) {T : Stamp c.s p N L} (ht : T.Legal K.osc)
    (a b : I → ℝ) (u : I → Waves c.s p L) (v : I → J → Waves c.s p L)
    (hu : ∀ i, Available c P K ⟨x, -a i, u i⟩)
    (hv : ∀ i j, Available c P K ⟨y, -b i, v i j⟩)
    (r : J → Waves c.s p L) (leg : ∀ j, Proper K.osc (r j))
    (eq : ∀ j, r j = ∑ᶠ i, u i * v i j) :
    total c P K (((⟨J,0,r⟩ : Tray c.s p L).stamp y).pair T) ≤
      (total c P K T).shift
        (wExtend (Tensor.soft (Book.distE x y) (fun i => ↑(a i + b i)))) := by
  classical
  let R := (⟨J,0,r⟩ : Tray c.s p L).stamp y
  have lr : R.Legal K.osc := ⟨Rack.legal_nil _,fun l j => leg j l⟩
  let f := @Prod.fst L I
  let g := @Prod.snd L I
  let Q := total c (P.pull f) (K.pull f)
  let A := (chosen fun i (_ : Unit) => u i).stamp x
  let B := (chosen v).stamp y
  let D := c.D.score x id a * c.D.score y id b
  obtain ⟨la,ca⟩ := choose_ticket hK a (fun i (_ : Unit) => u i) (fun i _ => hu i)
  obtain ⟨lb,cb⟩ := choose_ticket hK b v hv
  calc
    total c P K (R.pair T) = total c P K ((Tray.one.stamp x).pair (R.pair T)) := by
      rw [Tray.one_stamp, total_one_pair hK (lr.pair ht)]
    _ = (Q (A.pair (B.pair (T.pull f)))).push f := by
      refine total_push hK f rfl _ _ ((Tray.legal_one.stamp _).pair (lr.pair ht))
        (la.pair (lb.pair (ht.pull f))) ?_
      intro l t
      rcases t with ⟨_,j,t⟩
      refine Eventually.of_forall fun k => ?_
      change 1 * (r j l k * T.val l t k) = ∑ᶠ l' : L × I, if l'.1 = l then
        u l'.2 l'.1 k * (v l'.2 j l'.1 k * T.val l'.1 t k) else 0
      let := Fintype.ofFinite I
      let := Fintype.ofFinite L
      rw [one_mul, eq, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        Fintype.sum_prod_type_right]
      simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
    _ ≤ ((D.pull g) * Q (T.pull f)).push f := by
      refine Probe.push_mono _ ((ca _ (lb.pair (ht.pull f))).trans ?_)
      simp only [D, Probe.pull_mul, Scene.pull_score, mul_assoc]
      exact mul_le_mul_right (cb _ (ht.pull f)) _
    _ = (total c P K T).shift D.price := by
      rw [mul_comm]
      unfold Q
      rw [total_pull hK ht]
      exact Probe.push_fst_prod _ _
    _ = _ := by rw [← diag_pair c x y]


@[expose] def letter {s : Scale} (e : Set L) (b : Bool) : Waves s p L :=
  fun l _ => bit (if b then e else eᶜ) l

private theorem wire_record (hK : K.Good)
    (a b : I → ℝ) (u : I → Waves c.s p L) (v : I → Bool → Waves c.s p L)
    (hu : ∀ i, Available c P K ⟨x, -a i, u i⟩)
    (hv : ∀ i j, Available c P K ⟨y, -b i, v i j⟩)
    (e : Set L) (eq : ∀ j, letter e j = ∑ᶠ i, u i * v i j) {d : ℝ}
    (h : Tensor.soft (Book.distE x y) (fun i => ↑(a i + b i)) ≤ ↑d) :
    Charge c P K {Offer.record y e} d := by
  refine ⟨hK, Kit.legal_record, ?_⟩
  intro M _ g H hH hsub T ht
  let key := bitOf (g ⁻¹' e)
  let r (j : Bool) : Waves c.s p M := fun l => (Stamp.record y key).val l j
  rw [Set.image_singleton, Offer.pull_record, total_add_record hH ht, ← total_record hH ht]
  refine (wire hH ht a b (fun i => u i ∘ g) (fun i j => v i j ∘ g)
    (fun i => (hu i).context g hH hsub) (fun i j => (hv i j).context g hH hsub)
    r (fun i l => (Stamp.legal_record y key).2 l i) ?_).trans (Probe.shift_mono le_rfl ?_)
  · intro j
    have re : r j = (letter e j) ∘ g := by
      funext l k
      by_cases hm : g l ∈ e <;> cases j <;> simp [r,key,letter,bit,bitOf,hm]
    rw [re,eq]
    let := Fintype.ofFinite I
    funext l
    simp [finsum_eq_sum_of_fintype, Finset.sum_apply]
  · exact le_trans (wExtend_mono h) (by simp)

set_option backward.isDefEq.respectTransparency.types false in
/-- Three-term diagonal has arbitrarily low cost when the last two
terms can be strongly penalized. -/
theorem wire_copy (x y : Book N) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L : Type} [Finite L] (c : LocalScene p N) (P : Probe c.D.data L)
      (K : Kit c.s p N L) (e : Set L)
      (R : Waves c.s p L) (Z : Bool → Waves c.s p L),
    Available c P K ⟨x,0,R⟩ →
    (∀ j, Available c P K ⟨x,B,letter e j - R * Z j⟩) →
    (∀ j, Available c P K ⟨y,-(ε/2),Z j⟩) →
    Charge c P K {Offer.record y e} ε := by
  let w := Book.distE x y
  obtain ⟨r,hr,hr',he⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ε/2 < ε + w * Real.log r :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and
      (((continuousAt_const.add (continuousAt_const.mul
          (Real.continuousAt_log one_ne_zero))).continuousWithinAt).eventually
        (lt_mem_nhds (show ε/2 < ε + w * Real.log 1 by rw [Real.log_one]; linarith))))
      |>.mono (fun r h => ⟨h.1.1, h.1.2, h.2⟩) |>.exists
  let q := (1-r)/2
  have hq : 0 < q := half_pos (by linarith)
  obtain ⟨B,hB,hb⟩ : ∃ B, 0 < B ∧ - B + ε/2 ≤ ε + w * Real.log q :=
    ⟨max 1 (-(w * Real.log q)), lt_of_lt_of_le zero_lt_one (le_max_left ..),
      by linarith [le_max_right (1:ℝ) (-(w * Real.log q))]⟩
  refine ⟨B,hB,fun c P K e R Z hR hx hy => ?_⟩
  let a (i : Option Bool) := i.elim (0 : ℝ) (fun _ => -B)
  let u (i : Option Bool) := i.elim R (fun j => letter e j - R * Z j)
  let v (i : Option Bool) (j : Bool) := i.elim (Z j) (fun k => if k = j then 1 else 0)
  refine wire_record (x := x) hR.good a (fun _ => ε/2) u v ?_ ?_ e ?_ ?_
  · rintro (_ | j)
    · simpa [a,u] using hR
    · simpa [a,u] using hx j
  · rintro (_ | j) k
    · exact hy k
    simp only [v, Option.elim]
    split
    · exact (Available.one hR.good).lower (by linarith)
    · exact Available.zero hR.good
  · rintro (_|_) <;> simp [v,u,finsum_eq_sum_of_fintype, Fintype.sum_option]
  · let g (i : Option Bool) := i.elim r (fun _ => q)
    have hg (i) : 0 < g i := by cases i; exact hr; exact hq
    refine Tensor.soft_le_credit (Book.distE_nonneg _ _) g (fun i => (hg i).le) ?_ ?_
    · simp [g,finsum_eq_sum_of_fintype, Fintype.sum_option,q]
      linarith
    intro i
    rw [Tensor.wlog_pos_arg (hg i), ← WithBot.coe_mul, ← WithBot.coe_add, WithBot.coe_le_coe]
    cases i
    · simpa [a,g,w] using he.le
    · exact hb

end Catalyst
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
