module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sash.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Budget
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density

/-!
# Splitting local inclusion across charts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

namespace Sash

open Rx Tape

variable {F : Level} {D P Q : Rx} {v u z : Place F}

/-- Support on one chart, possibly just a pin. -/
structure Chart (v u : Place F) (P : Rx) : Prop where
  seam {x : F.Time} : P.seam.down F x ≠ 0 → x.g • v = u
  pin {z : Place F} : P.x.down F z ≠ 0 → z = u

lemma Chart.add (cp : Chart v u P) (cq : Chart v u Q) : Chart v u (P+Q) := by
  constructor
  · intro x h
    by_contra ne
    exact h (by rw [seam_add,Profile.down_add,not_ne_iff.mp (mt cp.seam ne),
      not_ne_iff.mp (mt cq.seam ne),zero_add])
  · intro z h
    by_contra ne
    exact h (by rw [x_add,Pole.down_add,not_ne_iff.mp (mt cp.pin ne),
      not_ne_iff.mp (mt cq.pin ne),zero_add])

lemma rx_ext (hp : P.Reg F) (hq : Q.Reg F)
    (s : ∀ x, P.seam.down F x = Q.seam.down F x)
    (d : ∀ z, P.x.down F z = Q.x.down F z) : P = Q := by
  apply Rx.ext
  · ext x
    rw [← hp.reg.atLevel.down_resTime,← hq.reg.atLevel.down_resTime,s]
  · rw [← hp.pin.pin_eq,← hq.pin.pin_eq,hp.level.x.pin_eq_ofPlaces,hq.level.x.pin_eq_ofPlaces]
    exact congrArg _ (Finsupp.ext d)
  · rw [hp.y,hq.y]

lemma apart_down (hp : P.Reg F) (hq : Q.Reg F)
    (s : ∀ x, P.seam.down F x ≠ 0 → Q.seam.down F x ≠ 0 → False)
    (d : ∀ z, P.x.down F z ≠ 0 → Q.x.down F z ≠ 0 → False) :
    P ⊓ Q = 0 := by
  have aux {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (h : x ≠ 0 → y ≠ 0 → False) :
      min x y = 0 := by grind
  apply rx_ext (hp.inf hq) .zero
  · exact fun x => aux (hp.reg.nonneg _) (hq.reg.nonneg _) (s x)
  · intro z
    rw [x_inf,Pole.down_inf,x_zero,Pole.down_zero]
    exact aux (Pole.down_nonneg hp.x _) (Pole.down_nonneg hq.x _) (d z)

open _root_.MeasureTheory MeasureTheory

lemma contact_zero
    (seam : ∀ x : F.Time, ∀ᵐ y ∂gamma F v,
      P.seam.down F x ≠ 0 → Q.seam.down F (x*y) ≠ 0 → False)
    (p : ∀ x : F.Time, P.seam.down F x ≠ 0 → Q.x.down F (x.g • v) ≠ 0 → False)
    (q : ∀ x : F.Time, Q.seam.down F x ≠ 0 → P.x.down F (x.g • v) ≠ 0 → False) :
    P.localContact Q v = 0 := by
  have aux {x y : ℝ} (h : x ≠ 0 → y ≠ 0 → False) : x*y = 0 := by grind
  rw [localContact,integral_eq_zero_of_ae,mul_zero]
  refine .of_forall fun x => ?_
  have a : P.seamTerm Q v x = 0 :=
    integral_eq_zero_of_ae ((seam x).mono fun _ h => aux h)
  simp [integrand,pinTerm,a,aux (p x),aux (q x)]

lemma chart_apart (hp : P.Reg F) (hq : Q.Reg F)
    (cp : Chart v u P) (cq : Chart v z Q) (ne : u ≠ z) :
    Apart v P Q := by
  refine ⟨hp,hq, apart_down hp hq (fun _ a b => ne ((cp.seam a).symm.trans (cq.seam b)))
    (fun _ a b => ne ((cp.pin a).symm.trans (cq.pin b))), contact_zero ?_
    (fun _ a b => ne ((cp.seam a).symm.trans (cq.pin b)))
    (fun _ a b => ne ((cp.pin b).symm.trans (cq.seam a)))⟩
  intro x
  filter_upwards [ae_gamma_smul F v] with y hy a b
  apply ne
  rw [← cp.seam a,← cq.seam b,TimeType.mul_g,mul_smul,hy]

open scoped Classical

lemma pin_down (u z : Place F) (s : ℝ) :
    (pin u s).x.down F z = if z = u then s else 0 := by
  by_cases h : z = u <;> simp [pin,Pole.down_place,h]

lemma chart_pin (v u : Place F) (s : ℝ) : Chart v u (pin u s) where
  seam h := (h rfl).elim
  pin {z} h := by_contra fun ne => h (by rw [pin_down,_root_.ite_eq_right ne])

lemma pin_repr (hp : P.Reg F) (cp : Chart v u P) :
    P = ofSeam P.seam + pin u (P.x.down F u) := by
  have rp := Reg.ofSeam hp.reg
  refine rx_ext hp (rp.add (pin_reg u (Pole.down_nonneg hp.x _))) (by simp [pin]) fun z => ?_
  rw [x_add,Pole.down_add,pin_down,x_ofSeam,Pole.down_zero,zero_add]
  split_ifs with e
  · rw [e]
  exact not_ne_iff.mp (mt cp.pin e)

lemma piece (hp : P.Reg F) (v u : Place F) :
    ∃ Q : Rx, Q.Reg F ∧
      (∀ x : F.Time, Q.seam.down F x = if x.g • v = u then P.seam.down F x else 0) ∧
      (∀ z, Q.x.down F z = if z = u then P.x.down F z else 0) := by
  obtain ⟨c,hc⟩ := P.seam.bounded
  let U : Set F.G := {g | g • v = u}
  let S := tsupport (P.seam.down F) ∩ (TimeType.g ⁻¹' U)
  have cs : IsCompact S := (hp.reg.compact.hasCompactSupport_down F).inter_right
    ((isClosed_discrete U).preimage TimeType.continuous_g)
  obtain ⟨q,k,tube,floor⟩ := plateau cs one_pos ((abs_nonneg _).trans (hc 1))
  refine ⟨_, (Reg.ofSeam (hp.reg.inf k.reg)).add (pin_reg u (Pole.down_nonneg hp.x u)),
    fun x => ?_, fun z => ?_⟩
  · simp only [pin,seam_add,seam_ofSeam,seam_ofX,add_zero]
    change min (P.seam.down F x) (q.down F x) = _
    split_ifs with e
    · apply min_eq_left
      by_cases n : P.seam.down F x = 0
      · rw [n]; exact k.down_nn _
      exact (le_trans (le_abs_self _) (hc _)).trans
        (floor ⟨subset_tsupport _ n,e⟩)
    have zero : q.down F x = 0 := by
      by_contra n
      obtain ⟨y,hy,z,hz,rfl⟩ := tube n
      exact e (by rw [TimeType.mul_g,hy.2,one_mul]; exact hz.2)
    rw [zero]
    exact min_eq_right (hp.reg.nonneg _)
  · rw [x_add,Pole.down_add,pin_down,x_ofSeam,Pole.down_zero,zero_add]
    split_ifs with e
    · rw [e]
    rfl

lemma parts (hp : P.Reg F) (v : Place F) (s : Finset (Place F)) :
    ∃ p : Place F → Rx, (∀ u, Chart v u (p u)) ∧
    ∃ t, s ⊆ t ∧ Parts v P t p := by
  choose p rp x z using piece hp v
  have cp : ∀ u, Chart v u (p u) := by
    intro u
    exact ⟨fun h => by_contra fun ne => h (by rw [x,_root_.ite_eq_right ne]),
      fun h => by_contra fun ne => h (by rw [z,_root_.ite_eq_right ne])⟩
  let t := s ∪ (Set.finite_range (fun g : F.G => g • v)).toFinset ∪
    (P.x.finite_support_down F).toFinset
  refine ⟨p, cp,t, fun u h => by simp [t,h], fun u _ => rp u, ?_,
    fun u _ i _ => chart_apart (rp u) (rp i) (cp u) (cp i)⟩
  apply rx_ext (reg_sum fun u _ => rp u) hp
  · intro y
    have m : y.g • v ∈ t := Finset.mem_union_left _
      (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨_,rfl⟩))
    simp [x,m]
  · intro i
    by_cases n : P.x.down F i = 0
    · simp [z,n]
    have m : i ∈ t := Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr n)
    simp [z,m]

lemma Chart.zero (hp : P.Reg F) (cp : Chart v u P)
    (s : ∀ x : F.Time, x.g • v = u → P.seam.down F x = 0) (d : P.x.down F u = 0) :
    P = 0 := by
  refine rx_ext hp .zero (fun x => by_contra fun n => n (s x (cp.seam n))) ?_
  intro z
  rw [x_zero,Pole.down_zero]
  exact by_contra fun n => n (by rw [cp.pin n,d])

universe u
open H
variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
variable {w s : ℝ}

open Guard (Budget)

/-- The remaining case for chart budgets. We may assume that there is a
color in the chart, and that both increments are nonempty. -/
def One (v : Place F) (s : ℝ) : Prop :=
  ∀ (k : F.G), ∀ {w D P Q}, Square F w D P Q →
    Chart v (k • v) D → Chart v (k • v) P → Chart v (k • v) Q →
    P ≠ 0 → Q ≠ 0 →
    Budget v P Q (ENNReal.ofReal s) → Paid T v w D P Q s

variable {T}

lemma One.chart (h : One T v s)
    (sq : Square F w D P Q)
    (d : Chart v u D) (p : Chart v u P) (q : Chart v u Q)
    (b : Budget v P Q (ENNReal.ofReal s)) : Paid T v w D P Q s := by
  by_cases hp : P = 0
  · rw [hp]; exact Paid.zero ..
  by_cases hq : Q = 0
  · rw [hq]; exact (Paid.zero ..).symm
  by_cases c : ∃ k : F.G, k • v = u
  · obtain ⟨k,rfl⟩ := c
    exact h k sq d p q hp hq b
  have a : Apart v P Q := ⟨sq.left,sq.right,sq.apart,
    contact_zero (fun _ => .of_forall fun _ hx _ => c ⟨_,p.seam hx⟩)
      (fun _ hx _ => c ⟨_,p.seam hx⟩) (fun _ hx _ => c ⟨_,q.seam hx⟩)⟩
  exact a.paid T sq

lemma One.prior (h : One T v s)
    (sq : Square F w D P Q) (p : Chart v u P) (q : Chart v u Q)
    (b : Budget v P Q (ENNReal.ofReal s)) : Paid T v w D P Q s := by
  obtain ⟨d,cd,t,sub,pieces⟩ := parts sq.prior v {u}
  have ut := sub (Finset.mem_singleton_self u)
  have rd := pieces.reg u ut
  let R := ∑ z ∈ t.erase u, d z
  have e : D = d u + R := by rw [← pieces.sum,Finset.add_sum_erase _ _ ut]
  have small : Square F w (d u) P Q :=
    ⟨rd,sq.left,sq.right,sq.apart,
      (mu_mono (add_le_add (add_le_add (pieces.le ut) le_rfl) le_rfl)).trans_lt sq.wide⟩
  have a {P} (rp : Reg F P) (cp : Chart v u P) : Apart v R P :=
    Apart.sum rp fun z hz => chart_apart (pieces.reg z (Finset.mem_erase.mp hz).2)
      rp (cd z) cp (Finset.mem_erase.mp hz).1
  rw [e] at sq ⊢
  exact (a sq.left p).prior (a sq.right q) rd sq (h.chart small (cd u) p q b)

lemma One.paid (h : One T v s) (sq : Square F w D P Q)
    (b : Budget v P Q (ENNReal.ofReal s)) : Paid T v w D P Q s := by
  obtain ⟨p,cp,t,-,a⟩ := parts sq.left v ∅
  obtain ⟨q,cq,y,-,d⟩ := parts sq.right v ∅
  refine a.pairs d sq fun u hu z hz k => ?_
  by_cases eq : u = z
  · subst z
    exact h.prior k (cp u) (cq u) (b.mono (a.le hu) (d.le hz))
  exact (chart_apart k.left k.right (cp u) (cq z) eq).paid T k

open Guard
open scoped ENNReal

/-- Chart budget witness in one orientation. -/
def Bill (v : Place F) (k : F.G) (P Q : Rx) (c : ℝ≥0∞) : Prop :=
  match v with
  | .finite v => ∀ b : F.Time, b.g • Place.finite v = k • Place.finite v →
      finCharge v b P Q + finCharge v b Q P ≤ c
  | .infinite v => ∃ f, Splits v k P Q f ∧ archCharge v k f P + archCharge v k f Q ≤ c

variable {k : F.G} {c : ℝ≥0∞}

lemma chart_mem {v : IPlace F} {x : F.Time} :
    x ∈ chart v k ↔ x.g • Place.infinite v = k • Place.infinite v := by
  rw [Guard.mem_chart]
  simp [Place.smul_infinite]

lemma arch_nonempty {v : IPlace F} (hp : P.Reg F) (nz : P ≠ 0)
    (cp : Chart (.infinite v) (k • Place.infinite v) P) :
    (archPts v k P).Nonempty := by
  by_contra n
  apply nz
  refine cp.zero hp (fun x hx => le_antisymm (not_lt.mp fun q => n
    ⟨some x,some_mem_points.mpr (chart_mem.mpr hx),q⟩) (hp.reg.nonneg _)) ?_
  exact le_antisymm (not_lt.mp fun q => n ⟨none,none_mem_points _,q⟩) (Pole.down_nonneg hp.x _)

lemma bill (hp : P.Reg F) (hq : Q.Reg F)
    (cp : Chart v (k • v) P) (cq : Chart v (k • v) Q) (p : P ≠ 0) (q : Q ≠ 0)
    (b : Budget v P Q c) :
    Bill v k P Q c := by
  cases v with
  | finite => exact fun x _ => b x
  | infinite => exact b k (arch_nonempty hp p cp) (arch_nonempty hq q cq)

variable (T)

/-- The profile-only case. -/
def Plain (v : Place F) (k : F.G) (s : ℝ) : Prop :=
  ∀ {w D P Q}, Square F w D P Q → D.x = 0 → P.x = 0 → Q.x = 0 →
    Chart v (k • v) P → Chart v (k • v) Q →
    Bill v k P Q (ENNReal.ofReal s) → Paid T v w D P Q s

end Sash

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
