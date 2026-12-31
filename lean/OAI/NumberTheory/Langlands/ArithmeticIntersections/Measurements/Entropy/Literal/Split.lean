module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ordinary.Tents
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
# K: the two parts of the state
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {C D L M : Type} [Finite L] [Finite M]


/-- Records vs sensors. -/
inductive Shelf where
| sled | lid

def Rod.half (s : Shelf) (r : Rod V C L) :=
  match s with
  | .sled => r.sled
  | .lid => r.lid

lemma Rod.half_send (s : Shelf) (r : Rod V C L) (f : C → D) (g : M → L) (d : Dial D) (σ) :
    (Rod.send f g d r).half s σ = ((r.half s (σ ∘ f)).pull g).vert (d σ) := by
  cases s
  · exact Rod.sled_send ..
  · exact Rod.lid_send ..

namespace Quiver

variable (s : Shelf)

def half (q : Quiver V C L) (σ : C → ℝ) : Pad V L :=
  (q.map fun r => r.half s σ).sup

variable (q q' : Quiver V C L)

@[simp] lemma half_zero (σ) : half s (0 : Quiver V C L) σ = ⊥ := rfl

@[simp] lemma half_cons (r : Rod V C L) (σ) :
    half s (r ::ₘ q) σ = r.half s σ ⊔ half s q σ := by simp [half]

@[simp] lemma half_singleton (r : Rod V C L) (σ) :
    half s {r} σ = r.half s σ := by simp [half]

@[simp] lemma half_add (σ) :
    half s (q+q') σ = half s q σ ⊔ half s q' σ := by simp [half]

lemma half_send (f : C → D) (g : M → L) (d : Dial D) (σ) :
    (send f g d q).half s σ = ((half s q (σ ∘ f)).pull g).vert (d σ) := by
  induction q using Multiset.induction with
  | empty => simp
  | cons r _ ih => simp [ih,Rod.half_send]


lemma half_le {a : Pad V L} {σ} : half s q σ ≤ a ↔ ∀ r ∈ q, r.half s σ ≤ a := by
  simp [half,Multiset.sup_le]

lemma half_finsum {I : Type*} [Finite I] (u : I → Quiver V C L) (σ) :
    half s (∑ᶠ i, u i) σ = ⨆ i, half s (u i) σ := by
  apply eq_of_forall_ge_iff
  intro a
  simp_rw [iSup_le_iff,half_le,mem_finsum]
  exact ⟨fun h i r e => h r ⟨i,e⟩,fun h _ ⟨i,e⟩ => h i _ e⟩

lemma split (σ) : q.board σ = q.half .sled σ ⊔ q.half .lid σ := by
  induction q using Multiset.induction with
  | empty => simp
  | cons r _ ih =>
    simp only [board_cons,half_cons,ih,r.split,Rod.half]
    ac_rfl

end Quiver

open Ordinary

/-- If clocks describe all record positions, we can print the records. -/
lemma Quiver.Separates.sled {q : Quiver V C L} (h : q.Separates)
    (z : Scale → C → ℝ) (clk : Dial C → Clock)
    (read : ∀ d σ, (clk d).read σ = d (z σ)) :
    Printed (fun σ => q.half .sled (z σ)) := by
  let f : Rod V C L → Slat V L := fun r => ⟨r.ap,clk r.x,clk r.y,r.code⟩
  refine ⟨⟨⟨q.toList.map f,[]⟩,fun a b g =>
    h a b fun r m => g (f r) (List.mem_map_of_mem (by simpa))⟩,?_⟩
  simp only [Picture.board]

  rw [show draw Tent.board ([] : List (Tent V L)) = ⊥ from rfl,sup_bot_eq]
  conv_rhs => rw [← Multiset.coe_toList q]
  funext σ
  induction q.toList with
  | nil => rfl
  | cons r l ih =>
    change (f r).board σ ⊔ draw Slat.board (l.map f) σ = _
    rw [ih, ← Multiset.cons_coe,half_cons]
    simp [f,Slat.board,Slat.site,Slat.place,read,Rod.half,Rod.sled,Rod.site]


section
variable [Finite C] (ρ : C → ℕ)

lemma Rod.sketch_lid (r : Rod V C L) :
    Sketch (fun σ => r.half .lid (σ ∘ ρ)) := by
  unfold half lid
  induction r.flags with
  | nil => exact sketch_bot
  | cons s _ ih =>
    simp only [← Multiset.cons_coe,Multiset.map_cons,Multiset.sup_cons]
    exact (s.tent (ρ s.tick) (Dial.clock ρ r.y)).sketch.sup ih

lemma Quiver.sketch_lid (q : Quiver V C L) :
    Sketch (fun σ => q.half .lid (σ ∘ ρ)) := by
  induction q using Multiset.induction with
  | empty => exact sketch_bot
  | cons r _ ih =>
    simp only [half_cons]
    exact (r.sketch_lid ρ).sup ih


lemma Quiver.Separates.printed {q : Quiver V C L} (h : q.Separates) :
    Printed (fun σ => q.board (σ ∘ ρ)) := by
  simp only [q.split]
  exact (h.sled _ (Dial.clock ρ) (fun _ _ => rfl)).sup (q.sketch_lid ρ)

end

/-- Plain ordinary pricing. -/
structure Fair (a : (C → ℝ) → Pad V L) (c : ℝ) : Prop where
  shape : Desk.Shape a
  compare (σ E) : V.M.Compare E (fun _ => (a σ).pack) (a σ).pack c

lemma fair_bot : Fair (C := C) (V := V) (L := L) ⊥ 0 where
  shape := shape_bot
  compare _ _ := V.M.compare_one _

lemma Fair.sup {a b : (C → ℝ) → Pad V L} {c d} (h : Fair a c) (k : Fair b d) :
    Fair (a ⊔ b) (c+d) :=
  ⟨h.shape.sup k.shape, fun σ E => (h.compare σ E).mul (k.compare σ E)⟩

lemma Rod.fair_sled (r : Rod V C L) : Fair (r.half .sled) 0 where
  shape := (shape_record _ _).pre (fun σ => ⟨r.x σ,r.y σ⟩)
    (by intros; apply Complex.ext <;> simp) (by intros; apply Complex.ext <;> simp)
  compare _ _ := compare_record ..

variable [SaveAPI]


lemma Pennant.fair (s : Pennant V C L) (y : Dial C) :
    Fair (s.panel y) s.cost := by
  let t := s.tent 0 0
  let f (σ : C → ℝ) : Scale := fun _ => σ s.tick
  have e : s.panel y = fun σ => (t.board (f σ)).vert (y σ) := by
    funext
    simp [panel,t,f,Tent.board,tent]
  have d : s.cost = t.cap := by
    simp [t,cost,Tent.cap,Band.breadth,tent]; ring
  rw [e,d]
  exact ⟨(t.plain.shape.pre f (fun _ _ => rfl) (fun _ _ => rfl)).vert y,
    fun σ E => (t.plain.compare (f σ) E).vert (y σ)⟩

lemma Rod.fair_lid (r : Rod V C L) : Fair (r.half .lid) r.cost := by
  unfold half lid cost
  induction r.flags with
  | nil => exact fair_bot
  | cons s _ ih =>
    simp only [← Multiset.cons_coe,Multiset.map_cons,Multiset.sup_cons]
    exact (s.fair _).sup ih

namespace Quiver

variable (q : Quiver V C L)

omit [SaveAPI] in
lemma fair_sled : Fair (q.half .sled) 0 := by
  induction q using Multiset.induction with
  | empty => exact fair_bot
  | cons r q ih =>
    rw [show half .sled (r ::ₘ q) = r.half .sled ⊔ half .sled q from funext (half_cons _ _ _)]
    simpa using r.fair_sled.sup ih

lemma fair_lid : Fair (q.half .lid) q.cost := by
  induction q using Multiset.induction with
  | empty => exact fair_bot
  | cons r q ih =>
    rw [show half .lid (r ::ₘ q) = r.half .lid ⊔ half .lid q from funext (half_cons _ _ _)]
    simpa [cost] using r.fair_lid.sup ih


lemma fair : Fair q.board q.cost := by
  rw [show q.board = q.half .sled ⊔ q.half .lid from funext q.split]
  simpa using q.fair_sled.sup q.fair_lid

variable {q} [Nonempty L]

lemma Separates.nice_sled (h : q.Separates) (σ) : (q.half .sled σ).Nice := by
  obtain ⟨g,e⟩ := h.sled (fun z => z 0 • σ) (fun d => d σ • Clock.tick 0)
    (by intros; simp [mul_comm])
  have := g.sound.base (fun _ => 1)
  simpa [Background.stack,e] using this

lemma Separates.nice (h : q.Separates) (σ) : (q.board σ).Nice := by
  rw [q.split]
  exact (h.nice_sled σ).sup (q.fair_lid.shape.ok σ)

/-- Deficit covered at each finite stage, ordinary cost. -/
lemma Separates.sum_loss (h : q.Separates) (σ) (S : Finset Nat.Primes) :
    ∑ p ∈ S, (q.board σ).loss p ≤ q.cost := by
  let E := insert two S
  have hn := h.nice σ
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert two S)
    (fun p _ _ => hn.loss_nonneg p)).trans ?_
  have k := compare_bound (d := 0) (show E.Nonempty from Finset.insert_nonempty ..)
    (q.fair.compare σ E) hn.price_eq (by simp [hn.price_eq]) (f := (q.board σ).avg)
      (fun p _ => (hn.av_eq p).le)
  change ∑ p ∈ E, _ ≤ _
  simp [Pad.loss,Finset.sum_sub_distrib]
  linarith

end Quiver


lemma Pennant.zero (s : Pennant V C L) (y : Dial C) :
    s.panel y 0 = axis (info s.anchor) 0 := by
  rw [panel,map_zero]
  exact (s.tent 0 0).small_board (σ := 0) le_rfl

lemma Rod.zero (r : Rod V C L) : r.board 0 = axis r.code 0 := by
  rw [r.split,sled,site,map_zero,map_zero]
  rw [show r.ap.site ⟨0,0⟩ = (0,0) by simp [Apt.site], ← axis]
  apply sup_eq_left.mpr
  rw [lid,Multiset.sup_le]
  intro a h
  obtain ⟨s,hs,rfl⟩ := Multiset.mem_map.mp h
  rw [s.zero,(r.agrees s (by simpa using hs)).2]

/-- Kit for ordinary files and cost. -/
theorem kit : Kit V where
  shape q := q.fair.shape
  nice h := h.nice
  sum_loss h := h.sum_loss
  loss_le h σ p := by simpa using h.sum_loss σ {p}
  idle h := (Quiver.board_le _).mpr fun r m => by
    rw [r.zero]
    exact record_mono _ (h r m)

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
