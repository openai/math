module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Journey
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Triangle
import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
# Side copies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter Multiset
open scoped Topology
open Thin

set_option autoImplicit false

open Real (log)

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

variable {X : Type} [Finite X] [Nonempty X]

open scoped Classical in
lemma corner [SaveAPI] (a : Apt V.N) (u v z : Plane) (hu : u.re = 0) (y : L → X) :
    Pays (V := V) (record (a.site u) (info y) ⊔ record (a.site v) (info y))
      (record (a.site z) (info y))
      ((Tensor.meanWidth {u,v,z} - Tensor.meanWidth {u,v}) * log (Nat.card X)) := by
  rw [record_info,record_info,record_info]
  have h : ({u,v} : Finset Plane) ⊆ {u,v,z} := by simp
  intro p i
  have nn := mul_nonneg (sub_nonneg.mpr (Tensor.meanWidth_mono h))
    (Real.log_nonneg (show 1 ≤ (Nat.card X : ℝ) from by exact_mod_cast Nat.card_pos))
  have k := (Probe.gap_le_ofReal_iff nn).mp
    ((V.B.loc p i).records_gap a h ⟨u,by simp,hu⟩ y)
  simp only [Finset.image_insert,Finset.image_singleton,Scene.records_insert,
    Scene.records_singleton] at k
  exact (State.val_mono (le_sup_of_le_right le_sup_right)).trans k


structure Side (V : Venue) (L : Type) where
  a : Apt V.N
  edge : Edge
  y : Code L
  cost : ℝ
  bound : ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (f : L → X),
    y = info f ∧ edge.mass * log (Nat.card X) ≤ cost

omit [Finite X] [Nonempty X] in
lemma Pin.anchor {A : Stack V L} {b : Post} {x} (p : Pin A b x) (σ) :
    axis x 0 ≤ focus A b.clock σ := by
  simpa [Post.send,vert_axis,focus,Raster.vert,plate] using Pad.vert_mono (p σ 0) (-b.clock.read σ)

namespace Side
variable (s : Side V L)

def Done (o : Pole) (u : Raster V L) : Prop :=
  ∀ w : View V, w.Face u s.a (s.edge.vec o) s.y

def payload (o : Pole) : Payload V L :=
  fun t => record (s.a.site (t • s.edge.vec o)) s.y

variable [Nonempty L] {x : Code L}

lemma postage (o : Pole) (le : s.y ≤ x) : Postage (s.payload o) x 0 where
  shape := (shape_record s.a s.y).pre _ (add_smul · · _) (mul_smul · · _)
  zero := by simp [payload]; exact record_mono _ le
  cost t _ := ⟨_,(pay_record s.a 0 _ _).have_more (by simp; exact record_mono _ le)⟩
  compare _ _ _ _ := compare_record ..

omit [Nonempty L] in
lemma advance [SaveAPI] (o : Pole) (le : s.y ≤ x) {t} (ht : 0 ≤ t) :
    Pays (axis x o.sign ⊔ s.payload o t) ((s.payload o t).vert o.sign) s.cost := by
  obtain ⟨X,_,_,f,eq,k⟩ := s.bound
  let v := t • s.edge.vec o
  have w := s.edge.advance o 0 ht (d := 1) zero_le_one
  simp only [one_smul,zero_add,one_mul] at w

  have p := corner s.a o.axis v (o.axis + v) (by simp) f
  rw [← eq, show s.a.site (o.axis+v) = higher o.sign (s.a.site v) by
        simp [Apt.site,higher,add_comm],
      ← vert_record, show s.a.site o.axis = (0,o.sign) by simp [Apt.site]] at p
  have nn : 0 ≤ log (Nat.card X) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
  exact p.mono (sup_le_sup (record_mono _ le) le_rfl) le_rfl
    ((mul_le_mul_of_nonneg_right w nn).trans k)

variable {A : Stack V L} {b : Post}

lemma finish (p : Pin A b x) (le : s.y ≤ x) (n : ℕ) :
    s.Done b.pole (focus (append A b (s.payload b.pole) n) b.clock) := by
  intro w r hr
  apply w.free_of_eventually

  rw [focus_append]
  filter_upwards [(Scale.tendsto_coord n).eventually (eventually_gt_atTop r)] with σ ht
  have k := s.postage b.pole le
  have arc := k.shape.arc (r / σ n) 0 (σ n)
  rw [smul_zero, zero_add, smul_eq_mul,div_mul_cancel₀ _ (hr.trans_lt ht).ne'] at arc
  exact arc.le ⟨div_nonneg hr (hr.trans ht.le),(div_le_one (hr.trans_lt ht)).mpr ht.le⟩
    (le_sup_of_le_left (k.zero.trans (p.anchor σ))) le_sup_right

lemma Done.keep {s : Side V L} {o u v} (h : s.Done o u)
    (le : s.y ≤ x) (k : Keeps u v id x) : s.Done o v :=
  k.face le h


open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

omit [Nonempty L] in
lemma stamp (le : s.y ≤ x) : Stamp b x (s.payload b.pole) 0 := by
  intro m n hn hb
  apply Ink.rod
  filter_upwards [hb,TailClock.exists_slot hn]
  rintro _ ⟨t,e⟩ ⟨i,rfl⟩
  let v := s.edge.vec b.pole
  refine ⟨Rod.bare s.a (v.re • Dial.tick i) (v.im • Dial.tick i + t) s.y,le,le_rfl,fun σ => ?_⟩
  simp [Rod.bare,Rod.board,Rod.site,payload,Dial.tick,mul_comm,deliver,vert_record,v,higher,
    Apt.site,← e]

end Side

variable {x : Code L} {A : Stack V L} {b : Post}

structure Parcel (x : Code L) (b : Post) (P : Payload V L) (fee : ℝ) : Prop extends Postage P x 0 where
  toll t : 0 ≤ t → Pays (axis x b.pole.sign ⊔ P t) ((P t).vert b.pole.sign) fee
  stamp : Stamp b x P 0

lemma Parcel.empty : Parcel (V := V) x b ⊥ 0 where
  shape := shape_bot
  zero := bot_le
  cost _ _ := ⟨_,Pays.free bot_le⟩
  compare _ _ _ _ := V.M.compare_one _
  toll _ _ := by simp; exact Pays.free bot_le
  stamp _ _ _ _ := by simp only [deliver,Pi.bot_apply,Pad.vert_bot]; exact Ink.bot

lemma Parcel.add {P Q : Payload V L} {c d}
    (h : Parcel x b P c) (k : Parcel x b Q d) :
    Parcel x b (P ⊔ Q) (c+d) where
  shape := h.shape.sup k.shape
  zero := sup_le h.zero k.zero
  cost t ht := ⟨_,(h.cost t ht).choose_spec.sup (k.cost t ht).choose_spec⟩
  compare _ ht _ e := ((h.compare _ ht _ e).mul (k.compare _ ht _ e)).cost (by simp)
  toll t ht := by
    rw [Pi.sup_apply,Pad.vert_sup]
    exact ((h.toll _ ht).have_more (sup_le_sup le_rfl le_sup_left)).sup
      ((k.toll _ ht).have_more (sup_le_sup le_rfl le_sup_right))
  stamp _ _ g a := by
    simp only [deliver,Pi.sup_apply,Pad.vert_sup]
    exact ((h.stamp _ _ g a).sup (k.stamp _ _ g a)).cost (by simp)


lemma Parcel.canMove {P : Payload V L} {c} (post : Parcel x b P c) (ha : Sound A) :
    CanMove A b x P P 1 c := by
  filter_upwards [eventually_ge_atTop 0] with t ht
  have ok := post.shape.ok t
  refine ⟨ok,post.cost t ht, Reaches.of_ge (.of_forall fun σ => ?_)⟩
  rw [neg_le_sub_iff_le_add]

  have trial_eq : trial A b x P 1 σ t =
      query A b x σ 1 ⊔ (P t).vert (b.clock.read σ) := sup_right_comm ..
  have h := (post.toll t ht).vert (b.clock.read σ)
  rw [Pad.vert_sup,vert_axis,Pad.vert_vert,
      show b.pole.sign + b.clock.read σ = b.time σ 1 by simp [Post.time,add_comm]] at h
  rw [trial_eq]
  exact ((h.have_more (sup_le_sup le_sup_right le_rfl)).keep.mono le_rfl
    (sup_le_sup le_sup_left le_rfl) le_rfl).rate
    ((query_nice ha ..).sup (ok.vert _)) ((query_nice ha ..).sup (ok.vert _))


def bundlePost (o : Pole) (l : Multiset (Side V L)) : Payload V L :=
  fun t => (l.map fun s => s.payload o t).sup


variable [Nonempty L]

lemma parcel [SaveAPI] (l : Multiset (Side V L)) (le : ∀ i ∈ l, i.y ≤ x) :
    Parcel x b (bundlePost b.pole l) (l.map Side.cost).sum := by
  induction l using Multiset.induction with
  | empty => exact .empty
  | cons i l ih =>
    simp only [mem_cons,forall_eq_or_imp] at le
    rw [show bundlePost b.pole (i ::ₘ l) = i.payload b.pole ⊔ bundlePost b.pole l by
      funext; simp [bundlePost], map_cons,sum_cons]
    exact .add ⟨i.postage _ le.1,fun _ => i.advance _ le.1,i.stamp le.1⟩ (ih le.2)

namespace Side

lemma batch [SaveAPI] (l : Multiset (Side V L)) (le : ∀ i ∈ l, i.y ≤ x)
    {T : Teller V} {c} (p : Till T A b x c) :
    ∃ B d, Till T B ⟨d,b.pole⟩ x c ∧ Journey A b B ⟨d,b.pole⟩ x ∧
      energy A b x - energy B ⟨d,b.pole⟩ x ≤ (l.map cost).sum ∧
      ∀ i ∈ l, i.Done b.pole (focus B d) := by

  have k := parcel (b := b) l le
  obtain ⟨n,f,m⟩ := ((p.sound.fresh b).and (p.deposit k.toPostage k.stamp)).exists
  rw [add_zero] at m

  obtain ⟨_,_,q,j,e⟩ := m.activate
  have w := (k.canMove p.sound).bound k.toSafe zero_le_one p.ready f
  refine ⟨_,_,q,(k.journey p.pin f p.sound).trans j,by rw [e]; simpa using w,
    fun i hi => Done.keep ?_ (le i hi) j.keeps⟩
  intro v
  refine (i.finish p.pin (le i hi) n v).more (v.free ?_)
  rw [focus_append,focus_append]
  exact sup_le_sup le_rfl fun _ => Multiset.le_sup (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)



end Side

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
