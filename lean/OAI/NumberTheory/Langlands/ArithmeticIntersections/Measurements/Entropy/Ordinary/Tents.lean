module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Kite.Ride
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Tiny
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
Ordinary tent sensors: shapes and sharper cap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Ordinary

open Filter NumberField Thin Desk PF
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem]

variable {V : Venue} {L : Type} [Finite L]

/-- Every-scale plain budget certificate for each component. -/
structure Plain (A : Scale → Pad V L) (c : ℝ) : Prop where
  shape : Desk.Shape A
  sparse : Sparse A
  compare (σ E) : V.M.Compare E (fun _ => (A σ).pack) (A σ).pack c

lemma Plain.sup {A B : Scale → Pad V L} {c d} (h : Plain A c) (k : Plain B d) :
    Plain (A ⊔ B) (c + d) where
  shape := h.shape.sup k.shape
  sparse := h.sparse.map₂ k.sparse (· ⊔ ·)
  compare σ E := (h.compare σ E).mul (k.compare σ E)

lemma plain_bot : Plain (⊥ : Scale → Pad V L) 0 where
  shape := shape_bot
  sparse := Sparse.const _
  compare _ E := V.M.compare_one E

private theorem shape' (ap : Apt V.N) {A : Scale → Pad V L} (h : Desk.Shape A) :
    Desk.Shape (V := {V with ap}) A :=
  ⟨h.dil,h.arc⟩

namespace Tent
variable (s : Tent V L)

def kite : Kite Unit s.X :=
  ⟨s.pole,fun _ => s.band,(),s.P,fun _ => s.value⟩

def mast (t : ℝ) : Pad V L :=
  s.kite.mast (V := {V with ap := s.ap}) s.anchor 0 t

def cap : ℝ := 1/s.band.a * (2 * log 7) + s.band.breadth * s.W

omit [Finite L] in
lemma cap_nonneg : 0 ≤ s.cap :=
  add_nonneg (mul_nonneg (one_div_nonneg.mpr s.band.ha.le)
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))
    (mul_nonneg s.band.breadth_pos.le s.nonneg)

variable [SaveAPI]

/-- Applying PF here via the ordinary uniform disks,
like tiny but keeping the sharper constant. -/
private lemma compare (t E) :
    V.M.Compare E (fun _ => (s.mast t).pack) (s.mast t).pack s.cap := by
  let U := {V with ap := s.ap}
  let k := s.kite
  change U.M.Compare E (fun _ => (k.mast s.anchor 0 t).pack)
    (k.mast s.anchor 0 t).pack _
  rcases le_or_gt t 0 with ht|ht
  · rw [k.low _ le_rfl ht,axis_zero]
    exact (compare_record ..).cost s.cap_nonneg
  let r := k.receiver {0} t 0
  have hw := Finset.mem_singleton_self (0 : Plane)
  have hc := shield_wideOpen k.pole {0} t
  let q : Tariff Unit := ⟨1, true, ()⟩
  let h := 2 * log 7
  have hp : 0 ≤ h := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have aux := U.M.compare_uniform _ U.ap (E := E) (D := fun _ => s.W) (H := fun _ => h)
    (fun _ => 0) k.integral (k.valid hw ht le_rfl) zero_lt_one
    (γ := fun _ => 1) (by simp) (by simp) (Gauge.valid_trivial ..)
    (fun i => show q.Valid r i from ⟨by simp [q], by simp [q]⟩) (fun _ => hp)
  simp [Gauge.trivial_eval,q,Tariff.factor,Tariff.charge,posPart_eq_self.mpr s.nonneg,
    finsum_eq_sum_of_fintype] at aux
  rw [← k.rig_min,← k.sensor_rig]
  refine ((aux ?_).pull s.anchor).cost ?_
  · intro σ l z hz i
    have hb : ‖σ (k.ink i l)‖ ≤ exp s.W := s.small (σ.comp k.P.color.toAlgHom.toRingHom) l
    simp [Gauge.n,Gauge.trivial]
    apply le_trans (norm_le_norm_sub_add _ (σ (k.ink i l)))
    apply le_trans (add_le_add (hz i) hb)
    rw [Real.exp_add, show h = log 7 + log 7 from two_mul _, Real.exp_add, Real.exp_log (by norm_num)]
    linarith [Real.exp_pos s.W]
  · have a := k.aperture hw ht hc ()
    have b := k.exposure hw ht hc ()
    change _ ≤ 1 * _ at a b
    rw [one_mul] at a b
    exact add_le_add (mul_le_mul_of_nonneg_right a hp) (mul_le_mul_of_nonneg_right b s.nonneg)

omit [SaveAPI] in
private lemma board_mast :
    s.board = fun σ => (s.mast (σ s.scale)).vert (s.atClock.read σ) := by
  funext σ
  rw [board,mast,Kite.mast,iSup_unique]
  unfold kite Kite.form
  simp
  rfl

lemma plain : Plain s.board s.cap where
  sparse := by
    rw [board_mast]
    exact (Sparse.coord s.scale).map₂ s.atClock.sparse (fun t d => (s.mast t).vert d)
  shape := by
    rw [board_mast]
    let U := {V with ap := s.ap}
    have k := s.kite.shape_ray (V := U) s.anchor s.allowed 1 le_rfl
    rw [s.kite.ray_base] at k
    have h := k.pre (Clock.tick s.scale).val (map_add _) (fun t => (Clock.tick s.scale).val.map_smul t)
    exact (shape' (V := U) V.ap h).vert s.atClock.val
  compare _ _ := by rw [board_mast]; exact (s.compare _ _).vert _

omit [SaveAPI] in
lemma anchor_le (σ) :
    axis (info s.anchor) (s.atClock.read σ) ≤ s.board σ := by
  rw [board_mast, ← zero_add (s.atClock.read σ), ← vert_axis]
  exact Pad.vert_mono (s.kite.axial (V := {V with ap := s.ap}) _ _ _) _

lemma small_board {σ : Scale} (h : σ s.scale ≤ 0) :
    s.board σ = axis (info s.anchor) (s.atClock.read σ) := by
  have hm : s.mast (σ s.scale) = axis (info s.anchor) 0 :=
    s.kite.low (V := {V with ap := s.ap}) _ le_rfl h
  simp only [board_mast,hm,vert_axis,zero_add]

end Tent

namespace Slat
variable (r : Slat V L)


lemma plain : Plain r.board 0 where
  shape := (shape_record _ _).pre r.place
    (by intros; apply Complex.ext <;> simp [place]) (by intros; apply Complex.ext <;> simp [place])
  sparse := r.x.sparse.map₂ r.y.sparse (fun x y => record (r.ap.site ⟨x,y⟩) r.c)
  compare _ _ := compare_record ..

end Slat

namespace Background
variable (g : Background V L)

def cap := (g.tents.map Tent.cap).sum

lemma le {r} (h : r ∈ g.records) : r.board ≤ g.board := by
  refine le_sup_of_le_left ?_
  revert h
  induction g.records with
  | nil => simp
  | cons s _ ih =>
    intro h
    rcases List.mem_cons.mp h with rfl|k
    · exact le_sup_left
    · exact le_sup_of_le_right (ih k)

lemma plain [SaveAPI] : Plain g.board g.cap := by
  rw [← zero_add g.cap]
  apply Plain.sup
  · induction g.records with
    | nil => exact plain_bot
    | cons r _ ih => simpa [draw] using r.plain.sup ih
  · unfold cap
    induction g.tents with
    | nil => exact plain_bot
    | cons s _ ih => exact s.plain.sup ih

private lemma nonneg (σ p i) (rs : List (Slat V L))
    (h : ∀ r ∈ rs, r ∈ g.records)
    {M : Type} [Finite M] [Nonempty M] (f : M → L)
    (hf : ∀ a b, (∀ r ∈ rs, r.c.rel (f a) (f b)) → a = b) :
    0 ≤ ((g.board σ).pack p i |>.pull f).price := by
  induction rs generalizing M with
  | nil =>
    have : Unique M := ⟨⟨Classical.ofNonempty⟩,fun a => hf a _ (by simp)⟩
    have e := Equiv.ofUnique Unit M
    rw [← Probe.price_pull_equiv e]
    exact Probe.price_unit_one.ge.trans
      (Probe.price_mono (((g.board σ p (i,i,0)).pull f).pull e).one_le)
  | cons r rs ih =>
    let c : M → Quotient r.c.rel := r.c.read ∘ f
    let S := (g.board σ p (i,i,0)).pull f
    let a : M := Classical.ofNonempty
    let N := {b // c b = c a}
    have : Nonempty N := ⟨⟨a,rfl⟩⟩
    let j : N → M := Subtype.val
    let D := (V.cross.loc p (i,i,0)).D
    have k : D.record (r.site σ) c ≤ S := by
      unfold c
      simp only [Function.comp_def]
      rw [← Scene.pull_record]
      exact State.pull_mono f (g.le (h _ (by simp)) σ p (i,i,0))
    refine le_trans ?_ (Probe.price_mono (D.record_select k (r := j) Subtype.val_injective
      (fun b n e => ⟨⟨b,e.trans n.property⟩,rfl⟩)))
    rw [Probe.price_push]
    change 0 ≤ (((g.board σ).pack p i |>.pull f).pull j).price
    rw [← Probe.pull_comp]
    apply ih (fun r m => h _ (by simp [m]))
    intro x y e
    refine Subtype.ext (hf _ _ ?_)
    intro s hs
    rcases List.mem_cons.mp hs with rfl|m
    · exact (Code.read_eq ..).mp (x.property.trans y.property.symm)
    · exact e _ m

def stack : Stack V L := fun σ _ => g.board σ

lemma sound [Nonempty L] [SaveAPI] : Sound g.stack where
  toStable := g.plain.shape.stable g.plain.sparse
  nice σ _ _ := ⟨g.plain.shape.ok σ,fun p i => by
    simpa [stack] using g.nonneg σ p i g.records (fun _ => id) id g.separates⟩

/-- The code is determined by records colocated at this
position (identity of placement formulas). -/
def Holds (t : Clock) (c : Code L) : Prop :=
  ∃ rs : List (Slat V L),
    (∀ r ∈ rs, r ∈ g.records ∧ ∀ σ, r.site σ = (0,t.read σ)) ∧
    c ≤ rs.foldr (fun r z => r.c ⊔ z) ⊥

lemma holds {t c} (h : g.Holds t c) (σ) :
    axis (V := V) c (t.read σ) ≤ g.board σ := by
  obtain ⟨rs,hr,hc⟩ := h
  apply le_trans (record_mono _ hc)
  clear hc
  induction rs with
  | nil => simp
  | cons r _ ih =>
    rw [List.foldr_cons,record_sup]
    refine sup_le ?_ (ih fun r h => hr r (by simp [h]))
    obtain ⟨mem,e⟩ := hr r (by simp)
    rw [← e]
    exact g.le mem σ

end Background


end Ordinary

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
