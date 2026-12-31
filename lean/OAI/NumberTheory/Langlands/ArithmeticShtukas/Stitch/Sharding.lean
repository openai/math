module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Ticketing
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Wages on tap shards
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [Probe.PricingAPI]
  {i : Poster W L.d X} {j : Poster W L.d Y}
  {K : Set W} {b : Booth W (Jordan μ) Y.base.toDial}
  {p : Bridge X.base.toDial b.cache}
  {n : ℕ} {Ω : Jordan μ}

omit [Probe.PricingAPI] in
/-- Transport an image across conjugate idempotents. -/
lemma shutter_transport {C : TriCat.{0}} {v w x y : C} (i : v ≅ w)
    {e : v ⟶ v} {f : w ⟶ w} (s : e ≫ i.hom = i.hom ≫ f)
    (h : Shutter e x) (k : Shutter f y) :
    Nonempty (x ≅ y) := by
  obtain ⟨p,q,a,b⟩ := h
  obtain ⟨r,t,c,d⟩ := k
  refine ⟨⟨q ≫ i.hom ≫ r, t ≫ i.inv ≫ p, ?_, ?_⟩⟩
  · rw [Category.assoc,Category.assoc,← Category.assoc r t,d]
    rw [← Category.assoc i.hom f,← s,Category.assoc]
    simp [← b,a]
  · rw [Category.assoc,Category.assoc,← Category.assoc p q,b]
    rw [← Category.assoc e i.hom,s,Category.assoc]
    simp [← d,c]

omit [Probe.PricingAPI] in
lemma shutter_map {C D : TriCat.{0}} {v x : C} {e : v ⟶ v} (F : C ⥤ D)
    (h : Shutter e x) : Shutter (F.map e) (F.obj x) := by
  obtain ⟨p,q,a,b⟩ := h
  exact ⟨F.map p,F.map q, by rw [← F.map_comp,a,F.map_id], by rw [← F.map_comp,b]⟩

abbrev Poster.pay (i : Poster W L.d X) (r : Index) (w : W) (v : X.H.Act) : ℝ :=
  i.chalk r w (X.left.obj v)

lemma Poster.OK.pay (h : i.OK L) (r : Index) (w : W) (v : X.H.Act) :
    i.pay r w v = i.house.fee w ((X.right r).obj v) := by
  rw [h.wages]
  exact h.paid.compare r w v

omit [Probe.PricingAPI] in
lemma Fair.wear {X : Dial} {fx : X.C ⟶ X.C} {r}
    {u} (h : Fair X u) (w : Scalary (heights X) fx.h r) (v) :
    u (fx.obj v) = r * u v := by
  obtain ⟨m,-,t⟩ := h.2
  rw [← heights_one] at t
  exact w.charge h.1 t v

abbrev postSeat (p : Bridge X.base.toDial b.cache) (r : Index) (v : X.H.Act) :=
  p.send.obj ((X.right r).obj v)

namespace Pilot

variable (d : Pilot L i j K b p n Ω)

include d
lemma checkin (r : Index) (w : W) (v : X.H.Act) :
    b.house.fee w (postSeat p r v) = i.pay r w v := by
  rw [d.left.pay]
  exact d.fits.sent _ _

lemma bill (r : Index) (w : W) (v : X.H.Act) :
    i.pay r w (d.D.stage.bow.T.obj v) =
      d.rate * b.house.fee w (d.lot.T.tgt.h.obj (postSeat p r v)) := by
  obtain ⟨-,v', -⟩ := d.ticket (𝟙 ((X.right r).obj v))
  obtain ⟨-,k,-⟩ := d.matched.sync r
  let u := d.lot.T.tgt.h.obj (postSeat p r v)
  let g : (X.right r).obj (d.D.stage.bow.T.obj v) ≅ d.x.obj (p.back.obj u) :=
    k.app v ≪≫ v'
  rw [d.left.pay,IsCharge.iso (d.left.fair w).1 g,
    (d.left.fair w).wear d.claim.wearsX,d.fits.fees,d.rate_line]

abbrev stop (ω : Jordan μ) : Mountain.Task (Jordan μ) := { d.task with mask := ω }

lemma shard (r : Index) (w : W) {ω : Jordan μ} (le : ω ≤ Ω) (pos : 0 < μ.real ω)
    {v : X.H.Act} {u : Y.H.Act}
    (h : Shutter ((d.D.stage.tap ω).app v) u) :
    j.pay r w u =
      (μ.real ω / μ.real Ω) *
        ((b.parcel (d.stop ω)).rate *
          j.house.fee w ((d.lot.S ω).tgt.h.obj (postSeat p r v))) := by
  let V := (X.right r).obj v
  let Z := (d.lot.S ω).tgt.h.obj (postSeat p r v)
  obtain ⟨_,_,dst,-,q⟩ := d.matched.square r
  obtain ⟨g,f,a,k⟩ := d.claim.shard ω le pos V
  have sy : Shutter ((d.D.pin.tap ω).app V) (d.z.obj Z) := ⟨f,g,a,k⟩
  obtain ⟨e⟩ := shutter_transport (dst v) (q _ le v) (shutter_map (Y.right r) h) sy
  have rate : μ.real ω / μ.real Ω * (b.parcel (d.stop ω)).rate = d.lot.line.r := by
    rw [div_mul_eq_mul_div,mul_comm]
    exact (div_eq_iff d.pos.ne').mpr (d.opens.rates ω le pos)
  rw [d.right.pay,IsCharge.iso (d.right.fair w).1 e,(d.right.fair w).wear d.claim.wearsY]
  rw [← mul_assoc,rate] -- RHS

lemma ticketFee (r : Index) (w : W) (v : X.H.Act) :
    j.pay r w (d.D.stage.S.obj v) =
      d.rate * j.house.fee w ((d.lot.S Ω).tgt.h.obj (postSeat p r v)) := by
  have h : Shutter ((d.D.stage.tap Ω).app v) (d.D.stage.S.obj v) := by
    rw [(d.matched.switch v).whole]
    exact ⟨𝟙 _,𝟙 _,Category.id_comp _,Category.id_comp _⟩
  rw [d.shard r w le_rfl d.pos h,div_self d.pos.ne',one_mul]

end Pilot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
