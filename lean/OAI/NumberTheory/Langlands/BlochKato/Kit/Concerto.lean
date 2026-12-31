module

public import OAI.NumberTheory.Langlands.BlochKato.Broadcast
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Radiance
public import OAI.NumberTheory.Langlands.BlochKato.Aperture
public import OAI.NumberTheory.Langlands.BlochKato.Overture
import OAI.NumberTheory.Langlands.BlochKato.PullBound
import OAI.NumberTheory.Langlands.BlochKato.Float
import OAI.NumberTheory.Langlands.BlochKato.Pickup.ReadLaw
import OAI.NumberTheory.Langlands.BlochKato.Kit.Basic.Staff
import OAI.NumberTheory.Langlands.Mark.Exists
import OAI.NumberTheory.Langlands.BlochKato.Transmission

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup ArithmeticIntersections.Packet
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

/-!
## Constructing the stage Pulpit

Given ray capture, we feed all rails, completing the stage source.
-/

section

namespace Kit
open Generator HS

private lemma Captures.target
    {w : Place A} {p : Nat.Primes} {m : Mesh} {t : Bend G m p A}
    {s : Script B.D A} {M} {u} (h : K.Captures w t s M u)
    {x} (hx : x ∈ (K.free A).dom) (j : m.Index)
    {v : PhasePair G p → ℝ} (hv : MemLp v ⊤ (legMeasure G p)) :
    Tendsto (fun n => 1 * ∫ z, v z * (u n).pt j (K.draw w x) z ∂legMeasure G p)
      atTop (𝓝 (∫ z, v z * (K.dark p j x z + K.engine.leak s t x j z) ∂legMeasure G p)) := by
  simp only [one_mul,mul_comm (v _)]
  obtain ⟨g,hg,k⟩ := h.recovery hx j
  refine integral_dial (fun n => int_mul_top (((h.air n).voice j).post _) hv)
    (int_mul_top hg hv.norm) (fun ε he => ?_)
  filter_upwards [k ε he] with n hn
  filter_upwards [hn] with z hz
  rw [← sub_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans_eq (mul_assoc ..)

namespace Valid

variable [SecondCountableTopology G]
  {D : Fan} {P : Plan K.remote A} {t : Tilts G D P.both A}

private lemma signal (m : K.Mechanical) (hp : P.Valid) (ht : K.engine.Allows P t)
    {v : Pickup G D P.both} (hv : v.Valid B t) (x) :
    K.engine.background v x + K.engine.signal P t v x =
      (⟪K.w 0 x,B.score.vec v.f⟫ + K.engine.spectral P.rel v.f x) +
      v.read (fun i p j z => K.dark p j x z + K.engine.leak (P.cell i).s (t i p) x j z) := by
  have a (p : D.primes) (j : D.mesh.Index) : Integrable (K.dark p j x) (legMeasure G p) :=
    (Lp.memLp (K.dim p j x)).integrable (by norm_num)
  have b i p j := (m.core.leak_mem (hp.cell i)
    (ht.good _ p.property) (ht.valid i p) x j).integrable le_top
  rw [v.read_add hv (fun _ => a) b,Engine.signal_leak hv,Engine.background,add_add_add_comm]
  rfl

variable
  [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]
  [Slate.API] [Fam.SweepAPI] [StabilizeAPI] [Cart.FreeAPI]
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI] [Scope.SunAPI] [Scope.RoomAPI] [Scope.MeasAPI]
  [TraceAPI] [Cart.WindowAPI] [SiteAPI]
  (k : K.Valid) (rich : Age.Rich G) (m : K.Mechanical) (b : K.Broadcasting)
include k rich m b

lemma feeds (hp : P.Valid) (ht : K.engine.Allows P t) :
    K.engine.Feeds P t (rail B D P.both) := by
  have := k.cart.sound
  obtain ⟨L,hl⟩ := hp.exists_log
  obtain ⟨w⟩ : Nonempty (Place A) := inferInstance
  obtain ⟨J,h,he⟩ := k.toBasic.exists_job w
  have exists_cap i p : ∃ u, K.Captures w (t i p) (P.cell i).s
      (fun n => ((J n).slate L).model i) u := by
    rw [← (hl.cell i).2]
    exact b h he (ht.good _ p.property) (hl.cell i).1
      (by rw [(hl.cell i).2]; exact ht.valid i p) _
  choose u hu using exists_cap
  have cost : Tendsto (fun n => fees (fun i p => u i p n)) atTop (𝓝 t.bill) := by
    unfold fees Tilts.bill Lottery.avg
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun p _ => (hu i p).fee)
  choose d hd read using fun n =>
    broadcast k.radar k.score.dense ht.good (t := t)
      (m.castable.decoupled (h.valid n) hl)
      (fun i => m.castable.cast_tame (h.valid n) (hl.cell i).1 _)
      (fun i p => (hu i p).air n)
      ((h.valid n).slate_spectral k m.castable hl)
      ((h.valid n).slate_band k m.castable hl).response
  obtain ⟨W,z,trace,fl⟩ := h.play k m hl hd ((m.cost h hl).sub (cost.div_const 2))
  refine ⟨W,trace,z,fun v hv => ⟨(test_norm hv).le,fun x hx => ?_⟩⟩
  rw [signal m hp ht hv, k.w_free rich m.eyes m.core hx w]
  refine tendsto_nhds_unique (fl x hx ((rail B D P.both).test v)) ?_
  refine Tendsto.congr (fun n => (read n v hv _ (k.cart.draw_domain hx w)).symm) ?_
  refine (Tendsto.add ?_ ?_).mono_left UFrame.omega_le_atTop
  · rw [← hl.rel.2]
    refine ((h.limit_color k m.castable m.eyes rich hl.rel.1 hx hv.test).const_add _).congr ?_
    intro n
    rw [inner_sub_left,add_sub_cancel]
  · have e := Pickup.read_tendsto hv (s := fun _ => 1)
      (g := fun i p j z => K.dark p j x z + K.engine.leak (P.cell i).s (t i p) x j z)
      (fun i p j _ hw => (hu i p).target hx j hw)
    simpa only [one_mul] using! e

theorem pulpit : K.Pulpit where
  relOnly _ := relOnly_w
  spectral hs _ hx := (k.spectral rich m hs).2 hx
  trace P hp := (k.radiance rich m P hp).1
  zero hs := (k.spectral rich m hs).1
  solo hp _ hs := k.solo hp hs
  rails D := ⟨rail B D,fun _ _ => k.feeds rich m b⟩
  scan := k.scan rich m.eyes m.core
  visible := k.visible rich m.eyes m.core
  audible hp _ hs _ := k.audible hp hs
  law := m.eyes.ray
  relay hp _ hs _ := k.relay hp hs m.eyes

end Valid
end Kit
end

/-!
## Workshop output

The valid kit provides both stage energy and the iterated
(replica) engine, including iterated energy and exceptional prism.
Here we assume mechanical-level and a number of standard APIs.
-/

section

namespace Kit.Valid
open HS

variable [SecondCountableTopology G] [T2Space G]
  [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]
  [Slate.API] [Fam.SweepAPI] [StabilizeAPI] [Cart.FreeAPI]
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI] [Scope.SunAPI] [Scope.RoomAPI] [Scope.MeasAPI]
  [TraceAPI] [Cart.WindowAPI] [SiteAPI]
  [ReplicaAPI] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI]
  [RepEyeAPI] [MechanicalAPI]

theorem concerto (k : K.Valid) (rich : Age.Rich G) : K.Output :=
  have m := k.mechanical
  have b : K.Broadcasting := k.broadcasting m.castable m.eyes
  (k.pulpit rich m b).output m k

end Kit.Valid
end

end OAI.NumberTheory.Langlands.BlochKato
