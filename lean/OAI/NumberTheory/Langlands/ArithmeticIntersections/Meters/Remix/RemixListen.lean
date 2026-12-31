module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReceiptSoft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix.RemixIllum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix.RemixPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.Scans.TollScan

/-!
# Listen in another basis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements _root_.NumberField Module Story Epoch Drawer

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable [VerticalSystem]

namespace Remix

open Filter First CaseData
open scoped _root_.Topology

variable {K : Type} [Fintype K]
variable {o : OrdFrame} (d : Drum o) (c : Case o) (b : Basis K ℤ (𝓞 c.F)) (soft : Bool)

open Lantern Arith

omit [VerticalSystem] in
lemma sky_tiny (p) (t) :
    Tendsto (fun j => 4 * surcharge d c b j.m t j.n) (sky o.U p) (𝓝 0) := by
  rw [← mul_zero (4:ℝ)]
  apply Tendsto.const_mul
  intro A hA
  change ∀ᶠ j in sky o.U p, surcharge d c b j.m t j.n ∈ A
  rw [sky_ev]
  refine Eventually.of_forall fun m => ((tiny d c b m t).eventually hA).mono ?_
  rintro _ hn j rfl rfl _; exact hn

section
variable [TestAPI]

lemma pick_written {p} [Fact p.Prime] (x : Cube) (b : Basis K ℤ (𝓞 x.F)) (k m t) :
    Written p fun a => pick a.listener x b k m t :=
  fun _ => (Ink.heat m).sup (Ink.test (fun e => x.relay b (e.ang _)) (fun _ => x.relay_ok _ _)
    (isDepth_peak _ x.a x.b m t))

lemma listed : (remix d c b soft).Listed := by
  intro n p m t
  unfold remix modulate
  exact Written.belt _ _ fun i => ((pick_written ((cube c n).dil i.width) b _ _ _).echo (c.m.ι n)).echo (d.I n)

end

variable [Pricing] [ReadingGlow] [SaveAPI] {E} (h : Boxable E c)
include h

lemma hush {p} (hp : p ∈ E) {t} (ht : 0 ≤ t) :
    Tendsto (fun j => dist ((original d c soft).glimpse p t j)
      ((remix d c b soft).glimpse p t j)^2) (sky o.U p) (𝓝 0) := by
  obtain ⟨_,_,_,_,u⟩ := original_illum d c soft h
  obtain ⟨_,_,_,_,v⟩ := illum d c b soft h
  refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ (sky_tiny d c b p t)
  filter_upwards [sky_shines o.U p, (sky_n o.U p).eventually u, (sky_n o.U p).eventually v]
    with j hj uj vj
  have hm : (0 : ℝ) ≤ j.m := by positivity
  exact hj.scans.via_toll (j.L.sensorRow _) ((uj j.ear.listener hp).tame hm ht)
    ((vj j.ear.listener hp).tame hm ht) (charge d c b soft h _ j.ear.listener hp hm ht)

lemma projected [HaveSun] {B : Base} [Full B.R] {T} {s} {u : Console o.U B}
    (good : u.Broadcasting E T s) {x} (hx : u.Projected E (d.shotOrd c) x) :
    u.Projected E (remix d c b soft) x := by
  have k : u.Projected E (original d c soft) x := by
    cases soft
    · exact hx
    · exact d.soft_projected c h good hx
  intro p hp t ht
  obtain ⟨a,ha⟩ := good.record hp
    ((illum d c b soft h).sailed.affordable (listed d c b soft) hp ht)
  have z := (good.live hp).square (k hp _ ht) ha (hush d c b soft h hp ht)
  rwa [dist_eq_zero.mp (sq_eq_zero_iff.mp z)]

end Remix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
