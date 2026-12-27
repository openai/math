module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Zephyr.Zephyr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Hoist

/-!
# Banach gauges and costs
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open _root_.CategoryTheory CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

open P3.Spec BSDSpec.Ports

variable {P Q : Probe.{0}} [P.Saturated] [Q.Saturated] {F : P.C ⥤ Q.C}
variable {D : Plaza}

namespace Race

variable (d : Race D F)

variable {k : Type} [RCLike k] {X Y : D.Δ} {U V : P.C} {R T : Q.C}

variable (H : BanGauge d.M k X)

lemma hold_short (x : Sec d.M X (F.obj U)) : d.hold X U (d.short X U x) = x :=
  (d.short X U).symm_apply_apply x

lemma persists (r) (x : Sec d.M X T) (c : R ⟶ T) (h : H.ball r (res d.M c x)) :
    Persistent (U := T) (fun c => H.ball r (res d.M c x)) c := by
  intro S k
  rw [show res d.M (k ≫ c) x = res d.M k (res d.M c x) from
    (d.way.air.obj (d.deck.obj X)).res_comp ..]
  exact H.restrict k h

lemma ball (r) (x : Sec d.M X T)
    (e : Loc (U := T) (fun c => H.ball r (res d.M c x))) :
    H.ball r x := by
  obtain ⟨_, hs, j⟩ := loc_sieve _ e
  exact H.local_ _ _ _ hs j

def receive : BanGauge d.L k X where
  scalar := H.scalar
  ball r U x := H.ball r (d.hold X U x)
  restrict a _ h := by rw [restrict]; exact H.restrict _ h
  zero _ _ := by rw [map_zero]; exact H.zero ..
  nonpos {_ U} _ hr h := (d.hold X U).injective (by rw [map_zero]; exact H.nonpos _ hr h)
  neg h := by rw [map_neg]; exact H.neg h
  add hr hs h j := by rw [map_add]; exact H.add hr hs h j
  scale c _ _ _ h := by rw [natural]; exact H.scale c h
  closed r _ _ := H.closed r _
  local_ r _ x s hs j := by
    refine d.ball H _ _ (d.way.loc_up (d.persists H _ _) ?_)
    apply (show Loc (fun f => s f) from hs).mono
    intro V f hf
    rw [← restrict]
    exact j _ _ hf
  exhaust x := by
    obtain ⟨s, hs, j⟩ := H.exhaust (d.hold _ _ x)
    exact loc_sieve _ ((d.way.loc_down (show Loc (fun a => s a) from hs)).mono (by
      intro V f hf
      rw [restrict]
      exact j _ _ hf))
  complete {U} x r hr summ h := by
    obtain ⟨y, hy⟩ := H.complete (fun n => d.hold _ _ (x n)) _ hr summ
      (fun n => by rw [← map_sub]; exact h n)
    exact ⟨d.short X U y, fun n s hs => by rw [map_sub, hold_short]; exact hy n s hs⟩

lemma gauge_ext {L : Alphabet D} (G H : BanGauge L k X) (e : G.scalar = H.scalar)
    (b : ∀ r U (x : Sec L X U), G.ball r x ↔ H.ball r x) : G = H := by
  have : @G.ball = @H.ball := by funext; exact propext (b ..)
  cases G; cases H; cases e; cases this; rfl

def gauge : BanGauge d.L k X ≃ BanGauge d.M k X where
  toFun := d.hoist
  invFun := d.receive
  left_inv _ := gauge_ext _ _ rfl fun _ _ _ => d.gust_hold ..
  right_inv H := by
    refine gauge_ext _ _ rfl fun r T x => ?_
    change (∀ U (a : F.obj U ⟶ T), H.ball r (d.hold X U (d.peek x a))) ↔ _
    simp_rw [← d.short_res, hold_short]
    refine ⟨fun h => d.ball H _ _ (d.way.test _ (d.persists H _ _) ?_),
      fun h _ a => H.restrict a h⟩
    exact fun _ _ => Loc.pure fun _ => h ..

lemma gust_iff (G : BanGauge d.L k X) (r) (x : Sec d.L X U) :
    (d.gauge G).ball r (d.hold X U x) ↔ G.ball r x :=
  d.gust_hold ..

lemma rr {L : Alphabet D} (f : X ⟶ Y) {U V : L.S.T}
    (x : Sec L X U) (a : V ⟶ U) :
    res L a (readout L f x) = readout L f (res L a x) :=
  ConcreteCategory.congr_hom ((L.F.map f).hom.naturality a.op).symm x

lemma cost (G : BanGauge d.L k X) (H : BanGauge d.L k Y) (f : X ⟶ Y) :
    mapCost G H f = mapCost (d.gauge G) (d.gauge H) f := by
  funext t
  simp_rw [mapCost, rr]
  have e := d.way.rel_eq (d.way.air.obj (d.deck.obj X)).toPre
    (fun _ x => (d.gauge G).ball 1 x)
    (fun _ x => (d.gauge H).ball (Real.exp t) (readout d.M f x))
    (fun _ _ a _ h => (d.gauge G).restrict a h)
    (fun _ _ a _ h => by
      change (d.gauge H).ball _ (readout d.M f (res d.M a _))
      rw [← rr]
      exact (d.gauge H).restrict a h)
  apply Eq.trans _ e.symm
  refine iSup_congr fun U => ?_
  change _ = ⨆ x : Sec d.M X (F.obj U), ⨆ (_ : (d.gauge G).ball 1 x),
    d.L.S.cost (fun a => (d.gauge H).ball (Real.exp t)
      (readout d.M f (res d.M (F.map a) x)))
  rw [← (d.hold X U).surjective.iSup_comp]
  simp_rw [← restrict, ← natural, gust_iff]

def vent : Vent d.L d.M F where
  sec := d.hold
  restrict _ _ _ a x := d.restrict a x
  natural f _ x := d.natural f x
  entropy := d.entropy
  gauge := d.gauge
  scalar _ := rfl
  ball _ _ _ _ := (d.gust_iff ..).symm
  cost := d.cost

end Race

public theorem wind : Wind := by
  intro D L T
  obtain ⟨Q, s, B, rfl⟩ := fromSite T
  obtain ⟨P, t, A, e⟩ := fromSite L.S
  let m : Mast D P := ⟨A, L, e.symm⟩
  rw [show L = m.L from (align_eq ..).symm]
  intro F h
  let d : Race D (P := P) (Q := Q) F := ⟨m, B, h⟩
  exact ⟨d.M, rfl, ⟨d.vent⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
