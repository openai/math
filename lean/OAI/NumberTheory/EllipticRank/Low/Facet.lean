module
public import OAI.NumberTheory.EllipticRank.Low.Stable
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

structure Facet (p : b.P) (a : b.W) (X : b.Q.H.Obj) where
  high : Band b.Q.H (core a)
  low : Band b.H a
  lit : (b.ruby p).Lit high low
  plate : X ≃ₕ high.obj

namespace Facet
variable {b} {p : b.P} {X Y : b.Q.H.Obj}

def space (b : Booth) := ((b.Q.H.zoneSpace.prod b.Q.H.zoneSpace).prod
  (b.H.zoneSpace.prod b.H.zoneSpace)).prod b.Q.H.zoneSpace

instance : Law (b.Facet p a X) (space b) :=
  Law.pull (β := Σ z : Band b.Q.H (core a) × Band b.H a, X ≃ₕ z.1.obj)
    (fun h => ⟨(h.high,h.low),h.plate⟩)

instance : AllLegal (b.Facet p a X) := ⟨fun h I =>
  ⟨⟨legal_all h.high I,legal_all h.low I⟩,legal_all h.plate I⟩⟩

@[legal] theorem legal_mk : Legal (@mk b) := by
  legal_intro I p hp a ha X hX u hu v hv k hk F hF
  exact ⟨⟨hu,hv⟩,hF⟩

@[legal] theorem legal_high : Legal (@high b) := by
  legal_intro I p hp a ha X hX u hu; exact hu.1.1

@[legal] theorem legal_low : Legal (@low b) := by
  legal_intro I p hp a ha X hX u hu; exact hu.1.2

@[legal] theorem legal_plate : Legal (@plate b) := by
  legal_intro I p hp a ha X hX u hu; exact hu.2

variable (h : b.Facet p a X)

abbrev obj := h.low.obj
@[legal] theorem legal_obj : Legal (@obj b) := by unfold obj; legal

theorem has_gate : ∃ T, Portal.Maps T h.lit.gate h.plate.hom (Hom.id _) :=
  have id : (Hom.id h.obj).Bijective := (Iso.refl _).bijective
  Portal.exists_left h.plate.injective id.1 (by rw [h.plate.range_eq,id.2.range]; exact Portal.top _)

def gate : Portal b.tune X h.obj := h.has_gate.choose

theorem maps_plate : h.gate.Maps h.lit.gate h.plate.hom (Hom.id _) := h.has_gate.choose_spec

theorem view (z) : h.lit.gate.view (b.tune.shot h.plate.hom z) = h.gate.view z := by
  simpa using h.maps_plate z

theorem maps_symm : h.lit.gate.Maps h.gate h.plate.symm.hom (Hom.id _) := by
  apply Portal.Maps.cancel_mono _ h.maps_plate h.plate.injective
  have : h.plate.hom.comp h.plate.symm.hom = Hom.id _ := by ext; simp
  rw [this,Hom.id_comp]; exact Portal.id _

theorem test {U : X.Sub} {u : h.obj.Sub} :
    h.gate.Matches U u ↔ h.lit.gate.Matches (h.plate.image U) u :=
  have e : (Hom.id _).image u = u := Iso.image_refl u
  ⟨fun g => by simpa only [e] using h.maps_plate.image g,
   fun g => by simpa only [Iso.symm_image_image,e] using h.maps_symm.image g⟩

theorem roll {U : X.Sub} {u : h.obj.Sub} (e : h.gate.Matches U u)
    {T t} (k : b.t.Fix T t) : h.gate.Matches (U.roll T) (u.roll t) := by
  rw [h.test, Hom.image_roll]
  exact b.gate_roll _ (h.test.mp e) k

theorem back {U : X.Sub} {u : h.obj.Sub} (e : h.gate.Matches U u)
    {T t} (k : b.t.Fix T t) : h.gate.Matches (U.back T) (u.back t) := by
  have q (W : X.Sub) : h.plate.image W = h.plate.symm.preimage W := by
    rw [Iso.preimage_eq, Iso.symm_symm]
  rw [h.test,q,Hom.preimage_back,← q]
  exact b.gate_back _ (h.test.mp e) k

theorem stable {F : X ⟶ₕ X} {f : h.obj ⟶ₕ h.obj} (e : h.gate.Maps h.gate F f)
    (k : ∀ U, F.image U ≤ U) (w : h.obj.Sub) : f.image w ≤ w := by
  have g := h.maps_plate.comp (e.comp h.maps_symm)
  rw [Hom.id_comp,Hom.comp_id] at g
  refine b.stable _ g (fun U => ?_) w
  rw [Hom.image_comp,Hom.image_comp,Hom.image_le,Iso.image_symm]
  exact k _

variable {R : Band b.Q.H (core a)} {r : Band b.H a}

abbrev blank (i : (b.ruby p).Lit R r) : b.Facet p a R.obj :=
  ⟨_,_,i, Iso.refl _⟩

@[legal] theorem legal_blank : Legal (@blank b) := by unfold blank; legal

theorem gate_blank (i : (b.ruby p).Lit R r) : (blank i).gate = i.gate := by
  apply Portal.ext; apply AddEquiv.ext; intro z
  rw [← view]
  change i.gate.view (b.tune.shot (Hom.id _) z) = _
  rw [Tune.shot_id,Hom.id_apply]

def relabel (e : Y = X) : b.Facet p a Y := e.symm ▸ h

@[legal] theorem legal_relabel : Legal (@relabel b) := by
  legal_intro I a ha p hp X hX Y hY g hg e he
  have : Y = X := funext e
  subst Y; exact hg

theorem relabel_obj (e : Y = X) : (h.relabel e).obj = h.obj := by cases e; rfl

end Facet
end Booth
