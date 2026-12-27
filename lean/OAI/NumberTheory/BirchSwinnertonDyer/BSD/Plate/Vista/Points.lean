module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-!
# Action on points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Common

namespace BSD.Plate.Vista

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X Y : QP k}

abbrev pt (B : Vista k) (X : QP k) := X.space.pt B.emb

namespace Turn

lemma comp_emb (t : B.Turn) : t.ring.comp B.emb = B.emb := RingHom.ext t.ring_emb

def «on» (t : B.Turn) (X : QP k) : B.pt X → B.pt X :=
  X.space.map t.ring t.comp_emb

@[simp] lemma one_on (x : B.pt X) : (1 : B.Turn).on X x = x := X.space.map_id _

@[simp] lemma mul_on (s t : B.Turn) (x : B.pt X) :
    (s*t).on X x = s.on X (t.on X x) :=
  (X.space.map_map _ t.comp_emb _ s.comp_emb _).symm

@[simp] lemma inv_on (t : B.Turn) (x : B.pt X) : t⁻¹.on X (t.on X x) = x := by
  rw [← mul_on, inv_mul_cancel, one_on]

@[simp] lemma on_inv (t : B.Turn) (x : B.pt X) : t.on X (t⁻¹.on X x) = x := by
  rw [← mul_on, mul_inv_cancel, one_on]

lemma bijective_on (t : B.Turn) (X : QP k) : Function.Bijective (t.on X) :=
  ⟨Function.LeftInverse.injective t.inv_on, Function.RightInverse.surjective t.on_inv⟩

lemma on_map (t : B.Turn) (p : Y ⟶ X) (y : B.pt Y) :
    t.on X (p.hom.app _ y) = p.hom.app _ (t.on Y y) :=
  (p.hom.naturality _ t.comp_emb y).symm

end Turn

def Fixed (B : Vista k) (X : QP k) (x : B.pt X) : Prop :=
  ∀ t : B.Turn, t.on X x = x

lemma fixed_emb (x : X.space.pt (.id k)) :
    B.Fixed X (X.space.map B.emb rfl x) := by
  intro t
  unfold Turn.«on»
  rw [X.space.map_map]
  apply X.space.map_congr t.comp_emb

lemma Fixed.bc {s : C.Step k} {x : s.src.pt X} (h : s.src.Fixed X x) :
    C.Fixed (X.bc s.map) x := fun t => h (s.unturn t)

lemma Fixed.map {x : B.pt Y} (h : B.Fixed Y x) (p : Y ⟶ X) :
    B.Fixed X (p.hom.app _ x) := by
  intro t
  rw [t.on_map, h t]

open Filter Topology

lemma lc_res (y : AlgebraicClosure k) :
    IsLocallyConstant (fun g : GalAbs k => g y) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa [Pi.mul_def] using (continuous_const (y := g⁻¹)).mul continuous_id |>.tendsto g
  filter_upwards [h.eventually (gal_eventually_one y)] with h hh
  simpa using congrArg g hh

lemma lc_turn_ring (h : Function.Surjective B.inc) (y : ℂ) :
    IsLocallyConstant (fun g => (B.turn g).ring y) := by

  obtain ⟨x,rfl⟩ := h y
  simp_rw [turn_ring_inc]
  exact (lc_res x).comp B.inc

lemma lc_turn_on (h : Function.Surjective B.inc) (x : B.pt X) :
    IsLocallyConstant (fun g => (B.turn g).on X x) := by
  obtain ⟨I,_,j,_⟩ := X.qp
  let y : PS.Point I ℂ := j.app _ x
  obtain ⟨i,hi⟩ := y.exists_inChart
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have H : ∀ᶠ g' in 𝓝 g, ∀ i, (B.turn g').ring (hi.normed i) = (B.turn g).ring (hi.normed i) := by
    rw [eventually_all]
    exact fun i => (lc_turn_ring h _).eventually_eq g
  filter_upwards [H] with g' h'
  apply j.app_injective_of_mono B.emb
  rw [Turn.«on», Turn.«on», j.naturality, j.naturality]
  apply (hi.coords.map (B.turn g').ring).unique
  simp_rw [h']
  exact hi.coords.map (B.turn g).ring

end BSD.Plate.Vista

end OAI.NumberTheory.BirchSwinnertonDyer
