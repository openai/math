module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Probe

/-!
# Tangential action specifications
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Plate CategoryTheory

/-- Filling property for every latch: a represented web with trivial
action of the positive loop extends to a represented web on plus. -/
def FillSpec : Prop :=
  ∀ (B : Latch) (t : Tip B.U) {E : Web B.R} (he : E.Representable),
    (B.spin t t.turn).act E he = .refl _ →
    ∃ F : Web B.A, F.Representable ∧ Nonempty (F.bc B.delete ≅ E)

/-- Tangential action specifications at all latches simultaneously.
`delete`: for plus, Galois at center transports along the ray.
`power`: compatible with root.
Together these characterize the action (by filling after enough root). -/
structure Hollow where
  tg (B : Latch) (t : Tip B.U) : B.G →* Track (B.probe t)
  continuous (B t) : Continuous (tg B t)
  delete (B : Latch) (t : Tip B.U) (g : B.G) :
    (B.cross t).pull ((tg B t g).map B.delete) = B.centerGal g
  power (B : Latch) (t : Tip B.U) (g : B.G) (e : ℕ+) :
    (tg (B.root e) (t.root e) g).map (B.power e) =
      (Trail.ofEq (B.probe_power t e)).pull (tg B t g)

namespace Latch

variable (B : Latch) (t : Tip B.U) (e : ℕ+)

/-- Via the ray, whether represented or not. -/
def crossFiber (F : Web B.A) :
    F.F B.central ≃ (F.bc B.delete).F (B.probe t) :=
  (F.tr (t.ray.map B.plus.continuous_atPoint)).trans
    (F.cast (B.atPoint_delete t.base).symm)

lemma crossFiber_eq {F : Web B.A} (hf : F.Representable) :
    B.crossFiber t F = (B.cross t).act F hf := (B.cross_act t hf).symm

/-- If E extends via φ after the root, identify the central fiber of the
extension with the tip fiber. -/
def fromCenter {E : Web B.R} {F : Web (B.root e).A}
    (φ : F.bc (B.root e).delete ≅ E.bc (B.power e)) :
    F.F (B.root e).central ≃ E.F (B.probe t) :=
  ((B.root e).crossFiber (t.root e) F).trans
    ((Web.isoApp φ _).trans (E.cast (B.probe_power t e)))

end Latch

variable (H : Hollow) (B : Latch) (t : Tip B.U) (g : B.G)

lemma Hollow.crossFiber {F : Web B.A} (hf : F.Representable) (x) :
    B.crossFiber t F ((B.centerGal g).act F hf x) =
      (H.tg B t g).act _ (hf.bc B.delete) (B.crossFiber t F x) := by
  erw [B.crossFiber_eq t hf, ← H.delete B t g, Trail.pull_act]
  rfl

lemma Hollow.cast_power (e : ℕ+) {E : Web B.R} (he : E.Representable) (x) :
    E.cast (B.probe_power t e)
      ((H.tg _ (t.root e) g).act _ (he.bc (B.power e)) x) =
    (H.tg B t g).act E he (E.cast (B.probe_power t e) x) := by
  have h := (Trail.ofEq (B.probe_power t e)).pull_act (H.tg B t g) he x
  rw [← H.power,Trail.ofEq_act] at h
  exact h

lemma Hollow.fromCenter (e : ℕ+) {E : Web B.R} (he : E.Representable)
    {F : Web (B.root e).A} (hf : F.Representable)
    (φ : F.bc (B.root e).delete ≅ E.bc (B.power e)) (x) :
    B.fromCenter t e φ (((B.root e).centerGal g).act F hf x) =
      (H.tg B t g).act E he (B.fromCenter t e φ x) := by
  simp only [Latch.fromCenter,Equiv.trans_apply]
  erw [H.crossFiber _ (t.root e) g hf, ← H.cast_power B t g e he]
  exact congrArg (E.cast (B.probe_power t e)) ((H.tg _ (t.root e) g).naturality φ.hom
    (hf.bc _) (he.bc _) _)

lemma FillSpec.root (hs : FillSpec) (e : ℕ+) {E : Web B.R} (he : E.Representable)
    (h : (B.spin t (t.turn ^ (e:ℕ))).act E he = .refl _) :
    ∃ F : Web (B.root e).A, F.Representable ∧
      Nonempty (F.bc (B.root e).delete ≅ E.bc (B.power e)) := by
  apply hs _ (t.root e) (he.bc _)
  change (((B.root e).spin (t.root e) (t.root e).turn).map (B.power e)).act E he = _
  rw [B.spin_power,Trail.pull_def]
  ext
  rw [Trail.trans_act,Trail.trans_act,h,Trail.symm_act]
  exact Equiv.symm_apply_apply ..

def Trail.permHom {R : Type} [CommRing R] (a : R →+* ℂ) {E : Web R} (he : E.Representable) :
    Track a →* Equiv.Perm (E.F a) where
  toFun p := p.act E he
  map_one' := rfl
  map_mul' _ _ := rfl

include t in
lemma FillSpec.exists_root (hs : FillSpec) {E : Web B.R} (he : E.Representable) :
    ∃ (e : ℕ+) (F : Web (B.root e).A), F.Representable ∧
      Nonempty (F.bc (B.root e).delete ≅ E.bc (B.power e)) := by
  let := he.finite (B.probe t)
  let ρ := (Trail.permHom (B.probe t) he).comp (B.spin t)
  refine ⟨⟨orderOf (ρ t.turn),orderOf_pos _⟩,hs.root B t _ he ?_⟩
  change ρ (t.turn ^ orderOf (ρ t.turn)) = 1
  rw [map_pow,pow_orderOf_eq_one]

lemma Hollow.unique (hs : FillSpec) (H H' : Hollow) : H = H' := by
  have h : H.tg = H'.tg := by
    funext B t
    refine MonoidHom.ext fun g => Trail.ext fun E he => Equiv.ext fun y => ?_
    obtain ⟨e,F,hf,⟨φ⟩⟩ := hs.exists_root B t he
    obtain ⟨x,rfl⟩ := (B.fromCenter t e φ).surjective y
    rw [← H.fromCenter B t g e he hf,← H'.fromCenter B t g e he hf]
  cases H; cases H'; congr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
