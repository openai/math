module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LiftDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Class

/-!
The modular class of tensor functionals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

open _root_.Filter Filter

variable {P Q K : Type} [Field K] {F : TF P K}

lemma Lift.Approx.push {x t : Ten P K} {D r} (h : Approx x t D r) (f : P → Q) :
    Approx (x.push f) (t.push f) D r := by
  intro s
  obtain ⟨J, _, g, hd, hg, ht⟩ := h s
  refine ⟨J, ‹_›, g, hd, fun j ↦ ?_, ht⟩
  obtain ⟨k, c, hk, hg⟩ := hg j
  exact ⟨k.push f, c, hk, hg⟩

lemma Ten.Supplies.push {x t : Ten P K} (h : x.Supplies t) (f : P → Q) :
    (x.push f).Supplies (t.push f) := by
  refine ⟨h.1, fun c hc e he ↦ ?_⟩
  filter_upwards [h.2 c hc e he] with N hN n hn
  simpa only [push_pow] using (hN n hn).push f

lemma TF.Modular.pull (h : F.Modular) (f : Q → P) : (F.pull f).Modular :=
  ⟨h.triv, fun ht ↦ h.mono (ht.push f)⟩

def ClassTF.modular (K : Type) [Field K] : ClassTF K where
  has := TF.Modular
  pull := TF.Modular.pull
  closed _ := TF.isClosed_setOf_modular

theorem ClassTF.modular_iff : ClassTF.modular K F ↔ F.Modular := Iff.rfl

lemma TF.Modular.scale (h : F.Modular) (r : ℝ) (hr : 0 < r) :
    (F.scale r hr).Modular :=
  ⟨h.triv.scale r hr, fun ht ↦ wbScale_mono hr.le (h.mono ht)⟩

lemma TF.Modular.normalize [Finite P] (h : F.Modular) (hw) :
    (F.normalize hw).Modular :=
  h.scale _ _

lemma HasFlat.pull [Dist P] [Dist Q] (h : HasFlat P K) (f : Q → P)
    (hd : ∀ x y, dist (f x) (f y) = dist x y) : HasFlat Q K := by
  obtain ⟨F, hm, he⟩ := h
  exact ⟨_, hm.pull f, by funext x y; rw [TF.pull_dist, he, hd]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
