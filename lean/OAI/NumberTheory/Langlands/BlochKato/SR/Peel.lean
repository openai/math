module

public import OAI.NumberTheory.Langlands.BlochKato.SR.MarkerFork
public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hearing
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.Probability.Langlands.CovarianceReindexing
import OAI.Probability.Langlands.Cov.Order
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings

/-!
# Spectator factors

Projecting a split state to a factor read by nonnegative tones.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable {G : Geo finiteKit} {X Y Z W : Lab finiteKit}

/-- The projection peels off one spectator. -/
def Peel (x : State G X) (y : State G Y) (π : X → Y) : Prop :=
  ∃ (Z : Lab finiteKit) (j : Tack Y Z X) (z : State G Z), π = j.l ∧ x = j.merge y z

namespace Peel
variable {π : X → Y} {σ : Y → Z} {x : State G X} {y : State G Y} {z : State G Z}

lemma trans (h : Peel x y π) (g : Peel y z σ) : Peel x z (σ ∘ π) := by
  obtain ⟨Y',j,t,rfl,rfl⟩ := h
  obtain ⟨Z',k,s,rfl,rfl⟩ := g
  refine ⟨Z'.prod Y',⟨(j.gate.trans (k.gate.prod (.refl _))).trans (.assoc ..)⟩,s ⊗ₑ t,rfl,?_⟩
  rw [← tile_id_eq]
  simp only [Tack.tile_merge, tile_tens, mul_assoc]; rfl

lemma pushGate (e : Gate X Y) (x : State G X) :
    Peel x (push e x) e := by
  let g : Gate Y (Y.prod finiteKit.unit) :=
    ⟨⟨fun y => (y,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩, trivial⟩
  refine ⟨_,⟨e.trans g⟩,0,rfl,?_⟩
  rw [← tile_id_eq,Tack.tile_merge,tile_unit (A := finiteKit.unit) (x := 0),mul_one]
  exact tile_gen _ e _

lemma after (e : Gate X Y) (x : State G X) :
    Peel (push e x) x e.symm := by
  simpa using pushGate e.symm (push e x)

lemma before (u : State G Z) (h : Peel x y π) :
    Peel (u ⊗ₑ x) (u ⊗ₑ y) (fun p => (p.1, π p.2)) := by
  obtain ⟨_,j,t,rfl,rfl⟩ := h
  refine ⟨_,j.tack _,t,rfl,?_⟩
  rw [← tile_id_eq]
  simp only [Tack.tile_merge, tile_tens, mul_assoc]; rfl

lemma next (h : Peel x y π) (u : State G Z) :
    Peel (x ⊗ₑ u) (y ⊗ₑ u) (fun p => (π p.1, p.2)) := by
  obtain ⟨_,j,t,rfl,rfl⟩ := h
  refine ⟨_,⟨((Gate.swap ..).trans (j.tack Z).gate).trans ((Gate.swap ..).prod (.refl _))⟩,t,rfl,?_⟩
  rw [← tile_id_eq]
  simp only [Tack.tile_merge, tile_tens]
  rw [mul_right_comm]
  rfl

lemma fst (x : State G X) (y : State G Y) :
    Peel (x ⊗ₑ y) x Prod.fst :=
  ⟨_,Tack.prod ..,y,rfl,by simp⟩

lemma snd (x : State G X) (y : State G Y) :
    Peel (x ⊗ₑ y) y Prod.snd :=
  ⟨_,(Tack.prod ..).swap,x,rfl,by simp⟩

lemma tensor (h : Peel x y π) {ρ : Z → W} {w} (k : Peel z w ρ) :
    Peel (x ⊗ₑ z) (y ⊗ₑ w) (fun p => (π p.1,ρ p.2)) :=
  (h.next z).trans (k.before y)

lemma J (h : Peel x y π) {Ω : Type} {e : Eye G Ω} (g : Resolves e)
    {t : Tone Y} (ht : t.Good) (ht' : 0 ≤ t) (w : Ω) :
    e.J x (Tone.pull π t) w = e.J y t w := by
  obtain ⟨Y',j,u,rfl,rfl⟩ := h
  obtain ⟨G,⟨_,_,g⟩,p⟩ := g
  have k := g.J_pull j.gate (j.merge y u) (ht.product (Tone.good_full _ 0)) w
  rw [Tack.push_merge,g.J_prism p y u ht,zero_mul,add_zero,Tone.full_zero] at k
  rw [←k]
  congr 1; funext a b
  by_cases h : (j.gate a).1 = (j.gate b).1
  · simp [Tone.pull,Tack.l,Tone.product,h,ht.self]
  · simp [Tone.pull,Tack.l,Tone.product,h]
    exact fun _ => ht' _ _

end Peel

namespace Screen

open Probability.Langlands

variable (T : Screen B S) (i : T.I) {a b c : T.R} (j : Join a b c)

lemma peelSplit (P Q) :
    Peel (T.chart i c ((Cov.Point.prod P Q).reindex j.equiv)) (T.chart i b Q)
      (fun y t => y (j.right t)) := by
  have : NeZero n := ⟨T.cast.n_pos.ne'⟩
  unfold chart
  rw [←j.stack,(T.loom i).reindex,(T.loom i).split]
  exact (Peel.after ..).trans ((Peel.after ..).trans (Peel.snd ..))

lemma peelDiag (s : c.ι → ℝ) :
    Peel (T.chart i c (Cov.diag s)) (T.chart i b (Cov.diag (s ∘ j.right)))
      (fun y t => y (j.right t)) := by
  have e : Sum.elim (s ∘ j.left) (s ∘ j.right) ∘ j.equiv.symm = s := by
    funext z
    obtain ⟨z,rfl⟩ := j.equiv.surjective z
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    cases z <;> rfl
  simpa only [Cov.prod_diag, Cov.reindex_diag,e] using
    T.peelSplit i j (Cov.diag (s ∘ j.left)) (Cov.diag (s ∘ j.right))

lemma peelIns (x P) :
    Peel (T.ins i j x P) x (fun y => (y.1, y.2 ∘ j.left)) :=
  (Peel.after ..).trans (Peel.fst ..)

end Screen

lemma Render.peel (r : Render a) (i y t d) :
    Peel (r.ins i y t)
      (T.meter i y {r.meter d with r := (r.meter d).r - t d}) (r.take i d) :=
  (T.peelDiag i (Batch.pop r.meter d) (fun x => (r.meter x.1).r - t x.1)).before y

end OAI.NumberTheory.Langlands.BlochKato.SR
