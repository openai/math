module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Wash
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Polyphony

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open DeskTheory
namespace Production.Panel
variable {P : Production} {S : P.Shape} (F : P.Panel S)
  {B : P.Shape} (x : P.Ore B)

open Real

/-- Tight cyclic listener at log radius w. -/
def Tight (w : ℝ) (f : B.Hom S) :=
  ∀ a, F.Box w (F.voiced x f a)

variable {x F} {w u : ℝ} {f g : B.Hom S}

lemma Tight.mono (h : F.Tight x w f) (l : w ≤ u) : F.Tight x u f :=
  fun a => (h a).mono l

lemma from_box {line : (P.floor x).Ω → F.Line}
    (box : ∀ a, F.Box w (line a))
    (room : 2 * exp w < (2:ℝ)^P.dial.k)
    (eq : ∀ a i, F.record (line a) i = P.hear x f a i) :
    F.Tight x w f ∧ F.voiced x f = line := by
  have e : F.voiced x f = line := by
    funext a; change F.replay _ = _
    rw [←funext (eq a), (box a).replay_record room]
  exact ⟨by unfold Tight; rw [e]; exact box, e⟩

lemma dye_sub (h : F.Tight x w f) (k : F.Tight x w g)
    (room : 2 * exp (w+1) < (2:ℝ)^P.dial.k) :
    F.Tight x (w+1) (f-g) ∧
      F.dye x (f-g) = F.dye x f - F.dye x g := by
  have e := from_box (F := F) (x := x) (f := f-g)
    (line := fun a => F.voiced x f a - F.voiced x g a)
    (fun a => by simpa [sub_eq_add_neg] using (h a).add (k a).neg)
    room (fun a i => by rw [map_sub,voiced_record,voiced_record]; rfl)
  refine ⟨e.1, ?_⟩
  funext j a
  simp only [dye,e.2,Pi.sub_apply,map_sub]

lemma dye_track (h : F.Tight x w f)
    {A : Matrix P.L P.L P.K} (ok : Integral A)
    (room : 2 * exp (w + (rowHt A + 2*P.kit.surcharge)) < (2:ℝ)^P.dial.k) :
    let g := (F.strut (P.kit.table A)).comp f
    F.Tight x (w + (rowHt A + 2*P.kit.surcharge)) g ∧
      F.dye x g = F.belt (fun _ => A) (F.dye x f) := by
  intro g
  have e := from_box (F := F) (x := x) (f := g)
    (fun a => (h a).mix (F.budgeted_track ok))
    room (fun a i => by rw [mix_record,voiced_record]; rfl)
  refine ⟨e.1, ?_⟩
  funext j a v σ
  simp only [dye,e.2,belt]
  change Frost.spray (F.mix (P.kit.table A) (F.voiced x f a) j v) σ = _
  rw [mix_track]
  exact Track.coe_act ok _
