module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.View
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Joint

/-!
## Daylight listening to a twilight duet

This law lends to a career at the *stationary* meetings; from fundability
there and off-shore. The alignment requirement on each of two common
pins in the face refers only to *relative* leg speeds. The receipt is
joint (including coupled kernel tests and tatted samples).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar

open Cabaret _root_.Filter
open LatticeModifications Supply PIT Stereo Twilight
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

section
variable {X W : WireSys B.N}
    (v : View S X W) (r : Rower S X W) (x : Col → S.clock.Color)
    (b : Pins) (root : r.l.RootDay v.style.a) (speed : S.clock.Panel → ℝ)
    {I : Type}

abbrev parterre : Meeting S (fun _ : I => X) :=
  ⟨r.o, r.l, v.style.a, (r.row v.style x).run, ⟨b.x.1,b.y.1,root,speed,b.j⟩⟩

abbrev loge : Meeting S (fun _ : I => W) :=
  ⟨r.o, r.l, v.style.a, (r.pool v.style x I).far, ⟨b.x.1,b.y.1,root,speed,b.j⟩⟩
end

abbrev InConcert (g : Face) (x : Col → S.clock.Color)
    (b : Pins) (speed : S.clock.Panel → ℝ) :=
  ∀ c, c = b.x ∨ c = b.y → c ∈ g ∧
    ∃ d > 0, ∀ i, S.clock.speed (x c) (.inl i) = d * speed (.inl i)

def DuetEvening (D : Daylight S) (good : Customs S B) : Prop :=
  ∀ {X W : WireSys B.N} [W.Attained] [W.Independent]
    (v : View S X W) (r r' : Rower S X W)
    (g : Face) (x : Col → S.clock.Color)
    (b : Pins) (root : r.l.RootDay v.style.a) (root' : r'.l.RootDay v.style.a)
    (speed : S.clock.Panel → ℝ)
    (ready : v.style.Ready r.l) (ready' : v.style.Ready r'.l)
    {I : Type} {U : UFrame I} {w : Foundry B S} {s : w.Shop}
    (K : Career s U (fun _ => X)) (E : U.Epoch) (wide : Qty → Prop) (μ μ' : Qty → ℝ),
    v.Repeats → good r.o r.l → good r'.o r'.l →
    (∃ L, v.Sees r g x L ∧ v.Sees r' g x L) →
    K.f ⊆ g → InConcert g x b speed →
    K.Runs →
    K.Funded (parterre v r x b root speed) D E ready.cradle wide μ →
    K.Funded (loge v r x b root speed) D E ready.cradle wide μ →
    K.Funded (parterre v r' x b root' speed) D E ready'.cradle wide μ' →
    K.Funded (loge v r' x b root' speed) D E ready'.cradle wide μ' →
    Joint K (parterre v r x b root speed) (parterre v r' x b root' speed) wide μ μ'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar
