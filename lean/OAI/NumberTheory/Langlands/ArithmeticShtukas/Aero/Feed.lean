module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Loud
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Chorus
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Readback

/-!
# Column sensor readings on albums

Speakers are taken to act directly on the seed. We express a naked-wire
reading condition for the signals being tested, and transport the
award through chair isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Pair Pocket ActionA
open scoped Ac

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    {F : AF S E} {A : Active F}
    {B : Store.{0}} {d : Stored B A} {r : B.Region}
    {C : TriCat.{0}} {L : Type*} {y : ActionA E S}
    {v : Album F C L} {z : (regular S).ModData y F}

/-- The mask reading on one wire, with no battery/pocket padding. -/
def Reading (v : Album F C L) (i : L)
    {J : C.ac} (u : Mor v.seed J) (U : Sb (v.wire i)) : Prop :=
  (Above (v.view i) 0 (C.unpack J) ∧ Below (v.view i) 0 (C.unpack J)) ∧
    ((v.read i).hom ≫ₐ (v.view i).map u).ker = F.sub U

variable (s : v.SetUp z d r)

/-- A sensor at the chair. -/
abbrev feed {J : C.ac} (u : Mor v.seed J) : Sensor s.hall.toBase :=
  ⟨J, s.chair.hom ≫ₐ u⟩

lemma sees {i : L} {J : C.ac} {u : Mor v.seed J} {U : Sb (v.wire i)}
    (h : Reading v i u U) :
    (s.hall.atom i).Sees (feed s u) U := by
  refine ⟨h.1, ?_⟩
  have eq := (s.eye i).fb.unit
  change (((s.eye i).fb.run.app (unit d r)).hom ≫ₐ
    (v.view i).map (s.chair.hom ≫ₐ u)).ker = F.sub ((tRUnit _).hom.pull U)
  rw [AF.map_seq, ← Mor.seq_assoc]
  erw [← eq, Mor.seq_assoc, Mor.ker_seq]
  change (F.map (tRUnit _).hom).pull (((v.read i).hom ≫ₐ _).ker) = _
  rw [h.2, s.shared.scale.exact.sub_pull]

/-- Availability of seed-player scalars. -/
def Spoken {P : Type*} (s : v.SetUp z d r) (speak : P → Mor v.seed v.seed) : Prop :=
  ∀ f, ∃ p, speak p = s.player.play f

theorem award_feed {P : Type*} {speak : P → Mor v.seed v.seed}
    {I : Type} [Finite I] {J : I → C.ac} {u : ∀ i, Mor v.seed (J i)}
    {fare : Price C} {χ : C → ℂ} {a e}
    (spell : Spoken s speak) (h : IsCharge χ)
    (hit : Transmits (fun i => feed s (u i)) fare χ a e) :
    Award speak u fare χ a e := by
  choose say eq using spell
  let z := fun i => s.chair.hom ≫ₐ u i
  have read (f : I → Mor (unit d r) (unit d r)) :
      readback fare χ (s.stage.innerCol z f) =
        readback fare χ (bipro.lift (fun i => speak (say (f i)) ≫ₐ u i)) := by
    apply readback_iso fare h s.chair (IsoA.refl _)
    rw [IsoA.refl_hom, Mor.seq_aid, bipro.seq_lift, Pair.Stage.innerCol]
    apply congrArg bipro.lift
    funext i
    rw [eq, Player.play, Mor.seq_assoc _ _ (u i)]
    erw [s.chair.hom_inv_seq, Mor.seq_assoc]
  have : s.stage.Rings z fare χ a e := s.stage.rings s.shared.peel
    (u := fun i => feed s (u i)) (P := fare) (χ := χ) h hit
  obtain ⟨f,g,left,right,gap⟩ := this
  refine ⟨fun i => say (f i), fun i => say (g i), ?_,?_,?_⟩
  · change (readback fare χ _).2.1 ≤ e ∧ (readback fare χ _).2.2 ≤ e
    rwa [← read]
  · change (readback fare χ _).2.1 ≤ e ∧ (readback fare χ _).2.2 ≤ e
    rwa [← read]
  · change a ≤ ‖(readback fare χ _).1 - (readback fare χ _).1‖
    rwa [← read, ← read]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
