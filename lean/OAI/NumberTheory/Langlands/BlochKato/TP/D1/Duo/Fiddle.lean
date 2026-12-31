module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.RibbonAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.Harbors
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.Peers
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Asphalt
public import OAI.NumberTheory.Langlands.BlochKato.TP.House
public import OAI.NumberTheory.Langlands.BlochKato.TP.Orchestra
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Regrowth
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed.Brewery
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Deckhouse
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Braid

/-!
# Sections duet with transport

Load the ENV laws for two Tate staffs, in particular exact
movement against standard tariff, and descend high-width synchronization
to a portfolio.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

open Studio CMP FIN ENV Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

abbrev deck (A : Stage K) : Floor K := ⟨A.P,A.b⟩

variable {A : Stage K} {S : Finset VPlace} {y p p' : ℕ}
  [Fact p.Prime] [Fact p'.Prime] {T : Tier A p} {T' : Tier A p'}
  {Z : Zoom A.E} {R : Rungs K y}

structure Vessel (S : Finset VPlace) (T : Tier A p) where
  U : Shader p Unit
  coat : Coat U T
  n : U.n = 0
  active : ¬ U.idle
  crew : coat.Crew (Shader.square ℚ p 1) S
  orchestra : Orchestra (A.spools.warp p) (Shader.square ℚ p 1) S
  house : House (A.spools.warp p) p A.bed

lemma launch (a : A.Primed) (b : Armor.Strong A) (ch : ∀ u, (A.F u).Chord)
    (s : Sail A S T) : Nonempty (Vessel S T) := by
  obtain ⟨k,O,t,c⟩ := s.kit
  exact ⟨.mk _ O t.n id c (a.orchestra b s.safe s.sound) (a.house p ch)⟩

namespace Vessel

variable (v : Vessel S T)

lemma step {a α c γ : ℝ} (le : a ≤ c) : v.U.Step a α c γ :=
  ⟨fun _ => le, fun ne => False.elim (ne v.n)⟩

lemma crossing {x z : ℕ} {B : Seam K} {c γ a α l h b k : ℝ} {r s : Paint K}
    (pr : v.coat.Price S x z B c γ a α l h b r)
    (visa : Visa S k x B l h b c a s) (le : v.coat.c ≤ k) :
    Crossing (stageDay A T) x z B c γ a α r s :=
  v.crew.move_raise v.orchestra pr (visa.price pr.ne v.n le) (v.step le_rfl) (v.step le_rfl)

include v

lemma steady : Steady (stageDay A T) where
  id := v.crew.raise_self
  comp x _ _ _ _ _ _ l m := v.crew.raise_comp x (v.step l) (v.step m)

lemma clear : Clear (stageDay A T) :=
  fun x c γ m => ((v.crew.house v.house x c γ).loom m).pos

lemma sturdy : Sturdy T :=
  fun x c γ m =>
    let h := v.crew.house v.house x c γ
    ⟨h.chord m, _, h.loom m⟩

lemma stand : Stand (deck A) (stageDay A T) := by
  intro x c _ i
  refine ⟨(A.bed.bump x (v.coat.rug A.bed x c 0)).rug, ?_⟩
  exact (v.crew.house v.house x c 0).loom _

end Vessel

set_option backward.isDefEq.respectTransparency.types false in
/-- Two vessels and their doubled section comparison at all
base labels, for chosen rung widths. -/
structure Duet (Z : Zoom A.E) (S : Finset VPlace) (R : Rungs K y)
    (T : Tier A p) (T' : Tier A p') where
  left : Vessel S T
  right : Vessel S T'
  k : ℝ
  left_le : left.coat.c ≤ k
  right_le : right.coat.c ≤ k
  bad : Set ℝ
  countable : bad.Countable
  pages : Portfolio.Pages Z (deck A) (stageDay A T) (stageDay A T') S k bad R

lemma duet (a : A.Primed) (b : Armor.Strong A) (ch : ∀ u, (A.F u).Chord)
    (tw : Twinned Z (deck A) (stageDay A T) (stageDay A T') S y)
    (s : Sail A S T) (s' : Sail A S T') (R : Rungs K y) :
    Nonempty (Duet Z S R T T') := by
  obtain ⟨v⟩ := launch a b ch s
  obtain ⟨v'⟩ := launch a b ch s'
  have ev := tw.sections (fun i => (a.pos i).le) v.stand v'.stand
  obtain ⟨k,⟨h,l⟩,r⟩ := ((ev.and (eventually_ge_atTop v.coat.c)).and
    (eventually_ge_atTop v'.coat.c)).exists
  obtain ⟨bad,ct,⟨sheets⟩⟩ := h R
  exact ⟨⟨v,v',k,l,r,bad,ct, ⟨⟨sheets,v.steady,v'.steady,v'.stand⟩, v.clear,v'.clear⟩⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo
