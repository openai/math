module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.JobsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Allowed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Desk.Normalize

/-!
# The unscored market

Actual raw price definition. For the players on small legs,
choose one standard desk matching the format; with tables,
the same listing works with any desk implementing the same
format by total information.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Tensor (Format)
open scoped Ac

variable {I X Y : Type} {t : Timer I} {L K : Type} [Finite L] [Finite K]
section
variable {F : Format X L} {G : Format X K}

namespace Desk

/-- Target ticket information. -/
abbrev specs (t : Timer I) (F : Format X L) (x : X) : Info (words t L) :=
  fun i => ⟨_,(Format.pi (fun _ : (phase t i).pos => F)).equiv x⟩

def Fits (D : Desk X (words t L)) (F : Format X L) :=
  D.hear = specs t F

variable {D : Desk X (words t L)} {E : Desk X (words t K)}

lemma fits_iff :
    D.Fits F ↔ ∀ x i l m, (D.hear x i).r l m ↔ ∀ j, F.eqAt x (l j) (m j) :=
  ⟨fun h => by rw [show D.hear = _ from h]; exact fun _ _ _ _ => Iff.rfl,
    fun h => funext fun x => funext fun i => Setoid.ext (h x i)⟩

abbrev layout (t : Timer I) (W : Finset X) (F : Format X L) :=
  span W (specs t F)

lemma fits_layout (t : Timer I) {W} (h : F.On W) :
    (layout t W F).Fits F :=
  hear_span fun _ hx => top_unique fun _ _ _ _ _ => h hx _ _

abbrev canonical (t : Timer I) (F : Format X L) := layout t F.support F

lemma fits_canonical (t : Timer I) (F : Format X L) :
    (canonical t F).Fits F :=
  fits_layout t F.on_support

lemma Fits.place (h : D.Fits F) (r : X → Y) :
    (D.place r).Fits (F.map r) := by
  rw [fits_iff] at *
  intro y i l m
  rw [hear_place]
  exact ⟨fun g j x e => (h ..).mp (g x e) j,
    fun g x e => (h ..).mpr fun j => g j x e⟩

abbrev duo (D : Desk X (words t L)) (E : Desk X (words t K)) :
    Desk X (words t (L × K)) :=
  (D.pull fun i l => (unzip t i l).1).pair (E.pull fun i l => (unzip t i l).2)

lemma Fits.duo (h : D.Fits F) (g : E.Fits G) : (D.duo E).Fits (F.prod G) := by
  rw [fits_iff] at *
  intro x i l m
  rw [Desk.duo,hear_pair,hear_pull,hear_pull]
  exact (and_congr (h x i ..) (g x i ..)).trans forall_and.symm

lemma fits_one (t : Timer I) [Subsingleton L] :
    (one : Desk X (words t L)).Fits Format.triv :=
  fits_iff.mpr fun x i l m => by
    rw [hear_one]
    exact ⟨fun _ _ => trivial,fun _ => trivial⟩

lemma fits_single (t : Timer I) (x : X) :
    (leaf x (⊥ : Info (words t L))).Fits (Format.single x) := by
  rw [fits_iff]
  intro y i l m
  rw [hear_leaf_iff]
  simp only [Format.single_eqAt]
  exact ⟨fun h j e => congrFun (h e.symm) j,fun h e => funext fun j => h j e.symm⟩

lemma fits_echo {H : Type} (t : Timer I) (W : Finset (H × ℝ)) (h : W.Nonempty) :
    (echo W (words t L)).Fits (Format.diag W h) := by
  rw [fits_iff]
  intro x i l m
  rw [hear_echo]
  exact ⟨fun g j hx => congrFun (g hx) j,fun g hx => funext fun j => g j hx⟩

end Desk
end

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]

/-- Raw market price (ignores the score argument). -/
def market (w : World I C H) : Price C H where
  val P Q _ _ F _ f := (job w P Q f * (Desk.canonical w.t F).play w).quote
  width := Desk.width w

/-- Listing rule. -/
def ListedMarket (w : World I C H) :=
  ∀ {P Q : Ports C} {L : Type} [Finite L] {F f} {D : Desk (H × ℝ) (words w.t L)},
    Allowed w.k.good P Q F 0 f → D.Fits F →
    (job w P Q f * D.play w).Lists ((market w).val P Q F 0 f)

variable {w : World I C H}

lemma listedMarket [TableLaw w] (caps : CappedJobs w) : ListedMarket w := by
  intro P Q L _ F f D hf hd
  obtain ⟨_,h⟩ := caps P Q hf.source hf.target hf.runs (Desk.canonical w.t F)
  exact h.lists.of_iff fun _ => Desk.same_with (modest_words ..)
    (hd.trans (Desk.fits_canonical ..).symm) _

namespace ListedMarket

variable {P Q : Ports C} {f : L → Mor P.obj Q.obj}

lemma single (lists : ListedMarket w) {x}
    (h : Allowed w.k.good P Q (Format.single x) 0 f) :
    (job w P Q f * agent w x ⊥).Lists ((market w).val P Q (Format.single x) 0 f) :=
  lists h (Desk.fits_single ..)

lemma triv [Subsingleton L] (lists : ListedMarket w)
    (h : Allowed w.k.good P Q (Format.triv (X := H × ℝ)) 0 f) :
    (job w P Q f).Lists ((market w).val P Q Format.triv 0 f) :=
  (lists h (Desk.fits_one _)).of_iff fun _ =>
    ⟨(Player.Sim.pad _).attain,(Player.Sim.unit _).attain⟩

lemma canonical (lists : ListedMarket w) {F}
    (h : Allowed w.k.good P Q F 0 f) :
    (job w P Q f * (Desk.canonical w.t F).play w).Lists ((market w).val P Q F 0 f) :=
  lists h (Desk.fits_canonical ..)

end ListedMarket

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
