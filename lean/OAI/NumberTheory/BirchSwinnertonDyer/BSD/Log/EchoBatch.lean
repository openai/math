module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorNear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len

/-!
# Expanded batches and precision

`SizeSystem` batch adjunction at expanded precision, between
`E.Expanded b` and `E.Expanded (b.comp Sigma.fst)`, when the batch
has cardinality exponential bounded. Uses `pan` for batching at
expanded indices. Compatible with the quotient and echo functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.Bound BSD.SharedCat Serre
open scoped ENNReal

namespace BSD.Log

variable {I J : Type} {β : I → Type} {b : Budget I}

namespace Budget

theorem error_pull_comp (b : Budget I) (s : J → I) :
    b.error.pull (fun p : J × ℕ => (s p.1,p.2)) = (b.comp s).error :=
  ErrorRate.pull_decay _

/-- Batch of cardinalities ≤ exp(O(u)). -/
abbrev ExpBatch (b : Budget I) (β : I → Type) [∀ i, Fintype (β i)] :=
  ExpLin b.u (fun i => Fintype.card (β i))

variable [∀ i, Fintype (β i)]

theorem ExpBatch.batch [∀ i, DecidableEq (β i)] (h : b.ExpBatch β) : b.Batch β :=
  b.scaledModerate_of_expLin h

theorem ExpBatch.absorbs (h : b.ExpBatch β) :
    b.error.Absorbs (fun p => Fintype.card (β p.1)) :=
  ErrorRate.decay_absorbs_nat (h.comp Prod.fst)

theorem ExpBatch.sum (h : b.ExpBatch β)
    {x : (Σ i, β i) × ℕ → ℝ≥0∞} (hx : (b.comp Sigma.fst).error.Small x) :
    b.error.Small (fun p => ∑ j : β p.1, x (⟨p.1,j⟩,p.2)) := by
  rw [← error_pull_comp] at hx
  obtain ⟨g,hg,hg'⟩ := hx
  exact ErrorRate.sum h.absorbs _ ⟨g,hg,fun ⟨⟨i,n⟩,j⟩ => hg' (⟨i,j⟩,n)⟩

theorem Batch.bump [∀ i, DecidableEq (β i)] (h : b.Batch β) :
    b.bump.Batch (panShape β ℕ) :=
  h.reindex Prod.fst b.le_bump

end Budget

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]


namespace SensorPi

variable (β) [∀ i, Fintype (β i)]

abbrev total : SensorPi C (Σ i, β i) ⥤ SensorPi C I :=
  BundlePi.total (fun z => C z.2) β
abbrev adj : BatchAdj (pull (C := C) Sigma.fst) (total β) :=
  BundlePi.adj (fun z => C z.2) β

abbrev panTotal (K : Type) : SensorPi C ((Σ i, β i) × K) ⥤ SensorPi C (I × K) :=
  BundlePi.panTotal (fun z => C z.2) β
abbrev panAdj (K : Type) : BatchAdj (pull (C := C) (pan β K)) (panTotal β K) :=
  BundlePi.panAdj (fun z => C z.2) β

end SensorPi

namespace SizeSystem

variable (E : SizeSystem C)

/-- Repetition along batch fibers in expanded quotient. -/
abbrev fan (b : Budget I) (β : I → Type) :
    E.Expanded b ⥤ E.Expanded (b.comp (Sigma.fst (β := β))) :=
  E.pull (pan β ℕ) (b.error_pull_comp _).le

variable [∀ i, Fintype (β i)]

theorem mass_panTotal {K : Type} (X : SensorPi C ((Σ i, β i) × K)) (p) :
    E.mass ((SensorPi.panTotal β K).obj X) p ≤ ∑ j : β p.1, E.mass X (⟨p.1,j⟩,p.2) :=
  iSup_le fun d => ((E.len d).len_biproduct (fun j : β p.1 =>
    X ((⟨p.1,j⟩,p.2),d))).le.trans (Finset.sum_le_sum fun _ _ => E.len_le ..)

variable (h : b.ExpBatch β)

include h in
theorem small_panTotal (X) (hx : E.small (b.comp Sigma.fst).error X) :
    E.small b.error ((SensorPi.panTotal β ℕ).obj X) :=
  (h.sum hx).of_le (E.mass_panTotal X)

/-- Batch total in expanded quotient. -/
@[instance_reducible]
def total : E.Expanded (b.comp (Sigma.fst (β := β))) ⥤ E.Expanded b :=
  Strict.desc _ _ _ (E.small_panTotal h)

instance : PreservesFiniteLimits (E.total h) := by unfold total; infer_instance
instance : PreservesFiniteColimits (E.total h) := by unfold total; infer_instance
instance : (E.total h).Additive := by unfold total; infer_instance

local notation "Q" => E.Q b.error
local notation "Q'" => E.Q (Budget.error (b.comp (Sigma.fst (β := β))))

theorem total_obj (X) :
    (E.total h).obj ((Q').obj X) = (Q).obj ((SensorPi.panTotal β ℕ).obj X) := rfl

theorem total_map {X Y} (f : X ⟶ Y) :
    (E.total h).map ((Q').map f) = (Q).map ((SensorPi.panTotal β ℕ).map f) :=
  Strict.desc_map _ _ _ (E.small_panTotal h) f

theorem Q_total : Q' ⋙ E.total h = SensorPi.panTotal β ℕ ⋙ Q :=
  Strict.fac _ _ _ (E.small_panTotal h)

def adj : BatchAdj (E.fan b β) (E.total h) :=
  let a := SensorPi.panAdj (C := C) β ℕ
  have hp := descends_of_exact _ _ _
    (E.small_pull (pan β ℕ) (b.error_pull_comp _).le)
  have ht := descends_of_exact _ _ _ (E.small_panTotal h)
  {
    left := lowerAdjunction ht hp a.left
    right := lowerAdjunction hp ht a.right
    split X := by
      let Y := Strict.rep _ X
      change (Q').map (a.incl Y) ≫ (Q').map (a.proj Y) = 𝟙 ((Q').obj Y)
      rw [← Functor.map_comp, a.incl_proj, (Q').map_id]
  }

instance : (E.total h).Faithful := (E.adj h).faithful
instance : (E.total h).ReflectsIsomorphisms := (E.adj h).reflectsIsomorphisms

theorem adj_incl (X) :
    (E.adj h).incl ((Q').obj X) = (Q').map ((SensorPi.panAdj β ℕ).incl X) := rfl
theorem adj_proj (X) :
    (E.adj h).proj ((Q').obj X) = (Q').map ((SensorPi.panAdj β ℕ).proj X) := rfl

def QAdj :
    (SensorPi.panAdj β ℕ).Hom (E.adj h) Q Q' where
  pull _ := Iso.refl _
  total _ := Iso.refl _
  pull_nat f := by simp; exact (E.pull_map _ _ f).symm
  total_nat f := by simp; exact (E.total_map h f).symm
  incl X := by simp; exact (E.adj_incl h X).symm
  proj X := by simp; exact E.adj_proj h X

def echoAdj :
    (SensorPi.adj β).Hom (E.adj h) (E.echo b) (E.echo (b.comp Sigma.fst)) where
  pull _ := Iso.refl _
  total _ := Iso.refl _
  pull_nat f := by
    simp
    exact (E.pull_map (pan β ℕ) (b.error_pull_comp _).le ((SensorPi.pull Prod.fst).map f)).symm
  total_nat f := by
    simp
    exact (E.total_map h ((SensorPi.pull Prod.fst).map f)).symm
  incl X := by
    simp
    exact (E.adj_incl h ((SensorPi.pull Prod.fst).obj X)).symm
  proj X := by
    simp
    exact E.adj_proj h ((SensorPi.pull Prod.fst).obj X)

@[simp] theorem QAdj_pull (X) : (E.QAdj h).pull X = Iso.refl _ := rfl
@[simp] theorem QAdj_total (X) : (E.QAdj h).total X = Iso.refl _ := rfl
@[simp] theorem echoAdj_pull (X) : (E.echoAdj h).pull X = Iso.refl _ := rfl
@[simp] theorem echoAdj_total (X) : (E.echoAdj h).total X = Iso.refl _ := rfl

end SizeSystem

variable {R : Type*} [Ring R] {L : Plot R}
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

namespace VP

variable {S : I → Subring R} (h : b.Batch β)

abbrev expandAdj :
    (adj (L := L) (S := S) h).Hom (panAdj h.bump) (expand b) (expand (b.comp Sigma.fst)) :=
  prodAdj h b.le_bump (fun _ => le_refl _)

@[simp] theorem expandAdj_pull (X : VP L b S) :
    (expandAdj h).pull X = Iso.refl _ := rfl
@[simp] theorem expandAdj_total (X : Batched L b S β) :
    (expandAdj h).total X = Iso.refl _ := rfl

end VP

namespace SensorSystem

variable (F : SensorSystem R C) (h : b.ExpBatch β)
    {S : I × ℕ → Subring R}


section
variable {S' : I → Subring R}

abbrev senseAdj (h : b.Batch β) :
    (VP.adj (L := L) (S := S') h).Hom (SensorPi.adj β) F.sense F.sense :=
  BundlePi.watchAdj (S := S') (C := fun z => C z.2)
    (fun z => RawOver.forget (S' z.1) ⋙ F.eval z.2) h

@[simp] theorem senseAdj_pull (h : b.Batch β) (X : VP L b S') :
    (F.senseAdj h).pull X = Iso.refl _ := rfl

end

section
variable {K : Type} {c : Budget (I × K)} {S' : I × K → Subring R}
  (j : c.Batch (panShape β K))

abbrev sensePanAdj :
    (VP.panAdj (L := L) (S := S') j).Hom (SensorPi.panAdj β K) F.sense F.sense :=
  BundlePi.watchPanAdj (S := S') (C := fun z => C z.2)
    (fun z => RawOver.forget (S' z.1) ⋙ F.eval z.2) j

@[simp] theorem sensePanAdj_pull (X : VP L c S') :
    (F.sensePanAdj j).pull X = Iso.refl _ := rfl

end

/-- At expanded precision, sensing preserves batches. -/
def QSenseAdj :
    (VP.panAdj (L := L) (S := S) h.batch.bump).Hom (F.adj h)
      (F.QSense b.error) (F.QSense (b.comp Sigma.fst).error) where
  pull _ := Iso.refl _
  total X := (F.Q b.error).mapIso ((F.sensePanAdj h.batch.bump).total X)
  pull_nat f := by
    simp
    exact (F.pull_map (pan β ℕ) (b.error_pull_comp _).le (F.sense.map f)).symm
  total_nat f := by
    rw [F.QSense_map, F.QSense_map, F.total_map,
      Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp,
      (F.sensePanAdj h.batch.bump).total_nat f]
  incl X := by
    have s := (F.sensePanAdj h.batch.bump).incl X
    rw [F.sensePanAdj_pull, Iso.refl_hom, Category.id_comp] at s
    rw [Iso.refl_hom, Category.id_comp, F.QSense_map, Functor.mapIso_hom,
      F.pull_map _ (b.error_pull_comp _).le, ← Functor.map_comp, s]
    rfl
  proj X := by
    have s := (F.sensePanAdj h.batch.bump).proj X
    rw [F.sensePanAdj_pull, Iso.refl_hom, Category.id_comp] at s
    rw [Iso.refl_hom, Category.id_comp, F.QSense_map, Functor.mapIso_hom,
      F.pull_map _ (b.error_pull_comp _).le, ← s, Functor.map_comp]
    rfl

@[simp] theorem QSenseAdj_pull (X : VP L b.bump S) :
    (F.QSenseAdj h).pull X = Iso.refl _ := rfl

theorem QSenseAdj_total (X : VP.Panned L b.bump S β) :
    (F.QSenseAdj h).total X =
      (F.Q b.error).mapIso ((F.sensePanAdj h.batch.bump).total X) := rfl

theorem QSenseAdj_expand {T : I → Subring R} (X : VP.Batched L b T β) :
    (F.QSenseAdj (S := fun p => T p.1) h).total ((VP.expand (b.comp Sigma.fst)).obj X) =
      (F.echo b).mapIso ((F.senseAdj h.batch).total X) := rfl

end SensorSystem

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
