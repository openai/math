module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Contractible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Completeness of wide realizations

Jet, adelic-tail towers are contractible along any sequence cofinal at
each place. We also give the separation step for completeness on
principal quotients (finite open set). See `RealFill.lean` for the
subobject-filtration results.
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite BSD.SharedCat

namespace BSD.P4.Wide

variable {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfSize.{0,0} C]

local instance countableLimits {D : Type u} [Category.{v} D] [HasLimitsOfSize.{0,0} D] :
    HasCountableLimits D where

namespace Band

variable (X : Band C) {d : ℕ → ℝ}

@[expose] def localTower (hd : Monotone d) : ℕᵒᵖ ⥤ C :=
  hd.functor.op ⋙ X.laurSystem

private def nest (hd : Monotone d) :
    X.localTower hd ⟶ (Functor.const ℕᵒᵖ).obj (X.J (d 0)) where
  app n := X.jetInc (hd (Nat.zero_le n.unop))
  naturality _ n f :=
    (X.jetInc_jetInc (hd (leOfHom f.unop)) (hd (Nat.zero_le n.unop))).trans
      (Category.comp_id _).symm

lemma contractible_localTower [Replete C] [CountableAB4Star C]
    (hd : Monotone d) (h : ∀ x, ∃ n, x ≤ d n) :
    Tower.Contractible (X.localTower hd) := by
  refine (Tower.contractible_iff_isLimit
    ((X.jetTowerCone (d 0)).whisker hd.functor.op) (X.nest hd) ?_).mpr
    ⟨X.jetTowerLimit (d 0) hd h⟩
  intro n
  exact ⟨_, X.jet_shortExact (hd (Nat.zero_le n))⟩

end Band

variable {V : Type} (X : Wide V C) {S : Set V}

def tailsInc {d e : S → ℝ} (h : d ≤ e) :
    X.tails S e ⟶ X.tails S d :=
  Limits.Pi.map fun v => (X.band v.val).jetInc (h v)

@[reassoc (attr := simp)] lemma tailsInc_π {d e : S → ℝ} (h : d ≤ e) (v : S) :
    X.tailsInc h ≫ Pi.π _ v =
      Pi.π (fun w : S => (X.band w.val).J (e w)) v ≫ (X.band v.val).jetInc (h v) :=
  Pi.map_π ..

@[simp] lemma tailsInc_self (d : S → ℝ) : X.tailsInc (le_refl d) = 𝟙 _ := by
  apply Pi.hom_ext; simp

@[reassoc (attr := simp)] lemma tailsInc_tailsInc {d e k : S → ℝ}
    (h : d ≤ e) (h' : k ≤ d) :
    X.tailsInc h ≫ X.tailsInc h' = X.tailsInc (h'.trans h) := by
  apply Pi.hom_ext; simp

instance {d e : S → ℝ} (h : d ≤ e) : Mono (X.tailsInc h) where
  right_cancellation f g fg := by
    apply Pi.hom_ext
    intro v
    rw [← cancel_mono ((X.band v.val).jetInc (h v)), Category.assoc,
      Category.assoc, ← tailsInc_π X h, ← Category.assoc, fg, Category.assoc]

variable {d : ℕ → S → ℝ}

@[expose] def tailsTower (hd : Monotone d) : ℕᵒᵖ ⥤ C where
  obj n := X.tails S (d n.unop)
  map f := X.tailsInc (hd (leOfHom f.unop))
  map_id _ := X.tailsInc_self _
  map_comp _ _ := (X.tailsInc_tailsInc ..).symm

def tailsTowerπ (hd : Monotone d) (v : S) :
    X.tailsTower hd ⟶ (X.band v.val).localTower (d := fun n => d n v)
      (fun _ _ h => hd h v) where
  app _ := Pi.π _ v
  naturality _ _ f := X.tailsInc_π (hd (leOfHom f.unop)) v

lemma contractible_tailsTower [Replete C] [CountableAB4Star C]
    (hd : Monotone d) (h : ∀ v x, ∃ n, x ≤ d n v) :
    Tower.Contractible (X.tailsTower hd) := by
  refine Tower.contractible_of_fan (X.tailsTowerπ hd) (fun n => ⟨?_⟩)
    (fun v => Band.contractible_localTower _ _ (h v))
  exact limit.isLimit (Discrete.functor fun v : S => (X.band v.val).J (d n v))

variable [HasColimitsOfSize.{0,0} C]

@[reassoc (attr := simp)] lemma tailsInc_in {d e : S → ℝ} (h : d ≤ e) :
    X.tailsInc h ≫ X.tailsIn S d = X.tailsIn S e := by
  apply Pi.hom_ext; simp

@[expose] def tailStage (S : Set V) (d : S → ℝ) : Subobject (X.adeles S) :=
  imageSubobject (X.tailsIn S d)

open Subobject

lemma tailStage_anti (S : Set V) : Antitone (X.tailStage S) := by
  intro d e h
  change imageSubobject (X.tailsIn S e) ≤ _
  rw [← X.tailsInc_in h, image_comp]
  exact push_le_image _ _

variable [SubobjectComplete C]

@[reassoc (attr := simp)] lemma tailsInc_Y {d e : S → ℝ} (h : d ≤ e) :
    X.tailsInc h ≫ X.tailsY S d = X.tailsY S e := by
  simp [tailsY]

lemma stage_eq (S : Set V) (d : S → ℝ) :
    X.stage S d = (X.tailStage S d).push (cokernel.π (X.diag S)) :=
  image_comp ..

lemma stage_anti (S : Set V) : Antitone (X.stage S) := by
  intro d e h
  rw [stage_eq, stage_eq]
  exact push_mono _ (X.tailStage_anti S h)

lemma mono_tailsY_of_le {d e : S → ℝ} (h : d ≤ e)
    (hm : Mono (X.tailsY S d)) :
    Mono (X.tailsY S e) := by
  rw [← X.tailsInc_Y h]; infer_instance

variable [AB5OfSize.{0,0} C]

lemma exists_mono_tailsY (S : Set V) [Nonempty S] :
    ∃ d, Mono (X.tailsY S d) := by
  let v : S := Classical.arbitrary _
  have : Nonempty V := ⟨v.val⟩
  obtain ⟨a, ha, h⟩ := X.lower 0 v.val
  exact ⟨_, X.tails_low ha (fun w hw => h.away (fun e => hw (e.symm ▸ v.property)))⟩

lemma exists_mono_tailsY_seq [Nonempty S] [Finite S]
    (hd : Monotone d) (h : ∀ v x, ∃ n, x ≤ d n v) :
    ∃ n, Mono (X.tailsY S (d n)) := by
  let := Fintype.ofFinite S
  obtain ⟨e,he⟩ := X.exists_mono_tailsY S
  choose f hf using fun v => h v (e v)
  exact ⟨Finset.univ.sup f, X.mono_tailsY_of_le
    (fun v => (hf v).trans (hd (Finset.le_sup (Finset.mem_univ v)) v)) he⟩

omit [SubobjectComplete C] in
lemma le_tailStage_iff (S : Set V) (d : S → ℝ) (U : Subobject (X.adeles S)) :
    U ≤ X.tailStage S d ↔
      ∀ v : S, U.push (Pi.π _ v) ≤ (X.band v.val).depth (d v) := by
  constructor
  · intro h v
    apply (push_mono (Pi.π _ v) h).trans
    rw [tailStage, ← image_comp, tailsIn_π, image_comp]
    exact push_le_image _ _
  · intro h
    have one (v : S) : ∃ f : (U : C) ⟶ (X.band v.val).J (d v),
        f ≫ (X.band v.val).jetι (d v) = U.arrow ≫ Pi.π _ v := by
      have := h v
      rw [Band.depth, imageSubobject_mono, push, image_le_iff] at this
      exact (mk_factors_iff ..).mp this
    choose f hf using one
    have hf' : Pi.lift f ≫ X.tailsIn S d = U.arrow := by
      apply Pi.hom_ext
      intro v
      rw [Category.assoc, tailsIn_π, _root_.CategoryTheory.Limits.Pi.lift_comp_π_assoc, hf]
    calc
      U = imageSubobject U.arrow := by rw [imageSubobject_mono, mk_arrow]
      _ = push (X.tailsIn S d) (imageSubobject (Pi.lift f)) := by
        rw [← image_comp, hf']
      _ ≤ _ := push_le_image _ _

lemma tailStage_eq (S : Set V) (d : S → ℝ) :
    X.tailStage S d =
      ⨅ v : S, ((X.band v.val).depth (d v)).pull (Pi.π _ v) := by
  apply eq_of_forall_le_iff
  intro U
  simp only [le_tailStage_iff, push_le_iff_le_pull, le_iInf_iff]

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
