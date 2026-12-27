module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Enlarge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Laurent
open Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}


def Closings (s t : Finset V) := {v : V // v ∈ t ∧ v ∉ s}

namespace Closings
variable {s t : Finset V}

instance : CoeOut (Closings s t) V := ⟨Subtype.val⟩

@[ext] lemma ext {v w : Closings s t} (h : (v : V) = w) : v = w :=
  Subtype.ext h

lemma mem (v : Closings s t) : (v : V) ∈ t := v.2.1
lemma notMem (v : Closings s t) : (v : V) ∉ s := v.2.2

abbrev place (v : Closings s t) : t := ⟨v, v.mem⟩

lemma place_injective : Function.Injective (place : Closings s t → t) :=
  fun _ _ h => ext (congrArg (Subtype.val (p:=fun v => v ∈ t)) h)

instance : Finite (Closings s t) := .of_injective _ place_injective

lemma card_le : Nat.card (Closings s t) ≤ t.card := by
  simpa using Nat.card_le_card_of_injective (place : Closings s t → t) place_injective

end Closings

/-- Keep the old closed bounds; additionally close some places
at the indicated (integral) depths. -/
structure Closing (s t : Finset V) (a b : Pole V) (k : V → ℤ) : Prop where
  sub : s ⊆ t
  eq : ∀ v ∉ t, a v = b v
  edge (v : Closings s t) : (k v:ℝ) = -a v

namespace Closing
variable {s t : Finset V} {a b : Pole V} {k : V → ℤ} (e : Closing s t a b k)

lemma zero (h : s ⊆ t) : Closing s t 0 0 (fun _ => 0) :=
  ⟨h,fun _ _ => rfl,by simp⟩

include e in lemma enlarge : Enlargement s t a b :=
  ⟨e.sub,fun v h => (e.eq v h).le⟩

end Closing

/-! ## Decomposition: old + new heads + new tails -/

section
variable (X : Wide V C) (s t : Finset V) (k : V → ℤ)

abbrev headSlices (v : Closings s t) : DSeq C := (X.band v).LA.head (k v)
abbrev headSum : DSeq C := sigma (headSlices X s t k)

def headsIn : headSum X s t k ⟶ X.LA t :=
  σdesc fun v => (X.band v).LA.incl _ ≫ σι (X.areas t) v.place

def headsOut : X.LA t ⟶ headSum X s t k :=
  σlift fun v => σπ _ v.place ≫ (X.band v).LA.proj _

lemma headsIn_level : (headsIn X s t k).LevelId := by
  intro y x
  rw [headsIn,σdesc_apply,incl_comp_apply]
  exact σι_level (X.areas t) _ _ _

lemma headsOut_level : (headsOut X s t k).LevelId := by
  intro y x
  rw [headsOut,σlift_apply,comp_proj_apply]
  exact σπ_level (X.areas t) _ _ _

lemma headsIn_drop : (headsIn X s t k).Drop 0 := (headsIn_level X s t k).drop
lemma headsOut_drop : (headsOut X s t k).Drop 0 := (headsOut_level X s t k).drop

section
variable {s t}

@[reassoc (attr := simp)] lemma σι_headsIn (v : Closings s t) :
    σι _ v ≫ headsIn X s t k = (X.band v).LA.incl _ ≫ σι (X.areas t) v.place :=
  σι_desc ..

@[reassoc (attr := simp)] lemma headsOut_σπ (v : Closings s t) :
    headsOut X s t k ≫ σπ _ v = σπ _ v.place ≫ (X.band v).LA.proj _ :=
  lift_σπ ..

@[reassoc (attr := simp)] lemma σι_headsOut (v : Closings s t) :
    σι _ v.place ≫ headsOut X s t k = (X.band v).LA.proj _ ≫ σι (headSlices X s t k) v :=
  σπ_ext fun w => by
    by_cases h : v = w
    · subst w; simp
    · simp [h,Closings.place_injective.ne h]

@[reassoc (attr := simp)] lemma keep_headsOut (h : s ⊆ t) :
    keep X h ≫ headsOut X s t k = 0 :=
  σπ_ext fun v => by simp [show (v.place:V) ∉ s from v.notMem]

@[reassoc (attr := simp)] lemma headsIn_forget (h : s ⊆ t) :
    headsIn X s t k ≫ Laurent.forget X h = 0 :=
  σι_ext fun v => by simp [show (v.place:V) ∉ s from v.notMem]

end

@[reassoc (attr := simp)] lemma headsIn_headsOut :
    headsIn X s t k ≫ headsOut X s t k = 𝟙 _ :=
  σι_ext (by simp)

abbrev tailSlices (v : Closings s t) : DSeq C := (X.band v).LA.tail (k v)
abbrev tailSum : DSeq C := sigma (tailSlices X s t k)

def tailsIn : tailSum X s t k ⟶ X.LA t :=
  σdesc fun v => (X.band v).LA.incl _ ≫ σι (X.areas t) v.place

def tailsOut : X.LA t ⟶ tailSum X s t k :=
  σlift fun v => σπ _ v.place ≫ (X.band v).LA.proj _

lemma tailsIn_level : (tailsIn X s t k).LevelId := by
  intro y x
  rw [tailsIn,σdesc_apply,incl_comp_apply]
  exact σι_level (X.areas t) _ _ _

lemma tailsOut_level : (tailsOut X s t k).LevelId := by
  intro y x
  rw [tailsOut,σlift_apply,comp_proj_apply]
  exact σπ_level (X.areas t) _ _ _

lemma tailsIn_drop : (tailsIn X s t k).Drop 0 := (tailsIn_level X s t k).drop
lemma tailsOut_drop : (tailsOut X s t k).Drop 0 := (tailsOut_level X s t k).drop

section
variable {s t}

@[reassoc (attr := simp)] lemma σι_tailsIn (v : Closings s t) :
    σι _ v ≫ tailsIn X s t k = (X.band v).LA.incl _ ≫ σι (X.areas t) v.place :=
  σι_desc ..

@[reassoc (attr := simp)] lemma tailsOut_σπ (v : Closings s t) :
    tailsOut X s t k ≫ σπ _ v = σπ _ v.place ≫ (X.band v).LA.proj _ :=
  lift_σπ ..

@[reassoc (attr := simp)] lemma σι_tailsOut (v : Closings s t) :
    σι _ v.place ≫ tailsOut X s t k = (X.band v).LA.proj _ ≫ σι (tailSlices X s t k) v :=
  σπ_ext fun w => by
    by_cases h : v = w
    · subst w; simp
    · simp [h,Closings.place_injective.ne h]

@[reassoc (attr := simp)] lemma keep_tailsOut (h : s ⊆ t) :
    keep X h ≫ tailsOut X s t k = 0 :=
  σπ_ext fun v => by simp [show (v.place:V) ∉ s from v.notMem]

@[reassoc (attr := simp)] lemma tailsIn_forget (h : s ⊆ t) :
    tailsIn X s t k ≫ Laurent.forget X h = 0 :=
  σι_ext fun v => by simp [show (v.place:V) ∉ s from v.notMem]

end

@[reassoc (attr := simp)] lemma tailsIn_tailsOut :
    tailsIn X s t k ≫ tailsOut X s t k = 𝟙 _ :=
  σι_ext (by simp)

@[reassoc (attr := simp)] lemma headsIn_tailsOut :
    headsIn X s t k ≫ tailsOut X s t k = 0 :=
  σι_ext fun v => by
    rw [σι_headsIn_assoc,σι_tailsOut, incl_proj_zero_assoc]
    · simp
    exact fun _ h => not_le.mpr h

@[reassoc (attr := simp)] lemma tailsIn_headsOut :
    tailsIn X s t k ≫ headsOut X s t k = 0 :=
  σι_ext fun v => by
    rw [σι_tailsIn_assoc,σι_headsOut, incl_proj_zero_assoc]
    · simp
    exact fun _ h => not_lt.mpr h

lemma close_parts (h : s ⊆ t) :
    Laurent.forget X h ≫ keep X h +
      (tailsOut X s t k ≫ tailsIn X s t k + headsOut X s t k ≫ headsIn X s t k) = 𝟙 _ :=
  σι_ext fun v => by
    by_cases hv : (v:V) ∈ s
    · rw [← σι_keep X h ⟨v,hv⟩,Category.assoc]
      simp [Preadditive.comp_add]
    · let w : Closings s t := ⟨v,v.2,hv⟩
      rw [show v = w.place from rfl]
      rw [Preadditive.comp_add,σι_forget_zero_assoc _ _ hv, Limits.zero_comp,zero_add]
      simp only [Preadditive.comp_add,σι_headsOut_assoc,σι_tailsOut_assoc,σι_tailsIn,
        σι_headsIn,proj_incl_assoc,Category.comp_id]
      rw [← Preadditive.add_comp,tail_head_add,Category.id_comp]

end

namespace Model.Tame

variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {t : I → Finset V} {b : I → Pole V}
  {N : ∀ i, Model (c i) (t i) (b i)}
  (hN : Tame T h u N)
  (s : I → Finset V) (k : I → V → ℤ)
include hN

omit hN in
lemma closings_card {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
    {X : I → Wide V C} {c : ∀ i, (X i).Coords} {t : I → Finset V} {b : I → Pole V}
    {N : ∀ i, Model (c i) (t i) (b i)} (hN : Tame T h u N) (s : I → Finset V) :
    Moderate u (fun i => Nat.card (Closings (s i) (t i))) :=
  hN.ms.card.of_le' (fun _ => by simpa using Closings.card_le)

lemma spots :
    RTame T (fun p : (Σ i, Closings (s i) (t i)) => u p.1)
      (fun p => ((X p.1).band p.2).LA) :=
  ((hN.obj.reindex Sigma.fst).band (hN.ms.joint.comp (fun p : (Σ i, Closings (s i) (t i)) => ⟨p.1,p.2.place⟩))).LA

lemma headSum : RTame T u (fun i => headSum (X i) (s i) (t i) (k i)) :=
  .sigma (hN.closings_card s) ((hN.spots s).restr _)

lemma headsIn : DSeq.Tame T u (fun i => headsIn (X i) (s i) (t i) (k i)) :=
  .level (hN.headSum s k) hN.LA (fun _ => headsIn_level _ _ _ _)

lemma headsOut : DSeq.Tame T u (fun i => headsOut (X i) (s i) (t i) (k i)) :=
  .level hN.LA (hN.headSum s k) (fun _ => headsOut_level _ _ _ _)

lemma tailSum : RTame T u (fun i => tailSum (X i) (s i) (t i) (k i)) :=
  .sigma (hN.closings_card s) ((hN.spots s).restr _)

lemma tailsIn : DSeq.Tame T u (fun i => tailsIn (X i) (s i) (t i) (k i)) :=
  .level (hN.tailSum s k) hN.LA (fun _ => tailsIn_level _ _ _ _)

lemma tailsOut : DSeq.Tame T u (fun i => tailsOut (X i) (s i) (t i) (k i)) :=
  .level hN.LA (hN.tailSum s k) (fun _ => tailsOut_level _ _ _ _)

end Model.Tame
end BSD.P4.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
