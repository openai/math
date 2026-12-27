module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Detect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver.PlaceOverCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Glue

/-!
# Patching sectors on the x-pin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot Grid TopologicalSpace
open scoped Cut

variable {v : Place ℚ}

def wedge (a : Cut ℝ) (U : Clopens (PlaceOver v)) : Cut Pole :=
  ⟨a.val • Pole.sector v U, smul_nonneg a.2 (Pole.sector_nonneg _ _)⟩

lemma small_wedge (p : Nat.Primes) (a : Cut ℝ)
    (U : Clopens (PlaceOver (.finite p))) : Small p (wedge a U) :=
  ⟨a,smul_le_smul_of_nonneg_left (Pole.sector_le _ _) a.2⟩

variable (a : Cut ℝ)

lemma wedge_mono : Monotone (wedge (v:=v) a) := by
  intro U V h
  change a.val • Pole.sector v U ≤ a.val • Pole.sector v V
  apply smul_le_smul_of_nonneg_left _ a.2
  intro i
  induction i using PlaceOver.lab_cases v with
  | onLab x =>
    rw [Pole.sector_lab,Pole.sector_lab]
    by_cases e : x ∈ U
    · rw [_root_.ite_eq_left e, _root_.ite_eq_left (h e)]
    · rw [_root_.ite_eq_right e]; split <;> simp
  | off i n => rw [Pole.sector_off _ _ n, Pole.sector_off _ _ n]

lemma split_off (U V : Clopens (PlaceOver v)) :
    (wedge a (U ⊔ V)).val = (wedge a U).val + (wedge a (V \ U)).val ∧
      apart (wedge a U).val (wedge a (V \ U)).val := by
  simp only [wedge]
  classical
  have cup (x) : x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl
  have diff (x) : x ∈ V \ U ↔ x ∈ V ∧ x ∉ U := Iff.rfl
  constructor
  · rw [← smul_add]
    congr 1
    ext i
    rw [Pole.add_apply]
    induction i using PlaceOver.lab_cases v with
    | onLab x =>
      by_cases h : x ∈ U <;> simp [Pole.sector_lab,h,cup,diff]
    | off i n => simp [Pole.sector_off _ _ n]
  · intro i
    simp only [Pole.smul_apply]
    induction i using PlaceOver.lab_cases v with
    | onLab x =>
      by_cases h : x ∈ U <;> simp [Pole.sector_lab,h,diff]
    | off i n => simp [Pole.sector_off _ _ n]

lemma clopen_cover {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : Clopens X → Prop)
    (bot : g ⊥)
    (down : ∀ u v, u ≤ v → g v → g u)
    (up : ∀ u v, g u → g v → g (u ⊔ v))
    (u : Clopens X) (h : ∀ x ∈ u, ∃ v, x ∈ v ∧ g v) :
    g u := by
  let V (i : Subtype g) := (i.val : Set X)
  have : Nonempty (Subtype g) := ⟨⟨_,bot⟩⟩
  obtain ⟨i,hi⟩ := u.isClopen.1.isCompact.elim_directed_cover V
    (fun i => i.val.isClopen.2)
    (fun x hx => let ⟨w,m,q⟩ := h x hx; Set.mem_iUnion.mpr ⟨⟨_,q⟩,m⟩)
    (fun i j => ⟨⟨_,up _ _ i.2 j.2⟩, Set.subset_union_left, Set.subset_union_right⟩)
  exact down _ _ hi i.2

variable {C : Type*} [Category* C] [Abelian C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {I P : Type} [Fintype I] [LinearOrder I]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
variable {F : Sh I (Twist I P Seam) C} {ps : List (Cut (Twist I P Seam))}

local notation "T" => Twist I P Seam

lemma patch (h : Deck F) (x : I) (g : Cut T) (U : Clopens (PlaceOver v))
    (k : 0 < a.val → ∀ i ∈ U, ∃ W, i ∈ W ∧
      Killed (QSlot F (unaryCut x (lift P (wedge a W))::ps)) g) :
    Killed (QSlot F (unaryCut x (lift P (wedge a U))::ps)) g := by
  let m : Pole →+o T := (Twist.unaryHom x).comp (ordinary P)
  let p (W : Clopens (PlaceOver v)) : Cut T := unaryCut x (lift P (wedge a W))
  let G W := Killed (QSlot F (p W::ps)) g
  have base (W) (e : (wedge a W).val = 0) : G W :=
    (killed F List.mem_cons_self).mono (by
      change m (wedge a W).val ≤ g.val
      rw [e,map_zero m]
      exact g.2)
  rcases lt_or_eq_of_le a.2 with pos|eq
  swap
  · exact base U (by change a.val • _ = _; rw [← eq,zero_smul])
  have down W V (l : W ≤ V) (t : G V) : G W := by
    apply Killed.res t
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨(killed F List.mem_cons_self).mono (m.monotone' (wedge_mono a l)),
      fun _ j => killed _ (List.mem_cons_of_mem _ j)⟩
  have := PlaceOver.compactSpace v
  refine clopen_cover G (base _ (by simp [wedge])) down ?_ U (k pos)
  intro W V b c
  obtain ⟨e,t⟩ := split_off a W V
  have eq : p (W ⊔ V) = p W + p (V \ W) :=
    Subtype.ext ((congrArg m e).trans (map_add m _ _))
  unfold G
  rw [eq]
  exact glue_add
    (no_pair h (x:=x) (a:=lift P _) (b:=lift P _) (RefinesPole.apart_ordinary t)
      (killed _ List.mem_cons_self)
      (killed _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    b (down _ _ sdiff_le c)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
