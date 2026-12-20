module

public import Mathlib.Order.Extension.Linear
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.ShaFiniteness.Flags.Push

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.MRP

/-- A family of spans, to present the grades of a filtration on X. -/
structure SpanFil {C : Stage} (X : C.Obj) (R : Type) where
  pre : R → C.Obj
  layer : R → C.Obj
  incl : ∀ r, pre r ⟶ₒ X
  proj : ∀ r, pre r ⟶ₒ layer r

namespace SpanFil

variable {C : Stage} {X : C.Obj} {R : Type}

section Basic
variable (s : SpanFil X R)

/-- The individual ranges are nested in X. Not part of validity! -/
def Chain [Preorder R] : Prop :=
  Monotone fun r => (s.incl r).range

variable [C.Full] [Preorder R]

def prior (r : R) : X.Cut :=
  ⨆ i, ⨆ (_ : i < r), (s.incl i).range


/-- The cumulative cut, including the present span. -/
def bound (r : R) : X.Cut :=
  s.prior r ⊔ (s.incl r).range

theorem range_le_prior {i r : R} (h : i < r) : (s.incl i).range ≤ s.prior r :=
  le_iSup₂_of_le i h le_rfl

theorem range_le_bound (r : R) : (s.incl r).range ≤ s.bound r := le_sup_right

theorem prior_le_bound (r : R) : s.prior r ≤ s.bound r := le_sup_left

theorem bound_le_prior {i r : R} (h : i < r) : s.bound i ≤ s.prior r :=
  sup_le (iSup₂_le fun _ g => s.range_le_prior (lt_trans g h)) (s.range_le_prior h)

theorem prior_mono : Monotone s.prior :=
  fun _ _ h => iSup₂_le fun _ g => s.range_le_prior (lt_of_lt_of_le g h)

theorem Chain.bound_eq {s : SpanFil X R} (h : s.Chain) (r : R) :
    s.bound r = (s.incl r).range :=
  sup_eq_right.mpr (iSup₂_le fun _ g => h g.le)

structure Valid : Prop where
  surj : ∀ r, Function.Surjective (s.proj r)
  cover : (⨆ r, (s.incl r).range) = ⊤
  kernel : ∀ r, (s.incl r).map (s.proj r).ker ≤ s.prior r
  mass : ∑ᶠ r, (s.layer r).vol = X.vol

def gradeCut (r : R) (U : X.Cut) : (s.layer r).Cut :=
  (s.proj r).map ((s.incl r).comap (U ⊔ s.prior r))

def gradeAll [Finite R] (U : X.Cut) : (C.pi s.layer).Cut :=
  Cut.pi fun r => s.gradeCut r U


def gradeFlag (r : R) : ShaFiniteness.F X.Cut → ShaFiniteness.F (s.layer r).Cut :=
  ShaFiniteness.pushF (s.gradeCut r)

theorem gradeCut_mono (r : R) : Monotone (s.gradeCut r) :=
  fun _ _ h => (s.proj r).map_mono ((s.incl r).comap_mono (sup_le_sup h le_rfl))

namespace Valid
variable {s} (h : s.Valid)
include h

theorem proj_range (r : R) : (s.proj r).range = ⊤ :=
  Hom.range_eq_top.mpr (h.surj r)

theorem gradeCut_top (r : R) : s.gradeCut r ⊤ = ⊤ := by
  rw [gradeCut, top_sup_eq, Hom.comap_top, Hom.map_top, h.proj_range]

theorem comap_gradeCut (r : R) (U : X.Cut) :
    (s.proj r).comap (s.gradeCut r U) = (s.incl r).comap (U ⊔ s.prior r) := by
  rw [gradeCut, Hom.comap_map, sup_eq_right]
  exact Hom.map_le.mp ((h.kernel r).trans le_sup_right)

theorem codim_gradeCut_inf (r : R) (U V : X.Cut) :
    (s.layer r).vol - len (s.gradeCut r U ⊓ s.gradeCut r V) =
      gap (s.incl r).range ((U ⊔ s.prior r) ⊓ (V ⊔ s.prior r)) := by
  calc
    _ = gap ⊤ (s.gradeCut r U ⊓ s.gradeCut r V) := (gap_of_ge le_top).symm
    _ = _ := by
      rw [← h.proj_range r, ← Hom.map_top, Hom.gap_map,
        Hom.comap_inf, h.comap_gradeCut, h.comap_gradeCut,
        ← Hom.comap_inf, ← Hom.gap_map, Hom.map_top]

theorem codim_gradeCut (r : R) (U : X.Cut) :

    (s.layer r).vol - len (s.gradeCut r U) =
      gap (s.incl r).range (U ⊔ s.prior r) := by
  simpa only [inf_idem] using h.codim_gradeCut_inf r U U

theorem gap_gradeCut (r : R) (U V : X.Cut) :
    gap (s.gradeCut r U) (s.gradeCut r V) =
      gap ((U ⊔ s.prior r) ⊓ (s.incl r).range) (V ⊔ s.prior r) := by
  rw [gradeCut, Hom.gap_map, h.comap_gradeCut, ← Hom.gap_map, Hom.map_comap, inf_comm]

theorem gap_gradeCut_le (r : R) (U V : X.Cut) :
    gap (s.gradeCut r U) (s.gradeCut r V) ≤ gap U V := by
  rw [h.gap_gradeCut]
  exact (gap_mono_left inf_le_left _).trans (gap_sup_right_le ..)

end Valid
end Basic

/-! ### Total length identity and consequences -/
section
variable [C.Full] [LinearOrder R] {s : SpanFil X R}

/-- Sum of increments for an increasing filtration. -/
theorem finsum_inc [Finite R] {L : Type*} [CompleteLattice L]
    (f : L → ℝ) (g : R → L) :
    ∑ᶠ r, (f (g r ⊔ (⨆ i, ⨆ (_ : i < r), g i)) - f (⨆ i, ⨆ (_ : i < r), g i)) =
      f (⨆ r, g r) - f ⊥ := by
  let := Fintype.ofFinite R
  rw [finsum_eq_sum_of_fintype]
  suffices ∀ a : Finset R, (∀ r ∈ a, ∀ i, i < r → i ∈ a) →
      ∑ r ∈ a, (f (g r ⊔ (⨆ i, ⨆ (_ : i < r), g i)) - f (⨆ i, ⨆ (_ : i < r), g i)) =
        f (⨆ r ∈ a, g r) - f ⊥ by
    simpa using this Finset.univ (by simp)
  intro a ha
  induction a using Finset.induction_on_max with
  | empty => simp
  | insert r a h ih =>
    have e (i : R) : i ∈ a ↔ i < r :=
      ⟨h i, fun hi => (Finset.mem_insert.mp
        (ha r (Finset.mem_insert_self ..) i hi)).resolve_left hi.ne⟩
    rw [Finset.sum_insert (by simp [e]), ih (fun _ hu _ hi =>
      (e _).mpr (hi.trans (h _ hu)))]
    simp only [Finset.mem_insert, e, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    abel


variable [Finite R]

namespace Valid
variable (h : s.Valid)
include h

/-- Total length of the record grades. -/
theorem finsum_len_gradeCut (U : X.Cut) :
    ∑ᶠ r, len (s.gradeCut r U) = len U := by
  have z : ∑ᶠ r, ((s.layer r).vol - len (s.gradeCut r U)) = len (U ⊔ ⊤) - len (U ⊔ ⊥) := by
    simp_rw [h.codim_gradeCut, gap_eq_sup]
    have tel := finsum_inc (fun t => len (U ⊔ t)) (fun r => (s.incl r).range)
    rw [h.cover] at tel
    rw [← tel]
    congr 1
    funext r
    rw [sup_left_comm]
    rfl
  rw [finsum_sub_distrib, h.mass, sup_top_eq, len_top, sup_bot_eq] at z
  · exact sub_right_inj.mp z
  all_goals exact Set.toFinite _

theorem grade_gradeAll : ShaFiniteness.Grade 1 s.gradeAll where
  nonneg := zero_le_one
  top := by simp only [gradeAll, h.gradeCut_top, Cut.pi_top]
  mono _ _ h' _ hu := Cut.mem_pi.mpr fun r =>
    s.gradeCut_mono r h' (Cut.mem_pi.mp hu r)
  len_eq U := by
    let := Fintype.ofFinite R
    rw [gradeAll, Cut.len_pi, ← finsum_eq_sum_of_fintype, h.finsum_len_gradeCut, one_mul]

theorem gradeCut_bot (r : R) : s.gradeCut r ⊥ = ⊥ := by
  rw [← Cut.eval_map_pi (fun r => s.gradeCut r ⊥) r,
    ← gradeAll, h.grade_gradeAll.toPush.bot, Hom.map_bot]


theorem push_gradeCut (r : R) : ShaFiniteness.Push 1 (s.gradeCut r) where
  nonneg := zero_le_one
  bot := h.gradeCut_bot r
  top := h.gradeCut_top r
  gap_le U V := by simpa only [one_mul] using h.gap_gradeCut_le r U V

theorem cut_gradeFlag (r : R) (F : ShaFiniteness.F X.Cut) (t : ℝ) :
    cut (s.gradeFlag r F) t = s.gradeCut r (cut F t) :=
  ShaFiniteness.Push.cut_push (Y := ShaFiniteness.F (s.layer r).Cut) (h.push_gradeCut r) F t

/-- Layer length agrees with the filtration increment. -/
theorem layer_vol (r : R) :
    (s.layer r).vol = len (s.bound r) - len (s.prior r) := by
  simpa only [h.gradeCut_bot, Cut.len_bot, sub_zero, bot_sup_eq, gap_eq_sup, bound,
    sup_comm (s.incl r).range] using h.codim_gradeCut r ⊥

/-- Every earlier relation is already in the kernel. -/
theorem comap_prior (r : R) :
    (s.incl r).comap (s.prior r) = (s.proj r).ker := by
  simpa only [h.gradeCut_bot, bot_sup_eq, Hom.comap_bot] using (h.comap_gradeCut r ⊥).symm

end Valid
end


end SpanFil

/-! ### Record labels for matched pair experiments -/

/-- The record has the outcomes as seen by left and by right positions. -/
@[ext]
structure Record (ι Ω : Type) where
  left : ι → Ω
  right : ι → Ω

namespace Record
variable {ι Ω S : Type}

def equivProd : Record ι Ω ≃ (ι → Ω) × (ι → Ω) where
  toFun r := (r.left, r.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite ι] [Finite Ω] : Finite (Record ι Ω) :=
  Finite.of_equiv _ equivProd.symm

/-- The two lists of outcomes agree according to the permutation. -/
def Compat (r : Record ι Ω) (π : Equiv.Perm ι) : Prop :=
  ∀ i, r.left i = r.right (π i)

/-- Which sectors contribute to this record. -/
abbrev Compatible (r : Record ι Ω) (π : S → Equiv.Perm ι) : Type :=
  {s : S // r.Compat (π s)}

/-- Record determined by the sector permutation and the left outcomes. -/
def ofLeft (π : Equiv.Perm ι) (x : ι → Ω) : Record ι Ω where
  left := x
  right j := x (π.symm j)

@[simp] theorem left_ofLeft (π : Equiv.Perm ι) (x : ι → Ω) :
    (ofLeft π x).left = x := rfl

theorem right_ofLeft (π : Equiv.Perm ι) (x : ι → Ω) (j : ι) :
    (ofLeft π x).right j = x (π.symm j) := rfl

@[simp] theorem compat_ofLeft (π : Equiv.Perm ι) (x : ι → Ω) :
    (ofLeft π x).Compat π := by simp [Compat, ofLeft]


theorem ofLeft_injective (π : Equiv.Perm ι) :
    Function.Injective (ofLeft π : (ι → Ω) → _) :=
  fun _ _ h => congrArg left h

theorem Compat.ofLeft_eq {π : Equiv.Perm ι} {r : Record ι Ω} (hr : r.Compat π) :
    ofLeft π r.left = r := by
  ext j
  · rfl
  · rw [right_ofLeft, hr, Equiv.apply_symm_apply]

/-- Swap the order of indexing, from records plus compatible sectors to
sectors plus the list of outcomes (in left order). -/
def equivCompatible (π : S → Equiv.Perm ι) :
    (Σ r : Record ι Ω, r.Compatible π) ≃ S × (ι → Ω) where
  toFun x := (x.2, x.1.left)
  invFun x := ⟨ofLeft (π x.1) x.2, x.1, compat_ofLeft _ _⟩
  right_inv _ := rfl
  left_inv := by
    intro x
    apply Sigma.subtype_ext
    · exact x.2.property.ofLeft_eq
    · rfl

variable [LinearOrder Ω]

/-- A common order for all sectors (even when permutations differ). -/
instance : LinearOrder (Record ι Ω) :=
  LinearOrder.lift' (fun r => toLinearExtension (equivProd r))
    equivProd.injective

theorem le_of_le {r r' : Record ι Ω} (hl : r.left ≤ r'.left) (hr : r.right ≤ r'.right) :
    r ≤ r' :=
  toLinearExtension.monotone (show equivProd r ≤ equivProd r' from ⟨hl, hr⟩)

theorem ofLeft_strictMono (π : Equiv.Perm ι) :
    StrictMono (ofLeft π : (ι → Ω) → _) := by
  intro _ _ h
  exact lt_of_le_of_ne (le_of_le h.le fun _ => h.le _) (fun e => h.ne (ofLeft_injective π e))

end Record
end OAI.NumberTheory.BSD.MRP
