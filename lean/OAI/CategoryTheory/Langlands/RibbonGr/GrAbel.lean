module

public import OAI.CategoryTheory.Langlands.RibbonGr.Gr
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Gradings: abelian structure

A stable subobject and its quotient inherit the grading. In particular
kernel and cokernel have this property. Thus we get the abelian structure
using element models in the original category.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D]
variable {X Y Z : Gr C}

/-- Stability under homogeneous projectors. -/
def Stable (X : Gr C) (S : Sb (U X)) : Prop := ∀ i, ((dec X).p i).Sends S S

namespace Stable
variable {S : Sb (U X)} (h : Stable X S)

def obj : Gr C := ⟨S.obj, {
  p i := (h i).restrict
  orth i j := by
    apply S.incl_monic.cancel.mp
    rw [Mor.seq_assoc, Mor.Sends.restrict_incl, raₐ% Mor.Sends.restrict_incl, (dec X).orth]
    split <;> simp
  exists_sum := by
    use (dec X).supp
    apply S.incl_monic.cancel.mp
    simp [Mor.sum_seq, ← Mor.seq_sum, (dec X).sum (by rfl)]
}⟩

def quot : Gr C := ⟨S.quot, {
  p i := (h i).onQuot
  orth i j := by
    apply S.proj_epic.cancel.mp
    rw [raₐ% Mor.Sends.proj_onQuot, Mor.Sends.proj_onQuot, ← Mor.seq_assoc, (dec X).orth]
    split <;> simp
  exists_sum := by
    use (dec X).supp
    apply S.proj_epic.cancel.mp
    simp [Mor.seq_sum, ← Mor.sum_seq, (dec X).sum (by rfl)]
}⟩

def incl : Mor h.obj X := arrow S.incl fun i => (h i).restrict_incl

def proj : Mor X h.quot := arrow S.proj fun i => (h i).proj_onQuot.symm

theorem ker (f : Mor X Y) : Stable X (U.map f).ker := by
  intro i x hx
  change U.map f x = 0 at hx
  change U.map f _ = 0
  rw [← Mor.seq_apply, p_nat, Mor.seq_apply, hx, Mor.map_zero]

theorem range (f : Mor X Y) : Stable Y (U.map f).range := by
  rintro i _ ⟨x,rfl⟩
  refine ⟨(dec X).p i x, ?_⟩
  rw [← Mor.seq_apply, p_nat, Mor.seq_apply]

end Stable

def model : ModelA (Gr C) where
  El X := El (U X)
  act f := (U.map f).addHom
  act_aid x := Mor.aid_apply x
  act_seq f g x := Mor.seq_apply (U.map f) (U.map g) x
  act_add f g x := Mor.add_apply (U.map f) (U.map g) x

instance : Abel (Gr C) where
  model := model
  good := {
    faithful := fun _ _ h => faithful (Mor.ext h)
    hasKer := fun f => ⟨_, (Stable.ker f).incl, (U.map f).ker.incl_monic, (U.map f).exact_ker⟩
    hasCoker := fun f =>
      ⟨_, (Stable.range f).proj, (U.map f).range.proj_epic, (U.map f).exact_range⟩
    reflects := fun f h => of_isIso (Abel.good.reflects (U.map f) h)
  }

theorem short_iff (f : Mor X Y) (g : Mor Y Z) :
    ShortExactA f g ↔ ShortExactA (U.map f) (U.map g) :=
  ⟨fun h => ⟨h.monic, h.exact, h.epic⟩, fun h => ⟨h.monic, h.exact, h.epic⟩⟩

theorem exact_U : (U (C := C)).Exact := fun _ _ _ _ _ h => (short_iff ..).mp h

theorem exact_inc (i : ℝ) : (inc (C := C) i).Exact :=
  fun _ _ _ _ _ h => (short_iff ..).mpr h

theorem exact_map {F : AF C D} (h : F.Exact) : (map F).Exact :=
  fun _ _ _ _ _ s => (short_iff ..).mpr (h (exact_U s))

theorem mem_sub {S : Sb X} (x : El (U X)) :
    x ∈ U.sub S ↔ (show El X from x) ∈ S :=
  (Sb.mem_iff (S := S)).symm

theorem mem_inc {A : C} {S : Sb A} {i : ℝ} (x : El (inc i A)) :
    x ∈ (inc i).sub S ↔ (show El A from x) ∈ S :=
  (Sb.mem_iff (S := S)).symm

/-- All subobjects of single-grade objects are old. -/
def cuts (i : ℝ) (A : C) : Sb A ≃o Sb (inc i A) where
  toFun := (inc i).sub
  invFun := U.sub
  left_inv _ := Sb.ext fun x => (mem_sub x).trans (mem_inc x)
  right_inv _ := Sb.ext fun x => (mem_inc x).trans (mem_sub x)
  map_rel_iff' := ⟨fun h x hx => (mem_inc x).mp (h ((mem_inc x).mpr hx)),
    fun h x hx => (mem_inc x).mpr (h ((mem_inc x).mp hx))⟩

/-! ### Splitting induction -/

variable {i : ℝ}

theorem single_image (X : Gr C) (i : ℝ) : Single (proj X i).range.obj i := by
  apply (proj X i).range.incl_monic.cancel.mp
  rw [proj_nat, Mor.aid_seq]
  apply (proj X i).factor_epic.cancel.mp
  rw [← Mor.seq_assoc, Mor.factor_incl, proj_idem]

theorem proj_kernel (X : Gr C) (i : ℝ) : proj (proj X i).ker.obj i = 0 := by
  apply (proj X i).ker.incl_monic.cancel.mp
  rw [proj_nat, (proj X i).exact_ker.seq_eq_zero, Mor.zero_seq]

theorem proj_zero_of_monic (hy : proj Y i = 0) {f : Mor X Y} (hf : f.Monic) : proj X i = 0 := by
  apply hf.cancel.mp
  rw [proj_nat, hy, Mor.seq_zero, Mor.zero_seq]

theorem split_at (X : Gr C) (i : ℝ) :
    (bip.desc (proj X i).range.incl (proj X i).ker.incl).IsIso := by
  let p := proj X i
  have he (x) : p (p x) = p x := by rw [← Mor.seq_apply, proj_idem]
  rw [Mor.isIso_iff, Mor.monic_iff]
  constructor
  · intro t ht
    obtain ⟨a,b,rfl⟩ : ∃ a b, bip.pair a b = t := ⟨_, _, bip.pair_eta t⟩
    have h : p.range.incl a + p.ker.incl b = 0 := by simpa using ht
    have hb : p (p.ker.incl b) = 0 := p.ker.incl_mem b
    have ha : p.range.incl a = 0 := by
      obtain ⟨x,hx⟩ := p.range.incl_mem a
      rw [← hx] at h ⊢
      simpa only [Mor.map_add, he, hb, add_zero, Mor.map_zero] using congrArg p h
    rw [ha, zero_add] at h
    have ea : a = 0 := p.range.incl_monic (by simpa)
    have eb : b = 0 := p.ker.incl_monic (by simpa)
    subst a b
    simp [bip.pair]
  · intro x
    obtain ⟨b,hb⟩ := (Sb.mem_iff (S := p.ker)).mp
      (show p (x - p x) = 0 by rw [Mor.map_sub, he, sub_self])
    refine ⟨bip.pair (p.factor x) b, ?_⟩
    change bip.desc p.range.incl p.ker.incl _ = x
    simp [hb]

/-- Induct by splitting off a grade. Auxiliary property `Q` should be
closed under subobjects. -/
theorem split_induction (Q P : Gr C → Prop)
    (sub : ∀ {A B : Gr C} {f : Mor A B}, Q B → f.Monic → Q A)
    (one : ∀ {A i}, Single A i → Q A → P A)
    (step : ∀ {A B T i}, Single A i → proj B i = 0 → IsoA (bip A B) T →
      Q A → Q B → Q T → P A → P B → P T)
    (X : Gr C) (hx : Q X) : P X := by
  obtain ⟨s,h⟩ := (dec X).exists_sum
  induction s using Finset.induction_on generalizing X with
  | empty =>
    have hz : IsZeroA X := isZero_iff.mpr (by simpa [IsZeroA] using h.symm)
    exact one (show Single X 0 by rw [Single, hz, hz.eq_to (proj X 0)]) hx
  | @insert i s _ ih =>
    have ha := sub hx (proj X i).range.incl_monic
    have hb := sub hx (proj X i).ker.incl_monic
    refine step (single_image X i) (proj_kernel X i) (split_at X i).iso ha hb hx
      (one (single_image X i) ha) (ih _ hb ?_)
    apply ((dec _).sum_iff s).mpr
    intro j hj
    rw [← U_proj]
    by_cases hji : j = i
    · subst j; rw [proj_kernel, AF.map_zero]
    · have e : proj X j = 0 := faithful (((dec X).sum_iff _).mp h j (by simp [hji, hj]))
      rw [proj_zero_of_monic e (proj X i).ker.incl_monic, AF.map_zero]

@[elab_as_elim]
theorem split_all {P : Gr C → Prop} (X : Gr C)
    (one : ∀ {A i}, Single A i → P A)
    (iso : ∀ {A B}, IsoA A B → P A → P B)
    (plus : ∀ {A B i}, Single A i → proj B i = 0 → P A → P B → P (bip A B)) : P X :=
  split_induction (fun _ => True) P (fun _ _ => trivial) (fun h _ => one h)
    (fun ha hb e _ _ _ pa pb => iso e (plus ha hb pa pb)) X trivial
