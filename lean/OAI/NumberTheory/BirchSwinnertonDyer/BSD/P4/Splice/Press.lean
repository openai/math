module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
# Restricting global lanes by away conditions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open P3.Paired
open SharedCat FM

variable {C : Type*} [Category* C] [Abelian C]

section
variable {X Y Z : Pair C ℤ}

lemma ap_pair_congr {f g : X ⟶ Y} (h : f = g) (i : ℤ) (x : El (X.R i)) :
    ap (f.f i) x = ap (g.f i) x := by subst h; rfl

lemma ap_pair_exact {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).Exact)
    (i : ℤ) (y : El (Y.R i)) :
    ap (g.f i) y = 0 ↔ ∃ x, ap (f.f i) x = y := by
  exact (exact_iff_function_exact _).mp ((Pair.exact_iff _).mp h i) y

lemma ap_pair_cokernel (f : X ⟶ Y) (i : ℤ) (y : El (Y.R i)) :
    ap ((cokernel.π f).f i) y = 0 ↔ ∃ x, ap (f.f i) x = y :=
  ap_pair_exact (w := cokernel.condition f) (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)) i y

lemma ap_pair_kernel (f : X ⟶ Y) (i : ℤ) (x : El (X.R i)) :
    ap (f.f i) x = 0 ↔ ∃ z, ap ((kernel.ι f).f i) z = x :=
  ap_pair_exact (w := kernel.condition f) (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)) i x

end

lemma parts_ext {I : Type} {X : I → C} {A : C} (p : Parts X A) {x y : El A}
    (h : ∀ i, ap (p.π i) x = ap (p.π i) y) : x = y := by
  rw [← ap_id x, ← ap_id y, ← p.total_support]
  simp [h]

variable {I : Type} {A : Lines I C} {p : I}

/-- Away conditions as stable lane subobjects. -/
structure Press (A : Lines I C) (p : I) where
  U (q : I) (i : ℤ) : Subobject ((A.L q).R i)
  bot (i : ℤ) : U p i = ⊥
  stable (q : I) : Stable (A.L q) (U q)

namespace Press

variable (s : Press A p)

/-- Away quotient at one place (at p this is the full local complex). -/
abbrev R (q : I) := cokernel (s.stable q).arrow
abbrev π (q : I) : A.L q ⟶ s.R q := cokernel.π _

lemma ap_π_zero (q : I) (i : ℤ) (x) :
    ap ((s.π q).f i) x = 0 ↔ x ∈ s.U q i :=
  (ap_pair_cokernel _ i x).trans mem_iff.symm

lemma iso_π : IsIso (s.π p) := by
  have : Mono (s.π p) := by
    rw [Pair.mono_iff]
    intro i
    rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
    simp [s.ap_π_zero, s.bot]
  exact isIso_of_mono_of_epi _

variable [Finite I]

abbrev T : Pair C ℤ := ∏ᶜ s.R

open Classical in
def parts : Parts s.R s.T := .product .finite

def pin : A.L p ⟶ s.T := s.π p ≫ s.parts.ι p

@[reassoc] lemma pin_self : s.pin ≫ s.parts.π p = s.π p := by simp [pin]

@[reassoc] lemma pin_ne {q} (h : q ≠ p) : s.pin ≫ s.parts.π q = 0 := by
  rw [pin, assoc, s.parts.ι_π_ne h.symm, comp_zero]

instance : Mono s.pin := by
  let := s.iso_π
  exact mono_of_mono_fac s.pin_self

def loc : A.G ⟶ s.T := s.parts.lift fun q => A.fin q ≫ s.π q

@[reassoc] lemma loc_π (q : I) : s.loc ≫ s.parts.π q = A.fin q ≫ s.π q :=
  s.parts.lift_π ..

abbrev Out := cokernel s.pin
def out : A.G ⟶ s.Out := s.loc ≫ cokernel.π s.pin

lemma ap_parts_ext (i : ℤ) {x y : El (s.T.R i)}
    (h : ∀ q, ap ((s.parts.π q).f i) x = ap ((s.parts.π q).f i) y) :
    x = y :=
  parts_ext (s.parts.map (Pair.eval C i)) h

lemma ap_out_zero (i : ℤ) (x) :
    ap ((cokernel.π s.pin).f i) x = 0 ↔ ∀ q ≠ p, ap ((s.parts.π q).f i) x = 0 := by
  rw [ap_pair_cokernel]
  constructor
  · rintro ⟨y,rfl⟩ q ne
    simpa using ap_pair_congr (s.pin_ne ne) i y
  · intro h
    obtain ⟨y,hy⟩ := surjective_ap ((s.π p).f i) (ap ((s.parts.π p).f i) x)
    refine ⟨y, s.ap_parts_ext i fun q => ?_⟩
    by_cases e : q = p
    · subst q
      simpa using (ap_pair_congr s.pin_self i y).trans hy
    · rw [h q e]
      simpa using ap_pair_congr (s.pin_ne e) i y

lemma ap_loc_π (i : ℤ) (x) (q) :
    ap ((s.parts.π q).f i) (ap (s.loc.f i) x) =
      ap ((s.π q).f i) (ap ((A.fin q).f i) x) := by
  simpa using ap_pair_congr (s.loc_π q) i x

/-- Globals satisfying the away conditions. -/
abbrev G := kernel s.out
abbrev emb : s.G ⟶ A.G := kernel.ι _
def arch : s.G ⟶ A.B := s.emb ≫ A.arch
def fin : s.G ⟶ A.L p := s.emb ≫ A.fin p

instance [Mono A.arch] : Mono s.arch := by unfold arch; infer_instance

lemma ap_out (i : ℤ) (x) :
    ap (s.out.f i) x = 0 ↔ ∀ q ≠ p, ap ((A.fin q).f i) x ∈ s.U q i := by
  simp [out, s.ap_out_zero, s.ap_loc_π, s.ap_π_zero]

lemma ap_emb (i : ℤ) (x) :
    (∃ y, ap (s.emb.f i) y = x) ↔ ∀ q ≠ p, ap ((A.fin q).f i) x ∈ s.U q i :=
  (ap_pair_kernel _ i x).symm.trans (s.ap_out ..)

lemma ap_mem (i : ℤ) (y) (q) (h : q ≠ p) :
    ap ((A.fin q).f i) (ap (s.emb.f i) y) ∈ s.U q i :=
  (s.ap_emb ..).mp ⟨_,rfl⟩ q h

@[reassoc] lemma fin_pin : s.fin ≫ s.pin = s.emb ≫ s.loc := by
  apply s.parts.π_ext
  intro q
  rw [assoc, assoc, s.loc_π]
  by_cases e : q = p
  · subst q
    rw [s.pin_self, fin, assoc]
  · rw [s.pin_ne e, comp_zero]
    refine Pair.hom_ext fun i => ap_ext fun y => ?_
    simpa [s.ap_π_zero] using (s.ap_π_zero ..).mpr (s.ap_mem i y q e) |>.symm

/-- Surjectivity onto all away quotients. -/
def Coverage : Prop :=
  ∀ (i : ℤ) (y : ∀ q, El ((A.L q).R i)),
    ∃ x, ∀ q ≠ p, y q - ap ((A.fin q).f i) x ∈ s.U q i

variable {s}

lemma Coverage.epi (h : s.Coverage) : Epi s.out := by
  rw [Pair.epi_iff]
  intro i
  rw [FM.epi_iff_surjective]
  intro t
  obtain ⟨z,rfl⟩ := surjective_ap ((cokernel.π s.pin).f i) t
  choose y hy using fun q => surjective_ap ((s.π q).f i) (ap ((s.parts.π q).f i) z)
  obtain ⟨x,hx⟩ := h i y
  refine ⟨x, Eq.symm ?_⟩
  rw [out, Pair.comp_f, ap_comp, ← sub_eq_zero, ← map_sub, s.ap_out_zero]
  intro q e
  rw [map_sub, s.ap_loc_π, ← hy, ← map_sub, s.ap_π_zero]
  exact hx q e

lemma coverage_of_ferries {V : ∀ (i : ℤ) q, Subobject ((A.L q).R i)}
    (off : ∀ i q, q ≠ p → V i q = s.U q i)
    (h : ∀ i, Ferries (fun q => (A.fin q).f i) (V i)) :
    s.Coverage := by
  intro i y
  obtain ⟨x,hx⟩ := ferries_iff.mp (h i) y
  exact ⟨x, fun q e => off i q e ▸ hx q⟩

lemma ferries_fin {i : ℤ} {V : ∀ q, Subobject ((A.L q).R i)}
    (off : ∀ q, q ≠ p → V q = s.U q i)
    (h : Ferries (fun q => (A.fin q).f i) V) :
    Epi (s.fin.f i ≫ (V p).proj) := by
  classical
  rw [FM.epi_iff_surjective]
  intro t
  obtain ⟨z,rfl⟩ := surjective_ap (V p).proj t
  obtain ⟨x,hx⟩ := ferries_iff.mp h (Function.update 0 p z)
  obtain ⟨y,rfl⟩ := (s.ap_emb i x).mpr (fun q e => by
    simpa [e, off q e] using (V q).neg_mem (hx q))
  refine ⟨y, Eq.symm ?_⟩
  simp only [ap_comp, fin, Pair.comp_f]
  rw [← sub_eq_zero, ← map_sub, ap_proj_eq_zero]
  simpa using hx p

lemma window {i : ℤ} {V : ∀ q, Subobject ((A.L q).R i)}
    {X : C} {x : X ⟶ A.B.R i} [Mono A.arch]
    (off : ∀ q, q ≠ p → V q = s.U q i)
    (h : Displays (fun q => (A.fin q).f i) V (A.arch.f i) x) :
    ∃ z : X ⟶ s.G.R i, z ≫ s.arch.f i = x ∧ Mono z ∧
      imageSubobject z = (V p).pull (s.fin.f i) := by
  have hm (q : I) y : ap ((A.fin q).f i) (ap h.foot y) ∈ V q := by
    simpa using (factors_iff ..).mp (h.foot_factors q) y
  have : h.foot ≫ cokernel.π (s.emb.f i) = 0 := by
    refine ap_ext fun y => ?_
    rw [ap_comp, ap_zero, cokernel_iff, s.ap_emb]
    exact fun q e => off q e ▸ hm q y
  let z := Abelian.monoLift _ _ this
  have zz : z ≫ s.emb.f i = h.foot := Abelian.monoLift_comp ..
  have zx : z ≫ s.arch.f i = x := by
    rw [arch, Pair.comp_f, ← assoc, zz, h.foot_α]
  let := h.left
  refine ⟨z, zx, mono_of_mono_fac zx, le_antisymm (FM.le_iff.mpr ?_) ?_⟩
  · intro y hy
    obtain ⟨t,rfl⟩ := (mem_imageSubobject _ _).mp hy
    rw [mem_pull, fin, Pair.comp_f, ap_comp, ← ap_comp z, zz]
    exact hm p t
  · let W := (V p).pull (s.fin.f i)
    have haux (q : I) : (V q).Factors ((W.arrow ≫ s.emb.f i) ≫ (A.fin q).f i) := by
      rw [factors_iff]
      intro y
      by_cases e : q = p
      · subst q
        simpa [fin] using (mem_pull ..).mp (arrow_mem W y)
      · rw [off q e, ap_comp, ap_comp]
        exact s.ap_mem _ _ _ e
    obtain ⟨t,ht⟩ := (h.range _).mpr haux
    have he : t ≫ z = W.arrow := by
      rw [← cancel_mono (s.emb.f i), assoc, zz]
      exact ht
    refine Subobject.le_of_factors ((factors_iff ..).mpr fun y => ?_)
    change ap W.arrow y ∈ _
    rw [← he, ap_comp, mem_imageSubobject]
    exact ⟨_,rfl⟩

open Local

variable [HasLimitsOfShape ℕᵒᵖ C]
variable (s) {ℓ : Nat.Primes} {i : ℤ}

/-- Hypotheses for constructing a patch from given windows. -/
structure Facade (a : Slot ℓ ((A.L p).R i))
    {X : ℝ → C} (x : ∀ r, X r ⟶ A.B.R i) where
  V (r t : ℝ) (q : I) : Subobject ((A.L q).R i)
  off (r t : ℝ) (q) (ne : q ≠ p) : V r t q = s.U q i
  at_p (r t : ℝ) : V r t p = a.U r t
  ferry (r t : ℝ) : Ferries (fun q => (A.fin q).f i) (V r t)
  displays (r : ℝ) : Displays (fun q => (A.fin q).f i) (V r 0) (A.arch.f i) (x r)

variable {s} [Mono A.arch] {a : Slot ℓ ((A.L p).R i)} {X : ℝ → C}
  {x : ∀ r, X r ⟶ A.B.R i}

def Facade.patch (f : s.Facade a x) : Patch a (s.fin.f i) where
  X := X
  emb r := (window (f.off r 0) (f.displays r)).choose
  mono r := (window (f.off r 0) (f.displays r)).choose_spec.2.1
  range r := by
    rw [← f.at_p]
    exact (window (f.off r 0) (f.displays r)).choose_spec.2.2
  epi r t := by
    rw [← f.at_p]
    exact ferries_fin (f.off r t) (f.ferry r t)

@[reassoc] lemma Facade.arch (f : s.Facade a x) (r : ℝ) :
    (f.patch.emb r : X r ⟶ _) ≫ s.arch.f i = x r :=
  (window (f.off r 0) (f.displays r)).choose_spec.1

end Press
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice
