module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Extend
import OAI.NumberTheory.Langlands.AFExact

/-! Testing alignments on a shining light. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe Filter

open scoped Ac

variable {H : Heart} {Y : Mint H} {r : ℝ} {B : H.C} {k : Sb B}

theorem Reads.pours {X Z : Y.metal.C.Obj} {u : X ⟶ Z}
    {i : X ≅ Y.up.obj B} (read : Reads Y u k i) (y : Y.Good r) :
    Pours Y.metal u := by
  obtain ⟨j,e⟩ := read
  have ok (A : H.C) : Y.metal.ok (Y.up.obj A) := (Y.lift A).2
  refine ⟨(ok _).iso i,(ok _).iso j, Y.up.obj k.obj,Y.up.map k.incl ≫ i.inv,ok _,?_⟩
  have t : Y.metal.C.triCat.tri (Y.up.map k.incl) (Y.up.map k.proj) :=
    Cuts.shortExact_iff.mp (y.exact k.short)
  exact t.of_iso (Iso.refl _) i.symm j.symm (by simp) (by
    erw [← cancel_mono j.hom]; simp [e])

theorem Reads.square {X Z X' Z' : Y.metal.C.Obj} {B' : H.C}
    {u : X ⟶ Z} {u' : X' ⟶ Z'} {i : X ≅ Y.up.obj B} {i' : X' ≅ Y.up.obj B'} {k' : Sb B'}
    (h : Reads Y u k i) (h' : Reads Y u' k' i')
    {f : X ⟶ X'} {b : B ⟶ B'} (e : f ≫ i'.hom = i.hom ≫ Y.up.map b)
    (le : Mor.push b k ≤ k') :
    ∃ g, u ≫ g = f ≫ u' := by
  obtain ⟨j,w⟩ := h
  obtain ⟨j',w'⟩ := h'
  obtain ⟨c,hc⟩ : ∃ c, k.proj ≫ c = b ≫ k'.proj := by
    refine ⟨_, k.proj_desc (b ≫ₐ k'.proj) ?_⟩
    rw [Mor.ker_seq,Sb.ker_proj,← Mor.push_le_iff]
    exact le
  refine ⟨j.hom ≫ Y.up.map c ≫ j'.inv, ?_⟩
  rw [← cancel_mono j'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, w']
  rw [← Category.assoc,w,Category.assoc,← Functor.map_comp,hc,Functor.map_comp,
    ← Category.assoc f,e,Category.assoc]

/-- Small eventual predicate for use with `square`. -/
def Fits (M : Metal) {X Z X' Z' : M.C.Obj} (u : X ⟶ Z) (v : X' ⟶ Z') (f : X ⟶ X') :=
  Pours M u ∧ M.ok Z' ∧ ∃ g, u ≫ g = f ≫ v

/-- Small eventual predicate for use with `matchLight`. -/
def Snug (M : Metal) {X Z X' Z' : M.C.Obj} (u : X ⟶ Z) (v : X' ⟶ Z') (f : X ≅ X') :=
  Pours M u ∧ Align u v f

variable {M : Metal} {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {L : Lab ι} {s : Lab.Stencil σ ι}
  {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat}
  {j : Light C M d} [PricingAPI] [PrismLaw]
  {X Z X' Z' : C.Obj} {u : X ⟶ Z} {v : X' ⟶ Z'}
  (sh : Light.Shines j L s p r) (m : M.Good) (c : s.Covers L)

omit [Stable C] [Fintype σ] [PricingAPI] [PrismLaw] in
theorem trace_bundle (j : Light C M d) (t) : j.trace (bundle d t) = j.eval t := rfl

include sh m c

theorem square {f : X ⟶ X'}
    (h : ∀ᶠ t in probeHigh d, Fits M ((j.trace t).map u) ((j.trace t).map v) ((j.trace t).map f)) :
    ∃! g, u ≫ g = f ≫ v := by
  simp only [probeHigh, eventually_map, trace_bundle] at h
  exact desc sh m c (h.mono fun t ht => by rw [Functor.map_comp]; exact ht)

theorem matchLight {f : X ≅ X'}
    (h : ∀ᶠ t in probeHigh d, Snug M
      ((j.trace t).map u) ((j.trace t).map v) ((j.trace t).mapIso f)) :
    Align u v f := by
  have fits : ∀ᶠ t in probeHigh d, Fits M
      ((j.trace t).map u) ((j.trace t).map v) ((j.trace t).map f.hom) := by
    refine h.mono ?_
    rintro t ⟨p,k,w⟩
    exact ⟨p,p.tgt.iso k.symm,k.hom,w⟩
  obtain ⟨g,hg,_⟩ := square sh m c fits
  simp only [probeHigh, eventually_map, trace_bundle] at h fits
  have : IsIso g := by
    refine sh.iso m c (fits.mono fun _ p => p.1.tgt) (fits.mono fun _ p => p.2.1) g (h.mono ?_)
    rintro t ⟨p,k,w⟩
    have e : (j.eval t).map g = k.hom := by
      apply p.cancel (p.tgt.iso k.symm)
      rw [← Functor.map_comp,hg,Functor.map_comp,w]
      rfl
    rw [e]
    infer_instance
  exact ⟨asIso g,hg⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
