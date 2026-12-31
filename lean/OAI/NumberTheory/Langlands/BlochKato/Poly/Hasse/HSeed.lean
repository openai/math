module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HOrbit
public import OAI.NumberTheory.Langlands.BlochKato.Poly.View.ViewExist
public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.RestrictSplit
import OAI.NumberTheory.Langlands.RestrictChar
import OAI.NumberTheory.Langlands.FRep.Splitting
import Mathlib.NumberTheory.Cyclotomic.Basic

/-! # Hasse: from splitting field to character field -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open Langlands

variable {E G : Type} [Field E] [Group G] [TopologicalSpace G]

/-- A field of realization, and the field of traces. -/
structure Seed [NumberField E] [IsTopologicalGroup G] [CompactSpace G] (σ : E →+* ℂ) (χ : FRep ℂ G) where
  openχ : χ.OpenKer
  simple : χ.Simple
  B : Type
  [fieldB : Field B]
  [numberB : NumberField B]
  D : Type
  [fieldD : Field D]
  [numberD : NumberField D]
  i : E →+* B
  f : B →+* D
  gal : f.IsGalois
  d : D →+* ℂ
  comp : (d.comp f).comp i = σ
  tr : G → B
  separates (u v : B →+* ℂ) :
    u.comp i = v.comp i → u ∘ tr = v ∘ tr → u = v
  X : FRep D G
  char : X.char = f ∘ tr
  iso : (X.map d).Iso χ

attribute [instance] Seed.fieldB Seed.numberB Seed.fieldD Seed.numberD


variable [NumberField E] [IsTopologicalGroup G] [CompactSpace G]
variable {σ : E →+* ℂ} {χ : FRep ℂ G}

open IntermediateField in
lemma seed_of_split (ho : χ.OpenKer) (hc : χ.Simple)
    {D : Type} [Field D] [NumberField D] [Algebra E D] [IsGalois E D]
    (d : D →+* ℂ) (hd : d.comp (algebraMap E D) = σ)
    (X : FRep D G) (h : (X.map d).Iso χ) :
    Nonempty (Seed σ χ) := by
  let B := IntermediateField.adjoin E (Set.range X.char)
  let i := algebraMap E B
  let tr (g) : B := ⟨X.char g, subset_adjoin _ _ ⟨g,rfl⟩⟩
  refine ⟨⟨ho,hc,B,D,i,algebraMap (↥B) D,
    (RingHom.isGalois_algebraMap ..).mpr inferInstance, d, hd, tr, ?_, X, rfl, h⟩⟩
  intro u v e h'
  let := (v.comp i).toAlgebra
  let U : B →ₐ[E] ℂ := {u with commutes' := DFunLike.congr_fun e}
  let V : B →ₐ[E] ℂ := {v with commutes' := fun _ => rfl}
  refine congrArg AlgHom.toRingHom (show U = V from adjoin_algHom_ext E ?_)
  rintro _ ⟨g,rfl⟩
  exact congrFun h' g

lemma seed (σ : E →+* ℂ) (ho : χ.OpenKer) (hc : χ.Simple) :
    Nonempty (Seed σ χ) := by
  obtain ⟨H, _, _, π, W, -, rfl⟩ := finite_factor ho
  let n := Nat.card H
  let D := CyclotomicField n E
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  have : IsGalois E D := IsCyclotomicExtension.isGalois {n} E D
  obtain ⟨ζ,hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot E D
    (Set.mem_singleton n) (NeZero.ne _)
  let := σ.toAlgebra
  let d : D →ₐ[E] ℂ := IsAlgClosed.lift
  obtain ⟨Y,h⟩ := FRep.exists_map_of_root d.toRingHom (fun _ : H => pow_card_eq_one') hζ W
  exact seed_of_split ho hc d.toRingHom (RingHom.ext d.commutes) (Y.comp π) (h.comp π)

namespace Seed

variable (s : Seed σ χ)

abbrev b := s.d.comp s.f

lemma char_eq : χ.char = s.b ∘ s.tr := by
  rw [← s.iso.char]
  ext g; rw [FRep.char_map,s.char]; rfl

lemma openX : s.X.OpenKer := by
  unfold FRep.OpenKer
  rw [← FRep.ker_map s.d]
  exact s.iso.openKer.mpr s.openχ

open scoped Classical in
lemma hom (u : s.B →+* ℂ) {m : ℕ} (A : FRep s.B G) (ho : A.OpenKer)
    (h : A.char = m • s.tr) (τ : FRep ℂ G) (ht : τ.Simple) :
    τ.homDim (A.map u) = if τ.char = u ∘ s.tr then m else 0 := by
  classical
  obtain ⟨a,e⟩ := View.match_embeddings Cardinal.mk_complex (View.small _) s.b u
  subst u
  let R := χ.map a.toRingHom
  have hr : R.Simple := s.simple.map _
  have e : a.toRingHom.comp s.b ∘ s.tr = R.char := by
    ext g; unfold R; rw [FRep.char_map,s.char_eq]; rfl
  have hi : (A.map (a.toRingHom.comp s.b)).Iso (R.copies m) := by
    refine ((semisimple (ho.map _)).iso_iff_char_eq (hr.semisimple.copies m)).mpr ?_
    rw [FRep.char_copies,← e]
    ext g; rw [FRep.char_map,h,Pi.smul_apply,Pi.smul_apply,map_nsmul]; rfl
  rw [FRep.Iso.homDim (.refl _) hi, FRep.homDim_copies_right,e,
    ← ht.semisimple.iso_iff_char_eq hr.semisimple]
  split
  · rename_i h
    rw [h.homDim (.refl _), hr.homDim_self, mul_one]
  · rename_i h
    rw [ht.homDim_zero hr h,mul_zero]

lemma mem_orbit (u : s.B →+* ℂ) (h : u.comp s.i = σ) :
    u ∘ s.tr ∈ orbit σ χ := by
  obtain ⟨a,e⟩ := View.match_embeddings Cardinal.mk_complex (View.small _) s.b u
  subst u
  refine ⟨a,fun x => ?_,by rw [s.char_eq]; rfl⟩
  have eq := DFunLike.congr_fun s.comp x
  exact (congrArg a eq.symm).trans (DFunLike.congr_fun h x)

lemma piece {m : ℕ} (A : FRep s.B G) (ho : A.OpenKer) (h : A.char = m • s.tr) :
    Piece σ χ m := by
  classical
  let := σ.toAlgebra
  let := s.i.toAlgebra
  refine ⟨A.restrictScalars E, by unfold FRep.OpenKer; rw [FRep.ker_restrictScalars]; exact ho,
    fun τ _ ht => ?_⟩
  change τ.homDim ((A.restrictScalars E).baseChange ℂ) = _
  rw [FRep.Iso.homDim (.refl _) (FRep.baseChange_restrictScalars _ _ _), FRep.homDim_pi_right]
  split
  · rename_i he
    obtain ⟨a,ha,e⟩ := he
    let v : s.B →ₐ[E] ℂ :=
      { a.toRingHom.comp s.b with
        commutes' := fun x => (congrArg a (DFunLike.congr_fun s.comp x)).trans (ha x) }
    have e' : τ.char = v.toRingHom ∘ s.tr := by rw [e,s.char_eq]; rfl
    rw [Finset.sum_eq_single v, s.hom _ A ho h _ ht, ite_eq_left e']
    · intro u _ hn
      rw [s.hom _ A ho h _ ht, ite_eq_right]
      intro eu
      apply hn
      have := s.separates _ _
        (RingHom.ext (fun x => (u.commutes x).trans (v.commutes x).symm))
        (eu.symm.trans e')
      exact AlgHom.ext (fun x => by have := DFunLike.congr_fun this x; exact this)
    · simp
  · rename_i he
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [s.hom _ A ho h _ ht, ite_eq_right]
    intro eu
    apply he
    rw [eu]
    exact s.mem_orbit _ (RingHom.ext u.commutes)

include s in
lemma zero : Piece σ χ 0 :=
  s.piece 0 FRep.openKer_zero (by simp)

lemma from_field {P : Type} [Field P] [NumberField P] (j : s.B →+* P)
    (U : FRep P G) (ho : U.OpenKer) (h : U.char = j ∘ s.tr) :
    Piece σ χ j.degree := by
  let := j.toAlgebra
  refine s.piece (U.restrictScalars s.B)
    (by unfold FRep.OpenKer; rw [FRep.ker_restrictScalars]; exact ho) ?_
  ext g; rw [FRep.char_restrictScalars,h]
  exact Algebra.trace_algebraMap _

end Seed

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
