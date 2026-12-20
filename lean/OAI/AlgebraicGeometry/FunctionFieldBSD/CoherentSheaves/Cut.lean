module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutPush
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
public import OAI.NumberTheory.Transcendence.Geo.QC.Finite
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Cutting a module

Use `hi : i.IsHypersurface s` to express that `i` realizes the vanishing scheme
of `s`. Typically `hs : L.Reg s`, where `L` is a line bundle. The Cartier
condition is `hn : ∀ x, s x ∈ nonZeroDivisors _`.

Given `u` exhibiting restriction of `M` to this hypersurface
(`hu : u.IsBC`), `hi.shortExact_cut hs hreg hu` under regularity of `s` on
`M` gives the usual short exact sequence. No coherence needed.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence ModSh
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {L : LineBundle R} {s : R.Raw} (M : ModSh R)

/-- Multiplication as a map out of an inverse twist. -/
def cutMul (hs : L.Reg s) : (M.twist L⁻¹).Hom M where
  stalk x := s x • (LinearMap.id : M x →ₗ[R x] M x)
  good := Sheets.map_of_regAt fun x m h => by
    have := TwRegAt.smul (M := M) (K := L⁻¹) h (hs x)
    rw [mul_inv_cancel, twRegAt_one] at this
    exact this

theorem cutMul_apply (hs : L.Reg s) (x : X) (v : M x) :
    M.cutMul hs x v = s x • v := rfl

lemma VB.isSMulRegular {M : ModSh R} (h : M.VB) {x : X} {a : R x} (ha : a ∈ (R x)⁰) :
    IsSMulRegular (M x) a := by
  have := (h x).free
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors ha

end OAI.NumberTheory.Transcendence.ModSh

namespace AlgebraicGeometry.Scheme.Hom.IsHypersurface

variable {X Y : Scheme.{0}} {i : Y ⟶ X} {s : X.Raw} (hi : i.IsHypersurface s)
  {L : X.Line} {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
  {u : ModSh.Map i.map𝒪 M N}

include hi

lemma exact_transpose (hu : u.IsBC) (x : X) :
    Exact (fun m : M x => s x • m) (u.transpose x) := by
  have := hi.closed
  intro m
  rw [← LinearMap.mem_ker, hu.ker_transpose_closed x, hi.stalk,
    Submodule.ideal_span_singleton_smul]
  change (∃ n ∈ (⊤ : Submodule (X.Os x) (M x)), s x • n = m) ↔ ∃ n, s x • n = m
  simp

lemma shortExact_cut (hs : L.Reg s) (hreg : ∀ x : X, IsSMulRegular (M x) (s x))
    (hu : u.IsBC) :
    ModSh.ShortExact (M.cutMul hs) u.transpose := by
  have := hi.closed
  exact ⟨hreg, hi.exact_transpose hu, hu.surjective_transpose_closed⟩

lemma shortExact_cut_vb (hs : L.Reg s) (hn : ∀ x, s x ∈ nonZeroDivisors _)
    (h : M.VB) (hu : u.IsBC) :
    ModSh.ShortExact (M.cutMul hs) u.transpose :=
  hi.shortExact_cut hs (fun x => h.isSMulRegular (hn x)) hu

lemma shortExact_cut' (hs : L.Reg s) (hreg : ∀ x : X, IsSMulRegular (M x) (s x))
    {u : ModSh.Map i.map𝒪 (M.twist L) N} (hu : u.IsBC) :
    ModSh.ShortExact (M.smulMap s hs) u.transpose := by
  have := hi.closed
  exact ⟨hreg, hi.exact_transpose hu, hu.surjective_transpose_closed⟩

end AlgebraicGeometry.Scheme.Hom.IsHypersurface

namespace OAI.NumberTheory.Transcendence.ModSh

/-! ## Cohomology helpers -/

namespace Map

variable {S T : Site} {f : Geom T S} {R : RingSh S} {P : RingSh T}
  {φ : RingSh.Map f R P} {M : ModSh R} {N : ModSh P}
  (u : Map φ M N)

lemma transpose_H (q : ℤ) :
    ((φ.counitMod N).H q).comp (u.transpose.H q) = u.H q := by
  have e : (φ.counitMod N).precomp u.transpose = u := by
    ext; exact u.counitMod_transpose ..
  rw [← precomp_H, e]

lemma injective_sections_of_H (h : Function.Injective (u.H 0)) :
    Function.Injective u.sections := by
  intro x y he
  exact M.hZero.injective (h ((u.H_hZero x).trans ((congrArg N.hZero he).trans
    (u.H_hZero y).symm)))

lemma surjective_sections_of_H (h : Function.Surjective (u.H 0)) :
    Function.Surjective u.sections := by
  intro y
  obtain ⟨x, hx⟩ := h (N.hZero y)
  obtain ⟨x, rfl⟩ := M.hZero.surjective x
  exact ⟨x, N.hZero.injective ((u.H_hZero x).symm.trans hx)⟩

end Map

section
variable {X Y : Scheme.{0}} {i : Y ⟶ X} [IsClosedImmersion i]
  {M' M : ModSh X.𝒪} {N : ModSh Y.𝒪}
  {a : M'.Hom M} {u : ModSh.Map i.map𝒪 M N}

lemma bijective_counit_H_closed (q : ℤ) :
    Bijective ((i.map𝒪.counitMod N).H q) :=
  (i.map𝒪.isPush_counitMod N).bijective_H_closed i.isClosedEmbedding q

namespace ShortExact
variable (s : ShortExact a u.transpose)
include s

lemma exact_closed_H (q : ℤ) : Exact (a.H q) (u.H q) := by
  intro x
  rw [← u.transpose_H, AddMonoidHom.comp_apply,
    map_eq_zero_iff _ (bijective_counit_H_closed q).1]
  exact s.les.mid q x

lemma injective_closed_H (q : ℤ) (h : Subsingleton (M'.H q)) :
    Function.Injective (u.H q) :=
  Cx.inj_of_exact_zero (s.exact_closed_H q) h

lemma surjective_closed_H (q : ℤ) (h : Subsingleton (M'.H (q+1))) :
    Function.Surjective (u.H q) := by
  rw [← u.transpose_H]
  have hb := (bijective_counit_H_closed (i := i) (N := N) q).2
  have hu := Cx.surj_of_exact_zero (s.les.right (i := q) rfl) h
  intro y
  obtain ⟨w, rfl⟩ := hb y
  obtain ⟨z, rfl⟩ := hu w
  exact ⟨z, rfl⟩

lemma injective_closed_sections (h : Subsingleton (M'.H 0)) :
    Function.Injective u.sections :=
  u.injective_sections_of_H (s.injective_closed_H 0 h)

lemma surjective_closed_sections (h : Subsingleton (M'.H 1)) :
    Function.Surjective u.sections :=
  u.surjective_sections_of_H (s.surjective_closed_H 0 h)

end ShortExact
end

end OAI.NumberTheory.Transcendence.ModSh
