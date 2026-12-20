module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.View
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutDetect
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances

/-!
# Sections via the Laurent lattice

If a meromorphic vector is vertical, its global numerator is divisible
by the denominator at each stalk, so it comes from an actual section.

Conversely, a section with zero expansion vanishes at the marks on the
stalk level by Krull intersection. That's impossible for a nonzero
section: its leading term along the thickness filtration is nonzero
in every stalk since D is integral.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}


open Scheme Jet ModSh

omit [IsAlgClosed k] in
lemma _root_.OAI.NumberTheory.Transcendence.ModSh.PowFlat.eval_ne_zero
    {X Y : Scheme.{0}} [IsIntegral Y] {M : X.Mod} {s : X.Raw} {L : X.Line}
    {i : Y ⟶ X} {N : Y.Mod} {u : Map i.map𝒪 M N}
    (hm : M.PowFlat s n) (hs : L.Reg s) (hi : i.IsHypersurface s)
    (hu : u.IsBC) (hn : N.VB) {e : M.Sections} (he : e ≠ 0) (y : Y) :
    e (i y) () ≠ 0 := by
  obtain ⟨a,h,_,h'⟩ := hm.leading hs hi hu hn he
  obtain ⟨m,eq,ne⟩ := h' y
  intro hz
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨v,rfl⟩ := (hm (i y) (show b+1+a=n by omega) m).mp (eq.symm.trans hz)
  exact ne ((hi.exact_stalk hu y _).mpr ⟨s (i y)^b • v, by simp only [pow_succ',mul_smul]⟩)

variable {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}

omit [IsAlgClosed k] in
private lemma at_mark_ne_zero (he : E.Neutral) (hn : 0 < n) (s : Mark d)
    {e : E.sheaf.Sections} (ne : e ≠ 0) : e (P.pointD hn s) () ≠ 0 := by
  let i : P.D 1 ⟶ P.D n := P.X.thickIncl P.F.x hn
  have eq : P.pointD hn s = i (P.pointD zero_lt_one s) := by
    apply (P.ι n).injective
    rw [P.ι_pointD, ← Scheme.Hom.comp_apply, thickIncl_ι, P.ι_pointD]
  rw [eq]
  have := P.surface.integral_D
  exact (he.vb.powFlat (P.F.reg_x.thick n) P.surface.x_regular).eval_ne_zero
    (P.F.reg_x.pull (P.ι n)) (P.F.reg_x.thickIncl_one hn) (he.isBC_pull i)
    (he.pull i).vb ne _

variable [ExpansionLaw]

open IsLocalRing

private lemma section_zero (he : E.Neutral) (e : E.sheaf.Sections)
    (hz : ∀ j, P.view E j (fun x ↦ e x ()) = 0) : e = 0 := by
  ext y
  by_cases ne : e = 0
  · rw [ne]
  have hn := P.pos_of_D y
  let s := (Side.Y, (⟨0, lt_of_lt_of_le (by decide) P.surface.two_le⟩ : Fin d))
  let x := P.pointD hn s
  have : IsLocallyNoetherian (P.D n) := LocallyOfFiniteType.isLocallyNoetherian (P.ι n)
  have : IsLocalRing ((P.D n).𝒪 x) := inferInstanceAs (IsLocalRing ((P.D n).Os x))
  have : IsNoetherianRing ((P.D n).𝒪 x) := inferInstanceAs (IsNoetherianRing ((P.D n).Os x))
  have hx : P.pole n x ∈ maximalIdeal ((P.D n).𝒪 x) :=
    Ideal.mul_mem_right _ _ (P.nonunit_pointD hn s)
  exfalso
  apply at_mark_ne_zero P he hn s ne
  have := (he.vb x).finite
  change e x () ∈ (⊥ : Submodule ((P.D n).𝒪 x) _)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal _) (Ideal.IsMaximal.ne_top inferInstance),
    Submodule.mem_iInf]
  intro j
  obtain ⟨w,hw⟩ := P.divisible_of_vertical he (j := j) (v := fun x ↦ e x ()) (by simp [hz])
  have ex : P.pole n x ^ j • w x = e x () := congrFun hw x
  rw [← ex]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hx j) Submodule.mem_top

lemma view_injective (he : E.Neutral) : Function.Injective (P.secExp E) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨e,ee⟩ := he.rep.lift_section s.prop
  have : e = 0 := section_zero P he e fun j ↦ (P.view_eq ..).mpr fun i ↦ by
    rw [Pi.zero_apply,mul_zero,ee]
    exact congrFun hs i
  subst e
  exact Subtype.ext (ee.symm.trans (map_zero _))

lemma view_range (he : E.Neutral) :
    LinearMap.range (P.secExp E) = P.mer E ⊓ vertical := by
  apply Submodule.ext; intro z
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨P.expn_mem_mer s.prop, mem_vertical.mpr fun i ↦ P.vert_expn _⟩
  · rintro ⟨mz,hz⟩
    obtain ⟨j,v,hv,rfl⟩ := (P.eventually_global_of_mer he mz).exists
    obtain ⟨w,rfl⟩ := P.divisible_of_vertical he hz
    have hw : E.sheaf.sheets.Global w :=
      Sheets.global_of_regAt fun x ↦ Sheets.regAt_reflect
        (fun _ h ↦ (P.poleMap _ j).good.regAt h)
        (Filter.Eventually.of_forall (P.poleMap_thin he.vb j).inj)
        (hv.regAt x)
    refine ⟨⟨_,he.rep.reg_iff.mpr hw⟩, ?_⟩
    rw [show P.view E j (P.denom n j • w) = P.view E 0 w from P.view_raise E 0 j w]
    exact ((P.view_eq ..).mpr fun i ↦ by rw [pow_zero,one_mul]; rfl).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
