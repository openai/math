module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Controlled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.IsForm.SliceDensity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OverBan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Ports P3 P3.Vol

open SharedCat CoeffMod

/-- A lattice, with its discrete realization exhibited by an exact functor. -/
structure Shell (P : Probe.{0}) where
  X : Lat P
  F : ModuleCat.{0} ℤ ⥤ P.RAb
  add : F.Additive
  left : PreservesFiniteLimits F
  right : PreservesFiniteColimits F
  e : X.disc ≅ F.obj EW.Z

namespace Shell

attribute [instance] add left right
variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} (K D : Shell P) (q : B.Privacy)

omit [P.Saturated] in
theorem modulus (m : ℕ) {Y} (f : K.F.obj EW.Z ⟶ Y) :
    m • f = 0 ↔ ∃ g, K.F.map (toCyc m) ≫ g = f := by
  rw [← mk_adicIso]
  refine ⟨fun h => ⟨(adicIso _ _).inv ≫ Adic.Red.desc m f h,
    by rw [Category.assoc, Iso.hom_inv_id_assoc, Adic.Red.mk_desc]⟩, ?_⟩
  rintro ⟨g, rfl⟩
  rw [Category.assoc, ← Preadditive.nsmul_comp, Adic.nsmul_mk, zero_comp]

theorem separates (p : Nat.Primes) {Y} (f g : Y ⟶ K.F.obj EW.Z)
    (h : ∀ n : ℕ, f ≫ K.F.map (toCyc ((p : ℕ)^n)) = g ≫ K.F.map (toCyc ((p : ℕ)^n))) :
    f = g := by
  apply ((K.X.separated p).of_mono K.e.inv).hom_ext
  intro n
  rw [← cancel_mono (adicIso K.F _).hom, Category.assoc, Category.assoc, mk_adicIso,
    h n]

theorem spans {Y} (f g : K.X.arch ⟶ Y)
    (h : (K.e.inv ≫ K.X.incl) ≫ f.hom = (K.e.inv ≫ K.X.incl) ≫ g.hom) : f = g := by
  rw [Category.assoc, Category.assoc, cancel_epi] at h
  have H : K.X.incl ≫ (f-g).hom = 0 := by
    change K.X.incl ≫ (f.hom-g.hom) = 0
    rw [Preadditive.comp_sub, h, sub_self]
  apply sub_eq_zero.mp
  apply Ban.over_injective P.k.term
  change (f-g).over P.k.term = 0
  apply K.X.isForm.slice_zero
  change (P.over _).map _ ≫ (P.over _).map _ = _
  rw [← Functor.map_comp, H, Functor.map_zero]

theorem finite : K.X.arch.rank ≠ ⊤ := K.X.finite.rank_ne_top

abbrev grain : Grain (gBoard q ℝ) where
  arch := K.X.arch
  disc := K.F.obj EW.Z
  incl := K.e.inv ≫ K.X.incl
  mono := inferInstance
  spans := K.spans
  finite := K.finite
  red p n := K.F.obj (cyc ((p : ℕ)^n))
  reduce _ _ := K.F.map (toCyc _)
  epi _ _ := inferInstance
  modulus _ _ := K.modulus _
  cut _ _ _ h := K.F.map (CoeffMod.cast (pow_dvd_pow _ h))
  reduce_cut _ _ _ h := by rw [← Functor.map_comp, toCyc_cast]
  separates := K.separates

abbrev map (t : K.F ⟶ D.F) (f : K.X ⟶ D.X) (i : f.Integral)
    (h : f.disc i ≫ D.e.hom = K.e.hom ≫ t.app EW.Z) :
    (K.grain q).Map (D.grain q) where
  arch := f.arch
  disc := t.app _
  red _ _ := t.app _
  square := by
    change _ ≫ D.e.inv ≫ D.X.incl = (K.e.inv ≫ K.X.incl) ≫ f.arch.hom
    rw [← cancel_epi K.e.hom, ← Category.assoc, ← h, Category.assoc,
      D.e.hom_inv_id_assoc, Category.assoc, K.e.hom_inv_id_assoc, Lat.Hom.disc_incl]
  natural _ _ := t.naturality _ |>.symm

end Shell

open Log

variable (C : Context)

abbrev stone (d : C.R.Rect) : Shell C.R.sat where
  X := C.R.V d
  F := C.R.label d
  e := .refl _
  add := inferInstance
  left := inferInstance
  right := inferInstance

abbrev sift (X : Raw C.R.A) : Shell C.R.sat where
  X := C.R.evalLat.obj X
  F := C.R.eval.flip.obj X
  e := C.R.discIso X
  add := inferInstance
  left := inferInstance
  right := inferInstance

/-- The slot lattice. -/
abbrev sand (X : Raw C.R.A) : Grain (board C ℝ) :=
  (sift C X).grain C.R.q.up

/-- Unit integer label lattice. -/
abbrev sandstone : Grain (board C ℝ) :=
  (stone C .base).grain C.R.q.up

variable {X Y : Raw C.R.A}

abbrev dust (f : X ⟶ Y) : (sand C X).Map (sand C Y) :=
  Shell.map _ _ _ (C.R.eval.flip.map f) (C.R.evalLat.map f)
    (C.R.integral_evalLat f) (C.R.discIso_natural f)

lemma dust_zero_arch : (dust C (0 : X ⟶ Y)).arch = 0 :=
  congrArg Lat.Hom.arch (C.R.evalLat.map_zero X Y)

lemma dust_zero_disc : (dust C (0 : X ⟶ Y)).disc = 0 :=
  (C.R.eval.obj EW.Z).map_zero X Y

lemma dust_zero_red (p n) : (dust C (0 : X ⟶ Y)).red p n = 0 :=
  (C.R.eval.obj _).map_zero X Y

open Probe RAb _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

section Rounding
variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} (q : B.Privacy) (K : Shell P)

lemma Shell.rounds {r : ℝ} {U} {x : K.X.arch.obj U}
    (hx : (K.X.L + K.X.arch.ball r) x) :
    Loc (fun a => (K.grain q).Rounds r (K.X.arch.obj.res a x)) := by
  refine ((Part.add_apply ..).mp hx).bind ?_
  rintro V a ⟨y, z, hy, hz, e⟩
  refine (Lat.L_iff.mp hy).mono ?_
  rintro W b ⟨d, hd⟩
  refine ⟨K.e.hom d, ?_⟩
  change K.X.arch.ball r (K.X.arch.obj.res (b ≫ a) x - K.X.incl (K.e.inv (K.e.hom d)))
  rw [iso_inv_hom, hd, Pre.res_comp, ← e, PreAb.res_add, add_sub_cancel_left]
  exact (K.X.arch.ball r).res b hz

private lemma Shell.round_cost (r : ℝ) {U} (x : K.X.arch.obj U) :
    cost (fun a => (K.grain q).Rounds r (K.X.arch.obj.res a x)) ≤ K.X.ccost r := by
  refine le_trans cost_loc ((cost_mono ?_).trans
    (cost_le_h (K.X.L + K.X.arch.ball r) (Part.top_apply x)))
  intro V a ha
  exact (K.rounds q ha).mono fun b h => by rw [Pre.res_comp]; exact h

private lemma gentle_of_controlled {I : Type} (K : I → Shell P) (d : I → ℤ)
    (h : Lat.Controlled (fun i => ell (d i)) (fun i => (K i).X)) :
    Grain.Gentle (fun i => (K i).grain q) d := by
  obtain ⟨Q, h⟩ := h
  obtain ⟨n, hn⟩ := Q.power
  refine ⟨n, fun i t ht hd _ x => ((K i).round_cost q _ x).trans ?_⟩
  have hh : |ell (d i)| ≤ t := by rw [abs_of_nonneg (ell_nonneg _)]; exact hd
  refine ((K i).X.ccost_anti ?_).trans (h t ht i hh).2
  exact Real.exp_le_exp.mpr (hn t (zero_le_one.trans ht))
end Rounding

theorem sand_gentle {I : Type} (X : I → Raw C.R.A) (d : I → ℤ)
    (h : C.R.plot.Good (Budget.basic (fun i => ell (d i))) (fun i => (X i).proj)) :
    Grain.Gentle (fun i => sand C (X i)) d :=
  gentle_of_controlled C.R.q.up (fun i => sift C (X i)) d
    (Lat.controlled_evalRaw_basic C.R.W_isControlled h)

theorem sand_layered {I : Type} (X : I → Raw C.R.A) (d : I → ℤ)
    (h : C.R.plot.Good (Budget.basic (fun i => ell (d i))) (fun i => (X i).proj)) :
    Grain.Layered (fun i => sand C (X i)) (sandstone C) d := by
  let a (i : I) (j : (X i).shape) : (sand C (X i)).Map (sandstone C) :=
    Shell.map _ _ _ (C.R.evalProj _ j) (Lat.evalProj C.R.W.actA (X i) j)
      (Lat.integral_evalProj ..)
      ((Category.comp_id _).trans (C.R.discIso_proj j).symm)
  let b (i : I) (j : (X i).shape) : (sandstone C).Map (sand C (X i)) :=
    Shell.map _ _ _ (C.R.evalIncl _ j) (Lat.evalIncl C.R.W.actA (X i) j)
      (Lat.integral_evalIncl_of_integral _ C.R.W.integral_actA _ _)
      ((C.R.incl_discIso j).trans (Category.id_comp _).symm)
  refine ⟨_, fun _ => inferInstance, a, b, slowOver_iff.mpr ?_, (weigh_iff C).mpr ?_,
    fun i => ⟨(Ban.rawFrame (Lat.archAct C.R.W.actA) (X i)).total,
      fun r _ _ => Ban.evalRaw_mem_ball (Lat.archAct C.R.W.actA) _ r⟩⟩
  · simpa [lg, ell, Budget.Fits, ScaledModerate, Moderate, Budget.basic] using h.row
  · exact (Lat.ScaledTame.basic_iff.mp (Lat.scaledTame_evalIncl
      (ρ := C.R.W.actA) (X := fun k : Σ i, (X i).shape => X k.1)
      (fun k => k.2) (h.reindex Sigma.fst .rfl))).weight

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
