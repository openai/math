module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Begins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HodgeWick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PolarisSail


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Pool

open P3.Raw (Sheet)

variable {C : Context} (P : Pool C) {Y : Primary} (m : Marking Y)

open Log

theorem wickCol_eq_iff (x : Y.obj.ι → ℂ) :
    P.wickCol m = (Sheet.flame C).hom.real ≫ P.cCol Y x ≫ (P.projJ Y).real ↔ Hol.Begins m x := by
  let r := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange C.R.W.archAQ
  have t : (P.projJ Y).real ≫ (P.mapJ m.ι).real =
      (P.mapD m.ι).real ≫ (P.projJ m.E).real := by
    have := congrArg r.map (P.projJ_mapJ m.ι)
    rwa [r.map_comp, r.map_comp] at this
  suffices h : Hol.adjust m x ∈ m.E.obj.archFil ↔ Hol.Begins m x by
    have := P.isIso_mark_mapJ_real m
    rw [← h, P.arch_mem, Hol.adjust, cCol_sub, Preadditive.sub_comp, sub_eq_zero]
    rw [← cancel_mono (P.mapJ m.ι).real, wickCol_mapJ, Category.assoc, cancel_epi,
      Category.assoc, t, ← Category.assoc (P.cCol Y x), cCol_mapD]
    rfl
  refine ⟨fun h => ⟨_, m.E.forecast_in C, h⟩, ?_⟩
  rintro ⟨F, h, hx⟩
  rwa [h.eq_in C m.E] at hx

/-- In particular, when building positive markings. -/
theorem wickCol_eq_of_begins {x : Y.obj.ι → ℂ} (hx : Hol.Begins m x) :
    P.wickCol m = (Sheet.flame C).hom.real ≫ P.cCol Y x ≫ (P.projJ Y).real :=
  (P.wickCol_eq_iff m x).mpr hx

end BSD.P4.Pool

end OAI.NumberTheory.BirchSwinnertonDyer
