module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Honest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathOps

/-!
# Forcing a path surjection by simplicity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common TruncPath Plate CategoryTheory
open scoped Common.Analytic TensorProduct

namespace Whole

open Function Cord Module

variable {X Y U : Cord meshQ}

/-- Pure odd rational object can't be a line. -/
theorem not_line (hx : X.Honest) (k : ℤ)
    (full : X.hodge.W (2*k-1) = ⊤) (zero : X.hodge.W (2*k-1-1) = ⊥) :
    finrank ℚ X.space ≠ 1 := by
  intro h
  have dim : finrank ℂ (ℂ ⊗[ℚ] X.space) = 1 := finrank_baseChange.trans h
  have : Nontrivial (ℂ ⊗[ℚ] X.space) := (finrank_pos_iff (R:=ℂ)).mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : ℂ ⊗[ℚ] X.space)
  have bar : ExtQ.changeV (starRingEnd ℂ) v ≠ 0 := by
    rw [← map_zero (ExtQ.changeV (starRingEnd ℂ) (V := X.space))]
    exact (ExtQ.changeV_injective _).ne hv
  have s := hx.mh.good.opp (2*k-1) k
  have d := hx.mh.good.sep (2*k-1) k
  simp only [full,zero,show 2*k-1+1-k=k by omega,top_inf_eq,sup_bot_eq,
    bot_sup_eq,inf_top_eq] at s d
  by_cases f : X.hodge.F k = ⊤
  · exact bar (d ⟨by rw [f]; trivial,hx.bar.f k (by rw [f]; trivial)⟩)
  have z : X.hodge.F k = ⊥ := Submodule.finrank_eq_zero.mp (by
    have := Submodule.finrank_lt f
    omega)
  rw [z, bot_sup_eq] at s
  exact bar (d ⟨hx.bar.g k (s trivial), s trivial⟩)

def Simple (X : Cord meshQ) := ∀ p, X.StableQ p → p = ⊥ ∨ p = ⊤

theorem simple_of_two (hx : X.Honest) (dim : finrank ℚ X.space = 2)
    (k : ℤ) (full : X.hodge.W (2*k-1) = ⊤) (zero : X.hodge.W (2*k-1-1) = ⊥) :
    Simple X := by
  intro p hp
  let Y := X.subQ p hp
  have hy : Y.Honest := hx.sub hp
  have hom : Y.HomQ X p.subtype := hp.subtype
  have mono := (BC.injective_bc ℂ).mpr p.subtype_injective
  have ww := (((hom.filtered hy.mh hx.mh).strict hy.mh.good hx.mh.good).reflects mono).w
  have ne : finrank ℚ p ≠ 1 := not_line hy k
    (top_unique fun v _ => (ww _ _).mp (by rw [full]; trivial))
    (bot_unique fun v hv => mono (by
      rw [map_zero]
      exact Set.mem_singleton_iff.mp (show _ ∈ (⊥ : Submodule ℂ _) from
        zero ▸ ((ww _ _).mpr hv))))
  refine or_iff_not_imp_right.mpr fun pn => Submodule.finrank_eq_zero.mp ?_
  have := Submodule.finrank_lt pn
  omega

theorem descend {f g}
    (hf : X.HomQ Y f) (onto : Surjective f)
    (hg : X.HomQ U g) (van : ∀ x, f x = 0 → g x = 0) :
    ∃ c, Y.HomQ U c ∧ ∀ x, c (f x) = g x := by
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have e (x) : (g ∘ₗ s) (f x) = g x := by
    rw [LinearMap.comp_apply,← sub_eq_zero, ← map_sub]
    apply van
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  exact ⟨_,hf.of_surjective (fun _ => onto) (hg.congr_apply fun _ x => (e x).symm),e⟩

theorem dichotomy (hx : Simple X) {i p} (h : X.SeqQ U (unit meshQ) i p)
    {t} (ht : Y.HomQ U t) (onto : Surjective (p ∘ₗ t)) :
    Surjective t ∨ ∀ y, p (t y) = 0 → t y = 0 := by
  let M := t.range.comap i
  rcases hx M (ht.range.comap h.left) with k|k
  · right
    intro y e
    obtain ⟨x,hx⟩ := (h.ex () (t y)).mp e
    have : x ∈ M := ⟨y,hx.symm⟩
    rw [k, Submodule.mem_bot] at this
    rw [← hx,this,map_zero]
  · left
    intro u
    obtain ⟨y,h1⟩ := onto (p u)
    obtain ⟨x,hx⟩ := (h.ex () (u - t y)).mp (by
      rw [map_sub, ← LinearMap.comp_apply, h1, sub_self])
    have : x ∈ M := by rw [k]; trivial
    obtain ⟨z,hz⟩ := this
    exact ⟨z+y, by rw [map_add,hz,hx,sub_add_cancel]⟩

theorem aug_surj (C : QP ℚ) [C.AffCurve] (x y : C.Seat) (d : ℕ) :
    Surjective (aug : (C.pathQ d x y).space →ₗ[ℚ] ℚ) := by
  let b := arch (placeQ ())
  have : PathConnectedSpace (C.pt b) := curve_pathConnected C.space b
  let a : Arc (x.tip b) (y.tip b) := .mk (PathConnectedSpace.somePath ..)
  intro r
  exact ⟨r • cls ℚ d a, by rw [map_smul, aug_cls, smul_eq_mul, mul_one]⟩

/-- Path presentation for split extension, at exact indicated depth.
Endpoints required distinct if `apart`. -/
def Sings (X : Cord meshQ) (d : ℕ) (apart : Prop) : Prop :=
  ∃ (C : QP ℚ) (_c : C.AffCurve) (x y : C.Seat),
    (apart → x ≠ y) ∧ ∃ f, (C.pathQ d x y).HomQ X f ∧
      ∀ v r, ∃ w, f w = v ∧ aug w = r

theorem present_split {i p} (h : X.SeqQ U (unit meshQ) i p)
    {s} (hs : (unit meshQ).HomQ U s) (sec : ∀ v, p (s v) = v)
    {n} (hb : Sings X n True) :
    ∃ S : Ticket U p n, Surjective S.t := by
  obtain ⟨C,curve,x,y,apart,f,hf,top⟩ := hb
  let a : (C.pathQ n x y).space →ₗ[ℚ] (unit meshQ).space := aug
  have ha : (C.pathQ n x y).HomQ (unit meshQ) a := C.path_aug placeQ n x y
  let t := i ∘ₗ f + s ∘ₗ a
  have ht : (C.pathQ n x y).HomQ U t := (h.left.comp hf).add (hs.comp ha)
  have lift z : p (t z) = a z := by
    dsimp [t]
    rw [map_add,sec,h.zero (),zero_add]
  refine ⟨⟨C,x,y,apart trivial,t,ht,lift⟩,show Surjective t from ?_⟩
  intro u
  obtain ⟨v,e⟩ := (h.ex () (u - s (p u))).mp (by rw [map_sub,sec,sub_self])
  obtain ⟨w,wv,(wu : a w = p u)⟩ := top v (p u)
  exact ⟨w,by dsimp [t]; rw [wv,wu,e,sub_add_cancel]⟩

theorem raise (hx : Simple X) {n}
    {i p} (h : X.SeqQ U (unit meshQ) i p) {d} (T : Ticket U p d)
    (hb : Sings X n True) :
    ∃ d, ∃ S : Ticket U p d, Surjective S.t := by
  have onto : Surjective (p ∘ₗ T.t) := by
    rw [show p ∘ₗ T.t = aug from LinearMap.ext T.lift]
    exact aug_surj T.X T.x T.y d
  rcases dichotomy hx h T.hom onto with ht|hv
  · exact ⟨_,T,ht⟩
  obtain ⟨s,hs,es⟩ := descend (h.right.comp T.hom) onto T.hom hv
  have sec (v) : p (s v) = v := by
    obtain ⟨y,rfl⟩ := onto v
    rw [es,LinearMap.comp_apply]
  exact ⟨_,present_split h hs sec hb⟩

end Whole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
