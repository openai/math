module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Nuclear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Taylor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Model


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P3.ArcCat
open TopologicalSpace Vol Germ Germ.Impl

variable {S : Probe} [S.Saturated] {U : Opens ℂ} {g : ℂ → ℂ}

variable {V : Opens ℂ} {X Y : Ban ℂ S}

def pullRaw (hm : Set.MapsTo g U V) (t : Raw V X Y) : Raw U X Y :=
  fun z => substTaylor g z (t ⟨g z,hm z.property⟩)

variable {A B : ArcCat V S} {f : A ⟶ B}

lemma Fits.pullRaw {t : Raw V X Y} (ht : Fits t)
    (hg : AnalyticOnNhd ℂ g U) (hm : Set.MapsTo g U V) : Fits (pullRaw hm t) := by
  have h : Column ht.hom := ht
  obtain ⟨m,-⟩ := h.covered.model
  have e : t = m.raw := congrArg Hom.raw (h.eq_arc m)
  have eq : (m.comp hg hm).raw = ArcCat.pullRaw hm m.raw := funext (m.raw_comp hg hm)
  rw [e,← eq]
  exact (m.comp hg hm).fits

lemma Generated.pullRaw {t : Raw V X Y} (ht : Generated t)
    (hg : AnalyticOnNhd ℂ g U) (hm : Set.MapsTo g U V) : Generated (pullRaw hm t) := by
  induction ht with
  | column ht => exact .column (ht.pullRaw hg hm)
  | add _ _ ht hu =>
    convert ht.add hu using 1
    exact funext fun _ => substTaylor_add ..
  | comp _ _ ht hu =>
    convert ht.comp hu using 1
    exact funext fun z => substTaylor_comp (hg _ z.property) _ _

section
variable (hg : AnalyticOnNhd ℂ g U) (hm : Set.MapsTo g U V)

/-- Substitute an analytic scalar parameter. -/
@[instance_reducible]
def pull' (hg : AnalyticOnNhd ℂ g U) (hm : Set.MapsTo g U V) : ArcCat V S ⥤ ArcCat U S where
  obj A := of A.base
  map f := ⟨_,f.generated.pullRaw hg hm⟩
  map_id A := ext (funext fun _ => substTaylor_const _ _ (𝟙 A.base))
  map_comp _ _ := ext (funext fun z => substTaylor_comp (hg _ z.property) ..)

instance : (pull' (S := S) hg hm).Additive where
  map_add := ext (funext fun _ => substTaylor_add ..)

lemma pull_raw (f : A ⟶ B) (z : U) :
    ((pull' hg hm).map f).raw z =
      substTaylor g z.val (f.raw ⟨g z.val,hm z.property⟩) := rfl

lemma pull_coeff (f : A ⟶ B) (z : U) (n : ℕ) :
    ((pull' hg hm).map f).raw z n =
      ∑ k ∈ Finset.range (n+1),
        tcoef g z.val k n • f.raw ⟨g z.val,hm z.property⟩ k := rfl

lemma eval_pull (f : A ⟶ B) (z : ℂ) (hz : z ∈ U) :
    (eval z hz).map ((pull' hg hm).map f) = (eval (g z) (hm hz)).map f :=
  substTaylor_zero ..

lemma value_pull (f : A ⟶ B) (z : ℂ) (hz : z ∈ U) :
    value ((pull' hg hm).map f) z = value f (g z) := by
  rw [value_mem _ hz,eval_pull]
  exact (value_mem _ _).symm

lemma pull_const (u : X ⟶ Y) :
    (pull' hg hm).map ((const V).map u) = (const U).map u :=
  ext (funext fun _ => substTaylor_const ..)

end

theorem Column.pull (hf : Column f) (hg : AnalyticOnNhd ℂ g U)
    (hm : Set.MapsTo g U V) :
    Column ((pull' hg hm).map f) := hf.fits.pullRaw hg hm

theorem NColumn.pull (hf : NColumn f) (hg : AnalyticOnNhd ℂ g U)
    (hm : Set.MapsTo g U V) :
    NColumn ((pull' hg hm).map f) := by
  obtain ⟨k,hk,he⟩ := (hf.warm.comp hg hm).exists_arc
  have e : (pull' hg hm).map f = k := by
    refine (hf.column.pull hg hm).ext hk.column fun z hz => ?_
    rw [← value_mem,← value_mem,value_pull _ _ _ _ hz]
    exact (he hz).symm
  rw [e]
  exact hk

/-- Convenience abbreviation for the case of families on the plane. -/
abbrev pull (hg : AnalyticOnNhd ℂ g U) : ArcCat ⊤ S ⥤ ArcCat U S :=
  pull' hg (fun _ _ => trivial)

end BSD.P3.ArcCat

end OAI.NumberTheory.BirchSwinnertonDyer
