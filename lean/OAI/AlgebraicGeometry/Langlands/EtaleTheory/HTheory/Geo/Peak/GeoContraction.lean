module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.Peak.GeoTip
import OAI.NumberTheory.Langlands.GrassChart

/-! # Contraction at a vertex -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

namespace Peak

open NumberTheory.Langlands
open QC
variable {U : Space ℤ} {A : CommAlgCat.{0} ℤ}

variable (M : QC U)
abbrev X := ProjB M
abbrev Hx := ProjB.O1 M
abbrev projX : X M ⟶ U := Grass.π M 1
abbrev Tower := Head (Hx M).sheaf
abbrev base : Tower M ⟶ X M := down _

abbrev g : (QC.pull (projX M)).obj (Plus M) ⟶ Plus (Hx M).sheaf :=
  prodHom (Grass.q M 1) (𝟙 (unit _))

lemma sg : Surjective (g M) := by
  rintro A x ⟨n, a⟩
  obtain ⟨m, rfl⟩ := Grass.surjective_q M 1 x n
  exact ⟨(m, a), rfl⟩

def contract : Tower M ⟶ Head M :=
  Grass.pre 1 (sg M) ≫ Grass.pullback _ _ 1

lemma compat : contract M ≫ down M = base M ≫ projX M := rfl

lemma line : Pic.pull (contract M) (H M).cls = (H (Hx M).sheaf).cls :=
  Line.cls_eq (Grass.preIso 1 (sg M))

variable {M}
lemma kernel (z : Tower M A) :
    ((contract M).app z).pt.kernel = z.pt.kernel.comap ((g M).appL z.base) :=
  Grass.kernel_pre_app (sg M) z

lemma null_contract (z : Tower M A) : Null ((contract M).app z) ↔ Null z := by
  constructor
  · intro h n
    obtain ⟨m, rfl⟩ := Grass.surjective_q M 1 z.base n
    specialize h m
    rw [kernel] at h
    exact h
  · intro h m
    rw [kernel]
    exact h _

variable (M)

lemma comm : v (Hx M).sheaf ≫ contract M = projX M ≫ v M := by
  refine Space.hom_ext fun A x => ?_
  exact (of_null ((null_contract _).mpr (v_null x))).symm

lemma sq : IsPullback (v (Hx M).sheaf) (projX M) (contract M) (v M) := by
  apply isPullback_of_app (comm M)
  · exact fun _ _ _ h _ => congrArg Grass.Point.base h
  · intro A z u h
    have hn : Null z := (null_contract z).mp (by rw [h]; exact v_null u)
    exact ⟨z.base, of_null hn, congrArg Grass.Point.base h⟩

variable {M}
abbrev Good (y : Head M A) := Function.Surjective ((first M).appL y)

set_option backward.isDefEq.respectTransparency.types false in
def recover (y : Head M A) (h : Good y) : X M A :=
  ⟨y.base, ((first M).appL y).ker,
    ((H M).isLine y).equiv (((first M).appL y).quotKerEquivOfSurjective h).symm⟩

lemma recover_base (z : Tower M A) (h : Good ((contract M).app z)) :
    z.base = recover ((contract M).app z) h := by
  apply congrArg (Grass.Point.mk z.base.base)
  apply QuotientPoint.eq_of_le
  rw [← Grass.ker_q]
  intro m (e : (Grass.q M 1).app z.base m = 0)
  change (m, 0) ∈ ((Grass.q _ 1).appL ((contract M).app z)).ker
  rw [Grass.ker_q, kernel]
  change ((Grass.q M 1).app z.base m, 0) ∈ z.pt.kernel
  rw [e]
  exact zero_mem _

lemma hits (y : Head M A) (h : Good y) : ∃ z, (contract M).app z = y := by
  let x := recover y h
  have e : ((g M).appL x).ker ≤ y.pt.kernel := by
    rintro ⟨m, a⟩ h
    change ((Grass.q M 1).app x m, a) = (0, 0) at h
    obtain ⟨e, rfl⟩ := Prod.mk.inj h
    have he : m ∈ ((Grass.q M 1).appL x).ker := e
    rw [Grass.ker_q] at he
    rw [← Grass.ker_q]
    exact he
  obtain ⟨z, hz⟩ := (Grass.mem_range_pre (r := 1) (sg M) ⟨x, y.pt⟩).mpr e
  exact ⟨z, congrArg (Grass.pullback (projX M) (Plus M) 1).app hz⟩

lemma unique (y : Head M A) (h : Good y) {z z' : Tower M A}
    (hz : (contract M).app z = y) (hz' : (contract M).app z' = y) :
    z = z' := by
  apply Grass.pre_injective (sg M)
  refine (Grass.isPullback (projX M) (Plus M) 1).app_ext (hz.trans hz'.symm) ?_
  have r (w : Tower M A) (e : (contract M).app w = y) : w.base = recover y h := by
    clear hz hz'
    subst y
    exact recover_base w h
  exact (r z hz).trans (r z' hz').symm

lemma isoOver (M : QC U) : IsoOver (contract M) (ideal M).good := by
  intro W f hf
  have h {A} (x : W A) : Good (f.app x) :=
    surjective _ fun p => hf ⟨Space.point x p, rfl⟩
  choose l hl using fun {A} (x : W A) => hits _ (h x)
  refine ⟨⟨l, ?_⟩, Space.hom_ext @hl, fun j hj =>
    Space.hom_ext fun A x => unique _ (h x) (congrArg (·.app x) hj) (hl x)⟩
  intro A B a x
  refine unique _ (h _) (hl _) ?_
  rw [Space.Hom.naturality, hl, Space.Hom.naturality]

end Peak
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
