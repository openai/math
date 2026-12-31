module

public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.GeoFrobenius
import OAI.NumberTheory.Langlands.TateBasic

/-! WD wrappers on global representations. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Function Module WeilDegree LocalWeil

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y Z : FRep (QpBar p) (AbsGal F)}

theorem wd_zero (v : FinPlace F) :
    ((0 : FRep (QpBar p) (AbsGal F)).wd v).Iso 0 := localWD_zero

theorem wd_one (v : FinPlace F) :
    ((1 : FRep (QpBar p) (AbsGal F)).wd v).Iso 1 := localWD_one

theorem wd_tateLine (a : ℤ) (v : FinPlace F) :
    ((tateLine F p a).wd v).Iso ((1 : WD (QpBar p) (LocalWeil v.Comp)).tate a) := by
  rw [wd, loc, galRes_tateLine]
  exact localWD_tateLine a

theorem wd_pi {ι : Type} [Finite ι] {X : ι → FRep (QpBar p) (AbsGal F)}
    (hX : ∀ i, (X i).Geometric) (v : FinPlace F) :
    ((pi X).wd v).Iso (WD.pi fun i => (X i).wd v) :=
  localWD_pi fun i => (hX i).loc v

namespace Geometric

variable (hX : X.Geometric) (hY : Y.Geometric) (hZ : Z.Geometric)

include hX

theorem wd_dim (v : FinPlace F) : (X.wd v).r.dim = X.dim := (hX.loc v).localWD_dim

theorem wd_iso (hY : Y.Geometric) (e : X.Iso Y) (v : FinPlace F) :
    (X.wd v).Iso (Y.wd v) :=
  (hX.loc v).localWD_iso (hY.loc v) (e.galRes _)

theorem wd_dual (v : FinPlace F) : (X.dual.wd v).Iso (X.wd v).dual := by
  rw [wd, FRep.loc, galRes_dual]
  exact (hX.loc v).localWD_dual

theorem wd_tate (a : ℤ) (v : FinPlace F) :
    ((X.tate a).wd v).Iso ((X.wd v).tate a) := by
  rw [wd, FRep.loc, galRes_tate]
  exact (hX.loc v).localWD_tate a

theorem wd_map (σ : Gp p) (v : FinPlace F) :
    ((X.map σ.toAlgHom.toRingHom).wd v).Iso ((X.wd v).map σ.toAlgHom.toRingHom) :=
  (hX.loc v).localWD_map σ

section
include hY

theorem wd_prod (v : FinPlace F) : ((X.prod Y).wd v).Iso ((X.wd v).prod (Y.wd v)) :=
  (hX.loc v).localWD_prod (hY.loc v)

theorem wd_tensor (v : FinPlace F) : ((X.tensor Y).wd v).Iso ((X.wd v).tensor (Y.wd v)) :=
  (hX.loc v).localWD_tensor (hY.loc v)

theorem wd_linHom (v : FinPlace F) :
    ((X.linHom Y).wd v).Iso ((X.wd v).linHom (Y.wd v)) := by
  have e : (X.linHom Y).loc v = (X.loc v).linHom (Y.loc v) := by
    apply congrArg of
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro f
    change Y.ρ _ ∘ₗ f ∘ₗ X.ρ (v.loc.galMap g)⁻¹ =
      Y.ρ _ ∘ₗ f ∘ₗ X.ρ (v.loc.galMap g⁻¹)
    rw [map_inv v.loc.galMap]
  rw [wd, e]
  exact (hX.loc v).localWD_linHom (hY.loc v)

theorem wdMap_rank (f : X.Hom Y) (v : FinPlace F) :
    finrank (QpBar p) (LinearMap.range (X.wdMap v f).toLinearMap) =
      finrank (QpBar p) (LinearMap.range f.toLinearMap) :=
  (hX.loc v).localWDMap_rank (hY.loc v) (f.restrict _)

theorem wdMap_injective (f : X.Hom Y) (v : FinPlace F) :
    Injective (X.wdMap v f) ↔ Injective f :=
  (hX.loc v).localWDMap_injective (hY.loc v) (f.restrict _)

theorem wdMap_surjective (f : X.Hom Y) (v : FinPlace F) :
    Surjective (X.wdMap v f) ↔ Surjective f :=
  (hX.loc v).localWDMap_surjective (hY.loc v) (f.restrict _)

include hZ

theorem wdMap_exact (f : X.Hom Y) (g : Y.Hom Z) (v : FinPlace F) :
    Exact (X.wdMap v f) (Y.wdMap v g) ↔ Exact f g :=
  (hX.loc v).localWDMap_exact (hY.loc v) (hZ.loc v) (f.restrict _) (g.restrict _)

theorem wdMap_shortExact (f : X.Hom Y) (g : Y.Hom Z) (v : FinPlace F) :
    WD.ShortExact (X.wdMap v f) (Y.wdMap v g) ↔ ShortExact f g := by
  have a := hX.wdMap_exact hY hZ f g v
  have b := hX.wdMap_injective hY f v
  have c := hY.wdMap_surjective hZ g v
  exact ⟨fun e => ⟨b.mp e.injective, c.mp e.surjective, a.mp e.exact⟩,
    fun e => ⟨b.mpr e.injective, c.mpr e.surjective, a.mpr e.exact⟩⟩

theorem wd_SES (e : SES X Y Z) (v : FinPlace F) :
    WD.SES (X.wd v) (Y.wd v) (Z.wd v) := by
  obtain ⟨f, g, h⟩ := e
  exact ⟨_, _, (hX.wdMap_shortExact hY hZ f g v).mpr h⟩

end

variable {v : FinPlace F}

theorem wd_unramified_iff (hp : v.p.val ≠ p) :
    (X.wd v).Unramified ↔ X.UnramifiedAt v :=
  (hX.loc v).localWD_unramified_iff (by rwa [v.resChar_comp])

theorem wd_unramified (hv : X.Good v) : (X.wd v).Unramified :=
  (hX.wd_unramified_iff hv.1).mpr hv.2

theorem wd_iso_of_good (hv : X.Good v) :
    (X.wd v).r.Iso ((X.loc v).comp (toGalois v.Comp).toMonoidHom) :=
  (hX.loc v).localWD_of_N_eq_zero (by rw [v.resChar_comp]; exact hv.1)
    (hX.wd_unramified hv).1

omit [PeriodRings] [LocalWDData] [LocalWDTheory] hX in
private theorem ρ_good (hv : X.Good v) (w : LocalWeil v.Comp) (g : AbsGal v.Comp)
    (he : (AbsGal.degree v.Comp g).toAdd = (deg w : ZHat)) :
    (X.loc v).ρ (toGalois _ w) = (X.loc v).ρ g := by
  have hm : toGalois _ w * g⁻¹ ∈ AbsGal.inertia v.Comp := by
    rw [AbsGal.mem_inertia, map_mul, map_inv, mul_inv_eq_one,
      ← Multiplicative.toAdd.injective.eq_iff, degree_toGalois, he, deg_eq]
  exact calc
    _ = (X.loc v).ρ (toGalois _ w * g⁻¹) * (X.loc v).ρ g := by
      rw [← map_mul, inv_mul_cancel_right]
    _ = _ := by rw [hv.2 _ hm, one_mul]

private theorem good_compare (hv : X.Good v) (w : LocalWeil v.Comp)
    (g : AbsGal v.Comp) (he : (AbsGal.degree v.Comp g).toAdd = (deg w : ZHat)) :
    (X.wd v).r.char w = (X.loc v).char g ∧ (X.wd v).r.roots w = (X.loc v).roots g := by
  have hp : (resChar v.Comp).val ≠ p := by rw [v.resChar_comp]; exact hv.1
  rw [wd, (hX.loc v).localWD_char hp, (hX.loc v).localWD_roots hp]
  unfold char roots charpoly
  rw [ρ_good hv w g he]
  exact ⟨rfl, rfl⟩

theorem wd_char_frob (hv : X.Good v) :
    (X.wd v).r.char (frob _) = X.aFrobTrace v :=
  (hX.good_compare hv _ (AbsGal.aFrob _) (by simp)).1

theorem wd_roots_frob (hv : X.Good v) :
    (X.wd v).r.roots (frob _) = X.aFrobRoots v :=
  (hX.good_compare hv _ (AbsGal.aFrob _) (by simp)).2

theorem wd_char_frob_inv (hv : X.Good v) :
    (X.wd v).r.char ((frob _)⁻¹) = X.gFrobTrace v :=
  (hX.good_compare hv _ (AbsGal.gFrob _) (by simp)).1

theorem wd_roots_frob_inv (hv : X.Good v) :
    (X.wd v).r.roots ((frob _)⁻¹) = X.gFrobRoots v :=
  (hX.good_compare hv _ (AbsGal.gFrob _) (by simp)).2

end Geometric
end OAI.NumberTheory.Langlands.FRep

