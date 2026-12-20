module

public import OAI.NumberTheory.BSD.C03.Place.Local
public import OAI.NumberTheory.BSD.C03.Sat

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

variable {A : AC}

namespace Bundle.Hom

theorem ker_pays_iff {B D : A.Bundle} (f : B ⟶ᵦ D) (hf : Surjective f.fiber) :
    B.deg f.fiber.ker = ↑(B.mass - D.mass : ℝ) ↔ f.obj.range = ⊤ := by
  rw [f.good_ker.deg_eq, price_def, f.sat_ker, WithBot.coe_eq_coe,
    show B.mass = _ from (A.dlen_range_add_ker f.obj).symm,
    add_comm, eq_sub_iff_add_eq, add_right_inj, eq_comm]
  have len : HeckeWeil.AR.len f.obj.range = D.obj.vol := by
    rw [← D.len_generic, f.generic_range, Obj.Hom.range_eq_top.mpr hf,
      len_top, D.vol_obj]
    rfl
  exact ⟨fun h => A.top_of_dlen len h.ge, fun h => h.symm ▸ A.dlen_top⟩

/-- Joint range, as range of a difference of maps. -/
theorem range_difference {B D E : A.Bundle} (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) :
    (f ∘ᵦ B.fst D - g ∘ᵦ B.snd D).obj.range = f.obj.range ⊔ g.obj.range := by
  refine Obj.Cut.ext fun x => ?_
  rw [Obj.Hom.mem_range, Obj.Cut.mem_sup]
  simp only [Obj.Hom.mem_range]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    refine ⟨_,⟨a,rfl⟩,_,⟨-b,rfl⟩,?_⟩
    change f.obj a + g.obj (-b) = f.obj a - g.obj b
    rw [map_neg, sub_eq_add_neg]
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    refine ⟨(a,-b),?_⟩
    change f.obj a - g.obj (-b) = _
    rw [map_neg, sub_neg_eq_add]

end Bundle.Hom

namespace BarePlace

theorem diag_pays_iff (v w : A.BarePlace) (B : A.Bundle) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (v.tw (-s) B ×ᵦ w.tw (-t) B).deg B.fiber.id.graph =
        ↑((v.tw (-s) B).mass + (w.tw (-t) B).mass - B.mass : ℝ) ↔
      v.ideal s B.obj ⊔ w.ideal t B.obj = ⊤ := by
  let f := v.enterHom (neg_nonpos.mpr hs) B
  let g := w.enterHom (neg_nonpos.mpr ht) B
  let h := f ∘ᵦ Bundle.fst _ _ - g ∘ᵦ Bundle.snd _ _
  have surj : Surjective h.fiber :=
    fun x => ⟨(x,0),show x - 0 = x from sub_zero x⟩
  have ker : h.fiber.ker = B.fiber.id.graph := by
    apply Cut.ext
    rintro ⟨x,y⟩
    exact (sub_eq_zero (a := x) (b := y))
  rw [← Bundle.mass_prod, ← ker, h.ker_pays_iff surj, ideal_eq v hs, ideal_eq w ht]
  rw [show h.obj.range = _ from f.range_difference g]
  rfl

end BarePlace
end OAI.NumberTheory.BSD.AC
