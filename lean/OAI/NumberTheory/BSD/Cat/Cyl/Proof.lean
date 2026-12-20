module
public import OAI.NumberTheory.BSD.Cat.Cyl.API
public import OAI.NumberTheory.BSD.Cat.Gen.API
import OAI.NumberTheory.BSD.Cat.Cyl.BiComplete
import OAI.NumberTheory.BSD.Cat.Exact

noncomputable section
set_option autoImplicit false

universe u v

namespace OAI.NumberTheory.ShaFiniteness

open Stage AddSeed HeckeWeil.AR

namespace AddSeed.Model.Cyl

variable {S : AddSeed.{u,v}} [S.Tensor] {C : Stage}
variable (M : S.Model C) {x x' y y' : S.Obj}

/-! The bi-transport on generators -/

@[implicit_reducible] def model : BiModel S S C where
  right y := M.pre (S.tensRight y)
  lmap x := (M.pre (S.tensLeft x)).map
  lmap_id x := (M.pre (S.tensLeft x)).map_id
  lmap_comp x := (M.pre (S.tensLeft x)).map_comp
  lmap_add x := (M.pre (S.tensLeft x)).map_add
  naturality {x x' y y'} f g := by
    change M.map (S.id x' ⊗ₘₚ g) ∘ₒ M.map (f ⊗ₘₚ S.id y) =
      M.map (f ⊗ₘₚ S.id y') ∘ₒ M.map (S.id x ⊗ₘₚ g)
    simp only [← M.map_comp, ← S.tens_comp, S.id_comp, S.comp_id]

theorem factor (f : x ⟶ₚ x') (g : y ⟶ₚ y') :
    (model M).lmap x' g ∘ₒ ((model M).right y).map f = M.map (f ⊗ₘₚ g) := by
  change M.map (S.id x' ⊗ₘₚ g) ∘ₒ M.map (f ⊗ₘₚ S.id y) = _
  rw [← M.map_comp, ← S.tens_comp, S.id_comp, S.comp_id]

theorem braid (g : y ⟶ₚ y') (f : x ⟶ₚ x') :
    Sq (M.map (S.braid y x).hom) (M.map (S.braid y' x').hom)
      (M.map (g ⊗ₘₚ f)) (M.map (f ⊗ₘₚ g)) :=
  ⟨by rw [← M.map_comp, S.braid_nat, M.map_comp]⟩

variable {M} (p : M.Cyl)

theorem scale (y : S.Obj) (U : (M.obj x).Cut) :
    len (p.right y U) = (M.obj y).vol * len U := by
  have top : (M.map (S.braid y x).hom).map ⊤ = ⊤ :=
    Obj.Hom.range_eq_top.mpr (M.mapIso _).bijective.2
  have h := p.rectangle U (⊤ : (M.obj y).Cut)
  rw [p.top, top, inf_top_eq] at h
  exact h.trans (mul_comm _ _)

variable [C.Strict]

theorem transport (y : S.Obj) :
    M.IsTransport ((model M).right y) (p.right y) :=
  .of_inf (p.scale y) (p.top y) (p.inf y) (p.pre y)

theorem transportL (x : S.Obj) :
    M.IsTransport ((model M).left x) (p.left x) :=
  (p.transport x).of_map
    (fun {y} V => (Obj.Hom.len_map_of_injective (M.mapIso (S.braid y x)).bijective.1 _).trans
      (p.scale x V))
    (fun y => M.map (S.braid y x).hom)
    (fun _ => (M.mapIso _).bijective.2)
    (fun g => braid M g (S.id x))
    (fun _ => rfl)

@[implicit_reducible] def bi : M.BiTransport M C where
  toBiModel := model M
  cutR := p.right
  cutL := p.left
  transportR := p.transport
  transportL := p.transportL
  naturalR := p.natural
  naturalL {x x'} f {y} V := calc
    _ = (M.map (S.braid y x').hom).map ((M.map (S.id y ⊗ₘₚ f)).map (p.right x V)) :=
      ((braid M (S.id y) f).w_map _).symm
    _ ≤ _ := Obj.Hom.map_mono _ (p.natural f V)
  rectangle := p.rectangle

/-! Finish using tensor extension -/

variable {p} (r : p.bi.Realization)

def extn : M.BiExt r.F where
  tens x y := (r.iso x y).symm
  naturality {x x' y y'} f g := by
    have h := ((r.naturalR y f).horiz (r.naturalL x' g)).vinv.w
    have he : p.bi.lmap x' g ∘ₒ (p.bi.right y).map f = M.map (f ⊗ₘₚ g) := factor M f g
    rw [he, r.F.left_comp_right] at h
    exact h

theorem rightCut (y) (U : (M.obj x).Cut) :
    (extn r).rightCut y U = p.right y U := by
  unfold BiExt.rightCut extn
  simpa only [Obj.Iso.symm_symm] using! r.cutR y U

theorem leftCut (x) (V : (M.obj y).Cut) :
    (extn r).leftCut x V = p.left x V := by
  unfold BiExt.leftCut extn
  simpa only [Obj.Iso.symm_symm] using! r.cutL x V

theorem compatible : (extn r).Compatible where
  braid y U := by rw [rightCut,leftCut]; rfl
  assoc y z U := by rw [rightCut,rightCut,rightCut]; exact p.assoc y z U
  unit U := by rw [rightCut]; exact p.right_unit U

end AddSeed.Model.Cyl

open AddSeed.Model.Cyl in
public theorem cylinderAPI [GenAPI.{u,v}] : CylAPI.{u,v} where
  build {S} _ {C} _ {M} p gen := by
    obtain ⟨r⟩ := p.bi.realize gen gen
    have := r.exact
    obtain ⟨t⟩ := (extn r).complete (.inr ⟨gen,r.exact⟩) (.inr (compatible r))
    let := t.tensor
    let := t.monoidal
    exact ⟨t.tensor,t.monoidal,
      ⟨r.exact.left⟩,
      ⟨p.vol_unit,r.vol⟩,
      ⟨fun y _ U => rightCut r y U, fun x _ V => leftCut r x V⟩⟩

end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

public theorem cylinders [Generators] : Cylinders := by
  constructor <;> apply ShaFiniteness.cylinderAPI

end OAI.NumberTheory.BSD
