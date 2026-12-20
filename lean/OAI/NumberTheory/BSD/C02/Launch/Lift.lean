module

public import OAI.NumberTheory.BSD.C02.Launch.Defs
public import OAI.NumberTheory.BSD.C02.Launch.Pad
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.Cat.IsoCut

/-!
# Measurements after bundle isomorphism or taking a factor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil AR G

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {a b : S.F} {G : ShaFiniteness.Stage} {X Y : G.Obj}

def Pixel.reindex (p : Pixel S a X) (e : X ≅ₒ Y) : Pixel S a Y where
  cut x := e.hom.map (p x)
  map_bot := by simp
  map_top := by rw [p.map_top, e.hom_map_top]
  map_inf x y := by rw [p.map_inf, e.hom_map_inf]
  map_sup x y := by rw [p.map_sup, e.hom.map_sup]
  len_cut x := by rw [e.hom_len_map, p.len_cut, e.vol_eq]
  pos := e.vol_eq ▸ p.pos

@[simp] theorem Pixel.reindex_cut (p : Pixel S a X) (e : X ≅ₒ Y) (x) :
    p.reindex e x = e.hom.map (p x) := rfl

namespace Launch.Badge

variable {A : AC} [A.Tensor] {Λ : ℝ} {v : P → A.Place} {B D : A.Bundle}
  {p : Pixel S a B.fiber}

theorem pre (h : Badge Λ v B p) (m : Mount b a) : Badge Λ v B (p.pre m) where
  neutral := h.neutral
  deg x := by simp [h.deg]
  dlen_inf_spec i _ ht x y := by
    simp only [Pixel.pre_cut, h.dlen_inf_spec i ht, Mount.ind_cut,
      ← Mount.pt_dil, S.R_mount, ← Mount.pt_inf, Mount.len_pt]

theorem reindex (h : Badge Λ v B p) (e : B ≅ᵦ D) :
    Badge Λ v D (p.reindex e.fiber) where
  neutral := by
    constructor
    · rw [← e.mass_eq, ← e.rank_eq]
      exact h.neutral.1
    intro X
    simpa using h.neutral.2 (e.fiber.hom.comap X)
  deg x := by rw [Pixel.reindex_cut, e.deg_map, h.deg, e.rank_eq]
  dlen_inf_spec i t ht x y := by
    let f := ((v i).red (Λ*t)).mapIso e.obj
    have eq z : (v i).spec (Λ*t) D (p.reindex e.fiber z) =
        f.hom.map ((v i).spec (Λ*t) B (p z)) :=
      (v i).spec_map_iso _ e _
    rw [eq, eq, ← f.hom_map_inf, A.dlen_iso_map, h.dlen_inf_spec i ht, e.rank_eq]

end Launch.Badge
end OAI.NumberTheory.BSD.C02
