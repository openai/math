module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.BlochPt.BlochEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorusMap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext

open FrameGrid.BlochPt

variable {R S : Type} [CommRing R] [CommRing S] {G H : GS R}
  {ι κ : Type} [Fintype ι] [Finite κ]
  (P : Biext G H) (q : ι → H.pts R) (M : Matrix κ ι ℤ) {f : R →+* S}

@[simp] theorem bloch_add_eval (x y : (P.bloch q).pt f) (m) :
    (x+y).eval m = (P.obj f).h.add (x.eval m) (y.eval m) := add_eval x y m
@[simp] theorem bloch_zero_eval (m) :
    (0 : (P.bloch q).pt f).eval m =
      (P.obj f).h.zero (∑ i, m i • H.map f rfl (q i)) := zero_eval m
@[simp] theorem bloch_zsmul_eval (x : (P.bloch q).pt f) (k : ℤ) (m) :
    (k • x).eval m = (P.obj f).h.mul k (x.eval m) := zsmul_eval x m k
@[simp] theorem bloch_nsmul_eval (x : (P.bloch q).pt f) (k : ℕ) (m) :
    (k • x).eval m = (P.obj f).h.mul k (x.eval m) := nsmul_eval x m k

theorem blochIncl_eval (t m) :
    ((P.blochIncl q).app f t).eval m =
      (Additive.toMul (∑ i, m i • t i) : Sˣ) • (P.obj f).h.zero (∑ i, m i • H.map f rfl (q i)) :=
  torus_eval m t

@[simp] theorem bloch_map_eval {T : Type} [CommRing T] {g : R →+* T}
    (i : S →+* T) (h : i.comp f = g) (x m) :
    ((P.bloch q).map i h x).eval m = P.map i h (x.eval m) := by
  unfold eval
  rw [P.map_v_sum _ _ (by simp)]
  simp

/-- Lift along an integer matrix on the torus. -/
def blochMatrix : P.bloch q ⟶ P.bloch (fun j => ∑ i, M j i • q i) where
  app a := AddMonoidHom.mk'
    (fun x => ⟨x.base, fun j => x.eval (M j), by simp, by
      simp
      intro i
      symm
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      exact map_zsmul _ _ _⟩)
    (fun _ _ => bloch_ext _ _ rfl (fun _ => bloch_add_eval ..))
  naturality i h x := bloch_ext _ _ rfl (fun _ => bloch_map_eval ..)

@[simp] theorem blochMatrix_base (x) : ((P.blochMatrix q M).app f x).base = x.base := rfl

@[simp] theorem blochMatrix_frame (x j) :
    ((P.blochMatrix q M).app f x).frame j = x.eval (M j) := rfl

theorem blochMatrix_proj : P.blochMatrix q M ≫ P.blochProj _ = P.blochProj q := rfl

theorem blochMatrix_incl :
    P.blochIncl q ≫ P.blochMatrix q M = GS.torusMap R M ≫ P.blochIncl _ := by
  refine GS.hom_ext (fun a t => bloch_ext _ _ rfl (fun j => ?_))
  rw [GS.comp_app,GS.comp_app,blochMatrix_frame,blochIncl_eval,blochIncl_frame,GS.torusMap_app]
  simp only [map_sum,map_zsmul]

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
