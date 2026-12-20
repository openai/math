module
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.EtFrame
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Matrix

/-!
# Zariski frames for neutral TBs

The étale frames give a matrix descent datum on an affine étale cover
(near a given point). Solving it and gluing the modified frames gives
a Zariski-local frame (`Neutral.local_frame`).

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix Limits

variable {X Y : Scheme.{0}} {i : Type}

lemma EtLocally.surjective {P : ∀ {U}, (U ⟶ X) → Prop} (f : Y ⟶ X)
    [Etale f] [Surjective f] (h : P f) : EtLocally X P :=
  fun x ↦ ⟨_,f,inferInstance,f.surjective x,h⟩

namespace TB

variable [Fintype i] [DecidableEq i] {A : X.TB i}


private lemma frame_of_cover (f : Y ⟶ X)
    [IsAffine X] [IsAffine Y] [Etale f] [Surjective f]
    {F : Matrix i i Y.R0} (hf : (A.pull f).Frame F) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ F, (A.pull U.ι).Frame F := by
  have ha := hf.pull (pullback.fst f f)
  have hb := hf.pull (pullback.snd f f)
  rw [← pull_comp, pullback.condition, pull_comp] at ha
  obtain ⟨G,hG,h⟩ := iso_one_one.mp (ha.inv.mul hb)
  have hg : F.map (pullback.fst f f).r0 * G.map (pullback f f).gammaR0 =
      F.map (pullback.snd f f).r0 := by
    rw [h, ← mul_assoc, ha.equiv.mul_inv, one_mul]
  have e {Z} (a b : Z ⟶ Y) (he : a ≫ f = b ≫ f) :
      F.map a.r0 * (G.map (pullback.lift a b he).appTop).map Z.gammaR0 = F.map b.r0 := by
    have t := congrArg (fun m ↦ m.map (pullback.lift a b he).r0) hg
    rw [Matrix.map_mul, rmap_sq (Hom.r0_gammaR0 _), ← rmap_comp, ← rmap_comp _ _ F,
        ← Hom.r0_comp, ← Hom.r0_comp, pullback.lift_fst, pullback.lift_snd] at t
    exact t
  obtain ⟨M,U,hx,hD,hM⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.fpqc_matrix f G hG.isUnit (by
    intro Z a b c h k
    apply Matrix.map_injective Z.gammaR0_injective
    apply mul_left_cancel_of_injective (hf.equiv.map a.r0).injective
    dsimp only
    rw [Matrix.map_mul, ← mul_assoc, e, e, e]) x
  obtain ⟨H, hH⟩ := R0.glue_mat (fun _ : Unit ↦ f) (fun x ↦ ⟨(), f.surjective x⟩)
    (fun _ ↦ F * M.map Y.gammaR0) (fun _ _ ↦ by
      rw [Matrix.map_mul, Matrix.map_mul, rmap_sq (Hom.r0_gammaR0 _),
        rmap_sq (Hom.r0_gammaR0 _), hM, Matrix.map_mul, ← mul_assoc, hg])
  have hhom : Hom 1 A H := hom_etale (.surjective f (by
    rw [pull_one, hH ()]
    exact hf.hom.mul (hom_one_one.mpr ⟨_,rfl⟩)))
  refine ⟨U,hx,H.map U.ι.r0, ⟨by simpa using hhom.pull U.ι, R0.isEquiv_iff.mpr fun p ↦ ?_⟩⟩
  rw [rmap_sq (eval_r0 p U.ι)]
  apply IsEquiv.map
  obtain ⟨q,hq⟩ := geomPt_push_exists f (p.push U.ι) (f.surjective _)
  rw [← hq, ← isEquiv_map_bijective_iff (q.bijective_mapO f), ← rmap_sq (eval_r0 q f),
    hH (), Matrix.map_mul]
  apply (hf.equiv.map _).mul
  have hy : q.center ∈ Y.basicOpen M.det := by
    rw [← hD]
    change f q.center ∈ U
    rw [← q.center_push, hq, p.center_push]
    exact p.center.2
  rw [isEquiv_square, isUnit_iff_isUnit_det, rmap_det, rmap_det,
    Scheme.r0_gammaR0, ← q.ofOs_germOs_top]
  exact IsUnit.map q.ofOs ((Y.mem_basicOpen M.det q.center trivial).mp hy)

lemma Neutral.local_frame (h : A.Neutral) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ F, (A.pull U.ι).Frame F := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have := show IsAffine U from hU
  let u : U := ⟨x,hx⟩
  obtain ⟨Y,f,_,⟨y,hy⟩,F,hF⟩ := (h.pull U.ι).et_frame u
  obtain ⟨V,hV,hyV,_⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Y.Opens) from trivial)
  have := show IsAffine V from hV
  let g := V.ι ≫ f
  obtain ⟨W,hW,huW,hsub⟩ := exists_isAffineOpen_mem_and_subset (x := u)
    (U := ⟨_, g.isOpenMap.isOpen_range⟩) ⟨⟨y,hyV⟩,by exact hy⟩
  have := show IsAffine W from hW
  have : Surjective (pullback.fst W.ι g) := ⟨fun w ↦ by
    change w ∈ Set.range _
    rw [Pullback.range_fst]; exact hsub w.2⟩
  have hframe := (hF.pull V.ι).pull (pullback.snd W.ι g)
  rw [← pull_comp _ V.ι f, ← pull_comp, ← pullback.condition,
      pull_comp] at hframe
  obtain ⟨Z,hZ,G,hG⟩ := frame_of_cover _ hframe ⟨u,huW⟩
  let k := Z.ι ≫ W.ι ≫ U.ι
  have hG : (A.pull k).Frame G := by rwa [pull_comp, pull_comp]
  refine ⟨k.opensRange, ⟨⟨⟨_,huW⟩,hZ⟩,rfl⟩, ?_⟩
  rw [← IsOpenImmersion.lift_fac k k.opensRange.ι (by rw [Opens.range_ι]; exact Set.Subset.rfl),
    pull_comp]
  exact ⟨_, hG.pull _⟩

end TB
end AlgebraicGeometry.Scheme
