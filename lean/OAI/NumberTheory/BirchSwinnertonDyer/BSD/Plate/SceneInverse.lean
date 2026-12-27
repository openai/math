module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageInverse

/-! Holomorphic inverse function theorem. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

namespace Turn.Respects

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {I : Turn E} {J : Turn F} {f : E →ₗ[ℝ] F}

theorem leftInverse (hf : I.Respects J f) (hi : Injective f) :
    ∃ g, J.Respects I g ∧ g ∘ₗ f = LinearMap.id := by
  let := I.module
  let := I.isScalarTower
  let := J.module
  let := J.isScalarTower
  have h : (std E).Respects (std F) f := by rw [I.std_module, J.std_module]; exact hf
  obtain ⟨f,rfl⟩ := respects_std_iff.mp h
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hr := respects_std g
  rw [I.std_module,J.std_module] at hr
  exact ⟨_,hr,LinearMap.ext (LinearMap.congr_fun hg :)⟩

theorem rightInverse (hf : I.Respects J f) (hi : Surjective f) :
    ∃ g, J.Respects I g ∧ f ∘ₗ g = LinearMap.id := by
  let := I.module
  let := I.isScalarTower
  let := J.module
  let := J.isScalarTower
  have h : (std E).Respects (std F) f := by rw [I.std_module, J.std_module]; exact hf
  obtain ⟨f,rfl⟩ := respects_std_iff.mp h
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hi)
  have hr := respects_std g
  rw [I.std_module,J.std_module] at hr
  exact ⟨_,hr,LinearMap.ext (LinearMap.congr_fun hg :)⟩

end Turn.Respects

namespace Scene

variable {M : Scene X} {N : Scene Y} {P : Scene Z} {Q : Scene W}
variable {f f' : X → Y} {g g' : Y → X} {p : Y → Z} {q : Z → Y}
variable {x : X} {y : Y} {z : Z}

/-- The holomorphic inverse function theorem. -/
theorem HolAt.localIso (hf : M.HolAt N f x) (hd : Bijective (M.D N f x)) :
    ∃ g, M.LocalIso N f g x := by
  obtain ⟨g,hg⟩ := hf.smooth.localIso hd
  exact ⟨g,hg,hf⟩

theorem exists_localIso_iff :
    (∃ g, M.LocalIso N f g x) ↔ M.HolAt N f x ∧ Bijective (M.D N f x) :=
  ⟨fun ⟨_, h⟩ => ⟨h.hol, h.bijective⟩, fun h => h.1.localIso h.2⟩

theorem localIso_iff {g : Y → X} :
    M.LocalIso N f g x ↔
      M.HolAt N f x ∧ Bijective (M.D N f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  refine ⟨fun h => ⟨h.hol, h.bijective, h.left⟩, ?_⟩
  rintro ⟨hf, hd, hg⟩
  obtain ⟨g', h⟩ := hf.localIso hd
  exact h.congr .rfl (h.homeo.symm_eq hg)

variable (M N) in
/-- A holomorphic germ realizing any prescribed differential. -/
theorem exists_holAt (x : X) (y : Y) (L : M.Tx x →ₗ[ℝ] N.Tx y)
    (hL : (M.J x).Respects (N.J y) L) :
    ∃ a, M.HolAt N a x ∧ a x = y ∧ M.DTo N a x y = L := by
  let P := Salon (Fin (M.cdim x) → ℂ)
  let Q := Salon (Fin (N.cdim y) → ℂ)
  obtain ⟨c, d, hc, hx⟩ := M.exists_chart x
  obtain ⟨a, b, ha, hy⟩ := N.exists_chart y
  let g : (Fin (M.cdim x) → ℂ) →ₗ[ℝ] (Fin (N.cdim y) → ℂ) :=
    ha.equiv.toLinearMap ∘ₗ L ∘ₗ hc.equiv.symm.toLinearMap
  have hg : P.HolAt Q g (c x) := hol_linear_real g
    (ha.respects_equiv.comp (hL.comp hc.respects_equiv.symm)) _
  have hgy : g (c x) = a y := by rw [hx, hy, map_zero]
  refine ⟨_, (hc.hol.trans hg).trans_of_eq ha.hol_inv hgy,
    (congrArg b hgy).trans ha.eq, ?_⟩
  rw [(hc.smooth.trans hg.smooth).DTo_trans ha.smooth_inv hgy ha.eq,
    hc.smooth.DTo_trans hg.smooth rfl hgy]
  have dg : P.DTo Q g (c x) (a y) = g := Stage.D_linear g _
  rw [dg]
  ext v
  change ha.equiv.symm (ha.equiv (L (hc.equiv.symm (hc.equiv v)))) = L v
  simp

theorem HolAt.localIso_of_eq (hf : M.HolAt N f x)
    (he : f x = y) (hd : Bijective (M.DTo N f x y)) :
    ∃ g, M.LocalIso N f g x := by
  subst y
  exact hf.localIso hd

theorem HolAt.exists_leftInverse (hf : M.HolAt N f x)
    (hd : Injective (M.D N f x)) :
    ∃ g, N.HolAt M g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  obtain ⟨L, hr, hL⟩ := hf.respects.leftInverse hd
  obtain ⟨a, ha, hx, hda⟩ := N.exists_holAt M (f x) x L hr
  have he : M.DTo M (fun x => a (f x)) x x = LinearMap.id := by
    rw [hf.smooth.DTo_trans ha.smooth rfl hx, hda]
    exact hL
  obtain ⟨b, hb⟩ := (hf.trans ha).localIso_of_eq hx (by rw [he]; exact bijective_id)
  exact ⟨_, ha.trans hb.hol_inv, hb.left⟩

theorem HolAt.exists_rightInverse (hf : M.HolAt N f x)
    (hd : Surjective (M.D N f x)) :
    ∃ g, N.HolAt M g (f x) ∧ g (f x) = x ∧ f ∘ g =ᶠ[𝓝 (f x)] id := by
  obtain ⟨L, hr, hL⟩ := hf.respects.rightInverse hd
  obtain ⟨a, ha, hx, hda⟩ := N.exists_holAt M (f x) x L hr
  have he : N.DTo N (fun y => f (a y)) (f x) (f x) = LinearMap.id := by
    rw [ha.smooth.DTo_trans hf.smooth hx rfl, hda]
    exact hL
  obtain ⟨b, hb⟩ := (ha.trans_of_eq hf hx).localIso_of_eq (congrArg f hx)
    (by rw [he]; exact bijective_id)
  have hc := hb.symm
  simp only [hx] at hc
  have hbx : b (f x) = f x := by simpa only [hx] using hb.eq
  exact ⟨_, hc.hol.trans_of_eq ha hbx, (congrArg a hbx).trans hx, hc.left⟩

/-- Holomorphicity at an image point can be tested after precomposing
with a submersion germ. -/
theorem HolAt.holAt_iff_surjective (hf : M.HolAt N f x)
    (hd : Surjective (M.D N f x)) {p : Y → Z} :
    N.HolAt P p (f x) ↔ M.HolAt P (fun x => p (f x)) x := by
  refine ⟨hf.trans, fun hp => ?_⟩
  obtain ⟨g, hg, hgx, he⟩ := hf.exists_rightInverse hd
  exact (hg.trans_of_eq hp hgx).congr (he.mono fun _ => congrArg p)

/-- Assuming continuity at the point, holomorphicity can be tested after
postcomposing with an immersion germ. -/
theorem HolAt.holAt_iff_injective {p : Y → Z}
    (hp : N.HolAt P p (f x)) (hd : Injective (N.D P p (f x)))
    (hf : ContinuousAt f x) :
    M.HolAt N f x ↔ M.HolAt P (fun x => p (f x)) x := by
  refine ⟨(·.trans hp), fun h => ?_⟩
  obtain ⟨g, hg, he⟩ := hp.exists_leftInverse hd
  exact (h.trans hg).congr (hf.eventually he)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
