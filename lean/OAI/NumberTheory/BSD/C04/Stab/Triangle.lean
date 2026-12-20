module

public import OAI.NumberTheory.BSD.C04.Stab.Choose
import OAI.NumberTheory.BSD.C04.Stab.Meet
import OAI.NumberTheory.BSD.C04.Herm.RankOne
import OAI.NumberTheory.BSD.C04.Herm.SplitInv
import OAI.NumberTheory.BSD.C04.Face.Append
import OAI.NumberTheory.BSD.Cat.Zero

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.WallSys

variable {ι : Type} [Finite ι] {C : Stage} [C.Strict] {c : ℝ}
  (W : WallSys ι ℝ C c) {A : Herm ι ℝ} {y z : ι}
  (hyz : y ≠ z) (hy : A.SplitFour y) (hz : A.SplitFour z)

namespace Triangle

include hyz hy hz

local notation "d" => Col.wall (Col.pair y z) 0

/-- Linear length along the diagonal. -/
theorem len_diag (hp : A.PD) {t : Thick ℝ} (ht : t.val ≤ 2) :
    len ((W.D.single d t).range A) = (W.obj A).vol / 2 * (2 - t.val) := by
  classical
  have hs : A.span ((Col.pair y z).vec ℝ) = 2 := by
    rw [Herm.span, Col.vec_pair hyz, Col.vec_axis, Col.vec_axis,
      (hy.inv hp.det_pos.ne').quad_pair (hz.inv hp.det_pos.ne') hyz]
    norm_num
  rw [(W.mono_single d t).len_range (sub_add_cancel A _), W.vol, W.vol,
    WallAct.deg_single, WallPos.weight_single, Wall.sq_wall, Col.sq_eq,
    hp.delta_sub_outer ((Col.pair y z).vec_ne_zero ℝ), hs,
    max_eq_left (sub_nonneg.mpr ht)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

open Matrix Herm in
private theorem vanish {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : 8 ≤ u) :
    ¬ ((⊥ : Face ι ℝ).add d r).PD (A - u • (Col.axis y).sq ℝ) := by
  classical
  let := Fintype.ofFinite ι
  let v : ι → ℝ := Pi.single y 1 - Pi.single z 1
  have hv : v ≠ 0 := fun e => by simpa [v,hyz] using congrFun e y
  have hq : A.quad v = 8 := by
    simp only [v, quad_eq, star_sub, sub_dotProduct, Matrix.mulVec_sub]
    norm_num [split_iff.mp hy, split_iff.mp hz, hyz, Ne.symm hyz]
  intro h
  obtain ⟨t,ht⟩ := Face.pd_iff_exists_pd_cost.mp h
  have he := ht.quad_pos hv
  rw [(Face.bottom_free d).cost_add hr.le, Face.cost_bot, zero_add, Wall.sq_wall,
    quad_add, quad_sub, hq, quad_smul, quad_smul, quad_smul, Col.sq_eq, Col.sq_eq,
    quad_outer, quad_outer, Col.vec_pair hyz, Col.vec_axis, Col.vec_axis] at he
  simp [v, hyz, Ne.symm hyz] at he
  exact he.not_ge hu

variable {W}

private theorem meet_zero {r : ℝ} (hr : 0 < r)
    (E : Desk W ((⊥ : Face ι ℝ).add d r))
    (s : Thick ℝ) (J : Finset ℤ) (hc : 8 ≤ J.card * s.val) :
    (J.inf fun j => (E.D.single ((Col.axis y).wall j) s).range A) = ⊥ := by
  let p j := WallPos.single ((Col.axis y).wall j) s
  let B := A - (J.card * s.val) • (Col.axis y).sq ℝ
  have hv := (E.void (vanish hyz hy hz hr hc)).2
  have h : B + (E.D (∑ j ∈ J, p j)).deg = A := by
    rw [WallAct.deg, map_sum]
    simp only [p, WallPos.weight_single, Wall.sq_wall, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    exact sub_add_cancel ..
  unfold WallAct.single
  rw [← E.D.range_sum_of_pairwise J p]
  · rw [GOp.range_eq _ h, ← Hom.map_top, subsingleton_iff_top_eq_bot.mp hv, Hom.map_bot]
  · intro j _ k _ hn B B' hB
    exact (E.lex (by simpa using hn) s s).comap_range (by rwa [WallAct.deg_single])

local notation "τ" => Thick.cast ℝ

/-- Triangle sandwich, middle using `t = s + r`. -/
theorem sandwich (h : W.D.TriangleAt A y z)
    (s r : Thick ℚ) (hs : 0 < s.val) (hs' : s.val < 1/100)
    (hr : 99/100 < r.val) (ht : s.val + r.val < 101/100)
    (J : Finset ℤ) (hc : 8 ≤ J.card * s.val) :
    let U := J.inf fun j =>
      (W.D.single ((Col.axis y).wall j) (τ s)).range A ⊔
      (W.D.single ((Col.axis z).wall (-j)) (τ (s + r))).range A
    (W.D.single d (τ (s + (s + r)))).range A ≤ U ∧
    U ≤ (W.D.single d (τ r)).range A := by
  intro U
  constructor
  · exact Finset.le_inf (fun j _ =>
      (h j s (s + r) hs hs' (show 99/100 < s.val + r.val by linarith) ht).1)
  have hr' : 0 < (τ r).val := Rat.cast_pos.mpr (by linarith)
  let E := W.stab ((⊥ : Face ι ℝ).add d (τ r).val)
  have e := E.ker_enter_single hr' A
  rw [← e, ← Hom.comap_bot, ← Hom.gc,
    ← meet_zero hyz hy hz hr' E (τ s) J (by rw [Thick.val_cast]; exact_mod_cast hc)]
  refine Finset.le_inf fun j hj => ?_
  let Y := (W.D.single ((Col.axis y).wall j) (τ s)).range A
  have hu : (E.enter A).map U ≤ (E.enter A).map Y := by
    rw [Hom.gc, Hom.comap_map, sup_comm, e]
    exact (Finset.inf_le hj).trans
      (sup_le le_sup_left (h j s r hs hs' hr (by linarith)).2)
  refine hu.trans ?_
  rw [← GOp.run_lift E.enter A]
  exact GOp.range_sq (E.nat.single _ _) _ _


/-- Consequence for variation, allowing transfer along a cut map. -/
theorem estimate (hp : A.PD) (h : W.D.TriangleAt A y z)
    (X : C.Obj) (image : Wall ι → ℝ → X.Cut)
    (f : (W.obj A).Cut → X.Cut) (k : ℝ)
    (ftop : f ⊤ = ⊤)
    (finf : ∀ u v, f (u ⊓ v) = f u ⊓ f v)
    (fsup : ∀ u v, f (u ⊔ v) = f u ⊔ f v)
    (flen : ∀ u, len (f u) = k * len u)
    (fimage : ∀ w t, f ((W.D.single w t).range A) = image w t.val) :
    let D := image d 1
    len D = X.vol / 2 ∧
    ∀ (s : ℚ), 0 < s → s < 1/250 →
    ∀ (J : Finset ℤ), 8 ≤ J.card * s →
      let U := J.inf fun j =>
        image ((Col.axis y).wall j) s ⊔ image ((Col.axis z).wall (-j)) (1 - s)
      D ≤ U ∧ len U - len D ≤ s * X.vol := by
  have fm : Monotone f := fun _ _ h => inf_eq_left.mp (by rw [← finf, inf_eq_left.mpr h])
  have fv : X.vol = k * (W.obj A).vol := by simpa [ftop] using flen ⊤
  intro D
  have hlen {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
      len (image d t) = X.vol / 2 * (2 - t) := by
    rw [← fimage d ⟨t,ht⟩, flen, len_diag W hyz hy hz hp ht', fv]
    ring
  have hd : len D = X.vol / 2 := by
    rw [show D = image d 1 from rfl, hlen zero_le_one (by norm_num)]
    ring
  refine ⟨hd, ?_⟩
  intro q hq hq' J hc
  let s : Thick ℚ := ⟨q, hq.le⟩
  let r : Thick ℚ := ⟨1 - 2*q, by linarith⟩
  have hs : (τ s).val = q := rfl
  have hr : (τ r).val = 1 - 2 * (q : ℝ) := by rw [Thick.val_cast]; simp [r]
  have ht : (τ (s + r)).val = 1 - (q : ℝ) := by
    rw [map_add]
    change (τ s).val + (τ r).val = _
    rw [hs, hr]
    ring
  have ht' : (τ (s + (s + r))).val = 1 := by
    rw [map_add]
    change (τ s).val + (τ (s + r)).val = _
    rw [hs, ht]
    ring
  obtain ⟨hl,hu⟩ := sandwich hyz hy hz h s r hq
    (show q < _ by linarith) (show _ < 1 - 2*q by linarith)
    (show q + (1 - 2*q) < _ by linarith) J hc
  have hl' := fm hl
  have hu' := fm hu
  have fmeet (S : Finset ℤ) (u : ℤ → (W.obj A).Cut) :
      f (S.inf u) = S.inf fun j => f (u j) := by
    induction S using Finset.induction_on with
    | empty => simpa using ftop
    | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, finf, ih]
  simp only [fmeet, fsup, fimage, hs, hr, ht, ht'] at hl' hu'
  intro U
  refine ⟨hl', (sub_le_sub (len_mono hu') le_rfl).trans ?_⟩
  · rw [hd, hlen (by exact_mod_cast (show (0:ℚ) ≤ 1 - 2*q from r.prop)) (by
      exact_mod_cast (show (1:ℚ) - 2*q ≤ 2 by linarith))]
    exact le_of_eq (by ring)

end Triangle

variable {W}

include hyz hy hz in
theorem Desk.estimate (hp : A.PD) (h : W.D.TriangleAt A y z) (E : Desk W ⊥)
    (X : C.Obj) (image : Wall ι → ℝ → X.Cut)
    (f : (E.obj A).Cut → X.Cut) (k : ℝ)
    (ftop : f ⊤ = ⊤)
    (finf : ∀ u v, f (u ⊓ v) = f u ⊓ f v)
    (fsup : ∀ u v, f (u ⊔ v) = f u ⊔ f v)
    (flen : ∀ u, len (f u) = k * len u)
    (fimage : ∀ w t, f ((E.D.single w t).range A) = image w t.val) :
    let D := image ((Col.pair y z).wall 0) 1
    len D = X.vol / 2 ∧
    ∀ (s : ℚ), 0 < s → s < 1/250 →
    ∀ (J : Finset ℤ), 8 ≤ J.card * s →
      let U := J.inf fun j =>
        image ((Col.axis y).wall j) s ⊔ image ((Col.axis z).wall (-j)) (1 - s)
      D ≤ U ∧ len U - len D ≤ s * X.vol := by
  have he := E.enter_bijective A
  refine Triangle.estimate hyz hy hz hp h X image (fun U => f ((E.enter A).map U)) k
    ?_ ?_ ?_ ?_ ?_
  · rw [Hom.map_top, Hom.range_eq_top.mpr he.2, ftop]
  · intro u v
    rw [← finf, ← Hom.map_inf_comap, Hom.comap_map_of_injective he.1]
  · intro u v
    rw [Hom.map_sup, fsup]
  · intro u
    rw [flen, Hom.len_map_of_injective he.1]
  · intro w t
    rw [GOp.Carries.map_range (E.nat.single _ _) (sub_add_cancel A _)
      (E.enter_bijective _).2, fimage]

end OAI.NumberTheory.BSD.WallSys
