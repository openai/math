module
public import OAI.NumberTheory.BSD.AG.Metric.Norm
public import OAI.NumberTheory.RankCircuits.EC.Metric
import OAI.NumberTheory.ShaFiniteness.Green.Local

/-!
# Metric: coordinates and products

Coordinate section norms are bounded by powers of the slack constant;
at good places the basic pencil realizes norm one.
Also compatibility with resizing, and equality in sup product
under simultaneous domination or for independent variables.
-/

public section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.AG.Curve

variable [PtAPI] [CoordAPI]

lemma Z_green (E : Geo) (w : World) (x : Curve E (.of ℂ)) :
    w.v (Z E x) * green E w (toPt E x) = E.delta w (toPt E x) := by
  obtain ⟨P,rfl⟩ := (ofPt_bijective E).2 x
  rw [toPt_ofPt]
  by_cases h : P = 0
  · simp [h]
  rw [(coords_ofPt E h).1, map_one, one_mul, green_of_ne E w h]

lemma ZX_green (E : Geo) (w : World) (x : Curve E (.of ℂ)) :
    let z := max (w.v (Z E x)^2) (w.v (X E x)) * green E w (toPt E x)^2
    z ≤ E.slack w ∧ 1 ≤ E.slack w * z := by
  obtain ⟨P,rfl⟩ := (ofPt_bijective E).2 x
  rw [toPt_ofPt]
  by_cases h : P = 0
  · simpa [h] using E.one_le_slack w
  rw [(coords_ofPt E h).1, map_one, one_pow, (coords_ofPt E h).2.1, mul_comm]
  exact green_xy E w P

lemma X_green (E : Geo) (w : World) (x : Curve E (.of ℂ)) :
    w.v (X E x) * green E w (toPt E x)^2 ≤ E.slack w :=
  (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans (ZX_green E w x).1

lemma Y_green (E : Geo) (w : World) (x : Curve E (.of ℂ)) :
    w.v (Y E x) * green E w (toPt E x)^3 ≤ E.slack w ^ 5 := by
  obtain ⟨P,rfl⟩ := (ofPt_bijective E).2 x
  rw [toPt_ofPt]
  by_cases h : P = 0
  · simpa [h] using one_le_pow₀ (n := 5) (E.one_le_slack w)
  rw [(coords_ofPt E h).2.2, green_of_ne E w h, mul_comm]
  exact (E.delta_xy w P).2

end OAI.NumberTheory.BSD.AG.Curve

namespace OAI.NumberTheory.BSD.AG.stage

variable {E G : Geo} {A : Type} [CommRing A] {t : Bool} {I J K : Scope}

section Coords

variable [MetricAPI] [Curve.PtAPI] [Curve.CoordAPI]
variable {f : Hom (stage E A t J) (Curve G)}
  (hf : f.comp (mul E A t J 2) = (2 : ℤ) • f)
include hf

lemma fee_Z (w : World) (x : stage E A t J (.of ℂ)) :
    fee ((Curve.θ G).pull f) w (f.val (Curve.Z G)) x =
      G.delta w (Curve.toPt G (f x)) := by
  rw [fee, Hom.val_apply, metric_theta hf, Curve.Z_green]

lemma sNorm_Z_le (e : A →+* ℂ) (w : World) :
    sNorm ((Curve.θ G).pull f) e w (f.val (Curve.Z G)) ≤ G.slack w := by
  refine sNorm_le fun x => ?_
  rw [fee_Z hf]
  exact G.delta_le ..

lemma sNorm_X_le (e : A →+* ℂ) (w : World) :
    sNorm (2 • (Curve.θ G).pull f) e w (f.val (Curve.X G)) ≤ G.slack w := by
  refine sNorm_le fun x => ?_
  rw [fee, Hom.val_apply, metric_nsmul (.theta hf), metric_theta hf]
  exact Curve.X_green ..

lemma sNorm_Y_le (e : A →+* ℂ) (w : World) :
    sNorm (3 • (Curve.θ G).pull f) e w (f.val (Curve.Y G)) ≤ G.slack w ^ 5 := by
  refine sNorm_le fun x => ?_
  rw [fee, Hom.val_apply, metric_nsmul (.theta hf), metric_theta hf]
  exact Curve.Y_green ..

lemma max_fee_ZX {w : World} (hw : G.slack w = 1) (x : stage E A t J (.of ℂ)) :
    max (fee (2 • (Curve.θ G).pull f) w ((f.val (Curve.Z G))^2) x)
        (fee (2 • (Curve.θ G).pull f) w (f.val (Curve.X G)) x) = 1 := by
  have h := Curve.ZX_green G w (f x)
  dsimp only at h
  rw [hw, one_mul] at h
  rw [fee, fee, ← max_mul_of_nonneg _ _ (metric_pos ..).le,
    Val.pow_apply, map_pow, Hom.val_apply, Hom.val_apply,
    metric_nsmul (.theta hf), metric_theta hf]
  exact h.1.antisymm h.2

end Coords

variable {L M : Line (stage E A t J)}

lemma Thetalike.pull_resize (hL : Thetalike L) (I : Scope) :
    Thetalike (L.pull (resize E A t I J)) :=
  hL.pull (mul_comp_resize _).symm

variable [MetricAPI]

lemma metric_pull_resize (hL : Thetalike L) (I : Scope) (w : World) (x) :
    metric (L.pull (resize E A t I J)) w x =
      metric L w (resize E A t I J x) :=
  metric_pull hL (mul_comp_resize _).symm w x

lemma fee_resize (hL : Thetalike L) (I : Scope) (w : World) (s) (x) :
    fee (L.pull (resize E A t I J)) w ((resize E A t I J).val s) x =
      fee L w s (resize E A t I J x) :=
  fee_pull hL (mul_comp_resize _).symm w s x

lemma sNorm_resize_le (hL : Thetalike L) {s} (hs : L.Section s)
    (I : Scope) (e : A →+* ℂ) (w : World) :
    sNorm (L.pull (resize E A t I J)) e w ((resize E A t I J).val s) ≤
      sNorm L e w s :=
  sNorm_pull_le hL hs (mul_comp_resize _).symm (fun _ => rfl) w

lemma sNorm_resize (hL : Thetalike L) (hi : J ⊆ I)
    (e : A →+* ℂ) (w : World) (s) :
    sNorm (L.pull (resize E A t I J)) e w ((resize E A t I J).val s) =
      sNorm L e w s := by
  refine sNorm_pull hL (mul_comp_resize _).symm (fun _ => rfl) ?_ w s
  intro x
  have h : (resize E A t I J).comp (resize E A t J I) = Hom.id _ := by
    rw [resize_comp_resize (by simpa), resize_self]
  exact ⟨power.resize E t J I x, congrArg (fun g => (g (e,x)).2) h⟩

lemma sNorm_mul_of_exists (hL : Thetalike L) (hM : Thetalike M)
    {s u} (hs : L.Section s) (hu : M.Section u)
    (e : A →+* ℂ) (w : World)
    (h : ∀ x y, ∃ z,
      fee L w s (e,x) ≤ fee L w s (e,z) ∧
      fee M w u (e,y) ≤ fee M w u (e,z)) :
    sNorm (L+M) e w (s*u) = sNorm L e w s * sNorm M e w u := by
  refine (sNorm_mul_le hL hM hs hu e w).antisymm ?_
  rw [sNorm, Real.iSup_mul_of_nonneg (sNorm_nonneg ..)]
  refine ciSup_le fun x => ?_
  rw [sNorm, Real.mul_iSup_of_nonneg (fee_nonneg ..)]
  refine ciSup_le fun y => ?_
  obtain ⟨z,hx,hy⟩ := h x y
  apply (mul_le_mul hx hy (fee_nonneg ..) (fee_nonneg ..)).trans
  rw [← fee_mul hL hM]
  exact fee_le_sNorm (hL.add hM) (hs.mul hu) e w z

lemma sNorm_mul_disjoint {N : Line (stage E A t I)}
    (hN : Thetalike N) (hM : Thetalike M)
    {s u} (hs : N.Section s) (hu : M.Section u)
    (hi : I ⊆ K) (hj : J ⊆ K) (hd : Disjoint I J)
    (e : A →+* ℂ) (w : World) :
    sNorm (N.pull (resize E A t K I) + M.pull (resize E A t K J)) e w
      ((resize E A t K I).val s * (resize E A t K J).val u) =
      sNorm N e w s * sNorm M e w u := by
  rw [← sNorm_resize hN hi, ← sNorm_resize hM hj]
  refine sNorm_mul_of_exists (hN.pull_resize K) (hM.pull_resize K)
    (hs.pull _) (hu.pull _) e w ?_
  intro x y
  let z : power E t K (.of ℂ) := fun i => if i.val ∈ I then x i else y i
  refine ⟨z, ?_, ?_⟩
  · rw [fee_resize hN, fee_resize hN]
    apply le_of_eq
    apply congrArg
    refine Prod.ext rfl ?_
    funext i
    change power.get E t K i.val x = power.get E t K i.val z
    rw [power.get_apply _ (hi i.property), power.get_apply _ (hi i.property)]
    exact (ite_eq_left i.property).symm
  · rw [fee_resize hM, fee_resize hM]
    apply le_of_eq
    apply congrArg
    refine Prod.ext rfl ?_
    funext j
    change power.get E t K j.val y = power.get E t K j.val z
    rw [power.get_apply _ (hj j.property), power.get_apply _ (hj j.property)]
    exact (ite_eq_right (Finset.disjoint_right.mp hd j.property)).symm

lemma eval_zero_of_sNorm (hL : Thetalike L) {s} (hs : L.Section s)
    {e : A →+* ℂ} {w : World} (h : sNorm L e w s = 0)
    {F : Type} [Field F] (x : stage E A t J (.of F)) (g : F →+* ℂ)
    (hg : g.comp x.1 = e) :
    s x = 0 := by
  apply g.injective
  let y := (stage E A t J).map (S := .of ℂ) g x
  have hy : y.1 = e := by
    rw [← hg]
    have eq : (base E A t J).comp (test x) = Spec.map x.1 :=
      test_ext _ _ (by rw [Hom.comp_apply, test_id]; rfl)
    exact congrArg (fun f => f (R := .of ℂ) g) eq
  rw [map_zero, ← hL.eval_map hs (R := .of ℂ)]
  rw [← hy] at h
  exact (sNorm_eq_zero_iff hL hs _ w).mp h y.2

end OAI.NumberTheory.BSD.AG.stage
