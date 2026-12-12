import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Geometry.Skein.FramedBraids

/-!
Every tangle word has a smooth framed realization with prescribed straight strands at both ends.
-/

/-! Smooth U-turn as an implicit curve, strictly horizontal after reaching full level. -/

namespace OAI.Geometry.Skein.TangleWord

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open Projection Lee.Diagram
variable {x l r c m s A : ℝ} {b : Bool} {f : ℝ→ℝ}

structure FoldProfile (A : ℝ) (f : ℝ→ℝ) : Prop where
  radius_pos : 0 < A
  smooth : ContDiff ℝ ∞ f
  le_radius_sq x : f x ≤ A^2
  deriv_ne_zero x : f x = 0 → deriv f x ≠ 0

namespace FoldProfile

lemma exists_transition (A) (a : 0 < A) (p : l < r) : ∃c f : _, l < c ∧ c < r ∧
    FoldProfile A f ∧ (∀x, -f x ≤ A^2) ∧ (∀x < c, f x < 0) ∧ (∀x > c, 0 < f x) ∧ f c = 0 ∧
    (∀x ≥ r, f=ᶠ[𝓝 x] fun _ => A^2) ∧ ∀x ≤ l, f=ᶠ[𝓝 x] fun _ => -(A^2) := by
  obtain ⟨c, f, k⟩ := exists_smoothRamp p
  let F x := (2*f x-1)*A^2
  have z : 0<A^2 := by positivity
  have s x (i : x < c) : F x < 0 := mul_neg_of_neg_of_pos (by linarith[k.lt_half x i]) z
  have t x (i : c < x) : 0 < F x := mul_pos (by linarith[k.half_lt x i]) z
  refine ⟨c, F, k.left_lt_mid, k.mid_lt_right, ⟨a, by unfold F; have p := k.smooth; fun_prop, fun x => ?_ , fun x i => ?_⟩,
     fun x=> by dsimp[F];nlinarith[(k.mem_unitInterval x).1], s,t,by simp[k.eq_half,F],
     fun x h => (k.eventually_one _ h).mono (fun _ i => by norm_num [F, i]),
     fun x h=> (k.eventually_zero _ h).mono (fun _ i=>by simp [F,i]) ⟩
  · dsimp [F]; nlinarith [(k.mem_unitInterval x).2]
  rcases lt_trichotomy x c with m|rfl|m
  · exact (i.not_lt (s _ m)).elim
  swap
  · exact (i.not_gt (t _ m)).elim
  have h :=
    (((((k.smooth.differentiable (by simp)) _).hasDerivAt.const_mul (2 : ℝ)).sub_const 1).mul_const
        (A^2) : HasDerivAt F _ x)
  exact h.deriv.trans_ne (mul_pos (mul_pos (by norm_num) k.deriv_pos) z).ne'

end FoldProfile

variable {v : Space} {w : TransversePlane}

def foldFunction (m A : ℝ) (b : Bool) (f : ℝ→ℝ) (w : Space) : TransversePlane :=
   (orientationSign b * (((w.2.1-m)^2-f w.1)/(2*A)), w.2.2)

def foldCurve (m A : ℝ) (b : Bool) (f : ℝ→ℝ) : FramedCurve := zeroLocus (foldFunction m A b f)

def foldConormal (s A y m : ℝ) (b : Bool) : Frame :=
    ((-(orientationSign b * s)/(2*A)) • projX + (orientationSign b * ((y-m)/A)) • projY).prod projZ

lemma foldConormal_apply (s A y m b w) : foldConormal s A y m b w =
     ((-(orientationSign b*s)/(2*A))*w.1+(orientationSign b*((y-m)/A))*w.2.1, w.2.2) := rfl

@[simp] lemma vx_foldConormal (s A y m b) :
    vx (foldConormal s A y m b) = orientationSign b*((y-m)/A) := by
  simp [vx, e₂, e₃, foldConormal_apply, det]

@[simp] lemma vy_foldConormal (s A y m b) :
    vy (foldConormal s A y m b) = orientationSign b*s/(2*A) := by
  simp [vy, e₁, e₃, foldConormal_apply, det, neg_div]

lemma fderiv_foldFunction (m b v) (h : FoldProfile A f) :
    fderiv ℝ (foldFunction m A b f) v = foldConormal (deriv f v.1) A v.2.1 m b := by
  have t :=
    (((projY.hasFDerivAt (x := v)).sub_const m).pow 2).sub
      (((h.smooth.differentiable (by simp) v.1).hasDerivAt.hasFDerivAt).comp v projX.hasFDerivAt)
  have Z :=
    ((t.mul_const (2*A)⁻¹).const_mul (orientationSign b)).prodMk (projZ.hasFDerivAt (x := v))
  unfold foldFunction; simp_rw [div_eq_mul_inv]; refine Z.fderiv.trans ?_
  apply ContinuousLinearMap.ext; intro w; ext
  all_goals simp [foldConormal_apply, projX, projYZ, projY, projZ]
  field_simp [h.radius_pos.ne']; ring

namespace FoldProfile
variable (h : FoldProfile A f)
include h
lemma foldFunction_eq_zero_iff (m b v) :
    foldFunction m A b f v = 0 ↔ (v.2.1-m)^2 = f v.1 ∧ v.2.2 = 0 := by
  simp [foldFunction, orientationSign_ne_zero, h.radius_pos.ne', sub_eq_zero,
      show (0 : TransversePlane) = (0, 0) from rfl]

lemma mem_foldCurve : v ∈ (foldCurve m A b f).support ↔ (v.2.1-m)^2 = f v.1 ∧ v.2.2 = 0 :=
  h.foldFunction_eq_zero_iff m b v

lemma conormal_foldCurve (i : v ∈ (foldCurve m A b f).support) :
    (foldCurve m A b f).conormal v = foldConormal (deriv f v.1) A v.2.1 m b :=
  Eq.trans (ite_eq_left (c := foldFunction _ _ _ _ _ = 0) i) (fderiv_foldFunction m b v h)

lemma isRegular_foldCurve (m b) : IsRegular (foldCurve m A b f) := by
  apply IsRegular.zeroLocus
  · have t := h.smooth; unfold foldFunction; fun_prop
  intro v i w; rw [fderiv_foldFunction m b v h]
  by_cases p : v.2.1 = m
  · have d : f v.1=0:= by simpa[p] using ((h.foldFunction_eq_zero_iff ..).mp i).1.symm
    refine ⟨(-2*A*w.1/(orientationSign b * deriv f v.1), 0, w.2), ?_⟩
    rw[foldConormal_apply];ext
    · simp only [p, sub_self, zero_div, mul_zero, add_zero];field_simp [orientationSign_ne_zero b, h.radius_pos.ne', h.deriv_ne_zero v.1 d]
    rfl
  refine ⟨(0, A*w.1/(orientationSign b * (v.2.1-m)), w.2), ?_⟩; rw[foldConormal_apply]; ext
  · simp only [mul_zero, zero_add]; field_simp [orientationSign_ne_zero b, h.radius_pos.ne', sub_ne_zero.mpr p]
  rfl

lemma simpleFold_of_zero (m b) (i : f x = 0) : (foldCurve m A b f).simpleFold (x, m, 0) := by
    let p : (Space→L[ℝ]ℝ) := (orientationSign b/A) • projY
    let F (w : Space) := p w-(orientationSign b/A)*m
    have t : HasFDerivAt F p (x, m, 0) := p.hasFDerivAt.sub_const _
    refine ⟨F, t.differentiableAt, Eventually.of_forall (fun w k => by
        rw [h.conormal_foldCurve k, vx_foldConormal]; change orientationSign b/A*w.2.1-orientationSign b/A*m = _; ring), ?_⟩
    rw [t.fderiv, h.conormal_foldCurve (show (x, m, 0) ∈
          (foldCurve m A b f).support from h.mem_foldCurve.mpr (by simp [i]))]
    change (orientationSign b/A)*vy _ ≠ 0; rw [vy_foldConormal];simp [orientationSign_ne_zero, h.radius_pos.ne', h.deriv_ne_zero x i]

end FoldProfile

end

end OAI.Geometry.Skein.TangleWord

namespace OAI.Geometry.Skein.TangleWord

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open Projection Lee.Diagram
variable {n : ℕ} {L M : FramedCurve} {a b c x : ℝ} {A B C : OrientedBoundary}
    {z : Word A B} {u : Word B C}

/-- Fixed horizontal heights and conormal for neat tangles. -/
structure Endpoints (n : ℕ) where
  coord : Fin n→ℝ
  sorted : StrictMono coord

namespace Endpoints
variable (R : Endpoints n)

abbrev point (i : Fin n) : TransversePlane := (R.coord i, 0)

def standard (n : ℕ) : Endpoints n := ⟨fun i => i.val, fun _ _ h => Nat.cast_lt.mpr h⟩

end Endpoints

def parallelStrands (A : OrientedBoundary) (R : Endpoints A.n) := braid A fun i _ => R.point i

variable {R : Endpoints A.n} {S : Endpoints B.n} {T : Endpoints C.n}

lemma injective_of_strictMono_fst {n} {X : Fin n→TransversePlane}
    (p : StrictMono fun i => (X i).1) :
    Injective X :=
    fun _ _ e => p.injective (congrArg Prod.fst e)

lemma isBraid_parallel : IsBraid A (fun i _ => R.point i) :=
  ⟨fun _ => contDiff_const, fun _ => injective_of_strictMono_fst R.sorted⟩

lemma points_parallelStrands : (parallelStrands A R).curve.fiber x = range R.point := fiber_braid

lemma conormal_parallelStrands (i) :
    (parallelStrands A R).conormal (x, R.point i) = strandConormal (A.directions i) 0 := by
  simpa [parallelStrands] using (isBraid_parallel (R := R) (A := A)).conormal_eq i x

lemma agreeOnFiber_parallel (g : L.ZeroOffSupport) (m : L.fiber x = range R.point)
    (p : ∀ i, L.conormal (x, R.point i) = strandConormal (A.directions i) 0) :
      AgreeOnFiber L (parallelStrands A R) x := by
  intro w; have t : (x, w) ∈ L.support ↔ (x, w) ∈ (parallelStrands A R).support := by
    change w ∈ L.fiber x ↔ w ∈ (parallelStrands A R).curve.fiber x; rw[m, points_parallelStrands]
  refine ⟨t, ?_⟩; by_cases e : (x, w) ∈ L.support
  · obtain ⟨i, rfl⟩ := (m ▸ (show w ∈ L.fiber x from e) : w ∈ range R.point)
    rw [p, conormal_parallelStrands]
  exact (g _ e).trans ((isBraid_parallel (R := R) (A := A)).isRegular.zeroOffSupport _
      (mt t.mpr e)).symm

lemma agreeNearFiber_parallel {P : Fin B.n→ℝ→TransversePlane} (h : IsBraid B P)
    (p : Fin A.n≃Fin B.n)
    (e : ∀ i, A.directions i = B.directions (p i)) (v : ∀ i, P (p i)=ᶠ[𝓝 x] fun _ => R.point i) :
    AgreeNearFiber (braid B P) (parallelStrands A R) x := by
  filter_upwards [(eventually_all.mpr v
    ).eventually_nhds] with x u
  apply agreeOnFiber_parallel h.isRegular.zeroOffSupport
  · rw[fiber_braid, ←Surjective.range_comp p.surjective (g := fun i => P i x)]; congr 1; funext i; exact u.self_of_nhds i
  intro i
  rw [← u.self_of_nhds i, h.conormal_eq, e]
  have j : P (p i) =ᶠ[𝓝 x] fun _ => R.point i := u.mono fun _ h => h i
  rw [j.deriv_eq, deriv_const]

structure Realizes (L : FramedCurve) (a b : ℝ) (R : Endpoints A.n) (S : Endpoints B.n)
    (z : Word A B) :
    Prop extends IsRegular L where
  generic : L.generic
  reads : ReadsMovie L.curve a b z
  left_collar (x : ℝ) (m : x ≤ a) : AgreeNearFiber L (parallelStrands A R) x
  right_collar (x : ℝ) (m : b ≤ x) : AgreeNearFiber L (parallelStrands B S) x

lemma Realizes.splice (p : Realizes L a c R S z) (q : Realizes M c b S T u) :
    Realizes (splice L M c) a b R T (z.cat u) := by
  have m : AgreeNearFiber L M c :=
    ((p.right_collar _ le_rfl).and (q.left_collar _ le_rfl)).mono fun _ h i =>
    (h.1 i).trans (h.2 i).symm
  refine { p.toIsRegular.splice q.toIsRegular m with
    reads := (transport_reading (fun _ j => (agreeNearFiber_splice_left m j.2).self_of_nhds) p.reads).append
         (transport_reading (fun _ j => (agreeNearFiber_splice_right m j.1).self_of_nhds) q.reads)
    generic := fun x => (le_total x c).elim (fun h => AgreeNearFiber.genericAt (agreeNearFiber_splice_left m h) (p.generic _))
         (fun h => AgreeNearFiber.genericAt (agreeNearFiber_splice_right m h) (q.generic _))
    left_collar := fun x h => ((agreeNearFiber_splice_left m (h.trans p.reads.ends.1.le)).and (p.left_collar x h)).mono
            (fun _ u i => (u.1 i).symm.trans (u.2 i))
    right_collar := fun x h => ((agreeNearFiber_splice_right m (q.reads.ends.1.le.trans h)).and (q.right_collar x h)).mono
            (fun _ u i => (u.1 i).symm.trans (u.2 i)) }

lemma exists_identity (A : OrientedBoundary) (R S : Endpoints A.n) (m : a < b) :
    ∃ L, Realizes L a b R S (.nil A) := by
  obtain ⟨c, f, k⟩ := exists_smoothRamp m
  let P (i : Fin A.n) (x) : TransversePlane := ((1-f x)*R.coord i + f x*S.coord i, 0)
  have h (x) : StrictMono (fun i => (P i x).1) := by
    intro i j e; dsimp [P]; have d := k.mem_unitInterval x; have r := R.sorted e; have t := S.sorted e
    by_cases g : f x = 0
    · simpa [g]
    have y := lt_of_le_of_ne d.1 (Ne.symm g)
    exact add_lt_add_of_le_of_lt (by gcongr; exact sub_nonneg.mpr d.2) (mul_lt_mul_of_pos_left t y)
  have v : IsBraid A P := ⟨fun _ => by dsimp [P]; have u := k.smooth;fun_prop, fun x => injective_of_strictMono_fst (h x)⟩
  refine ⟨braid A P, { v.isRegular with
    generic := fun x => genericAt_of_sorted (v.sorted (h x))
    reads := ElementaryStrip.reads (.regularStrip ⟨⟨fun x i => P i x, m.ne, fun i => (v.smooth i).continuous.continuousOn,
          fun i => (v.sorted (h b)).mem _, fun x _ _ => v.sorted (h x)⟩, m, v.sorted (h b)⟩)
    left_collar := fun x e => agreeNearFiber_parallel v (Equiv.refl _) (fun _ => rfl) (fun j =>
          (k.eventually_zero x e).mono (fun _ u=> by simp[P,u]))
    right_collar := fun x e => agreeNearFiber_parallel v (Equiv.refl _) (fun _ => rfl) (fun j =>
          (k.eventually_one x e).mono (fun _ u=> by simp[P,u])) }⟩

end

end OAI.Geometry.Skein.TangleWord

namespace OAI.Geometry.Skein.TangleWord

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open Projection Lee.Diagram
open Lee.Diagram.Position
variable {a b c : ℝ} {f : ℝ→ℝ} {n : ℕ} {ι : Type}
    {L : FramedCurve} {r : Fin (n+2)→TransversePlane}

def Endpoints.deletePair (R : Endpoints (n+2)) (i : Position n) : Endpoints n :=
    ⟨R.coord ∘ skipPair i, R.sorted.comp (by intro j k e; simp [skipPair, Fin.lt_def]; split_ifs<;>omega)⟩

lemma Endpoints.inGap_deletePair (R : Endpoints (n+2)) (i : Position n) {x : TransversePlane}
    (h : x.1 ∈ Icc (R.coord (top i)) (R.coord (bot i))) : InGap i (R.deletePair i).point x :=
  fun j => ⟨fun m => lt_of_lt_of_le (R.sorted (show skipPair i j <
          top i by simp [skipPair, top, m, Fin.lt_def])) h.1,
    fun m=> lt_of_le_of_lt h.2 (R.sorted (show bot i<skipPair i j by simp [skipPair,bot,m.not_gt,Fin.lt_def];omega))⟩

/-- Sharp criterion at a crossing bar. -/
lemma genericAt_crossing (k l : Fin (n+2)) (p : L.fiber c = range r)
    (j : ∀ i, vx (L.conormal (c, r i)) ≠ 0)
    (m : L.slope (c, r k) ≠ L.slope (c, r l))
    (u : ∀ i j, i < j → (r i).1 = (r j).1 → i = k ∧ j = l) : L.GenericAt c := by
  constructor
  · intro v i s; rw[p] at i; obtain ⟨i, rfl⟩ := i; exact (j i s).elim
  intro v w x y e d; rw[p] at x y; obtain ⟨i, rfl⟩ := x; obtain ⟨j, rfl⟩ := y
  have q {i j} (l : r i ≠ r j) (p : (r i).1 = (r j).1) := show _ ∨ _ from
     (lt_or_gt_of_ne (mt (congrArg r) l)).imp (fun h => u i j h p) (fun h => u j i h p.symm)
  have y := q e d
  constructor
  · rcases y with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩ <;> first|exact m|exact m.symm
  intro u l a b w k n t; rw[p] at l k; obtain ⟨s, rfl⟩ := l; obtain ⟨w, rfl⟩ := k
  have z := q n t; grind

set_option maxHeartbeats 600000 in
lemma exists_crossing (i : Position n) (R : Endpoints (n+2)) (x : Orientations (n+2)) (e : Bool)
    (g : a < b) :
    ∃ L, Realizes L a b R R (singletonWord (Step.cross i e x _ rfl)) := by
  obtain ⟨c, f, k⟩ := exists_smoothRamp g
  let A : OrientedBoundary := ⟨n+2, x⟩
  let τ := Permutation.swap i
  let B : OrientedBoundary := ⟨n+2, x∘τ⟩
  let T := top i; let U := bot i
  let u := R.coord T; let d := R.coord U - u
  have p : 0 < d := sub_pos.mpr (R.sorted (show top i < bot i by simp [top, bot, Fin.lt_def]))
  have Y (x) := k.mem_unitInterval x
  let s (x : ℝ) : TransversePlane := (u+f x*d, 0)
  let t (x : ℝ) : TransversePlane := (u+(1-f x)*d, (orientationSign e)*f x*(1-f x))
  let S : Endpoints n := R.deletePair i
  let P (z : ℝ) : Fin (n+2)→TransversePlane := insertPair i S.point (s z) (t z)
  have hs x : InGap i S.point (s x) := R.inGap_deletePair i ⟨by
    change u ≤ u+f x*d; linarith [mul_nonneg (Y x).1 p.le], by
    change u+f x*d ≤ _; have w := mul_le_mul_of_nonneg_right (Y x).2 p.le
    rw [show R.coord (bot i)=u+d by dsimp [d,U]; ring]; linarith⟩
  have ht x : InGap i S.point (t x) := R.inGap_deletePair i ⟨by
    change u ≤ u+(1-f x)*d; linarith [mul_nonneg (sub_nonneg.mpr (Y x).2) p.le], by
    change u+(1-f x)*d ≤ _; rw[show R.coord (bot i) = u+d by dsimp [d, U]; ring]
    nlinarith [mul_nonneg (Y x).1 p.le]⟩
  have hi : StrictMono (fun j => (S.point j).1) := S.sorted
  have a0 : ∀z < c, StrictMono fun i => (P z i).1 :=
    fun z j => insertPair_strictMono hi (hs z) (ht z) (by
      change u+f z*d < u+(1-f z)*d; gcongr; linarith [k.lt_half z j])
  have a1 : ∀z > c, StrictMono fun i => (P z (τ i)).1 := fun z j => by
      have m :=
        insertPair_strictMono hi (ht z) (hs z) (show u+(1-f z)*d < u+f z*d from add_lt_add_right
        (by nlinarith [k.half_lt z j]) u)
      rw [insertPair_swap i] at m; exact m
  have mid : (P c T).1=(P c U).1 := by simp only [k.eq_half,P,T,U,s,t,insertPair_upper,insertPair_lower];ring
  have tie i j (p : i < j) (q : (P c i).1 = (P c j).1) : i = T ∧ j = U :=
    insertPair_mono hi (hs _) (ht _) i j p (not_lt.mpr q.ge)
  have d2 : (P c T).2 ≠ (P c U).2 := by
    simp only [k.eq_half, P, T, U, s, t, insertPair_upper, insertPair_lower]; cases e<;> norm_num [orientationSign]
  have sm := k.smooth
  have q : IsBraid A (flip P) := by
    constructor
    · intro j; obtain rfl|rfl|⟨_,rfl⟩:=cover i j
      all_goals unfold flip P; simp only [insertPair_upper, insertPair_lower, insertPair_other]
      · unfold s; fun_prop
      · unfold t; fun_prop
      exact contDiff_const
    intro z; rcases lt_trichotomy z c with l|rfl|l
    · exact injective_of_strictMono_fst (a0 z l)
    · intro i j p; by_contra A
      rcases lt_or_gt_of_ne A with l|l
      · obtain ⟨rfl, rfl⟩ := tie i j l (congrArg Prod.fst p); exact d2 (congrArg Prod.snd p)
      obtain ⟨rfl, rfl⟩ := tie j i l (congrArg Prod.fst p.symm); exact d2 (congrArg Prod.snd p.symm)
    have m : Injective (P z∘τ) := injective_of_strictMono_fst (a1 z l)
    exact m.of_comp_right τ.surjective
  let L := braid A (flip P)
  have eq (x) : L.fiber x = range (P x) := fiber_braid
  have eq' (x) : L.fiber x = range (P x ∘ τ) := by rw [eq,τ.surjective.range_comp]
  have w z (l : z < c) : OrderedFiber L.curve z A (P z) := q.sorted (a0 _ l)
  have m z (l : c < z) : OrderedFiber L.curve z B (P z∘τ) := ⟨eq' z, a1 z l, fun i => by
    change signOption (vx ((braid A (flip P)).conormal (z, (flip P) (τ i) z))) = _; rw [q.conormal_eq, vx_strandConormal]; exact signOption_orientationSign _⟩
  have hit (i) : P c i ∈ L.fiber c := eq c ▸ mem_range_self i
  let D : SingularFiber L.curve a c b A B := {
    lower := k.left_lt_mid
    upper := k.mid_lt_right
    left := ⟨P, k.left_lt_mid.ne, fun i => (q.smooth i).continuous.continuousOn, hit, fun x h n =>
       w _ (lt_of_le_of_ne ((uIcc_of_lt k.left_lt_mid ▸ h) : x ∈ Icc a c).2 n)⟩
    right := ⟨fun z => P z∘τ, k.mid_lt_right.ne', fun i => (q.smooth (τ i)).continuous.continuousOn,
       fun i => hit (τ i), fun x h n => m _ (lt_of_le_of_ne
         (((uIcc_of_gt k.mid_lt_right ▸ h) : x ∈ Icc c b).1) n.symm)⟩
    singular := fun h => d2 (congrArg Prod.snd ((regularFiber_params h).2 (hit _) (hit _) mid)) }
  have lv : D.left.graph = P := rfl
  have C : ElementaryStrip L.curve a b (singletonWord (Step.cross i e x _ rfl)) := .box D <|
    (show CrossingLimits i e D.left D.right from ⟨eq _, q.injective _, fun _ => rfl, mid, by
        -- Height strictly by hand.
        rw[lv]; cases e <;> norm_num [P, s, t, k.eq_half, orientationSign]⟩)
  have d₀ := (k.smooth.differentiable (by simp) c).hasDerivAt
  have dx : (deriv (flip P T) c).1 = deriv f c * d := by
     rw [show flip P T = s from funext fun _ => insertPair_upper ..]
     exact congrArg Prod.fst (HasDerivAt.prodMk ((d₀.mul_const d).const_add u)
         (hasDerivAt_const c (0 : ℝ))).deriv
  have dy : (deriv (flip P U) c).1=-deriv f c*d := by
     rw [show flip P U = t from funext fun _ => insertPair_lower ..]
     exact congrArg Prod.fst (HasDerivAt.prodMk (((d₀.const_sub 1).mul_const d).const_add u)
       ((d₀.const_mul (orientationSign e)).mul (d₀.const_sub 1))).deriv

  refine ⟨L, { q.isRegular with
    reads := C.reads
    generic := ?_
    left_collar := ?_
    right_collar := ?_ }⟩
  · intro z
    rcases lt_trichotomy z c with l|l|l; exact genericAt_of_sorted (w _ l)
    · subst z; refine genericAt_crossing T U (eq c) ?_ ?_ tie
      · exact fun i => (congrArg vx (q.conormal_eq i c)).trans (vx_strandConormal ..) |>.trans_ne
          (orientationSign_ne_zero _)
      rw [show L.slope (c, P c T) = _ from q.slope_eq T c,
          show L.slope (c, P c U) = _ from q.slope_eq U c, dx, dy]
      nlinarith [mul_pos k.deriv_pos p]
    exact genericAt_of_sorted (m _ l)
  · intro s' t'; apply agreeNearFiber_parallel q (Equiv.refl _) (fun _ => rfl)
    intro j; filter_upwards [k.eventually_zero _ t'] with z l
    obtain rfl|rfl|⟨s',rfl⟩:=cover i j <;> simp [P,flip, s,t,l,Endpoints.point,d,u,U,T,S,Endpoints.deletePair]
  intro s' t'; apply agreeNearFiber_parallel q (τ) (fun _ => rfl)
  intro j; filter_upwards [k.eventually_one _ t'] with z l
  obtain rfl|rfl|⟨s',rfl⟩:=cover i j <;> simp [P,flip, s,t,l,Endpoints.point,d,u,U,T,S,Endpoints.deletePair,τ]

end

end OAI.Geometry.Skein.TangleWord

/-! A single Morse turn in either direction. -/

namespace OAI.Geometry.Skein.TangleWord

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open Projection Lee.Diagram
open Lee.Diagram.Position
variable {n : ℕ}
    {L : FramedCurve} {a b c d x l r m A : ℝ} {f : ℝ→ℝ}

lemma genericAt_of_simpleFold (L : FramedCurve) (h : L.separated x)
    (v : ∀v ∈ L.fiber x, vx (L.conormal (x, v)) = 0 →
       vy (L.conormal (x, v)) ≠ 0 ∧ L.simpleFold (x, v) ∧ ∀w ∈ L.fiber x, w ≠ v→vx (L.conormal (x, w)) ≠ 0) : L.GenericAt x :=
  ⟨fun i m t => let ⟨j, k, a⟩ := v i m t; ⟨j, k, a, h⟩, fun _ _ p q e t => (e (h p q t)).elim⟩

-- Assemble either fold from geometry independent of direction.
open Real

structure FoldStrands (L : FramedCurve) (i : Position n) (R : Endpoints (n+2)) (x : Orientations n)
    (y : Orientations (n+2))
      (f : ℝ→ℝ) (P : ℝ→Fin (n+2)→TransversePlane) : Prop extends IsRegular L where
  generic : L.generic
  continuous (j) : Continuous fun x => P x j
  agree_of_neg (x') (m : f x' < 0) : AgreeOnFiber L (parallelStrands ⟨n, x⟩ (R.deletePair i)) x'
  coalesce_of_zero (x') (m : f x' = 0) :
    L.fiber x' = range (P x') ∧
    (∀j, P x' (skipPair i j) = (R.deletePair i).point j) ∧ P x' (top i) = P x' (bot i) ∧
    ¬ RegularFiber L.curve x' ∧ ∀ u v, u < v→ P x' u = P x' v→u = top i ∧ v = bot i
  sorted_of_pos (x') (m : 0 < f x') : OrderedFiber L.curve x' ⟨_, y⟩ (P x')
  agree_at_endpoint (x') (m : f=ᶠ[𝓝 x'] fun _ => ((R.coord (bot i)-R.coord (top i))/2)^2) : AgreeNearFiber L (parallelStrands ⟨_, y⟩ R) x'

namespace FoldStrands
variable {z : ℝ} {x : Orientations n} {y : Orientations (n+2)} {i : Position n}
  {R : Endpoints (n+2)}
    {P : ℝ→Fin (n+2)→TransversePlane} (k : FoldStrands L i R x y f P)

include k in
lemma sorted_of_neg (m : f z < 0) : OrderedFiber L.curve z ⟨_, x⟩ (R.deletePair i).point :=
  AgreeOnFiber.sorted (fun u => (k.agree_of_neg z m u).symm) (isBraid_parallel.sorted (x := z)
      (R.deletePair i).sorted)

include k in
protected lemma exists_foldLimits (p : a ≠ c) (q : b ≠ c) (h : f c = 0)
    (l : ∀ z ∈ uIcc a c, z ≠ c → f z < 0) (r : ∀ z ∈ uIcc b c, z ≠ c → 0 < f z) :
    ∃ (s : StrandGraphs L.curve a c ⟨_, x⟩) (t : StrandGraphs L.curve b c ⟨_, y⟩),
      FoldLimits i s t ∧ ¬RegularFiber L.curve c := by
  obtain ⟨o, v, d, g, x⟩ := k.coalesce_of_zero c h
  have y (j) : P c j ∈ L.fiber c := o ▸ mem_range_self j
  exact ⟨⟨fun _ => (R.deletePair i).point, p, fun _ => continuous_const.continuousOn,
        fun j => v j ▸ y (skipPair i j), fun z h n => k.sorted_of_neg (l z h n)⟩,
     ⟨P, q, fun j => (k.continuous j).continuousOn, y, fun x h n => k.sorted_of_pos _ (r x h n)⟩,
     ⟨o, fun j => (v j).symm, d, fun {i j} => x i j⟩, g⟩

end FoldStrands

@[simp] lemma signOption_mul_pos (b : Bool) (y : ℝ) (t : 0 < y) :
    signOption (orientationSign b*y) = some b := by
  cases b<;> simp [orientationSign, signOption, t.ne', t, t.not_gt]

set_option maxHeartbeats 600000 in
lemma exists_foldStrands (i : Position n) (R : Endpoints (n+2)) (x : Orientations n)
    (y : Orientations (n+2)) (a : CupDirections i x y)
    (h : FoldProfile ((R.coord (bot i) - R.coord (top i))/2) f) : ∃ L P,
      FoldStrands L i R x y f P := by
  let T := top i; let U := bot i; let m := (R.coord (top i)+R.coord (bot i))/2
  let d := (R.coord (bot i) - R.coord (top i))/2
  have h : FoldProfile d f := h
  have z : 0 < d := h.radius_pos
  have lo : R.coord (top i)=m-d:=by unfold m d;ring
  have hi : R.coord (bot i)=m+d:=by unfold m d;ring
  let R' := R.deletePair i
  let M := parallelStrands ⟨_, x⟩ R'
  let N := foldCurve m d (y U) f
  let L := union M N
  have s : IsRegular M := isBraid_parallel.isRegular
  have t : IsRegular N := h.isRegular_foldCurve m (y U)
  have mEq (v k) : (v, k) ∈ M.support ↔ k ∈ range R'.point :=
    show k ∈ (parallelStrands (OrientedBoundary.mk _ x) R').curve.fiber v ↔ _ from
     points_parallelStrands ▸ Iff.rfl
  have K {w : Space} : w ∈ N.support ↔ (w.2.1-m)^2 = f w.1 ∧ w.2.2 = 0 := h.mem_foldCurve
  let S (z) : TransversePlane := (m - √(f z), 0); let Q (z) : TransversePlane := (m+√(f z), 0)
  let P (z) := insertPair i R'.point (S z) (Q z)
  have j z' (v : TransversePlane) (j : v ∈ N.fiber z') : InGap i R'.point v := by
    have e : (v.1-m)^2 = f z' := (K.mp j).1
    have t : (-d ≤ v.1-m ∧ v.1-m ≤ d) :=
      ⟨by nlinarith [h.le_radius_sq z'], by nlinarith [h.le_radius_sq z']⟩
    exact R.inGap_deletePair i ⟨by rw [lo]; linarith[t.1], by rw [hi];linarith[t.2]⟩
  have u : Disjoint M.support N.support := disjoint_left.mpr fun w p v => by
    obtain ⟨g, e⟩ := (mEq w.1 w.2).mp p
    have b := j w.1 w.2 v g
    rw[e] at b; rcases lt_or_ge g.val i.val with m|m
    · exact lt_irrefl _ (b.1 m)
    exact lt_irrefl _ (b.2 m)
  have r : IsRegular L := s.union t u
  have en (z) (j) : (z, R'.point j) ∈ M.support := (mEq ..).mpr (mem_range_self _)
  have seg (z j) : L.conormal (z, R'.point j) = strandConormal (x j) 0 :=
     ((agreeNear_union s t u).1 (en z j)).self_of_nhds.conormal_eq.symm.trans (conormal_parallelStrands (A := ⟨_, x⟩) j)
  have n (z) (k) (p : (z, k) ∈ N.support) :
      L.conormal (z, k) = foldConormal (deriv f z) d k.1 m (y U) :=
     ((agreeNear_union s t u).2 p).self_of_nhds.conormal_eq.symm.trans (h.conormal_foldCurve p)
  have over x (e : 0 ≤ f x) (v : TransversePlane) : v ∈ N.fiber x ↔ v = S x ∨ v = Q x := by
    rw [show v ∈ N.fiber x ↔ _ from K (w := (x, v))]
    dsimp
    have h0 := sq_sqrt e
    constructor
    · rintro ⟨a, b⟩
      by_cases t : v.1 < m
      · exact Or.inl (Prod.ext (show v.1 = m-√(f x) by nlinarith [sqrt_nonneg (f x)]) b)
      exact Or.inr (Prod.ext (show v.1 = m+√(f x) by nlinarith [sqrt_nonneg (f x)]) b)
    rintro (rfl|rfl) <;> dsimp [S,Q] <;> exact ⟨by nlinarith,rfl⟩
  have s0 {z' : ℝ} (e : 0 ≤ f z') := (over z' e (S z')).mpr (Or.inl rfl)
  have s1 {z' : ℝ} (e : 0 ≤ f z') := (over z' e (Q z')).mpr (Or.inr rfl)
  have eq (z') (e : 0 ≤ f z') : L.fiber z' = range (P z') := by
    ext v; rw [show v ∈ L.fiber _ ↔ (z', v) ∈ M.support ∨ v ∈ N.fiber _ from mem_union, mEq,
               over _ e, mem_insertPair]; tauto
  have pad z' (m : f z' < 0) : L.fiber z' = range R'.point := by
    ext x
    rw [← mEq z' x]; exact (show _ ↔ _ from mem_union).trans (or_iff_left (fun s => m.not_ge (((K (w := (z', x))).mp s).1 ▸ sq_nonneg _)))
  have low z' (m : f z' < 0) : AgreeOnFiber L M z' :=
    agreeOnFiber_parallel (A := ⟨_, x⟩) r.zeroOffSupport (pad z' m) (seg z')
  have far z' (e : 0 < f z') : OrderedFiber L.curve z' ⟨_, y⟩ (P z') := by
    have v := sqrt_pos.mpr e
    refine ⟨eq z' e.le, insertPair_strictMono R'.sorted (j _ _ (s0 e.le)) (j _ _ (s1 e.le))
      (show m-√(f z')<m+√(f z') by linarith),?_⟩
    intro k; obtain rfl|rfl|⟨u,rfl⟩:=cover i k
    · simp only [P, FramedCurve.curve, insertPair_upper, n _ _ (s0 e.le), vx_foldConormal]
      rw [show (S z').1-m = - √(f z') by dsimp[S];ring]
      have x : orientationSign (y U)= - orientationSign (y (top i)) := by rw [show y U=_ from a.1]; cases y (top i)<;>norm_num [orientationSign]
      rw[x, neg_div, neg_mul_neg, signOption_mul_pos _ _ (div_pos v z)]
    · simp only [P, FramedCurve.curve, insertPair_lower, n _ _ (s1 e.le), vx_foldConormal]
      exact signOption_mul_pos _ _ (div_pos (sub_pos.mpr (by change m < m+ _;linarith)) z)
    change _ = some (y _)
    rw [show y (skipPair i u) = x u from congrFun a.2 u]
    simp only [P, FramedCurve.curve, insertPair_other, seg, vx_strandConormal,
        signOption_orientationSign]

  have key (x : ℝ) (y : f x = 0) : (x, m, 0) ∈ N.support := K.mpr (by simp [y])
  have zero (z:ℝ) (y:f z=0) : vx (L.conormal (z,m,0))=0 := by rw [n _ _ (key z y)]; simp only [vx_foldConormal,sub_self,zero_div,mul_zero]
  refine ⟨L, P, { r with
    generic := ?_
    continuous := ?_
    agree_of_neg := low
    coalesce_of_zero := ?_
    sorted_of_pos := far
    agree_at_endpoint := ?_}⟩
  · intro W; rcases lt_trichotomy (f W) 0 with l|l|l
    · apply genericAt_of_sorted ((AgreeOnFiber.sorted (fun z => (low _ l z).symm))
           (show OrderedFiber M.curve W ⟨_, x⟩ R'.point from isBraid_parallel.sorted R'.sorted))
    swap
    · exact genericAt_of_sorted (far W l)
    have y v (p : v ∈ L.fiber W) : v.2 = 0 := by
      rcases mem_union.mp p with p|p
      · obtain ⟨i, rfl⟩ := (mEq ..).mp p; rfl
      exact (K.mp p).2
    have G v (p : v ∈ L.fiber W) (h : vx (L.conormal (W, v)) = 0) : v = (m, 0) := by
      rcases mem_union.mp p with p|p
      · obtain ⟨i, rfl⟩ := (mEq ..).mp p
        simp [seg, orientationSign_ne_zero] at h
      rcases (over _ l.ge v).mp p with rfl|rfl <;> simp [S,Q,l]
    apply genericAt_of_simpleFold L (fun _ i _ k v => Prod.ext v ((y _ i).trans (y _ k).symm))
    intro v p j; obtain rfl := G v p j
    refine ⟨by rw [n _ _ (key _ l)];simp [orientationSign_ne_zero,h.deriv_ne_zero W l,z.ne'],
      AgreeNear.simpleFold ((agreeNear_union s t u).2 (key W l)) (h.simpleFold_of_zero _ _ l), fun v p j h => j (G v p h)⟩
  · have g := h.smooth.continuous
    intro k; obtain rfl|rfl|⟨_,rfl⟩:=cover i k <;> simp only [P,insertPair_upper,insertPair_other,insertPair_lower,S,Q] <;> fun_prop
  · intro w k; exact ⟨eq w k.ge,fun j=> insertPair_other .., by simp [P,k,S,Q],
      fun l => (regularFiber_params l).1 _ (mem_union.mpr (Or.inr (key _ k))) (zero w k), fun u v l d =>
      insertPair_mono R'.sorted (j _ _ (s0 k.ge)) (j _ _ (s1 k.ge)) u v l (not_lt.mpr (congrArg Prod.fst d).ge)⟩
  intro x' m'
  filter_upwards [m'.eventually.eventually_nhds] with W vy
  have e : f W = d^2 := vy.self_of_nhds
  have p : 0 ≤ f W := e ▸ sq_nonneg d
  have V : deriv f W=0 := by rw [show deriv f W=_ from EventuallyEq.deriv_eq vy,deriv_const]
  have m0 : R.point (top i)= S W := by simp [Endpoints.point,S,e,sqrt_sq z.le,lo]
  have m1 : R.point (bot i)= Q W := by simp [Endpoints.point,Q,e,sqrt_sq z.le,hi]
  apply agreeOnFiber_parallel r.zeroOffSupport
  · rw [eq _ p]; congr 1; funext j; obtain rfl|rfl|⟨s,rfl⟩:=cover i j
    all_goals simp [P, m0, m1]
    rfl
  intro j; obtain rfl|rfl|⟨k,rfl⟩:=cover i j
  · rw [m0, n _ _ (s0 p), V, ←m0]
    apply ContinuousLinearMap.ext; intro w; simp only [foldConormal_apply, lo, strandConormal_apply]
    have x : orientationSign (y U)= -orientationSign (y (top i)) := by rw [show y U=_ from a.1]; cases y (top i)<;> norm_num [orientationSign]
    simp [x, z.ne']
  · rw [m1, n _ _ (s1 p), V, ←m1]
    apply ContinuousLinearMap.ext; intro w; simp [foldConormal_apply, z.ne', hi, strandConormal_apply, U]
  exact (show L.conormal (W, R.point (skipPair i k)) = strandConormal (y (skipPair i k)) 0 from
    (show x k = y (skipPair i k) from (congrFun a.2 k).symm) ▸ seg W k)

end

end OAI.Geometry.Skein.TangleWord

/-! ## Build a neatly presented framed tangle from a word (and a link in the closed case) -/

namespace OAI.Geometry.Skein.TangleWord

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open Projection Lee.Diagram
open Lee.Diagram.Position
variable {n : ℕ} {L : FramedCurve} {a b : ℝ} {f : ℝ→ℝ} {A B : OrientedBoundary}

lemma exists_cup_cap (i : Position n) (R : Endpoints (n+2)) (x : Orientations n)
    (y : Orientations (n+2)) (w : CupDirections i x y) (p : a < b) :
    (∃ L, Realizes L a b (R.deletePair i) R (singletonWord (Step.cup i x y w))) ∧
       (∃ M, Realizes M a b R (R.deletePair i) (singletonWord (Step.cap i x y w))) := by
  let d := (R.coord (bot i)-R.coord (top i))/2
  have v : 0 < d :=
    div_pos (sub_pos.mpr (R.sorted (show top i < bot i by simp [top, bot, Fin.lt_def])))
      (by norm_num)
  obtain ⟨c, f, d0, d1, t, t', l, r, z, h, k⟩ := FoldProfile.exists_transition d v p
  have m x (p : x ∈ uIcc a c) (t : x ≠ c) : f x < 0 :=
    l _ (lt_of_le_of_ne (((uIcc_of_lt d0 ▸ p) : x ∈ Icc a c).2) t)
  have j x (p : x ∈ uIcc b c) (t : x ≠ c) : 0 < f x :=
    r _ (lt_of_le_of_ne (((uIcc_of_gt d1 ▸ p) : x ∈ Icc c b).1) t.symm)
  constructor
  · obtain ⟨L, P, s⟩ := exists_foldStrands i R x y w t
    obtain ⟨S, T, u, v⟩ := s.exists_foldLimits d0.ne d1.ne' z m j
    exact ⟨L, { s.toIsRegular with
      generic := s.generic
      reads := ElementaryStrip.reads (.box (SingularFiber.mk d0 d1 S T v) u)
      left_collar := fun x p => (eventually_lt_nhds (p.trans_lt d0)).mono (fun x u => s.agree_of_neg _ (l x u))
      right_collar := fun x q => s.agree_at_endpoint x (h _ q) } ⟩
  have u : FoldProfile d (-f) := ⟨v, t.smooth.neg, t', fun x p => by
    rw [deriv.neg]; exact neg_ne_zero.mpr (t.deriv_ne_zero x (by simpa using p))⟩
  obtain ⟨L, P, s⟩ := exists_foldStrands i R x y w u
  obtain ⟨S, T, u, v⟩ := s.exists_foldLimits d1.ne' d0.ne (by simp [z])
     (fun x p n => neg_lt_zero.mpr (j x p n)) (fun x p n => neg_pos.mpr (m x p n))
  exact ⟨L, { s.toIsRegular with
    generic := s.generic
    reads := ElementaryStrip.reads (.box (SingularFiber.mk d0 d1 T S v) u)
    right_collar := fun x p => (eventually_gt_nhds (d1.trans_le p)).mono (fun x u => s.agree_of_neg _ (neg_lt_zero.mpr (r x u)))
    left_collar := fun x p => s.agree_at_endpoint x ((show -f=ᶠ[_] -(fun _ : ℝ => -(d^2)) from EventuallyEq.neg (k x p)).mono
          (fun z t => Eq.trans t (show -(-(d^2)) = d^2 from neg_neg _))) } ⟩

lemma exists_step (x : Step A B) (R : Endpoints A.n) (S : Endpoints B.n) (m : a < b) :
    ∃ L, Realizes L a b R S (singletonWord x) := by
  obtain ⟨c, j, k⟩ := exists_between m
  cases x with
  | cup i x y w =>
    obtain ⟨L, e⟩ := exists_identity ⟨_, x⟩ R (S.deletePair i) j
    obtain ⟨M, p⟩ := (exists_cup_cap i S x y w k).1; exact ⟨_, e.splice p⟩
  | cap i x y w =>
    obtain ⟨L, e⟩ := exists_identity ⟨_, x⟩ (R.deletePair i) S k
    obtain ⟨M, p⟩ := (exists_cup_cap i R x y w j).2; exact ⟨_, p.splice e⟩
  | cross i e x y w =>
    subst y; obtain ⟨L, v⟩ := exists_crossing i S x e k
    obtain ⟨M, p⟩ := exists_identity ⟨_, x⟩ R S j; exact ⟨_, p.splice v⟩

/-- Crossing words realized in ℝ-three, exactly prescribed x region. -/
theorem exists_realization (z : Word A B) (R : Endpoints A.n) (S : Endpoints B.n) (m : a < b) :
    ∃ L, Realizes L a b R S z := by
  induction z generalizing a b
  · exact exists_identity _ _ _ m
  rename_i A B C x y ih; obtain ⟨c, p, q⟩ := exists_between m
  obtain ⟨L, t⟩ := exists_step x R (Endpoints.standard _) p
  obtain ⟨M, w⟩ := ih (Endpoints.standard _) S q
  exact ⟨_, t.splice w⟩

end

end OAI.Geometry.Skein.TangleWord
