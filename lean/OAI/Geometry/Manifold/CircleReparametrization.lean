import OAI.Geometry.Skein.FramedCurve.Components
import OAI.Geometry.Skein.FramedFamily.CompactIsotopies

/-!
Lifting to the real line and interpolating increasing profiles constructs smooth reparametrizations
of the circle.
-/

/-! Angles in turns. Lifted orientation-preserving diffeomorphisms of the circle. -/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

lemma spin_add (x y : ℝ) : spin (x+y) = spin x * spin y := by simp [spin, mul_add]

lemma spin_zero : spin 0 = 1 := by simp [spin]

lemma spin_neg (x) : spin (-x) = (spin x)⁻¹ := by simp [spin]

lemma spin_sub (x y) : spin (x-y) = spin x / spin y := by
  simp [sub_eq_add_neg, spin_add, spin_neg, div_eq_mul_inv]

lemma spin_z (x : ℝ) (i : ℤ) : spin (x+i) = spin x := spin_eq.mpr ⟨i, rfl⟩

lemma spin_half : spin (1/2) = -1 := by
  rw [spin, show 2*Real.pi*(1/2) = Real.pi by ring]; apply Subtype.ext; simp

lemma spin_surj : Surjective spin := fun _ => image_subset_range _ _ (spin_bij.surjOn (mem_univ _))

lemma spin_continuous : Continuous spin :=
  continuous_iff_continuousAt.mpr fun x => (spin_here x).continuous

lemma spin_ne {x y} (h : x < y) (h' : y < x+1) : spin x ≠ spin y := by
  rintro e; obtain ⟨i, r⟩ := spin_eq.mp e
  have l : -1 < i := by exact_mod_cast (show -1 < (i:ℝ) by linarith)
  have u : i < 0 := by exact_mod_cast (show (i:ℝ) < 0 by linarith)
  omega

lemma spin_bijIco (a) : BijOn spin (Ico a (a+1)) univ := by
  refine ⟨mapsTo_univ .., ?_, ?_⟩
  · intro x hx y hy e
    rcases lt_trichotomy x y with l|l|l
    · exact (spin_ne l (by linarith [hx.1, hy.2]) e).elim
    · exact l
    · exact (spin_ne l (by linarith [hy.1, hx.2]) e.symm).elim
  · intro z _
    obtain ⟨y, rfl⟩ := spin_surj z
    obtain ⟨n, hn⟩ := existsUnique_add_zsmul_mem_Ico (show (0 : ℝ) < 1 by norm_num) y a
    refine ⟨y+n, ?_, spin_z ..⟩
    simpa using hn.1

/-- Angle based at cut a, left-inclusive. -/
def liftAngle (a : ℝ) : Circle → ℝ := invFunOn spin (Ico a (a+1))

lemma liftAngle_mem (a x) : liftAngle a x ∈ Ico a (a+1) :=
  (spin_bijIco a).surjOn.mapsTo_invFunOn (mem_univ _)

lemma spin_liftAngle (a x) : spin (liftAngle a x) = x :=
  (spin_bijIco a).surjOn.rightInvOn_invFunOn (mem_univ _)

lemma liftAngle_spin {a x} (hx : x ∈ Ico a (a+1)) : liftAngle a (spin x) = x :=
  (spin_bijIco a).injOn.leftInvOn_invFunOn hx

lemma liftAngle_self (a) : liftAngle a (spin a) = a := liftAngle_spin (by simp)

lemma liftAngle_inj (a) : Injective (liftAngle a) := LeftInverse.injective (spin_liftAngle a)

lemma liftAngle_gt {a x} (h : x ≠ spin a) : a < liftAngle a x :=
  lt_of_le_of_ne (liftAngle_mem a x).1 fun e => h <| (liftAngle_inj a) <| e.symm.trans (liftAngle_self _).symm

lemma spin_lift {x a} (h : x ≠ spin a) : ∃ b ∈ Ioo a (a+1), spin b = x :=
  ⟨_, ⟨liftAngle_gt h, (liftAngle_mem a x).2⟩, spin_liftAngle ..⟩

/-- Lift of a positively oriented circle diffeomorphism. -/
structure CircleLift extends Collars.IncreasingDiffeo where
  step : ∀ x, fn (x+1) = fn x+1

instance : CoeFun CircleLift fun _ => ℝ → ℝ := ⟨fun w => w.fn⟩

namespace CircleLift
variable (p q : CircleLift)

lemma step_z (x) (i : ℤ) : p (x+i) = p x+i := by
  have h : Periodic (fun y => p y - y) 1 := fun y => by dsimp; rw [p.step]; ring
  have e := h.zsmul i x
  simp only [zsmul_eq_mul, mul_one] at e
  linarith

def act (z) := spin (p (liftAngle 0 z))

lemma act_spin (x) : p.act (spin x) = spin (p x) := by
  obtain ⟨i, e⟩ := spin_eq.mp (spin_liftAngle 0 (spin x))
  rw [act, e, p.step_z, spin_z]

lemma act_positive :
    Orientation.PreservesOrientation Orientation.circleOrientation Orientation.circleOrientation
      p.act := by
  apply spin_positive.of_comp_right spin_surj
  rw [show p.act ∘ spin = spin ∘ p from funext p.act_spin]
  exact p.positive.comp spin_positive

def refl : CircleLift := ⟨.refl, fun _ => rfl⟩

def translate (b : ℝ) : CircleLift := ⟨.translate b, fun x => by change (x+1)+b = (x+b)+1; ring⟩

def trans : CircleLift := ⟨p.toIncreasingDiffeo.trans q.toIncreasingDiffeo, fun x => by
  change q (p (x+1)) = q (p x)+1
  rw [p.step, q.step]⟩

def symm : CircleLift :=
  ⟨p.toIncreasingDiffeo.symm, fun x => p.inj (by rw [p.step, p.right, p.right])⟩

def blend (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : CircleLift :=
  ⟨p.toIncreasingDiffeo.blend q.toIncreasingDiffeo t h, fun x => by
    change (1-t)*p (x+1) + t*q (x+1) = ((1-t)*p x + t*q x)+1
    rw [p.step, q.step]; ring⟩

lemma act_refl (z) : refl.act z = z := by
  obtain ⟨x, rfl⟩ := spin_surj z
  exact refl.act_spin x

lemma act_translate (b z) : (translate b).act z = z * spin b := by
  obtain ⟨x, rfl⟩ := spin_surj z
  exact ((translate b).act_spin x).trans (spin_add x b)

lemma act_trans (z) : (p.trans q).act z = q.act (p.act z) := by
  obtain ⟨x, rfl⟩ := spin_surj z
  rw [act_spin, act_spin, act_spin]
  rfl

lemma act_left (z) : p.symm.act (p.act z) = z := by
  obtain ⟨x, rfl⟩ := spin_surj z
  rw [act_spin, act_spin]
  exact congrArg spin (p.left x)

lemma act_right (z) : p.act (p.symm.act z) = z := by
  obtain ⟨x, rfl⟩ := spin_surj z
  rw [act_spin, act_spin]
  exact congrArg spin (p.right x)

lemma act_inj : Injective p.act := LeftInverse.injective p.act_left

lemma act_surj : Surjective p.act := RightInverse.surjective p.act_right

@[ext] lemma ext {p q : CircleLift} (e : ∀ x, p x = q x) : p = q := by
  rcases p with ⟨⟨p, _⟩, _⟩
  rcases q with ⟨⟨q, _⟩, _⟩
  obtain rfl : p = q := funext e
  rfl

lemma periodize (p : Collars.IncreasingDiffeo) (a : ℝ)
    (h : ∀ᶠ x in 𝓝 a, p (x+1) = p x+1) :
    ∃ w : CircleLift, ∀ x ∈ Icc a (a+1), w.fn =ᶠ[𝓝 x] p.fn := by
  let d x := p (a+x) - (a+x)
  have k : d =ᶠ[𝓝 0] fun x => d (x+1) := by
    have t : Tendsto (a+·) (𝓝 0) (𝓝 a) := by
      simpa [ContinuousAt] using (continuous_const.add continuous_id').continuousAt
        (x := (0 : ℝ)) (f := fun x => a+x)
    filter_upwards [t.eventually h] with x e
    dsimp [d]
    rw [← add_assoc, e]; ring
  obtain ⟨g, hg⟩ := spin_loop d k
  let w x := x + g (spin (x-a))
  have eq : ∀ x ∈ Icc a (a+1), w =ᶠ[𝓝 x] p.fn := by
    rintro x ⟨l, u⟩
    filter_upwards [(continuous_id'.sub continuous_const).continuousAt.eventually
      (hg (x-a) ⟨by linarith,by linarith⟩)] with y e
    dsimp [w]
    simp only [Pi.sub_apply, d, add_sub_cancel, comp_apply] at e
    rw [← e]; ring
  have shift (x : ℝ) (i : ℤ) : w (x+i) = w x+i := by
    dsimp [w]
    rw [add_sub_right_comm, spin_z]
    ring
  have pos :
      Orientation.PreservesOrientation Orientation.realOrientation Orientation.realOrientation
        w := by
    refine Orientation.positive_of fun x => ?_
    obtain ⟨i, e⟩ := spin_eq.mp (spin_liftAngle a (spin x))
    have m : x+i ∈ Icc a (a+1) := e ▸ Ico_subset_Icc_self (liftAngle_mem ..)
    let v :=
      ((Collars.IncreasingDiffeo.translate i).trans p).trans (Collars.IncreasingDiffeo.translate
          (-i))
    apply (v.positive.pointwise x).germ
    filter_upwards [(Collars.IncreasingDiffeo.translate i).continuous.continuousAt.eventually
        (eq _ m)] with y hy
    change p (y+i) + -↑i = w y
    change w (y+i) = p (y+i) at hy
    rw [← hy, shift]
    ring
  have sm : ContDiff ℝ ∞ w := pos.regular.contMDiff.contDiff
  have step (x) : w (x+1) = w x+1 := by simpa using shift x 1
  refine ⟨⟨⟨w, sm, fun x => (Orientation.emitsReal_iff _).mp (pos.preserves x), ?_⟩, step⟩, eq⟩
  intro y
  obtain ⟨i, e⟩ := spin_eq.mp (spin_liftAngle (w a) (spin y))
  have m : y+i ∈ Icc (w a) (w a+1) := e ▸ Ico_subset_Icc_self (liftAngle_mem ..)
  rw [← step] at m
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith) sm.continuous.continuousOn m
  refine ⟨x+↑(-i), ?_⟩
  rw [shift, hx]
  simp

end CircleLift

lemma profile_interpolation {s : Set ℝ} {f : ℝ → ℝ} (sf : s.Finite)
    (m : StrictMonoOn f s) : ∃ p : Collars.IncreasingDiffeo,
      ∀ x ∈ s, ∀ᶠ y in 𝓝 x, p y = y + (f x - x) := by
  lift s to Finset ℝ using sf
  induction s using Finset.induction_on_min with
  | empty => exact ⟨.refl,by simp⟩
  | insert a s l ih =>
    rw [Finset.coe_insert] at *
    let t := Collars.IncreasingDiffeo.translate (f a-a)
    rcases s.eq_empty_or_nonempty with e|e
    · exact ⟨t, by rw [e]; simp; exact Eventually.of_forall fun _ => rfl⟩
    let b := s.min' e
    have hb := s.min'_mem e
    obtain ⟨p, hp⟩ := ih (m.mono (subset_insert ..))
    have h : t a < p b := by
      change a + (f a - a) < p b
      rw [(hp b hb).self_of_nhds]
      linarith [m (mem_insert _ _) (mem_insert_of_mem _ hb) (l b hb)]
    obtain ⟨q, i, j, hi, hj, L, U⟩ := t.splice p (l b hb) h
    refine ⟨q, ?_⟩
    rintro x (rfl|hx)
    · filter_upwards [eventually_lt_nhds hi] with y hy using L _ hy.le
    · have hxj := lt_of_lt_of_le hj (s.min'_le x hx)
      filter_upwards [eventually_gt_nhds hxj, hp x hx] with y hy ey using (U _ hy.le).trans ey

theorem CircleLift.fit {ι : Type*} [Finite ι] {a b : ℝ} (f g : ι → ℝ)
    (hf : ∀ i, f i ∈ Ioo a (a+1)) (hg : ∀ i, g i ∈ Ioo b (b+1))
    (m : ∀ i j, f i < f j ↔ g i < g j) :
    ∃ w : CircleLift, (∀ᶠ x in 𝓝 a, w x = x + (b-a)) ∧
      ∀ i, ∀ᶠ x in 𝓝 (f i), w x = x + (g i - f i) := by
  classical
  let h x := if e : x ∈ range f then g e.choose else x+(b-a)
  have hi (i) : h (f i) = g i := by
    have r := mem_range_self (f := f) i
    rw [show h (f i) = g r.choose from dite_eq_left r]
    exact le_antisymm
      (not_lt.mp (mt (m _ _).mpr (by rw [r.choose_spec]; simp)))
      (not_lt.mp (mt (m _ _).mpr (by rw [r.choose_spec]; simp)))
  have ha : h a = b := by
    have k : a ∉ range f := by rintro ⟨i,e⟩; exact (hf i).1.ne e.symm
    rw [show h a = a+(b-a) from dite_eq_right k]; ring
  have hb : h (a+1) = b+1 := by
    have k : a+1 ∉ range f := by rintro ⟨i,e⟩; exact (hf i).2.ne e
    rw [show h (a+1) = a+1+(b-a) from dite_eq_right k]
    ring
  have H : StrictMonoOn h (insert a (insert (a+1) (range f))) := by
    intro x hx y hy l
    rcases hx with e|e|⟨i,rfl⟩ <;> try subst x
    all_goals rcases hy with e|e|⟨j,rfl⟩ <;> try subst y
    all_goals simp only [hi, ha, hb]
    · linarith
    · linarith
    · exact (hg j).1
    · linarith
    · linarith
    · exact ((hf j).2.not_gt l).elim
    · exact ((hf i).1.not_gt l).elim
    · exact (hg i).2
    · exact (m i j).mp l
  obtain ⟨p, hp⟩ := profile_interpolation (((finite_range f).insert _).insert _) H
  have L := hp _ (mem_insert ..)
  have R := hp _ (mem_insert_of_mem _ (mem_insert ..))
  rw [ha] at L
  rw [hb] at R
  obtain ⟨w, e⟩ := periodize p a (by
    have t : Tendsto (fun x => x+1) (𝓝 a) (𝓝 (a+1)) :=
      (continuous_id'.add continuous_const).continuousAt
    filter_upwards [t.eventually R, L] with x r l
    rw [r, l]; ring)
  refine ⟨w, ((e a (by simp)).and L).mono fun x k => k.1.trans k.2, fun i => ?_⟩
  have P := hp (f i) (by simp)
  rw [hi] at P
  exact ((e _ (Ioo_subset_Icc_self (hf i))).and P).mono fun x k => k.1.trans k.2

theorem CircleLift.two {x y a b : Circle} (h : x ≠ y) (k : a ≠ b) :
    ∃ w : CircleLift, w.act x = a ∧ w.act y = b := by
  obtain ⟨x, rfl⟩ := spin_surj x
  obtain ⟨a, rfl⟩ := spin_surj a
  obtain ⟨y, hy, rfl⟩ := spin_lift h.symm
  obtain ⟨b, hb, rfl⟩ := spin_lift k.symm
  obtain ⟨w, p, q⟩ := fit (fun _ : Unit => y) (fun _ => b)
    (fun _ => hy) (fun _ => hb) (by simp)
  refine ⟨w, ?_, ?_⟩
  · rw [act_spin, p.self_of_nhds]; simp
  · rw [act_spin, (q ()).self_of_nhds]; simp

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {m n : ℕ} {P : OpenManifold m} {Q : OpenManifold n} {f : P.X → Q.X}
variable {p q : P.X → Manifold.PlanarIsotopy.CircleLift} {x : P.X}

lemma Skein.FramedFamily.SmoothAt.postSmoothAt {l : ℕ} {L : OpenManifold l}
    (hf : SmoothAt P Q f x) {g : Q.X → L.X}
    (hg : SmoothAt Q L g (f x)) : SmoothAt P L (fun y => g (f y)) x := hg.comp hf

def Manifold.PlanarIsotopy.SmoothFamilyAt (P : OpenManifold m)
    (p : P.X → Manifold.PlanarIsotopy.CircleLift) (x : P.X) :
    Prop :=
 ∀ y, SmoothAt (P.prod R) R (fun z => p z.1 z.2) (x, y)

lemma Manifold.PlanarIsotopy.SmoothFamilyAt.eval {t : P.X → ℝ}
    (h : Manifold.PlanarIsotopy.SmoothFamilyAt P p x) (ht : SmoothAt P R t x) :
    SmoothAt P R (fun y => p y (t y)) x :=
 (smoothAt_id.pair ht).postSmoothAt (h _)

lemma Manifold.PlanarIsotopy.SmoothFamilyAt.const (w : Manifold.PlanarIsotopy.CircleLift) :
    Manifold.PlanarIsotopy.SmoothFamilyAt P (fun _ => w) x :=
 fun _ => (w.localDiffeoAt _).smoothAt.comp smoothAt_snd

lemma Manifold.PlanarIsotopy.SmoothFamilyAt.pull {w : Q.X → Manifold.PlanarIsotopy.CircleLift}
    (h : Manifold.PlanarIsotopy.SmoothFamilyAt Q w (f x)) (hf : SmoothAt P Q f x) :
    Manifold.PlanarIsotopy.SmoothFamilyAt P (w ∘ f) x :=
 fun y => ((smoothAt_fst.postSmoothAt (x := (x, y)) hf).pair smoothAt_snd).postSmoothAt (h y)

lemma Manifold.PlanarIsotopy.SmoothFamilyAt.trans (h : Manifold.PlanarIsotopy.SmoothFamilyAt P p x)
    (g : Manifold.PlanarIsotopy.SmoothFamilyAt P q x) :
    Manifold.PlanarIsotopy.SmoothFamilyAt P (fun y => (p y).trans (q y)) x :=
 fun y => (smoothAt_fst.pair (h y)).postSmoothAt (g _)

lemma Manifold.PlanarIsotopy.SmoothFamilyAt.translate {t : P.X → ℝ} (h : SmoothAt P R t x) :
    Manifold.PlanarIsotopy.SmoothFamilyAt P (Manifold.PlanarIsotopy.CircleLift.translate ∘ t) x :=
 fun y => smoothAt_snd.add (smoothAt_fst.postSmoothAt (x := (x, y)) h)

lemma Manifold.PlanarIsotopy.SmoothFamilyAt.blend (h : Manifold.PlanarIsotopy.SmoothFamilyAt P p x)
    (g : Manifold.PlanarIsotopy.SmoothFamilyAt P q x)
    {t : P.X → ℝ} (ht : SmoothAt P R t x) (ht' : ∀ y, t y ∈ Icc (0 : ℝ) 1) :
    Manifold.PlanarIsotopy.SmoothFamilyAt P (fun y => (p y).blend (q y) (t y) (ht' y)) x := by
 intro y
 have k := smoothAt_fst.postSmoothAt (P := P.prod R) (x := (x, y)) ht
 exact (((smoothAt_const (1 : ℝ)).sub k).mul (h y)).add (k.mul (g y))

lemma Manifold.PlanarIsotopy.SmoothFamilyAt.symm (h : Manifold.PlanarIsotopy.SmoothFamilyAt P p x) :
    Manifold.PlanarIsotopy.SmoothFamilyAt P (fun y => (p y).symm) x := by
 intro y
 obtain ⟨y, rfl⟩ := (p x).onto y
 exact ((h y).localDiffeoAt_over ((p x).localDiffeoAt y)).of_left
    (g := «over» fun z => (p z.1).symm z.2)
    (Eventually.of_forall fun z => Prod.ext rfl ((p z.1).left _))
    |>.smoothAt.snd

lemma Manifold.PlanarIsotopy.smoothAt_angle {t : P.X → Circle}
    (h : SmoothAt P Manifold.Surface.smoothCircle t x)
    (a : ℝ) (e : spin a = t x) :
    ∃ f : P.X → ℝ, SmoothAt P R f x ∧ f x = a ∧ spin ∘ f =ᶠ[𝓝 x] t := by
 let k := spin_here a
 refine ⟨_, h.postSmoothAt (e ▸ k.localDiffeoAt_inv.smoothAt), ?_, ?_⟩
 · exact e ▸ k.at_inv
 · exact (e ▸ k.right).comp_tendsto h.continuous

lemma Manifold.PlanarIsotopy.SmoothFamilyAt.act {t : P.X → Circle}
    (h : Manifold.PlanarIsotopy.SmoothFamilyAt P p x)
    (ht : SmoothAt P Manifold.Surface.smoothCircle t x) :
    SmoothAt P Manifold.Surface.smoothCircle (fun y => (p y).act (t y)) x := by
 obtain ⟨f, k, _, e⟩ :=
   Manifold.PlanarIsotopy.smoothAt_angle ht _ (Manifold.PlanarIsotopy.spin_liftAngle 0 _)
 apply ((h.eval k).postSmoothAt (spin_here _).smoothAt).congr
 filter_upwards [e] with y hy
 rw [← hy, comp_apply, Manifold.PlanarIsotopy.CircleLift.act_spin]

end

end OAI.Geometry

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

theorem make_compactIsotopy {n : ℕ} {M : OpenManifold n} (f : ℝ → M.X → M.X)
    (sm : ∀ z, SmoothAt (R.prod M) M (uncurry f) z)
    (loc : ∀ t x, LocalDiffeoAt M M (f t) x) (bij : ∀ t, Bijective (f t))
    (st : ∀ x, f 0 x = x)
    {K} (c : IsCompact K) (fixed : ∀ t, EqOn (f t) id Kᶜ) :
    ∃ p : CompactIsotopy M, p.Within K ∧ ∀ t x, p.f t x = f t x :=
 let g (t) : Diffeo M M :=
    IsLocalDiffeomorph.diffeomorphOfBijective (loc t) (bij t)
 ⟨⟨g, funext st, SmoothAt.global sm, ⟨K, c, fixed⟩⟩,
   ⟨K, Subset.rfl, c, fixed⟩, fun _ _ => rfl⟩

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}

theorem liftFamily (f : ℝ → A.X → B.X → B.X)
    (sm : ∀ z, SmoothAt (R.prod (A.prod B)) B (fun x => f x.1 x.2.1 x.2.2) z)
    (loc : ∀ t x y, LocalDiffeoAt B B (f t x) y)
    (bij : ∀ t x, Bijective (f t x))
    (st : ∀ x y, f 0 x y = y)
    {K} (c : IsCompact K)
    (fixed : ∀ t x y, (x, y) ∉ K → f t x y = y) :
    ∃ p : CompactIsotopy (A.prod B), p.Within K ∧ ∀ t x y, p.f t (x, y) = (x, f t x y) := by
 let g := fun t (z : A.X × B.X) => (z.1, f t z.1 z.2)
 have b (t) : Bijective (g t) := by
   constructor
   · rintro ⟨x, y⟩ ⟨a, b⟩ e
     obtain rfl : x = a := congrArg Prod.fst e
     exact Prod.ext rfl ((bij t x).1 (congrArg Prod.snd e))
   · rintro ⟨x, y⟩
     obtain ⟨y, rfl⟩ := (bij t x).2 y
     exact ⟨(x, y), rfl⟩
 obtain ⟨p, h, e⟩ := make_compactIsotopy (M := A.prod B) g
   (fun z => smoothAt_snd.fst.pair (sm z))
   (fun t z => (sm (t, z)).slice.localDiffeoAt_over (loc t z.1 z.2))
   b (fun z => Prod.ext rfl (st z.1 z.2)) c
   (fun t z hz => Prod.ext rfl (fixed t z.1 z.2 hz))
 exact ⟨p, h, fun t x y => e t (x, y)⟩

lemma exists_smooth_cutoff {x : ℝ} {s} (h : s ∈ 𝓝 x) :
    ∃ K, K ⊆ s ∧ IsCompact K ∧
     ∃ f : ℝ → ℝ, (∀ t, SmoothAt R R f t) ∧ (∀ t, f t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∉ K, f t = 0) ∧ (∀ᶠ t in 𝓝 x, f t = 1) := by
 obtain ⟨r, r0, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
 let f : ContDiffBump x := ⟨r/2, r, by positivity, by linarith⟩
 refine ⟨_, sub, isCompact_closedBall .., f,
   smoothAt_of_global f.contDiff.contMDiff, fun t => ⟨f.nonneg, f.le_one⟩,
   ?_, f.eventuallyEq_one⟩
 intro t ht
 by_contra n
 have l : t ∈ support f := n
 rw [f.support_eq] at l
 exact ht (Metric.ball_subset_closedBall l)

structure SmoothIsotopy (w : ℝ → CircleLift) : Prop where
 smoothFamilyAt : ∀ t, SmoothFamilyAt R w t
 start : w 0 = .refl

theorem SmoothIsotopy.exists_end (w : CircleLift) :
    ∃ f, SmoothIsotopy f ∧ f 1 = w := by
 have m (t) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
   ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
 let f t := CircleLift.refl.blend w _ (m t)
 refine ⟨f, ⟨fun t => (SmoothFamilyAt.const .refl).blend (SmoothFamilyAt.const w)
    (smoothAt_of_global Real.smoothTransition.contDiff.contMDiff t) m,
    ?_⟩, ?_⟩
 · ext x
   change (1-Real.smoothTransition 0)*x + Real.smoothTransition 0*w x = x
   simp
 · ext x
   change (1-Real.smoothTransition 1)*x + Real.smoothTransition 1*w x = w x
   simp

theorem isotopy_of_circleLifts {w : ℝ → A.X → CircleLift}
    (sm : ∀ z, SmoothFamilyAt (R.prod A) (uncurry w) z)
    (st : ∀ x, w 0 x = .refl)
    {K : Set (A.X × Circle)} (c : IsCompact K)
    (fixed : ∀ t x y, (x, y) ∉ K → (w t x).act y = y) :
    ∃ p : CompactIsotopy (A.prod Surface.smoothCircle), p.Within K ∧
      ∀ t x y, p.f t (x, y) = (x, (w t x).act y) :=
 liftFamily (A := A) (B := Surface.smoothCircle) (fun t x => (w t x).act)
   (fun z => ((sm _).pull (smoothAt_fst.pair smoothAt_snd.fst)).act smoothAt_snd.snd)
   (fun t x y => (w t x).act_positive.regular y)
   (fun t x => ⟨(w t x).act_inj, (w t x).act_surj⟩)
   (fun x y => by rw [st, CircleLift.act_refl]) c fixed

theorem SmoothIsotopy.liftFamily {w} (h : SmoothIsotopy w)
    {a : ℝ} {s} (m : s ∈ 𝓝 a)
    {u} (c : IsCompact u)
    (fixed : ∀ t y, y ∉ u → (w t).act y = y) :
    ∃ p : CompactIsotopy (R.prod Surface.smoothCircle), p.Within (s ×ˢ u) ∧
      ∀ᶠ x in 𝓝 a, ∀ t y, p.f t (x, y) = (x, (w t).act y) := by
 obtain ⟨K, sub, d, b, f, _, z, e⟩ := exists_smooth_cutoff m
 let v t x := w (b x * t)
 obtain ⟨p, g, i⟩ := isotopy_of_circleLifts (A := R) (w := v)
   (fun _ => (h.smoothFamilyAt _).pull ((smoothAt_snd.postSmoothAt (f _)).mul smoothAt_fst))
   (by intro x; unfold v; rw [mul_zero, h.start])
   (d.prod c)
   (by
    intro t x y n
    by_cases hx : x ∈ K
    · exact fixed _ y (fun hy => n ⟨hx, hy⟩)
    unfold v; rw [z _ hx, zero_mul, h.start, CircleLift.act_refl])
 refine ⟨p, g.mono (prod_mono sub Subset.rfl), ?_⟩
 filter_upwards [e] with x hx t y
 rw [i]; unfold v; rw [hx, one_mul]

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.Surface.AnnulusParametrization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing
open Set Function Filter _root_.Topology
open Skein.FramedFamily PlanarIsotopy

open Skein.FramedCurve
open Surface (smoothCircle)

lemma exists_periodic_germ (p : Collars.IncreasingDiffeo) (a : ℝ) :
    ∃ w : CircleLift, w.fn =ᶠ[𝓝 a] p.fn := by
  let q :=
    ((Collars.IncreasingDiffeo.translate (-1)).trans p).trans (Collars.IncreasingDiffeo.translate 1)
  have h : p a < q (a+1) := by
    change p a < p (a+1 + -1) + 1
    simp
  obtain ⟨r, l, u, i, j, L, U⟩ := p.splice q (by linarith) h
  have e : r.fn =ᶠ[𝓝 a] p.fn := by
    filter_upwards [Iic_mem_nhds i] with y hy using L y hy
  obtain ⟨w, g⟩ := CircleLift.periodize r a (by
    filter_upwards [e, (continuous_id'.add continuous_const).continuousAt
      (Ici_mem_nhds j)] with y ey hy
    rw [ey, U (y+1) hy]
    change p (y+1 + -1) + 1 = _
    simp)
  exact ⟨w, (g a ⟨le_rfl, by linarith⟩).trans e⟩

lemma exists_circleEquiv (f : ℝ → ℝ) (a : ℝ) (h : LocalDiffeoAt R R f a) :
    ∃ d : Circle → Circle, Bijective d ∧ (∀ z, LocalDiffeoAt smoothCircle smoothCircle d z) ∧
      d ∘ spin =ᶠ[𝓝 a] spin ∘ f := by
  obtain ⟨p, q⟩ := Collars.IncreasingDiffeo.germ_cases h
  obtain ⟨w, e⟩ := exists_periodic_germ p a
  have b : Bijective w.act := ⟨w.act_inj, w.act_surj⟩
  have l (z) : LocalDiffeoAt smoothCircle smoothCircle w.act z := w.act_positive.regular z
  rcases q with q|q
  · refine ⟨_, b, l, ?_⟩
    filter_upwards [q, e] with y qy ey
    rw [comp_apply, comp_apply, w.act_spin, qy, ey]
  refine ⟨Inv.inv ∘ w.act, (CurveShape.invol .loop).bijective.comp b,
    fun z => LocalDiffeoAt.comp (C := smoothCircle) (Orientation.negative_reflect_circ.regular _) (l z), ?_⟩
  filter_upwards [q, e] with y qy ey
  rw [comp_apply, comp_apply, comp_apply, w.act_spin, qy, ey, comp_apply, spin_neg]

variable {M : OpenManifold 1}

lemma mid_open {s : Set M.X} (o : IsOpen s) (x) (hx : x ∈ s) : InteriorPoint M s x := by
  let e : ModelSpace M ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofFinrankEq _ _ (M.atlas.dim.trans R.atlas.dim.symm)
  obtain ⟨f, p, _, r⟩ := realize_d x R.atlas.dim (0 : ℝ) e.toLinearMap.toContinuousLinearMap
  have h : LocalDiffeoAt M R f x := p.localDiffeoAt (by rw [r]; exact e.bijective)
  exact ⟨h.inv, f x, h.at_inv, h.localDiffeoAt_inv.immersionAt, by
    rw [h.localDiffeoAt_inv.map, h.at_inv, nhdsWithin_eq_nhds.mpr (o.mem_nhds hx)]⟩

variable [T2Space M.X]

lemma exists_circleParam_with_germ {s : Set M.X} (cp : IsCompact s) (o : IsOpen s)
    (conn : IsPreconnected s)
    (f : Circle → M.X) (x : Circle) (h : LocalDiffeoAt smoothCircle M f x) (w : f x ∈ s) :
    ∃ g : Circle → M.X, Injective g ∧ range g = s ∧ (∀ z, LocalDiffeoAt smoothCircle M g z) ∧
      g =ᶠ[𝓝 x] f := by
  obtain ⟨ι, _, c, k, rfl⟩ := loops cp (mid_open o)
  obtain ⟨i, u⟩ := mem_iUnion.mp w
  have r : range (c i) = route (fun _ => .loop) c :=
    (image_univ.symm.trans (k.component u)).trans
      (Subset.antisymm (connectedComponentIn_subset ..)
        (conn.subset_connectedComponentIn w (Subset.refl _)))
  have j : Injective (c i) := injOn_univ.mp (k.embeddedArc i).inj
  have g (z) : LocalDiffeoAt smoothCircle M (c i) z :=
    ((k.embeddedArc i).reg z trivial).localDiffeoAt rfl
  obtain ⟨a, rfl⟩ := spin_surj x
  obtain ⟨y, ey⟩ := (show f (spin a) ∈ range (c i) from r.ge w)
  obtain ⟨t, rfl⟩ := spin_surj y
  have ht := (g (spin t)).comp (spin_here t)
  have ha := h.comp (spin_here a)
  change (c i ∘ spin) t = (f ∘ spin) a at ey
  have k : LocalDiffeoAt M R ht.inv ((f ∘ spin) a) := ey ▸ ht.localDiffeoAt_inv
  obtain ⟨d, b, dl, de⟩ := exists_circleEquiv _ a (k.comp ha)
  refine ⟨c i ∘ d, j.comp b.injective, (b.surjective.range_comp _).trans r,
    fun z => (g _).comp (dl z), (spin_here a).lift ?_⟩
  have e : (c i ∘ spin) ∘ ht.inv =ᶠ[𝓝 ((f ∘ spin) a)] id := ey ▸ ht.right
  filter_upwards [de, ha.continuous.eventually e] with _ u v using (congrArg _ u).trans v

end

end OAI.Geometry.Manifold.Surface.AnnulusParametrization
