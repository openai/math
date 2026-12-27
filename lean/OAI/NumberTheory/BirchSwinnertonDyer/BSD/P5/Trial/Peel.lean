module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Radius.Radius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

open CategoryTheory.Preadditive Set

variable {C : Type*} [Category* C] [Preadditive C] {K : Kit C}

/-- Exact projector with weight at sensors, preserving the prefix
(up to weight) and killing the tail. -/
structure Kit.Reel (K : Kit C) (x : K.Axis) (b : K.Bg) (a p z β : ℝ) (n : ℕ)
    (f : K.L x p z ⟶ K.L x p z) : Prop where
  pre : f ≫ K.crop x p z p (K.mass b) = n • K.crop x p z p (K.mass b)
  send : K.Sends f ⊤ (K.V x b a p z)
  kill : K.Sends (n • 𝟙 _ - f) (K.V x b a p z) ⊥
  early : K.crop x (K.mass b + β * a) z p z ≫ f = 0

/-- Projectors for a given range and polynomial radius. -/
def Kit.Reach (K : Kit C) [Price C] (β : ℝ) (hi : ℝ → ℝ) : Prop :=
  ∃ R : Radius .poly,
    ∀ {v}, 1 ≤ v → ∀ {x y}, K.Pair x y →
      ∀ {b a p z}, K.Fits v b a p z → 0 < a →
        β * a ≤ K.mass b - p → K.mass b - p ≤ hi v * a →
        K.mass b + β * a ≤ z →
        ∃ f, K.Reel x b a p z β 1 f ∧ K.Supp x y f ∧ R.For v f

namespace Obs.Sends

variable {E : Obs C} {X Y Z : C} {f f' : X ⟶ Y} {g : Y ⟶ Z}
  {S : E.Subobjects X} {T : E.Subobjects Y} {U : E.Subobjects Z}

theorem mono_left (hf : E.Sends f S T) {S'} (hs : S' ≤ S) : E.Sends f S' T :=
  fun s => (Subobject.push_mono _ (hs s)).trans (hf s)

theorem neg (hf : E.Sends f S T) : E.Sends (-f) S T := by
  intro s
  rw [Functor.map_neg, Subobject.push_neg]
  exact hf s

theorem sub (hf : E.Sends f S T) (hf' : E.Sends f' S T) :
    E.Sends (f - f') S T := by
  rw [sub_eq_add_neg]; exact hf.add hf'.neg

theorem of_post (hf : E.Sends (f ≫ g) S U)
    (hp : ∀ s, (U s).pull ((E.see s).map g) = T s) :
    E.Sends f S T := by
  intro s
  rw [← hp s, ← Subobject.push_le_iff_le_pull, ← Subobject.push_comp, ← Functor.map_comp]
  exact hf s

end Obs.Sends

namespace Kit

variable {x : K.Axis} {b : K.Bg} {a p q z : ℝ} {β : ℝ} {n : ℕ}

theorem Reel.pre' {f} (h : K.Reel x b a p z β n f) (hq : q ≤ K.mass b) :
    f ≫ K.crop x p z p q = n • K.crop x p z p q := by
  rw [← K.shorten_shorten x hq, ← Category.assoc, h.pre, nsmul_comp]

/-- Peel once. Use a prefix extension and a projector on the tail. -/
theorem peel (law : K.Laws) (ha : 0 < a) (pq : p ≤ q) (hq : q ≤ K.mass b) (qz : q ≤ z)
    {f : K.L x p z ⟶ K.L x p z} (hf : K.Sends f ⊤ (K.V x b a p z))
    (pre : f ≫ K.crop x p z p q = K.crop x p z p q)
    (early : K.crop x (K.mass b + β * a) z p z ≫ f = 0)
    {g} (hg : K.Reel x b a q z β n g) :
    K.Reel x b a p z β n (n • f + (𝟙 _ - f) ≫ K.crop x p z q z ≫ g ≫ K.crop x q z p z) := by
  let e := 𝟙 _ - f
  let t := K.crop x p z q z
  let u := K.crop x q z p z
  have ep : e ≫ K.crop x p z p q = 0 := by
    rw [sub_comp, Category.id_comp, pre, sub_self]
  have tail : e ≫ t ≫ u = e := by
    simpa only [comp_add, ← Category.assoc, ep, Limits.zero_comp, zero_add, Category.comp_id] using
      congrArg (e ≫ ·) ((K.band x).cut pq qz)
  refine ⟨?_, (hf.nsmul _).add (.comp .top (.comp .top
    (hg.send.comp (law.tail_sends x ha pq hq qz)))), ?_, ?_⟩
  · rw [add_comp, Category.assoc, Category.assoc, Category.assoc, K.tail_shorten,
      ← Category.assoc g, hg.pre, nsmul_comp, nsmul_comp, comp_nsmul, comp_nsmul,
      ← smul_add, ← K.tail_shorten,
      ← Category.assoc t, ← Category.assoc e, tail, ← add_comp,
      add_sub_cancel, Category.id_comp]
  · have s : K.Sends (e ≫ t) (K.V x b a p z) (K.V x b a q z) := by
      refine Obs.Sends.of_post ?_ (law.tail x ha pq hq qz)
      rw [Category.assoc, tail]
      exact Obs.Sends.id.sub (hf.mono_left le_top)
    have kill : K.Sends ((e ≫ t) ≫ (n • 𝟙 _ - g) ≫ u) (K.V x b a p z) ⊥ :=
      s.comp (hg.kill.comp .bot)
    rw [Category.assoc, sub_comp _ g u, nsmul_comp, Category.id_comp, comp_sub, comp_sub,
      comp_nsmul, comp_nsmul, tail] at kill
    rw [← sub_sub, ← smul_sub]; exact kill

  · let c := K.crop x (K.mass b + β * a) z p z
    have e₁ : c ≫ e = c := by rw [comp_sub, Category.comp_id, early, sub_zero]
    have e₂ : c ≫ t = K.crop x (K.mass b + β * a) z q z :=
      (K.band x).crop_comp (inter_subset_right.trans (Ico_subset_Ico_left pq))
    rw [comp_add, comp_nsmul, early, ← Category.assoc, e₁, ← Category.assoc, e₂,
      ← Category.assoc, hg.early, Limits.zero_comp, smul_zero, add_zero]

/-- Trim to a tail. -/
theorem Reel.trim (law : K.Laws) (ha : 0 < a) (pq : p ≤ q) (hq : q ≤ K.mass b) (qz : q ≤ z)
    (through : q ≤ K.mass b + β * a)
    {f} (hf : K.Reel x b a p z β n f) :
    K.Reel x b a q z β n (K.crop x q z p z ≫ f ≫ K.crop x p z q z) := by
  let t := K.crop x p z q z
  let u := K.crop x q z p z
  have ut : u ≫ t = 𝟙 _ := (K.band x).crop_comp_id (Ico_subset_Ico_left pq)
  have c : u ≫ K.crop x p z p q = 0 :=
    (K.band x).crop_comp_zero (eq_empty_of_forall_notMem fun _ h =>
      not_lt.mpr h.1.1.1 h.2.2)
  have ep : (u ≫ f) ≫ K.crop x p z p q = 0 := by
    rw [Category.assoc, hf.pre' hq, comp_nsmul, c, smul_zero]
  have tail : (u ≫ f) ≫ t ≫ u = u ≫ f := by
    simpa only [comp_add, ← Category.assoc, ep, Limits.zero_comp, zero_add, Category.comp_id] using
      congrArg ((u ≫ f) ≫ ·) ((K.band x).cut pq qz)
  constructor
  · rw [Category.assoc, Category.assoc, K.tail_shorten, ← Category.assoc f,
      hf.pre, nsmul_comp, ← K.tail_shorten, comp_nsmul, ← Category.assoc, ut, Category.id_comp]
  · refine Obs.Sends.of_post ?_ (law.tail x ha pq hq qz)
    rw [← Category.assoc u, Category.assoc, tail]
    exact Obs.Sends.top.comp hf.send
  · have k := (law.tail_sends x ha pq hq qz).comp (hf.kill.comp (.bot (f := t) (T := ⊥)))
    rw [sub_comp, nsmul_comp, Category.id_comp, comp_sub, comp_nsmul, ut] at k
    exact k
  · rw [← Category.assoc, K.tail_tail _ through, ← Category.assoc, hf.early, Limits.zero_comp]

theorem Reel.early' {f} (h : K.Reel x b a p z β n f) {t}
    (le : K.mass b + β*a ≤ t) : K.crop x t z p z ≫ f = 0 := by
  rw [← K.tail_tail _ le, Category.assoc, h.early, Limits.comp_zero]

theorem Reel.mono {f} (h : K.Reel x b a p z β n f)
    (ha : 0 < a) {β'} (le : β ≤ β') :
    K.Reel x b a p z β' n f :=
  { h with early := h.early' (by gcongr) }

theorem Reel.kill_one {f} (h : K.Reel x b a p z β 1 f) :
    K.Sends (𝟙 _ - f) (K.V x b a p z) ⊥ := by
  simpa using h.kill

theorem Reel.pre_one {f} (h : K.Reel x b a p z β 1 f) (hq : q ≤ K.mass b) :
    f ≫ K.crop x p z p q = K.crop x p z p q := by
  simpa using h.pre' hq

end Kit

variable [Price C]

namespace Desk

variable (D : Desk K) {β v : ℝ} (hβ : 1 ≤ β)
  (room : 3 * exp v ≤ exp D.v)
  (crop : ∀ {p q z}, |p| ≤ exp v → |q| ≤ exp v → |z| ≤ exp v →
    D.Ticket (K.crop D.x p z q z) 1)
  (one : ∀ {b a p z}, K.Fits D.v b a p z → 0 < a →
    β * a ≤ K.mass b - p → K.mass b - p ≤ (β + 1)*a → K.mass b + β*a ≤ z →
    ∃ f, K.Reel D.x b a p z β 1 f ∧ D.Ticket f 1)

include hβ room crop one in
theorem peel (n : ℕ) {b : K.Bg} {a p z} (fit : K.Fits v b a p z) (ha : 0 < a)
    (lo : β * a ≤ K.mass b - p) (hi : K.mass b - p ≤ (β + n)*a)
    (long : K.mass b + β*a ≤ z) :
    ∃ f, K.Reel D.x b a p z β 1 f ∧ D.Ticket f (6 * n + 1) := by
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    have le : exp v ≤ exp D.v := by linarith [exp_pos v]
    have fit' (b') (hb : K.size b' ≤ exp D.v) : K.Fits D.v b' a p z :=
      ⟨fit.cutoff.trans le,fit.inv.trans le,hb,fit.left.trans le,fit.right.trans le⟩
    by_cases small : K.mass b - p ≤ (β + 1) * a
    · obtain ⟨f,h,t⟩ := one (fit' b (fit.bg.trans le)) ha lo small long
      exact ⟨_,h,t.mono (by simp)⟩
    cases n with
    | zero => push_cast at hi; exfalso; linarith
    | succ n =>
    push_cast at hi ⊢
    have βa : a ≤ β*a := le_mul_of_one_le_left ha.le hβ
    let q := p + a
    have pq : p ≤ q := le_add_of_nonneg_right ha.le
    have lo' : β*a ≤ K.mass b - q := by dsimp [q]; linarith
    have qm : q ≤ K.mass b := by linarith
    have qz : q ≤ z := by linarith
    have qv := both_bound fit.left fit.right pq qz
    obtain ⟨g,hg,tg⟩ := ih n (by omega)
      { fit with left := qv } lo' (by dsimp [q]; linarith)
    let d := p + β*a - K.mass b
    let b' := K.bump b d
    have dn : d ≤ 0 := by dsimp [d]; linarith
    have mb' : K.mass b' = p + β*a := by rw [D.laws.mass_bump]; dsimp [d]; ring
    have qm' : q ≤ K.mass b' := by rw [mb']; exact add_le_add le_rfl βa
    have size : K.size b' ≤ exp D.v := by
      apply le_trans (D.laws.size_bump b d)
      rw [abs_of_nonpos dn]; dsimp [d]
      linarith [fit.bg, (abs_le.mp fit.left).1, (abs_le.mp (D.laws.mass_le b)).2]
    obtain ⟨f,hf,tf⟩ := one (fit' _ size) ha (by linarith) (by linarith) (by linarith)
    have leV := D.laws.increase D.x ha (neg_nonneg.mpr dn) (pq.trans qm') (pq.trans qz)
    rw [D.laws.bump_add, add_neg_cancel, D.laws.bump_zero] at leV
    have id : D.Ticket (𝟙 (K.L D.x p z)) 1 := by
      simpa only [(K.band D.x).crop_id] using crop fit.left fit.left fit.right
    have r := Kit.peel D.laws ha pq qm qz (hf.send.mono_right leV) (hf.pre_one qm')
      (hf.early' (by linarith)) hg
    rw [one_smul] at r
    refine ⟨_, r,
      (tf.add ((id.sub tf).comp ((crop fit.left qv fit.right).comp
        (tg.comp (crop qv fit.left fit.right))))).mono ?_⟩
    rw [max_self, ← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)

end Desk

/-- Radius from polynomial work at polynomially changed size. -/
def Radius.work (R : Radius .poly) (w v : ℝ → ℝ) (nw : ∀ u, 0 ≤ w u)
    (pw : Poly id w) (pv : Poly id v) : Radius .poly where
  fee u t := w u * R.fee (v u) (t + w u)
  nonneg u _ := mul_nonneg (nw u) (R.nonneg ..)
  mono u _ _ h := mul_le_mul_of_nonneg_left (R.mono _ (add_le_add h le_rfl)) (nw u)
  poly := by
    apply of_poly
    have pw' := (pw.comp _).mono lon
    exact pw'.mul (R.poly_fee ((pv.comp _).mono lon) (lat.add pw'))
  rays M := pw.mul (R.poly_fee pv (((lin_pace id).const_mul M).poly.add pw))

/-- Exact projection with polynomial price extends to width ratio up to the size.
Can arbitrarily inflate size first to admit any polynomial bounds. -/
theorem Kit.Reach.peel (law : K.Laws) (N : K.Test) (crop : K.CheapCrop)
    {β : ℝ} (hβ : 1 ≤ β) (seed : K.Reach β (fun _ => β + 1)) :
    K.Reach β id := by
  obtain ⟨R,hR⟩ := seed
  obtain ⟨T,hT⟩ := crop
  let S := (R.add T.tame).add (Radius.minCash .poly)
  let w (v) := 10 * pace v
  refine ⟨S.work w (fun v => v+2) (fun v => mul_nonneg (by norm_num) (pace_pos v).le)
    (((lin_pace id).const_mul 10).poly) ((Poly.refl _).add (Poly.const _ 2)),
    fun {v} hv {x y} pair {b a p z} fit ha lo hi long => ?_⟩
  have cash (t) : v+2 ≤ S.fee (v+2) t :=
    le_trans (by dsimp [pace]; linarith [le_abs_self (v+2)] : v+2 ≤ pace (v+2))
      (Radius.le_add' (R.add T.tame) (Radius.minCash .poly) (v+2) t)
  let D : Desk K := ⟨law,x,y,pair,N,v+2,by linarith,S.fee (v+2),cash,0,le_rfl⟩
  have room : 3 * exp v ≤ exp D.v := by
    change _ ≤ exp (v+2)
    rw [add_comm, exp_add]
    gcongr; linarith [add_one_le_exp 2]
  have e : exp v ≤ exp D.v := by linarith [exp_pos v]
  have hi' : K.mass b - p ≤ (β + ⌈v⌉₊)*a :=
    hi.trans (mul_le_mul_of_nonneg_right (by dsimp; linarith [Nat.le_ceil v]) ha.le)
  refine (fun ⟨f,rf,tf⟩ => ?_) (D.peel hβ room ?_ ?_ ⌈v⌉₊ fit ha lo hi' long)
  · intro p q z hp hq hz
    refine Desk.Ticket.of_price (law.supp_crop pair ..) fun t => price_mono
      (hT D.large _ (hp.trans e) (hz.trans e) (hq.trans e) (hz.trans e) t) ?_ le_rfl
    exact le_trans (R.le_add' T.tame D.v t) (Radius.le_add _ (Radius.minCash .poly) _ _)
  · intro _ _ _ _ fit ha lo hi long
    obtain ⟨f,hf,s,r⟩ := hR D.large pair fit ha lo hi long
    refine ⟨f,hf,Desk.Ticket.of_price s (fun t => price_mono (r t) ?_ le_rfl)⟩
    exact le_trans (R.le_add T.tame D.v t) (Radius.le_add _ (Radius.minCash .poly) _ _)
  · replace tf : D.Ticket f (w v) := tf.mono (by
      dsimp [w,pace]
      linarith [le_abs_self v, Nat.ceil_lt_add_one (by linarith : 0 ≤ v)])
    exact ⟨f,rf,tf.supp,fun t => tf.export_bound (add_zero (w v)).le⟩

namespace Kit

omit [Price C] in
/-- One request for reproduction or a pulse. -/
structure Scene (K : Kit C) where
  x : K.Axis
  y : K.Axis
  b : K.Bg
  a : ℝ
  p : ℝ
  z : ℝ
  pair : K.Pair x y
  pos : 0 < a

namespace Scene

variable (s : K.Scene)
abbrev band := K.L s.x s.p s.z
abbrev view := K.V s.x s.b s.a s.p s.z
abbrev width := K.mass s.b - s.p
abbrev Fits (v : ℝ) := K.Fits v s.b s.a s.p s.z

structure Window (β hi : ℝ) : Prop where
  lo : β * s.a ≤ s.width
  upper : s.width ≤ hi * s.a
  long : K.mass s.b + β * s.a ≤ s.z

omit [Price C] in
theorem Window.mono {s : K.Scene} {β β' hi hi' : ℝ}
    (w : s.Window β hi) (hβ : β' ≤ β) (h : hi ≤ hi') :
    s.Window β' hi' :=
  let a := mul_le_mul_of_nonneg_right hβ s.pos.le
  ⟨a.trans w.lo, w.upper.trans (mul_le_mul_of_nonneg_right h s.pos.le),
    (add_le_add le_rfl a).trans w.long⟩

def Repro (β : ℝ) (n : ℕ) (f : s.band ⟶ s.band) : Prop :=
  K.Reel s.x s.b s.a s.p s.z β n f ∧ K.Supp s.x s.y f

end Scene

variable {ι : Type*}

/-- Uniform control in requests. -/
structure Control (K : Kit C) (u : ι → ℝ) (s : ι → K.Scene) : Prop where
  cutoff : ExpLin u (fun i => (s i).a)
  inv : ExpLin u (fun i => (s i).a⁻¹)
  bg : ExpLin u (fun i => K.size (s i).b)
  left : ExpLin u (fun i => (s i).p)
  right : ExpLin u (fun i => (s i).z)

namespace Control

variable {u : ι → ℝ} {s : ι → K.Scene}
omit [Price C]

theorem mass (h : K.Control u s) (law : K.Laws) : ExpLin u (fun i => K.mass (s i).b) :=
  h.bg.of_le' fun _ => law.mass_le _

theorem width (h : K.Control u s) (law : K.Laws) : ExpLin u (fun i => (s i).width) :=
  (h.mass law).sub h.left

theorem comp (h : K.Control u s) {κ : Type*} (r : κ → ι) :
    K.Control (fun j => u (r j)) (fun j => s (r j)) :=
  ⟨h.cutoff.comp _, h.inv.comp _, h.bg.comp _, h.left.comp _, h.right.comp _⟩

theorem of_fits (law : K.Laws) (h : ∀ i, (s i).Fits (u i)) : K.Control u s :=
  let e := (Lin.refl u).exp
  { cutoff := e.of_le' fun i => by rw [abs_of_pos (s i).pos]; exact (h i).cutoff
    inv := e.of_le' fun i => by rw [abs_of_pos (inv_pos.mpr (s i).pos)]; exact (h i).inv
    bg := e.of_le' fun i => by
      rw [abs_of_nonneg ((abs_nonneg _).trans (law.mass_le _))]
      exact (h i).bg
    left := e.of_le' fun i => (h i).left
    right := e.of_le' fun i => (h i).right }

theorem fits (h : K.Control u s) : ∃ v, Lin u v ∧ ∀ i, pace (u i) ≤ v i ∧ (s i).Fits (v i) := by
  obtain ⟨c,_,hc⟩ :=
    ((((h.cutoff.max h.inv).max h.bg).max h.left.abs).max h.right.abs).bound
  refine ⟨_, ((lin_pace u).const_mul c).max (lin_pace u),
    fun i => ⟨le_max_right .., Fits.mono ?_ (le_max_left ..)⟩⟩
  have hi := (le_abs_self _).trans (hc i)
  simp only [max_le_iff] at hi
  exact ⟨hi.1.1.1.1,hi.1.1.1.2,hi.1.1.2,hi.1.2,hi.2⟩

end Control

theorem reach_of_family (law : K.Laws) {β : ℝ} {hi : ℝ → ℝ}
    (h : ∀ {ι : Type} (u : ι → ℝ) (s : ι → K.Scene), (∀ i, 1 ≤ u i) →
      (∀ i, (s i).Window β (hi (u i))) → K.Control u s →
      ∃ f : ∀ i, (s i).band ⟶ (s i).band, (∀ i, (s i).Repro β 1 (f i)) ∧ Ordinary u f) :
    K.Reach β hi := by
  let ι := {t : ℝ × K.Scene // 1 ≤ t.1 ∧ t.2.Window β (hi t.1) ∧ t.2.Fits t.1}
  obtain ⟨f,hf,ho⟩ := h (ι := ι) (fun t => t.val.1) (fun t => t.val.2)
    (fun t => t.2.1) (fun t => t.2.2.1) (.of_fits law (fun t => t.2.2.2))
  obtain ⟨R,hR⟩ := Radius.of_ordinary ho
  refine ⟨R,fun {v} hv {x y} hp {b a p z} fit ha lo hi long => ?_⟩
  let i : ι := ⟨(v,⟨x,y,b,a,p,z,hp,ha⟩),hv,⟨lo,hi,long⟩,fit⟩
  exact ⟨f i,(hf i).1,(hf i).2,hR i⟩

theorem Reach.family {β : ℝ} (r : K.Reach β id) {u : ι → ℝ} {s : ι → K.Scene}
    (h : K.Control u s) {w : ι → ℝ} (p : Poly u w) (hw : ∀ i, (s i).Window β (w i)) :
    ∃ f : ∀ i, (s i).band ⟶ (s i).band, (∀ i, (s i).Repro β 1 (f i)) ∧ Ordinary u f := by
  obtain ⟨R,hR⟩ := r
  obtain ⟨v,pv,hv⟩ := h.fits
  have ex (i) : ∃ f, (s i).Repro β 1 f ∧ R.For (max (v i) (w i)) f := by
    have win := (hw i).mono le_rfl (le_max_right (v i) _)
    obtain ⟨f,h₁,h₂,h₃⟩ := hR
      (((one_le_pace _).trans (hv i).1).trans (le_max_left _ (w i))) (s i).pair
      ((hv i).2.mono (le_max_left ..)) (s i).pos win.lo win.upper win.long
    exact ⟨f,⟨h₁,h₂⟩,h₃⟩
  choose f hf ho using ex
  exact ⟨f,hf,(R.ordinary ho).mono (pv.poly.max p)⟩

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
