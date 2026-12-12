import OAI.Geometry.Skein.SignedDisk.MovieMap.Padding

/-!
The implicit function theorem identifies nearby sheets over a compact box by normal displacement.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box}  {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {X Y Z : MovieMap.Tangle A B}

namespace NormalDisplacement

def dot (q : TransversePlane) : TransversePlane →L[ℝ] ℝ :=
  q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma dot_eq (q r : TransversePlane) : dot q r = q.1*r.1+q.2*r.2 := rfl

def normal (f : SpaceTime →L[ℝ] TransversePlane) : TransversePlane →L[ℝ] SpaceTime :=
  (dot (f (1, 0))).prod ((dot (f (0, e₁))).prod
    ((dot (f (0, e₂))).prod (dot (f (0, e₃)))))

lemma normal_eq (f : SpaceTime →L[ℝ] TransversePlane) (q) : normal f q =
    (dot (f (1, 0)) q, dot (f (0, e₁)) q, dot (f (0, e₂)) q, dot (f (0, e₃)) q) := rfl

lemma normal_smooth : ContDiff ℝ ∞ normal := by
  let L : (SpaceTime →L[ℝ] TransversePlane) →ₗ[ℝ] TransversePlane →L[ℝ] SpaceTime := {
    toFun := normal
    map_add' := by intro f g; ext <;> simp [normal_eq,dot_eq]
    map_smul' := by intro c f; ext <;> simp [normal_eq,dot_eq]
  }
  exact L.toContinuousLinearMap.contDiff

def ip (p r : SpaceTime) :=
  p.1*r.1+p.2.1*r.2.1+p.2.2.1*r.2.2.1+p.2.2.2*r.2.2.2

lemma ip_normal (f : SpaceTime →L[ℝ] TransversePlane) (p : SpaceTime) (q : TransversePlane) :
    ip (normal f q) p = dot (f p) q := by
  have g : p.1 • ((1, 0) : SpaceTime) + p.2.1 • ((0, e₁) : SpaceTime)
      + p.2.2.1 • ((0, e₂) : SpaceTime) + p.2.2.2 • ((0, e₃) : SpaceTime) = p := by
    ext <;> simp [e₁, e₂, e₃]
  conv_rhs => rw [← g]
  simp only [map_add, map_smul]
  simp [ip, normal_eq, dot_eq]
  ring

lemma ip_zero (p : SpaceTime) (e : ip p p = 0) : p = 0 := by
  unfold ip at e
  have := sq_nonneg p.1
  have := sq_nonneg p.2.1
  have := sq_nonneg p.2.2.1
  have := sq_nonneg p.2.2.2
  ext <;> dsimp <;> nlinarith

lemma normal_zero {f : SpaceTime →L[ℝ] TransversePlane} (r : Surjective f) (q : TransversePlane)
    (e : f (normal f q) = 0) : q = 0 := by
  have g : normal f q = 0 := ip_zero _ (by rw [ip_normal, e]; simp [dot_eq])
  obtain ⟨p, k⟩ := r q
  have h : dot q q = 0 := (congrArg (fun x => dot x q) k).symm.trans
    ((ip_normal f p q).symm.trans (by rw [g]; simp [ip]))
  rw [dot_eq] at h
  ext <;> dsimp <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2]

variable {w : ℝ → ConormalField SpaceTime}

abbrev R := (ℝ × ℝ) × SpaceTime

abbrev Delta := SpaceTime × TransversePlane

structure Step (s v : ConormalField SpaceTime) (p : SpaceTime) (δ : Delta) : Prop where
  old : p ∈ support s
  new_ : p + δ.1 ∈ support v
  away : δ.1 = (normal (s p) + normal (v (p+δ.1))) δ.2

lemma Step.symm {s v p δ} (h : NormalDisplacement.Step s v p δ) :
    NormalDisplacement.Step v s (p + δ.1) (-δ) := by
  refine ⟨h.new_, ?_, ?_⟩
  · simpa only [Prod.fst_neg, add_neg_cancel_right] using h.old
  simpa only [Prod.fst_neg, Prod.snd_neg, add_neg_cancel_right, map_neg, add_comm]
    using congrArg Neg.neg h.away

private def system (m : ℝ × SpaceTime → TransversePlane) (n : ℝ × SpaceTime →
      (TransversePlane →L[ℝ] SpaceTime))
    (z : R × Delta) : Delta :=
  let i := z.1.1.1
  let j := z.1.1.2
  let p := z.1.2
  let d := z.2.1
  (d - (n (i, p) + n (j, p+d)) z.2.2, m (j, p+d))

private lemma deriv {m : ℝ × SpaceTime → TransversePlane} {n : ℝ × SpaceTime →
      (TransversePlane →L[ℝ] SpaceTime)}
    {i : ℝ} {p : SpaceTime} (dm : ContDiffAt ℝ 1 m (i, p)) (dn : ContDiffAt ℝ 1 n (i, p)) :
    ContDiffAt ℝ 1 (system m n) (((i, i), p), 0) ∧
      ∀ d, (fderiv ℝ (system m n) (((i, i), p), 0)) (0, d) =
        (d.1 - (n (i, p) + n (i, p)) d.2, fiberDeriv m (i, p) d.1) := by
  let x : R × Delta := (((i, i), p), 0)
  let a : R × Delta → ℝ × SpaceTime := fun z => (z.1.1.1, z.1.2)
  let b : R × Delta → ℝ × SpaceTime := fun z => (z.1.1.2, z.1.2+z.2.1)
  have bx : b x = (i, p) := Prod.ext rfl (add_zero _)
  have l : ContDiffAt ℝ 1 (fun z => n (a z) + n (b z)) x :=
    (dn.comp x (f := a) (by unfold a; fun_prop)).add
      ((show ContDiffAt ℝ 1 n (b x) from bx.symm ▸ dn).comp x (f := b) (by unfold b; fun_prop))
  have g : ContDiffAt ℝ 1 m (b x) := by rw [bx]; exact dm
  refine ⟨(contDiffAt_snd.fst.sub (l.clm_apply contDiffAt_snd.snd)).prodMk
    (g.comp x (by unfold b; fun_prop)),?_⟩
  have L := (l.differentiableAt (by simp)).hasFDerivAt
  have e := (hasFDerivAt_snd.fst.sub (L.clm_apply hasFDerivAt_snd.snd)).prodMk
    ((g.differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_fst.fst.snd.prodMk (hasFDerivAt_fst.snd.add hasFDerivAt_snd.fst)))
  intro d
  refine (DFunLike.congr_fun e.fderiv (0, d)).trans ?_
  rw [fiberDeriv_eq (dm.differentiableAt (by simp))]
  simp [a, b, x]

private lemma invert {T : Delta →L[ℝ] Delta} {f : SpaceTime →L[ℝ] TransversePlane}
    (r : Surjective f)
    (h : ∀ d, T d = (d.1 - (normal f + normal f) d.2, f d.1)) : T.IsInvertible := by
  have k : LinearMap.ker T.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨u, q⟩ e; change T (u, q) = 0 at e
    rw [h] at e
    have g : u = normal f q + normal f q := sub_eq_zero.mp (congrArg Prod.fst e)
    have i : f u = 0 := congrArg Prod.snd e
    rw [g, map_add] at i
    have z : q = 0 := normal_zero r q (Prod.ext
      (add_self_eq_zero.mp (congrArg Prod.fst i)) (add_self_eq_zero.mp (congrArg Prod.snd i)))
    subst q
    simpa [map_zero] using g
  exact ⟨ContinuousLinearEquiv.ofBijective T k (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp k))), rfl⟩

lemma patch {p : SpaceTime} {i : ℝ} (g : RegularFamily w) (s : p ∈ support (w i)) :
    ∃ f : R → Delta, f ((i, i), p) = 0 ∧ ContDiffAt ℝ 1 f ((i, i), p) ∧
      ∀ᶠ z : R × Delta in 𝓝 (((i, i), p), 0), z.1.2 ∈ support (w z.1.1.1) →
        (NormalDisplacement.Step (w z.1.1.1) (w z.1.1.2) z.1.2 z.2 ↔ f z.1 = z.2) := by
  obtain ⟨m, d, k, l⟩ := (g i p).form s
  let n := fun x => normal (fderiv ℝ m x ∘L .inr ℝ ℝ SpaceTime)
  have dm := d.self_of_nhds
  have dn : ContDiffAt ℝ 1 n (i, p) :=
    (normal_smooth.contDiffAt.comp _ ((dm.fderiv_right
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_comp contDiffAt_const)).of_le (by norm_num)
  have j : ∀ᶠ x in 𝓝 (i, p), x.2 ∈ support (w x.1) → n x = normal (w x.1 x.2) := by
    filter_upwards [d, l] with x dx lx h
    unfold n
    rw [← fiberDeriv_eq (dx.differentiableAt (by simp)), lx h]; rfl
  let x : R × Delta := (((i, i), p), 0)
  obtain ⟨D, E⟩ := deriv (dm.of_le (by simp)) dn
  rw [j.self_of_nhds s, l.self_of_nhds s] at E
  have I : (fderiv ℝ (system m n) x ∘L .inr ℝ R Delta).IsInvertible :=
    invert (g.rank s) E
  have F : system m n x = 0 := by simp [system,x,k.self_of_nhds.mp s]
  refine ⟨_, D.implicitFunction_apply_self one_ne_zero I,
    D.contDiffAt_implicitFunction one_ne_zero I, ?_⟩
  have E' := D.eventually_apply_eq_iff_implicitFunction one_ne_zero I
  rw [F] at E'
  have a : Tendsto (fun z : R × Delta => (z.1.1.1, z.1.2)) (𝓝 x) (𝓝 (i, p)) :=
    continuousAt_fst.fst.fst.prodMk_nhds continuousAt_fst.snd
  have b : Tendsto (fun z : R × Delta => (z.1.1.2, z.1.2+z.2.1)) (𝓝 x) (𝓝 (i, p)) := by
    have e : ContinuousAt (fun z : R × Delta => (z.1.1.2,z.1.2+z.2.1)) x := by fun_prop
    simpa only [ContinuousAt, x, Prod.fst_zero, add_zero] using e
  filter_upwards [E', a.eventually j, b.eventually j, b.eventually k] with z eq old nxt r q
  dsimp only [system] at eq
  rw [← eq, old q]
  constructor
  · intro h; rw [nxt h.new_]
    exact Prod.ext (sub_eq_zero.mpr h.away) (r.mp h.new_)
  intro h
  have e := r.mpr (congrArg Prod.snd h)
  rw [nxt e] at h
  exact ⟨q, e, sub_eq_zero.mp (congrArg Prod.fst h)⟩

end NormalDisplacement

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box}  {a b l r t : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {X Y Z : MovieMap.Tangle A B}

namespace NormalDisplacement

abbrev Ω (s : ConormalField SpaceTime) := area (surfaceData s) full

abbrev core := Projection.core (-1) 1 (-1) 1

lemma snug {s : J → ConormalField SpaceTime} (h : MovieFamily s) (i : J) :
    UpperCompactAt (fun i => Ω (s i)) i := by
  let K := Icc (-1 : ℝ) 1
  obtain ⟨L, c, g⟩ := h.uniformlyBounded
  have v : UpperCompactAt (fun _ => K ×ˢ K ×ˢ L) i :=
    ⟨isCompact_Icc.prod (isCompact_Icc.prod c), fun _ m => .of_forall fun _ => m⟩
  refine Eq.mp (congrArg (fun f => UpperCompactAt f i) ?_) (v.inter _ h.regularFamily.closed)
  funext; ext
  exact ⟨fun ⟨⟨a, b, _⟩, m⟩ => ⟨⟨a, m⟩, b⟩,
    fun ⟨⟨a, m⟩, b⟩ => ⟨⟨a, b, g _ m⟩, m⟩⟩

private lemma bounds {a b d : ℝ} (small : |b| < 1-d)
    (stationary : d < |a| → d < |a+b| → b=0) :
    (a+b ∈ Icc (-1) 1 ↔ a ∈ Icc (-1) 1) ∧
    (a+b ∈ Ioo (-1) 1 ↔ a ∈ Ioo (-1) 1) := by
  by_cases k : (d < |a| ∧ d < |a+b|)
  · simp [stationary k.1 k.2]
  have A : |a| ≤ |a+b|+|b| := by simpa using abs_sub (a+b) b
  have m : |a| < 1 ∧ |a+b| < 1 := by
    rcases not_and_or.mp k with k|k <;> constructor <;>
      linarith [abs_add_le a b, abs_nonneg b]
  have m' : a ∈ Ioo (-1) 1 ∧ a+b ∈ Ioo (-1) 1 :=
    ⟨abs_lt.mp m.1, abs_lt.mp m.2⟩
  exact ⟨iff_of_true (Ioo_subset_Icc_self m'.2) (Ioo_subset_Icc_self m'.1),
         iff_of_true m'.2 m'.1⟩

omit [NormedAddCommGroup J] [NormedSpace ℝ J] in
private lemma zero_dir {s : J → ConormalField SpaceTime} (h : ProductEnds s) :
    ∃ d : ℝ, d < 1 ∧ ∀ i p, d < |p.1| → s i p (1,0) = 0 := by
  obtain ⟨d, k, a, b⟩ := h
  refine ⟨d, k, fun i p m => ?_⟩
  rcases lt_abs.mp m with m|m
  · exact ((b i p.1 m).apply p.2 _).trans (map_zero _)
  exact ((a i p.1 (by linarith)).apply p.2 _).trans (map_zero _)

variable {w : ℝ → ConormalField SpaceTime}

lemma productEnds (h : MovieFamily w) :
    ∃ ε > (0 : ℝ), ∀ {i j p δ}, NormalDisplacement.Step (w i) (w j) p δ → ‖δ‖ < ε →
      (p + δ.1 ∈ Ω (w j) ↔ p ∈ Ω (w i)) ∧ (p + δ.1 ∈ NormalDisplacement.core ↔ p ∈
          NormalDisplacement.core) := by
  obtain ⟨d, m, g⟩ := zero_dir h.productEnds
  obtain ⟨e, n, k⟩ := zero_dir h.side
  have l (i p) (s : e < |p.2.1|) : w i p (0,e₁) = 0 :=
    k i (p.2.1, p.1, p.2.2) s
  refine ⟨min (1-d) (1-e), lt_min (by linarith) (by linarith), ?_⟩
  intro i j p δ t s
  simp only [Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at s
  obtain ⟨f, f'⟩ := bounds (a := p.1) ((lt_min_iff.mp s.1.1).1) fun a b =>
    (congrArg Prod.fst t.away).trans (by simp [normal_eq, g i p a, g j (p+δ.1) b, dot_eq])
  obtain ⟨r, r'⟩ := bounds (a := p.2.1) ((lt_min_iff.mp s.1.2.1).2) fun a b =>
    (congrArg (fun p => p.2.1) t.away).trans
      (by simp [normal_eq, l i p a, l j (p+δ.1) b, dot_eq])
  exact ⟨and_congr (and_congr f (iff_of_true t.new_ t.old)) r, and_congr f' r'⟩

def Unique (s v : ConormalField SpaceTime) (ε : ℝ) : Prop :=
  ∀ {p}, p ∈ Ω s → ∀ {a b}, ‖a‖ < ε → ‖b‖ < ε →
    NormalDisplacement.Step s v p a → NormalDisplacement.Step s v p b → a = b

lemma unique_near (h : MovieFamily w) (i : ℝ) :
    ∃ η > 0, ∀ ε ≤ η, ∀ᶠ ij : ℝ × ℝ in 𝓝 (i, i), Unique (w ij.1) (w ij.2) ε := by
  let J := (ℝ × ℝ) × Delta × Delta
  let x : J := ((i, i), 0, 0)
  have hw : MovieFamily (fun z : J => w z.1.1) := h.comp contDiff_fst.fst
  have g : ∀ᶠ z : J in 𝓝 x, ∀ p ∈ Ω (w z.1.1),
      NormalDisplacement.Step (w z.1.1) (w z.1.2) p z.2.1 → NormalDisplacement.Step (w z.1.1) (w z.1.2) p z.2.2 → z.2.1 = z.2.2 := by
    apply (snug hw x).through
    intro p hp
    obtain ⟨f, _, _, g⟩ := patch h.regularFamily (i := i) hp.1.2
    have m : ContinuousAt (fun z : J × SpaceTime => ((z.1.1,z.2),z.1.2.1)) (x,p) := by unfold J; fun_prop
    have n : ContinuousAt (fun z : J × SpaceTime => ((z.1.1,z.2),z.1.2.2)) (x,p) := by unfold J; fun_prop
    filter_upwards [m.eventually g, n.eventually g] with z gz uz hp a b
    exact ((gz hp.1.2).mp a).symm.trans ((uz hp.1.2).mp b)
  obtain ⟨η, p, g⟩ := Metric.eventually_nhds_iff.mp g
  refine ⟨η, p, fun ε w => ?_⟩
  filter_upwards [Metric.ball_mem_nhds (i, i) p] with ij hi
  intro k hk a b u v
  have m : dist (ij, a, b) x < η := by
    rw [Prod.dist_eq]
    refine max_lt hi ?_
    change dist (a, b) (0, 0) < η
    rw [Prod.dist_eq]
    exact max_lt (by simpa using u.trans_le w) (by simpa using v.trans_le w)
  exact g m _ hk

def choice (s v : ConormalField SpaceTime) (ε : ℝ) (p : SpaceTime) : Delta :=
  Classical.epsilon (fun δ => ‖δ‖ < ε ∧ NormalDisplacement.Step s v p δ)

lemma Unique.choose {s v ε} (h : Unique s v ε)
    {p} (m : p ∈ Ω s) {δ} (e : ‖δ‖ < ε) (t : NormalDisplacement.Step s v p δ) :
    choice s v ε p = δ :=
  let ⟨a, b⟩ :=
    Classical.epsilon_spec (show ∃ δ, ‖δ‖ < ε ∧ NormalDisplacement.Step s v p δ from ⟨_, e, t⟩)
  h m a e b t

def GoodAt (s v : ConormalField SpaceTime) (ε : ℝ) (p : SpaceTime) : Prop :=
  Unique s v ε →
    ‖choice s v ε p‖ < ε ∧ NormalDisplacement.Step s v p (choice s v ε p) ∧
      ContinuousWithinAt (choice s v ε) (Ω s) p

lemma good_near (h : MovieFamily w) (i : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ ij : ℝ × ℝ in 𝓝 (i, i), ∀ p ∈ Ω (w ij.1), GoodAt (w ij.1) (w ij.2) ε p := by
  have hw : MovieFamily (fun ij : ℝ × ℝ => w ij.1) := h.comp contDiff_fst
  apply (snug hw _).through
  intro p hp
  obtain ⟨f, e, d, g⟩ := patch h.regularFamily (i := i) hp.1.2
  have r : ∀ᶠ z : R in 𝓝 ((i, i), p), z.2 ∈ Ω (w z.1.1) →
      Unique (w z.1.1) (w z.1.2) ε →
        ‖f z‖ < ε ∧ NormalDisplacement.Step (w z.1.1) (w z.1.2) z.2 (f z)
          ∧ choice (w z.1.1) (w z.1.2) ε z.2 = f z := by
    have c : Tendsto f (𝓝 ((i, i), p)) (𝓝 0) := e ▸ d.continuousAt
    filter_upwards [(tendsto_id.prodMk_nhds c).eventually g,
      c.eventually (Metric.ball_mem_nhds 0 pos)] with z gz v m u
    have b : ‖f z‖ < ε := by simpa [Metric.mem_ball] using v
    exact ⟨b, (gz m.1.2).mpr rfl, u.choose m b ((gz m.1.2).mpr rfl)⟩
  filter_upwards [eventually_eventually_nhds.mpr r, d.eventually (by simp)] with z gz dz m u
  obtain ⟨b, t, e⟩ := gz.self_of_nhds m u
  refine ⟨e.symm ▸ b, e.symm ▸ t, ?_⟩
  let g' : SpaceTime → R := fun p => (z.1, p)
  have c : ContinuousAt g' z.2 := continuousAt_const.prodMk continuousAt_id
  refine (dz.continuousAt.comp (f := g') c).continuousWithinAt.congr_of_eventuallyEq ?_ e
  filter_upwards [(c.eventually gz).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with p gp mp
  exact (gp mp u).2.2

structure HasProjection (s v : ConormalField SpaceTime) (ε : ℝ) : Prop where
  unique : Unique s v ε
  good : ∀ p ∈ Ω s, GoodAt s v ε p
  preserve : ∀ {p δ}, NormalDisplacement.Step s v p δ → ‖δ‖ < ε →
    (p + δ.1 ∈ Ω v ↔ p ∈ Ω s) ∧ (p + δ.1 ∈ NormalDisplacement.core ↔ p ∈ NormalDisplacement.core)

lemma hasProjection_near (h : MovieFamily w) (i : ℝ) :
    ∃ ε : ℝ, ∀ᶠ ij : ℝ × ℝ in 𝓝 (i, i), HasProjection (w ij.1) (w ij.2) ε := by
  obtain ⟨δ, m, l⟩ := productEnds h
  obtain ⟨η, n, k⟩ := unique_near h i
  refine ⟨min δ η, ?_⟩
  filter_upwards [k _ (min_le_right δ η), good_near h i (lt_min m n)] with _ f g
  exact ⟨f, g, fun d b => l d (lt_min_iff.mp b).1⟩

def send (s v : ConormalField SpaceTime) (ε : ℝ) (p) := p + (choice s v ε p).1

variable {u v : ConormalField SpaceTime} {ε : ℝ}

lemma HasProjection.cont (h : HasProjection u v ε) : ContinuousOn (send u v ε) (Ω u) :=
  continuousOn_id.add (fun p m => (h.good p m h.unique).2.2.fst)

lemma HasProjection.maps (h : HasProjection u v ε) : MapsTo (send u v ε) (Ω u) (Ω v) := by
  intro p m
  obtain ⟨b, t, _⟩ := h.good p m h.unique
  exact (h.preserve t b).1.mpr m

lemma HasProjection.edge (h : HasProjection u v ε) :
    MapsTo (send u v ε) (Ω u \ NormalDisplacement.core) (Ω v \ NormalDisplacement.core) := by
  rintro p ⟨m, g⟩
  obtain ⟨b, t, _⟩ := h.good p m h.unique
  exact ⟨h.maps m, mt (h.preserve t b).2.mp g⟩

lemma HasProjection.cancel (h : HasProjection u v ε) (g : HasProjection v u ε) :
    LeftInvOn (send v u ε) (send u v ε) (Ω u) := by
  intro p m
  obtain ⟨b, t, _⟩ := h.good p m h.unique
  unfold send
  rw [Unique.choose g.unique (p := p + (choice u v ε p).1) (h.maps m) (by simpa using b) t.symm]
  exact add_neg_cancel_right _ _

def HasProjection.equiv (h : HasProjection u v ε) (g : HasProjection v u ε) : Ω u ≃ₜ Ω v where
  toFun p := ⟨_, h.maps p.property⟩
  invFun p := ⟨_, g.maps p.property⟩
  left_inv p := Subtype.ext (h.cancel g p.property)
  right_inv p := Subtype.ext (g.cancel h p.property)
  continuous_toFun := h.cont.mapsToRestrict h.maps
  continuous_invFun := g.cont.mapsToRestrict g.maps

end NormalDisplacement

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
