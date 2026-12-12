import OAI.Geometry.FramedLink.LinkCharge

/-!
Disjoint framed strands with endpoints matched by a permutation close into a link. Its component
loops follow the cycles of the permutation.
-/

/-! Composable segments of knots, tracking both tubes and fundamental groupoid classes. -/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

abbrev NormalChart (Y : Type) (M : Manifold.Collars.OrientedManifold 3) := Y → DiskVec → M.X

variable {M : Manifold.Collars.OrientedManifold 3}

def axis {Y : Type} (H : NormalChart Y M) : Y → M.X := fun y => H y 0

def OrientedAt (A : Manifold.Collars.OrientedManifold 1) (H : NormalChart A.X M) (y : A.X) :=
  Manifold.Orientation.PreservesOrientationAt (productOrientation A) M.orientation (uncurry H)
    (y, 0)

def StandardFrameAt (A : Manifold.Collars.OrientedManifold 1) (w : Frame M.toOpenManifold)
    (H : NormalChart A.X M) (y : A.X) :=
  pullFrame (normalBundle A) (uncurry H) w (y, 0) = .snd ℝ _ _

section
variable {A B : Manifold.Collars.OrientedManifold 1} {H H' : NormalChart A.X M} {y : A.X}
  {w : Frame M.toOpenManifold}

lemma OrientedAt.tube (h : OrientedAt A H y) :
    Tube (productOrientation A) M.orientation (axis H) (uncurry H) y :=
  ⟨h, Eventually.of_forall fun _ => rfl⟩

lemma OrientedAt.ct (h : OrientedAt A H y) : ContinuousAt (axis H) y :=
  h.tube.immersionAt.continuous

lemma OrientedAt.match (h : OrientedAt A H y) (k : StandardFrameAt A w H y)
    {v} (j : StandardFrameAt A v H y) : w (axis H y) = v (axis H y) :=
  h.tube.localDiffeoAt.cancel.mp (k.trans j.symm)

lemma normalChart_germ (e : H =ᶠ[𝓝 y] H') :
    uncurry H =ᶠ[𝓝 (y, 0)] uncurry H' :=
  ((continuous_fst.tendsto (y, 0)).eventually e).mono fun _ t => congrFun t _

lemma OrientedAt.germ (h : OrientedAt A H y) (e : H =ᶠ[𝓝 y] H') : OrientedAt A H' y :=
  Manifold.Orientation.PreservesOrientationAt.germ h (normalChart_germ e)

lemma StandardFrameAt.germ (h : StandardFrameAt A w H y) (e : H =ᶠ[𝓝 y] H') :
    StandardFrameAt A w H' y :=
  (pullFrame_germ (A := normalBundle A) w (normalChart_germ e)).symm.trans h

lemma orientedAt_comp {f : B.X → A.X} {z} (p : Manifold.Orientation.PreservesOrientationAt
      B.orientation A.orientation f z) :
    OrientedAt A H (f z) ↔ OrientedAt B (M := M) (H ∘ f) z :=
  ⟨fun h => (lefthand p).comp h, by
    intro h
    apply (lefthand p).of_comp_right (w := M.orientation) (g := uncurry H)
    exact h⟩

lemma standardFrameAt_comp {f : B.X → A.X} {z} (p : Manifold.Orientation.PreservesOrientationAt
      B.orientation A.orientation f z)
    (h : OrientedAt A H (f z)) : StandardFrameAt A w H (f z) ↔ StandardFrameAt B w (H ∘ f) z :=
  pull_chart p h.tube.smoothAt

end

structure BasedEnd (M : Manifold.Collars.OrientedManifold 3) (x : M.X) where
  chart : NormalChart ℝ M
  path : PathClass x (axis chart 0)

variable {x : M.X}

def basepointChange (p : BasedEnd M x) (g : PathClass x x) (q : BasedEnd M x) :=
  (p.path.symm.trans g).trans q.path

lemma basepointChange_trans (p : BasedEnd M x) (g) (q) (h) (r) :
    (basepointChange p g q).trans (basepointChange q h r) = basepointChange p (g.trans h) r := by
  unfold basepointChange
  simp [Path.Homotopic.Quotient.trans_assoc]

abbrev FrameCondition (M : Manifold.Collars.OrientedManifold 3) := Frame M.toOpenManifold → Prop

structure FramedArc (p : BasedEnd M x) (g : PathClass x x) (q : BasedEnd M x)
    (S : Set M.X) (L : FrameCondition M) (a b : ℝ) (H : NormalChart ℝ M) : Prop where
  lt : a < b
  orientedAt (t) : t ∈ Icc a b → OrientedAt line H t
  start : H =ᶠ[𝓝 a] (fun t => p.chart (t - a))
  stop : H =ᶠ[𝓝 b] (fun t => q.chart (t - b))
  representsPath : RepresentsPath (axis H ∘ interpolate a b) (basepointChange p g q)
  bij : BijOn (axis H) (Ioc a b) S
  standardFrameAt (w) : (∀ t ∈ Icc a b, StandardFrameAt line w H t) → L w

def Joins (p : BasedEnd M x) (g : PathClass x x) (q : BasedEnd M x) (S : Set M.X)
    (L : FrameCondition M) :=
  ∃ a b H, FramedArc p g q S L a b H

section

variable {p q r : BasedEnd M x} {g h : PathClass x x} {S T : Set M.X} {L J : FrameCondition M}
variable {a b c : ℝ} {H K : NormalChart ℝ M}

lemma FramedArc.joins (s : FramedArc p g q S L a b H) : Joins p g q S L := ⟨_, _, _, s⟩

lemma Joins.weaken (s : Joins p g q S L) (e : ∀ w, L w → J w) : Joins p g q S J :=
  let ⟨a, b, H, h⟩ := s
  ⟨a, b, H, {h with standardFrameAt := fun w v => e w (h.standardFrameAt w v)}⟩

lemma FramedArc.delay (s : FramedArc p g q S L a b H) (d : ℝ) :
    FramedArc p g q S L (a+d) (b+d) (H ∘ (· - d)) := by
  let j := fun t : ℝ => t - d
  have pos : Manifold.Orientation.PreservesOrientation line.orientation line.orientation j :=
    Manifold.Orientation.positive_real (by unfold j; fun_prop) (by simp [j])
  have germ (u : ℝ) (i : BasedEnd M x)
      (e : H =ᶠ[𝓝 u] (fun t => i.chart (t - u))) :
      H ∘ j =ᶠ[𝓝 (u+d)] (fun t => i.chart (t - (u+d))) := by
    have ju : Tendsto j (𝓝 (u+d)) (𝓝 u) := by
      simpa [j] using (show Continuous j from continuous_id.sub continuous_const).tendsto (u+d)
    filter_upwards [e.comp_tendsto ju] with t k
    exact k.trans (congrArg i.chart (by show t - d - u = _; ring))
  refine ⟨by linarith [s.lt], ?_, germ a p s.start, germ b q s.stop, ?_, ?_, ?_⟩
  · rintro t ⟨u, v⟩
    exact (orientedAt_comp (pos.pointwise t)).mp (s.orientedAt (t-d) ⟨by linarith, by linarith⟩)
  · convert s.representsPath using 1
    ext t
    simp [axis, interpolate_shift]
  · have e : BijOn j (Ioc (a+d) (b+d)) (Ioc a b) := by
      unfold j
      exact ⟨by rintro t ⟨u,v⟩; exact ⟨by linarith,by linarith⟩,
        fun _ _ _ _ g => by dsimp at g; linarith,
        by rintro t ⟨u,v⟩; exact ⟨t+d,⟨by linarith,by linarith⟩,by simp⟩⟩
    exact s.bij.comp e
  · intro w k
    apply s.standardFrameAt
    rintro t ⟨u, v⟩
    have e : j (t+d) = t := by simp [j]
    have gl := s.orientedAt (j (t+d)) (by rw [e]; exact ⟨u, v⟩)
    rw [← e]
    exact (standardFrameAt_comp (pos.pointwise _) gl).mpr (k (t+d) ⟨by linarith, by linarith⟩)

lemma bridge {Y : Type*} {f g : ℝ → Y} (e : f =ᶠ[𝓝 b] g) :
    ∃ h : ℝ → Y, (∀ t ≤ b, f =ᶠ[𝓝 t] h) ∧ ∀ t ≥ b, g =ᶠ[𝓝 t] h := by
  refine ⟨fun t => if t < b then f t else g t, ?_, ?_⟩
  · intro t s
    rcases lt_or_eq_of_le s with s|rfl
    · filter_upwards [gt_mem_nhds s] with u hu using (ite_eq_left hu).symm
    filter_upwards [e] with u eu
    simp only [eu, ite_self]
  · intro t s
    rcases lt_or_eq_of_le s with s|rfl
    · filter_upwards [lt_mem_nhds s] with u hu using
        (ite_eq_right (show ¬u < b from not_lt_of_ge hu.le)).symm
    filter_upwards [e] with u eu
    simp only [eu, ite_self]

private lemma bij_union {X Y : Type*} {a b : Set X} {c d : Set Y} {f : X → Y}
    (u : BijOn f a c) (v : BijOn f b d) (h : Disjoint c d) :
    BijOn f (a ∪ b) (c ∪ d) := by
  apply u.union v
  rintro x (hx|hx) y (hy|hy) e
  · exact u.injOn hx hy e
  · exact (disjoint_left.mp h (e ▸ u.mapsTo hx) (v.mapsTo hy)).elim
  · exact (disjoint_left.mp h (u.mapsTo hy) (e ▸ v.mapsTo hx)).elim
  · exact v.injOn hx hy e

lemma RepresentsPath.congr_interpolate {X : Type} [TopologicalSpace X] {x y : X} {t : PathClass x y}
    {f g : ℝ → X} (h : RepresentsPath (f ∘ interpolate a b) t)
    (ab : a ≤ b) (e : EqOn f g (Icc a b)) : RepresentsPath (g ∘ interpolate a b) t := by
  rwa [show g ∘ interpolate a b = f ∘ interpolate a b from
    funext fun u => (e (interpolate_mem ab u)).symm]

lemma FramedArc.append (s : FramedArc p g q S L a b H) (t : FramedArc q h r T J b c K)
    (d : Disjoint S T) :
    Joins p (g.trans h) r (S ∪ T) (fun w => L w ∧ J w) := by
  obtain ⟨F, i, j⟩ := bridge (s.stop.trans t.start.symm)
  have ab := s.lt.le
  have bc := t.lt.le
  have A : Icc a b ⊆ Icc a c := Icc_subset_Icc le_rfl bc
  have B : Icc b c ⊆ Icc a c := Icc_subset_Icc ab le_rfl
  have ai : EqOn (axis H) (axis F) (Icc a b) :=
    fun _ hu => congrFun (i _ hu.2).self_of_nhds _
  have bj : EqOn (axis K) (axis F) (Icc b c) :=
    fun _ hu => congrFun (j _ hu.1).self_of_nhds _
  have gl (u) (k : u ∈ Icc a c) : OrientedAt line F u := by
    rw [← Icc_union_Icc_eq_Icc ab bc] at k
    rcases k with k|k
    · exact (s.orientedAt u k).germ (i u k.2)
    · exact (t.orientedAt u k).germ (j u k.1)
  refine ⟨a, c, F, s.lt.trans t.lt, gl, (i _ ab).symm.trans s.start, (j _ bc).symm.trans t.stop,
    ?_, ?_, ?_⟩
  · rw [← basepointChange_trans p _ q]
    exact RepresentsPath.chain ab bc (fun u k => (gl u k).ct.continuousWithinAt)
      (s.representsPath.congr_interpolate ab ai) (t.representsPath.congr_interpolate bc bj)
  · rw [← Ioc_union_Ioc_eq_Ioc ab bc]
    exact bij_union (s.bij.congr (ai.mono Ioc_subset_Icc_self))
      (t.bij.congr (bj.mono Ioc_subset_Icc_self)) d
  · intro w k
    exact ⟨s.standardFrameAt w fun u hu => (k u (A hu)).germ (i u hu.2).symm,
      t.standardFrameAt w fun u hu => (k u (B hu)).germ (j u hu.1).symm⟩

lemma Joins.append (s : Joins p g q S L) (t : Joins q h r T J) (d : Disjoint S T) :
    Joins p (g.trans h) r (S ∪ T) (fun w => L w ∧ J w) := by
  obtain ⟨a, b, H, i⟩ := s
  obtain ⟨c, u, K, j⟩ := t
  have k := j.delay (b-c)
  rw [show c + (b-c) = b by ring] at k
  exact i.append k d

def FramedLoop (M : Manifold.Collars.OrientedManifold 3) (d : BasedLoopClass M.X) (S : Set M.X)
    (L : FrameCondition M) :=
  ∃ F : NormalChart Circle M,
    (∀ z, OrientedAt orientedCircle F z) ∧
    Injective (axis F) ∧ range (axis F) = S ∧
    (∃ c, Conjugate (circleLoopBasedLoopClass (axis F) c) d) ∧
    ∀ w, (∀ z, StandardFrameAt orientedCircle w F z) → L w

lemma basepointChange_conjugate (p : BasedEnd M x) (g : PathClass x x) :
    Conjugate (⟨_, basepointChange p g p⟩ : BasedLoopClass M.X) ⟨x, g⟩ := by
  refine ⟨p.path.symm, ?_⟩
  simp [basepointChange, Path.Homotopic.Quotient.trans_assoc]

private lemma via_spin {X : Type} {f : Circle → X} {S : Set X}
    (b : BijOn (f ∘ spin) (Ioc 0 1) S) :
    Injective f ∧ range f = S := by
  constructor
  · intro z z' e
    obtain ⟨t, ht, rfl⟩ := spin_bij.surjOn (mem_univ z)
    obtain ⟨u, hu, rfl⟩ := spin_bij.surjOn (mem_univ z')
    exact congrArg spin (b.injOn ht hu e)
  rw [← b.image_eq, image_comp, spin_bij.image_eq, image_univ]

lemma Joins.framedLoop (s : Joins p g p S L) : FramedLoop M ⟨x, g⟩ S L := by
  obtain ⟨a, b, H, s⟩ := s
  let j := fun t : ℝ => a + t * (b-a)
  have d : 0 < b-a := sub_pos.mpr s.lt
  have cj : Continuous j := by unfold j; fun_prop
  have pos : Manifold.Orientation.PreservesOrientation line.orientation line.orientation j := by
    apply Manifold.Orientation.positive_real (by unfold j; fun_prop)
    intro t
    rwa [show deriv j t = b-a from by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (b-a)).const_add a).deriv]
  have j0 : j 0 = a := by simp [j]
  have j1 : j 1 = b := by simp [j]
  have jm : StrictMono j := fun _ _ e =>
    add_lt_add_right (mul_lt_mul_of_pos_right e d) _
  have bj : BijOn j (Ioc 0 1) (Ioc a b) := by
    rw [← j0, ← j1]
    exact ⟨(jm.strictMonoOn _).mapsTo_Ioc, jm.injective.injOn,
      intermediate_value_Ioc zero_le_one cj.continuousOn⟩
  have seam : H ∘ j =ᶠ[𝓝 0] (fun t => H (j (t+1))) := by
    have t0 : Tendsto j (𝓝 0) (𝓝 a) := j0 ▸ cj.tendsto 0
    have t1 : Tendsto (fun t => j (t+1)) (𝓝 0) (𝓝 b) := by
      simpa [j1] using (show Continuous (fun t => j (t+1)) by fun_prop).tendsto 0
    filter_upwards [t0.eventually s.start, t1.eventually s.stop] with t u v
    exact (u.trans (congrArg p.chart (by unfold j; ring))).trans v.symm
  obtain ⟨F, e⟩ := spin_loop (H ∘ j) seam
  have posSpin :
      Manifold.Orientation.PreservesOrientation line.orientation orientedCircle.orientation spin :=
    spin_positive
  have gl (z) : OrientedAt orientedCircle F z := by
    obtain ⟨t, ht, rfl⟩ := spin_bij.surjOn (mem_univ z)
    have g := s.orientedAt _ (Ioc_subset_Icc_self (bj.mapsTo ht))
    exact (orientedAt_comp (posSpin.pointwise t)).mpr
      (((orientedAt_comp (pos.pointwise t)).mp g).germ (e t (Ioc_subset_Icc_self ht)))
  have v := via_spin (f := axis F) ((s.bij.comp bj).congr fun t ht =>
    congrFun (e t (Ioc_subset_Icc_self ht)).self_of_nhds _)
  refine ⟨F, gl, v.1, v.2, ?_, ?_⟩
  · have sh : RepresentsPath (axis F ∘ circleLoop) (basepointChange p g p) := by
      convert s.representsPath using 1
      exact funext fun t => congrFun (e t t.property).self_of_nhds.symm _
    refine ⟨continuous_iff_continuousAt.mpr (fun z => (gl z).ct), ?_⟩
    rw [sh.as_circleLoop]
    exact basepointChange_conjugate p g
  · intro w k
    apply s.standardFrameAt
    intro u hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one cj.continuousOn
      (show u ∈ Icc (j 0) (j 1) from by rwa [j0, j1])
    exact (standardFrameAt_comp (pos.pointwise _) (s.orientedAt _ hu)).mpr
      (((standardFrameAt_comp (posSpin.pointwise t) (gl _)).mp (k _)).germ (e t ht).symm)

lemma FramedLoop.representsLink {l : List (BasedLoopClass M.X)} {S : Fin l.length → Set M.X}
    {L : Fin l.length → FrameCondition M} (h : ∀ i, FramedLoop M (l.get i) (S i) (L i))
    (d : Pairwise (Function.onFun Disjoint S)) :
    ∃ w, RepresentsLink M w l ∧ Skein.TangleCategory.support w = ⋃ i, S i ∧ ∀ i, L i w := by
  classical
  unfold FramedLoop at h
  choose F gl inj ran conj lamps using h
  let A := circles (Fin l.length)
  let H : NormalChart A.X M := uncurry F
  have pos (i) :
      Manifold.Orientation.PreservesOrientation orientedCircle.orientation A.orientation
        (Prod.mk i) :=
    copies_enter orientedCircle i
  have g (y) : OrientedAt A H y := by
    rcases y with ⟨i, z⟩
    exact (orientedAt_comp ((pos i).pointwise z)).mpr (gl i z)
  have band : IsTubular A M (axis H) (uncurry H) := fun y => (g y).tube
  have mem (y : A.X) : axis H y ∈ S y.1 := by
    rw [← ran]
    exact ⟨y.2, rfl⟩
  have hi : Injective (axis H) := by
    rintro ⟨i, y⟩ ⟨j, z⟩ e
    obtain rfl : i = j := by
      by_contra n
      exact disjoint_left.mp (d n) (mem (i, y)) (e.symm ▸ mem (j, z))
    exact Prod.ext rfl (inj i e)
  have plays := band.tubularFraming hi
  refine ⟨_, plays.representsLink (.refl _) conj, ?_, fun i => lamps i _ fun z =>
    (standardFrameAt_comp ((pos i).pointwise z) (g _)).mp (plays.chart _)⟩
  rw [plays.supp]
  apply Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    exact mem_iUnion.mpr ⟨_, mem y⟩
  · refine iUnion_subset fun i => ?_
    rw [← ran]
    rintro _ ⟨z, rfl⟩
    exact ⟨(i, z), rfl⟩

end

variable {ι : Type} {p : ι → BasedEnd M x} {g : ι → PathClass x x}
  {σ : ι → ι} {S : ι → Set M.X} {L : ι → FrameCondition M}

lemma Joins.chain (s : ∀ i, Joins (p i) (g i) (p (σ i)) (S i) (L i))
    (d : Pairwise (Function.onFun Disjoint S))
    {j i : ι} {t : List ι}
    (n : (i::t).Nodup)
    (k : List.IsChain (fun a b => σ a = b) (i::(t ++ [j]))) :
    Joins (p i) (productLoop g (i::t)) (p j) (⋃ z ∈ i::t, S z)
      (fun w => ∀ z ∈ i::t, L z w) := by
  induction t generalizing i with
  | nil =>
    obtain rfl : σ i = j := (List.isChain_cons_cons.mp k).1
    simpa [productLoop] using s i
  | cons u t ih =>
    obtain ⟨out, m⟩ := List.nodup_cons.mp n
    obtain ⟨e, k'⟩ := List.isChain_cons_cons.mp k
    subst u
    have h : Disjoint (S i) (⋃ z ∈ σ i::t, S z) := by
      refine disjoint_iUnion_right.mpr fun z =>
        disjoint_iUnion_right.mpr fun hz => d (fun e => out (e ▸ hz))
    rw [show (⋃ z ∈ i::σ i::t, S z) = S i ∪ ⋃ z ∈ σ i::t, S z by
      apply Subset.antisymm
      · refine iUnion_subset fun z => iUnion_subset fun hz => ?_
        rcases List.mem_cons.mp hz with rfl|h
        · exact subset_union_left
        · exact fun _ hy => Or.inr (mem_iUnion₂.mpr ⟨z, h, hy⟩)
      · exact union_subset (fun _ hy => mem_iUnion₂.mpr ⟨_, List.mem_cons_self, hy⟩)
          (iUnion_subset fun z => iUnion_subset fun h =>
            fun _ hy => mem_iUnion₂.mpr ⟨z, List.mem_cons_of_mem _ h, hy⟩)]
    exact ((s i).append (ih m k') h).weaken (by simp)

lemma Joins.exists_closure_by_cycles (s : ∀ i, Joins (p i) (g i) (p (σ i)) (S i) (L i))
    (d : Pairwise (Function.onFun Disjoint S)) {l} (c : Cycles σ l) :
    ∃ w, RepresentsLink M w (l.map fun word => ⟨x, productLoop g word⟩) ∧
      Skein.TangleCategory.support w = ⋃ i, S i ∧ ∀ i, L i w := by
  obtain ⟨n, k⟩ := List.nodup_flatten.mp c.2.1
  let dates : List (BasedLoopClass M.X) := l.map fun word => ⟨x, productLoop g word⟩
  let e : Fin dates.length ≃ Fin l.length := finCongr (by simp [dates])
  let W := l.get ∘ e
  have all (z) : ∃ j, z ∈ W j := by
    obtain ⟨t, ht, hz⟩ := List.mem_flatten.mp (c.1 z)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨_, hz⟩
  let T := fun j => ⋃ z ∈ W j, S z
  let J := fun j w => ∀ z ∈ W j, L z w
  have r (j) : FramedLoop M (dates.get j) (T j) (J j) := by
    rw [show dates.get j = ⟨x, productLoop g (W j)⟩ by
      rw [List.get_eq_getElem, List.getElem_map]; rfl]
    dsimp only [T, J]
    have m := n (W j) (List.get_mem ..)
    have cy := c.2.2 (W j) (List.get_mem ..)
    generalize W j = t at m cy ⊢
    cases t with
    | nil => exact False.elim cy
    | cons i t => exact (Joins.chain s d m cy).framedLoop
  have dj : Pairwise (Function.onFun Disjoint T) := by
    intro i j ne
    have dij : (W i).Disjoint (W j) := by
      rcases (e.injective.ne ne).lt_or_gt with h | h
      · exact List.pairwise_iff_get.mp k _ _ h
      exact (List.pairwise_iff_get.mp k _ _ h).symm
    exact disjoint_iUnion_left.mpr fun z => disjoint_iUnion_left.mpr fun hz =>
      disjoint_iUnion_right.mpr fun y => disjoint_iUnion_right.mpr fun hy =>
        d fun eq => dij (eq ▸ hz) hy
  obtain ⟨w, t, a, b⟩ := FramedLoop.representsLink r dj
  refine ⟨w, t, a.trans (Subset.antisymm ?_ ?_), ?_⟩
  · exact iUnion_subset fun j => iUnion_subset fun z =>
      iUnion_subset fun _ => subset_iUnion _ z
  · apply iUnion_subset
    intro z
    obtain ⟨j, hz⟩ := all z
    exact subset_iUnion₂_of_subset z hz Subset.rfl |>.trans (subset_iUnion T j)
  · intro z
    obtain ⟨j, hz⟩ := all z
    exact b j z hz

end

end OAI.Geometry.FramedLink
