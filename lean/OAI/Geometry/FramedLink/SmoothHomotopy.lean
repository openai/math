import OAI.Geometry.FramedLink.LoopConjugacy

/-!
Smooth approximation gives smooth representatives of loop classes and smooth homotopies between
freely homotopic smooth loops.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

open scoped unitInterval

variable {m n : ℕ} {A : OpenManifold m} [T2Space A.X] [SecondCountableTopology A.X]

/-- Euclidean relative smooth approximation. -/
lemma approximate {K s : Set A.X} (k : IsClosed K) (j : s ⊆ K) (c : IsClosed s)
    {f : A.X → (Skein.TangleCategory.Euclidean n).X} (cf : ContinuousOn f K)
    (sf : ∀ x ∈ s, SmoothGermWithin A (Skein.TangleCategory.Euclidean n) f s x) {ε : ℝ}
      (hε : 0 < ε) :
    ∃ g, (∀ x, SmoothAt A (Skein.TangleCategory.Euclidean n) g x) ∧ EqOn g f s ∧ ∀ x ∈ K,
      dist (g x) (f x) < ε := by
  let C (x : A.X) := Metric.ball (f x) ε ∩ {y | x ∈ s → y = f x}
  have cv (x) : Convex ℝ (C x) := (convex_ball _ _).inter
    (fun _ a _ b _ _ ha hb p h => convex_singleton _ (a h) (b h) ha hb p)
  refine (convex_constraints A (Skein.TangleCategory.Euclidean n).atlas.dim k C
      (fun x _ => cv x) ?_).imp
    (fun g ⟨a, b⟩ => ⟨a, fun _ hx => (b _ (j hx)).2 hx, fun x hx => (b x hx).1⟩)
  intro x hx
  have sol :
      ∃ g, SmoothAt A (Skein.TangleCategory.Euclidean n) g x ∧ g x = f x ∧ g =ᶠ[𝓝[s] x] f := by
    by_cases h : x ∈ s
    · obtain ⟨g, cg, e⟩ := sf x h
      exact ⟨g, cg, e.self_of_nhdsWithin h, e⟩
    · exact ⟨_, smoothAt_const _, rfl, eventually_nhdsWithin_iff.mpr
        (eventually_of_mem (c.isOpen_compl.mem_nhds h) (fun _ hz hr => (hz hr).elim))⟩
  obtain ⟨g, cg, u, e⟩ := sol
  exact ⟨g, cg.smoothGermWithin,
    ((cg.continuous.continuousWithinAt.dist (cf x hx)).eventually
      (gt_mem_nhds (by rwa [u,dist_self]))).and
        ((eventually_nhdsWithin_iff.mp e).filter_mono nhdsWithin_le_nhds)⟩

variable {M : Manifold.Collars.OrientedManifold n}

/-- Relative smooth replacement on closed domain with compact image. -/
lemma smoothen [Nonempty M.X] {K s : Set A.X}
    (k : IsClosed K) (j : s ⊆ K) (c : IsClosed s)
    {f : A.X → M.X} (cf : ContinuousOn f K) (compact : IsCompact (f '' K))
    (sf : ∀ x ∈ s, SmoothGermWithin A M.toOpenManifold f s x) :
    ∃ g : A.X → M.X, (∀ x ∈ K, SmoothAt A M.toOpenManifold g x) ∧ EqOn g f s ∧
      ∃ H : I × A.X → M.X, ContinuousOn H (univ ×ˢ K) ∧
        (∀ x ∈ K, H (0, x) = f x) ∧ (∀ x ∈ K, H (1, x) = g x) ∧
        ∀ t, ∀ x ∈ s, H (t, x) = f x := by
  obtain ⟨v⟩ := EuclideanRetraction.exists_euclideanRetraction compact
  let F : A.X → (Skein.TangleCategory.Euclidean v.rank).X := v.lift ∘ f
  have l := (SmoothAt.global v.smooth_lift).continuous
  obtain ⟨ε, hε, r⟩ := (compact.image l).exists_thickening_subset_open
    (t := {z | SmoothAt (Skein.TangleCategory.Euclidean v.rank) M.toOpenManifold v.drop z})
    (isOpen_iff_mem_nhds.mpr fun _ => SmoothAt.near)
    (image_subset_iff.mpr fun x => v.smooth_drop x)
  have cF : ContinuousOn F K := l.comp_continuousOn cf
  obtain ⟨g, sg, e, d⟩ := approximate k j c cF
    (fun x hx => (v.smooth_lift _).smoothGermWithin.comp (t := univ)
      (sf x hx) hx (.of_forall fun _ => trivial)) hε
  have sd (x) (hx : x ∈ K) {z} (hz : z ∈ Metric.ball (F x) ε) :
      SmoothAt (Skein.TangleCategory.Euclidean v.rank) M.toOpenManifold v.drop z :=
    r (Metric.mem_thickening_iff.mpr ⟨_, ⟨_, mem_image_of_mem f hx, rfl⟩, hz⟩)
  have fix (x) (hx : x ∈ K) : v.drop (F x) = f x := v.at_drop (mem_image_of_mem f hx)
  let H := fun z : I × A.X => F z.2 + z.1.val • (g z.2 - F z.2)
  refine ⟨v.drop ∘ g, fun x hx => (sd x hx (d x hx)).comp (sg x),
    fun x hx => by rw [comp_apply,e hx,fix x (j hx)], v.drop ∘ H,
    ?_, fun x hx => by simpa [H] using fix x hx, by simp [H],
    fun t x hx => by simpa [H,e hx] using fix x (j hx)⟩
  have h : ContinuousOn H (univ ×ˢ K) :=
    (cF.comp continuousOn_snd (fun _ hz => hz.2)).add
      ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
        (((SmoothAt.global sg).continuous.continuousOn.sub cF).comp
          continuousOn_snd fun _ hz => hz.2))
  intro z hz
  exact (sd z.2 hz.2 (z := H z) ((convex_ball _ _).add_smul_sub_mem
    (Metric.mem_ball_self hε) (d z.2 hz.2) z.1.2)).continuous.comp_continuousWithinAt (h z hz)

/-- Smooth based representative. -/
lemma exists_smooth_loop {x : M.X} (q : PathClass x x) :
    ∃ f : Circle → M.X, (∀ z, SmoothAt smoothCircle M.toOpenManifold f z) ∧
      RepresentsPath (f ∘ circleLoop) q := by
  have : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)
  have : SecondCountableTopology smoothCircle.X :=
    inferInstanceAs (SecondCountableTopology Circle)
  have : CompactSpace smoothCircle.X := inferInstanceAs (CompactSpace Circle)
  have : Nonempty M.X := ⟨x⟩
  induction q using Path.Homotopic.Quotient.ind with
  | _ p =>
    let w := descendToCircle p
    obtain ⟨g, s, _, H, c, start, stop, fix⟩ :=
      smoothen (A := smoothCircle) (M := M) (s := {spin 0})
        isClosed_univ (subset_univ _) isClosed_singleton
        w.continuous.continuousOn (isCompact_univ.image w.continuous)
        (by
          rintro _ rfl
          exact ⟨_, smoothAt_const (w (spin 0)), eventually_mem_nhdsWithin.mono
            (by rintro _ rfl; rfl)⟩)
    rw [prod_univ, Set.preimage_univ, continuousOn_univ] at c
    refine ⟨g, fun z => s z trivial, ?_⟩
    rw [← show (fun z => H (1, z)) = g from funext fun z => stop z trivial]
    refine RepresentsPath.homotopy (c.comp (continuous_id.prodMap circleLoop.continuous))
      ?_ (fun t => (fix t _ rfl).trans (representsPath_wind p).start)
      (fun t => ?_)
    · simpa [Function.comp_def, start] using representsPath_wind p
    · exact (fix t (circleLoop 1) circleLoop.target).trans (representsPath_wind p).stop

lemma smooth_homotopic [CompactSpace A.X] [Nonempty M.X]
    {f g : A.X → M.X} (sf : ∀ x, SmoothAt A M.toOpenManifold f x) (sg : ∀ x,
        SmoothAt A M.toOpenManifold g x)
    (h : ContinuousMap.Homotopic ⟨f, (SmoothAt.global sf).continuous⟩
        ⟨g, (SmoothAt.global sg).continuous⟩) :
    ∃ H : ℝ × A.X → M.X, (∀ z, SmoothAt (R.prod A) M.toOpenManifold H z) ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) := by
  obtain ⟨p⟩ := h
  let i : ℝ → I := projIcc _ _ zero_le_one
  let u : ℝ × A.X → M.X := p ∘ Prod.map i id
  have c : Continuous u := p.continuous.comp (continuous_projIcc.prodMap continuous_id)
  have a (x) : u (0, x) = f x := by
    change p (projIcc _ _ _ 0, x) = _
    rw [projIcc_of_mem _ (show (0 : ℝ) ∈ Icc 0 1 by norm_num)]
    exact p.apply_zero x
  have b (x) : u (1, x) = g x := by
    change p (projIcc _ _ _ 1, x) = _
    rw [projIcc_of_mem _ (show (1 : ℝ) ∈ Icc 0 1 by norm_num)]
    exact p.apply_one x
  have k : IsCompact (u '' univ) := by
    have si : Surjective i := fun y => ⟨y, (projIcc_of_mem _ y.2)⟩
    rw [image_univ, (si.prodMap surjective_id).range_comp]
    exact isCompact_range p.continuous
  let s : Set (ℝ × A.X) := Prod.fst ⁻¹' ({0, 1} : Set ℝ)
  have su : ∀ z ∈ s, SmoothGermWithin (R.prod A) M.toOpenManifold u s z := by
    rintro ⟨t,x⟩ (h|h)
    · refine ⟨f ∘ Prod.snd, (sf _).comp smoothAt_snd, eventually_nhdsWithin_iff.mpr ?_⟩
      have ne : t ≠ 1 := by rw [show t = 0 from h]; norm_num
      filter_upwards [continuous_fst.continuousAt.eventually_ne ne]
      rintro ⟨t,y⟩ n (h|h)
      · rw [show t = 0 from h]; exact (a y).symm
      · exact absurd h n
    · refine ⟨g ∘ Prod.snd, (sg _).comp smoothAt_snd, eventually_nhdsWithin_iff.mpr ?_⟩
      have ne : t ≠ 0 := by rw [show t = (1:ℝ) from h]; norm_num
      filter_upwards [continuous_fst.continuousAt.eventually_ne ne]
      rintro ⟨t,y⟩ n (h|h)
      · exact absurd h n
      · rw [show t = (1 : ℝ) from h]; exact (b y).symm
  have : T2Space (R.prod A).X := inferInstanceAs (T2Space (ℝ × A.X))
  have : SecondCountableTopology (R.prod A).X :=
    inferInstanceAs (SecondCountableTopology (ℝ × A.X))
  obtain ⟨H, h, e, _⟩ := smoothen (A := R.prod A) (M := M) isClosed_univ (subset_univ s)
    (((finite_singleton _).insert _).isClosed.preimage continuous_fst)
    c.continuousOn k su
  exact ⟨H, fun z => h z trivial, fun x => (e (show (0, x) ∈ s from .inl rfl)).trans (a x),
    fun x => (e (show (1, x) ∈ s from .inr rfl)).trans (b x)⟩

lemma exists_smooth_homotopy
    {f g : Circle → M.X}
    (sf : ∀ x, SmoothAt smoothCircle M.toOpenManifold f x) (sg : ∀ x,
        SmoothAt smoothCircle M.toOpenManifold g x)
    (e : Conjugate (circleLoopBasedLoopClass f (SmoothAt.global sf).continuous)
      (circleLoopBasedLoopClass g (SmoothAt.global sg).continuous)) :
    ∃ H : ℝ × Circle → M.X, (∀ z, SmoothAt (R.prod smoothCircle) M.toOpenManifold H z) ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) := by
  have : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)
  have : SecondCountableTopology smoothCircle.X :=
    inferInstanceAs (SecondCountableTopology Circle)
  have : CompactSpace smoothCircle.X := inferInstanceAs (CompactSpace Circle)
  have : Nonempty M.X := ⟨f 1⟩
  exact smooth_homotopic sf sg (circleLoop_conjugate_iff.mp e)

end

end OAI.Geometry.FramedLink
