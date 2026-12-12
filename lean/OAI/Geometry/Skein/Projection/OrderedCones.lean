import OAI.Geometry.Skein.Projection.MovingFrames

/-!
Arrange a pointed conical surface with positively ordered input links and relate its map to the
corresponding ordered list.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {n : ℕ} {C B : LinkFamily n} {N : GenericLink} {W : FramedSurface}

namespace LinkFamily

def SameOrder(C B : LinkFamily n) : Prop :=
   C.links = B.links ∧ ∀i j, (C.centers i).1 < (C.centers j).1 → (B.centers i).1 < (B.centers j).1

def line (C B : LinkFamily n) (p : ℝ) (i : Fin n) := (1-p) • C.centers i+p • B.centers i

lemma SameOrder.ordered (e : C.SameOrder B) :
 ∀p ∈ unitSegment, Function.Injective (fun i => (C.line B p i).1) := by
  intro p t
  have l(i j)(h : (C.centers i).1 < (C.centers j).1) : (C.line B p i).1 < (C.line B p j).1 := by
    simp [line]
    rcases t.2.eq_or_lt with k|k
    · rw[k];simpa using e.2 _ _ h
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.mpr k))
       (mul_le_mul_of_nonneg_left (e.2 _ _ h).le t.1)
  intro i j h
  rcases lt_trichotomy (C.centers i).1 (C.centers j).1 with y|y|y
  · exact ((l _ _ y).ne h).elim
  · exact C.distinct_x y
  exact ((l _ _ y).ne h.symm).elim

lemma SameOrder.forms (e : C.SameOrder B) :
    MovingFrames C.centers B.centers (fun _ _ => 1) (C.line B) :=
 ⟨fun _=>by simp [line],fun _=>by simp [line],
    fun _ _ => Function.injective_id, fun _ _ => rfl, fun _ => contDiff_const,
    fun i=>by unfold line; fun_prop,
    fun p b _ _ h => e.ordered p b (congrArg (Prod.fst (β := ℝ)) h)⟩

end LinkFamily

lemma smooth_timeCutoff (c : ℝ) : ContDiff ℝ ∞ (fun t => 1*smoothCutoff c t) :=
  contDiff_const.mul (contDiff_smoothCutoff _)

lemma timeCutoff_mem (c t : ℝ) : 1*smoothCutoff c t ∈ unitSegment := by
 rw[one_mul];exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

namespace MovingFrames
variable {M : ℝ→Fin n→Space} {f : ℝ→Space→Space} {U : Fin n→Set Space} {c : ℝ}

lemma ExtendsFrames.pulled (k : ExtendsFrames C.centers B.centers (fun _ _ => 1) M f U)
    (s : C.PositiveConicalMovie N W) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ), pullbackMovie (W.slice a) (Function.uncurry (k.inversePath c 1)) =
       scaledLinks C.links a (M ∘ fun t => 1*smoothCutoff c t) := by
 filter_upwards [s.initial_scaledLinks, scaledLinks.eventually_agree_pullback
     (L := C.links) k] with a v m
 rw [←pullback_constant_family k.inversePath_smooth, v]
 exact FramedSurface.eq_of_agreeAt fun _ => m _ (smooth_timeCutoff _) (timeCutoff_mem _) _ _

lemma ExtendsFrames.limitingMap_move (k : ExtendsFrames C.centers B.centers (fun _ _ => 1) M f U)
 (w : ∀p ∈ unitSegment, Function.Injective (fun i => (M p i).1))
 (y : C.links = B.links)
 (s : C.PositiveConicalMovie N W){i : ClosedMap} (h : LimitingMovieMap W i) :
 ∀ᶠ c in 𝓝[>] (0 : ℝ), LimitingMovieMap (W.pullback (k.ambientInverse c 1)) i := by
 filter_upwards [CompactIsotopy.short_composition k.toCompactIsotopy s (k.poses y) h] with c h'
 obtain ⟨a, ⟨t, q, z, _, j, v, o, m⟩, b, e⟩ := (h'.and
     ((k.pulled (c := c) s).and (scaledLinks.eventually_separated_x (L := C.links) k.smooth_center w))).exists
 have u := v.admissible
 have l :
     FramedSurface.ZeroOffSupport (pullbackMovie (W.slice a) (Function.uncurry
           (k.inversePath c 1))) := by
    rw[b]; exact FramedSurface.ZeroOffSupport.sum _ _ (fun _ => movingLink_zeroOffSupport _ _ _)
 exact limitingMap_congr m o v (ClosedMovieMap.identity_of_constant u.regularSlab u.span
   (by rw[b];exact fun _ _=>e _ (smooth_timeCutoff _) (timeCutoff_mem _) _) (l.framedCurve _))

end MovingFrames

def centeredDilation (y v : SpaceTime) (k : ℝ) : SpaceTime→SpaceTime := fun x => k • (x-y)+v

structure SmoothInvertible.CompactlySupported(f : SpaceTime→SpaceTime) :
    Prop extends SmoothInvertible f where
   large : f=ᶠ[cocompact SpaceTime]_root_.id

def AgreesWithDilations {ι : Type} (O X : ι→SpaceTime) (f : SpaceTime→SpaceTime) : Prop :=
  ∀i, ∃k : ℝ, 0 < k ∧ f=ᶠ[𝓝 (O i)]centeredDilation (O i) (X i) k

namespace AgreesWithDilations
variable {ι : Type} {O X Y : ι→SpaceTime} {f g : SpaceTime→SpaceTime}

lemma at_ (h : AgreesWithDilations O X f) (i) : f (O i) = X i := by
 rw [(h i).choose_spec.2.eq_of_nhds];simp [centeredDilation]

lemma trans (a : AgreesWithDilations O X f) (b : AgreesWithDilations X Y g) (u : Continuous f) :
    AgreesWithDilations O Y (g ∘ f) := by
 intro i
 obtain ⟨k, p, l⟩ := a i
 obtain ⟨j, w, m⟩ := b i
 refine ⟨_, mul_pos w p, ?_⟩
 have e:Tendsto f (𝓝 (O i)) (𝓝 (X i)):=by rw[←a.at_];exact u.continuousAt
 filter_upwards [l, e.eventually m] with z a b
 rw[Function.comp_apply, b, a]
 simp [centeredDilation, smul_smul]

lemma reverse (a : AgreesWithDilations O X f) (d : SmoothInvertible f) :
    AgreesWithDilations X O d.inverse := by
 intro i
 obtain ⟨k, p, l⟩ := a i
 have e : Tendsto d.inverse (𝓝 (X i)) (𝓝 (O i)) := by
    rw [←show d.inverse (X i) = (O i) by rw[←a.at_];exact d.left_inv _]
    exact d.smooth_inverse.continuous.continuousAt

 refine ⟨_, inv_pos.mpr p, ?_⟩
 filter_upwards [e.eventually l] with z b
 unfold centeredDilation
 rw [show z-X i = k • (d.inverse z-O i) from (eq_sub_of_add_eq (b.symm.trans (d.right_inv _))).symm,
    inv_smul_smul₀ p.ne', sub_add_cancel]

end AgreesWithDilations

structure PointedSurface (ι : Type) where
   vertices : ι→SpaceTime
   surface : FramedSurface

namespace PointedSurface
variable {ι : Type}

def Equivalent (A B : PointedSurface ι) :=
  ∃f : SpaceTime→SpaceTime, SmoothInvertible.CompactlySupported f ∧
    AgreesWithDilations B.vertices A.vertices f ∧ A.surface.pullback f = B.surface

lemma Equivalent.trans {A B D : PointedSurface ι} (a : A.Equivalent B) (b : B.Equivalent D) :
    A.Equivalent D := by
 obtain ⟨f, y, i, h⟩ := a;obtain ⟨g, p, j, m⟩ := b
 exact ⟨_, ⟨y.mul p.toSmoothInvertible, (y.large.and p.large).mono fun _ q => by dsimp;rw[q.2];exact q.1⟩,
   j.trans i p.smooth.continuous,
   by rw[←m,←h,pullback_comp _ (y.smooth.differentiable (by simp)) (p.smooth.differentiable (by simp))];rfl⟩

lemma Equivalent.symm {A B : PointedSurface ι} (a : A.Equivalent B) : B.Equivalent A := by
 obtain ⟨f, y, i, h⟩ := a

 exact ⟨_, ⟨y.symm, y.large.mono fun _ q => y.bijective.1 ((y.right_inv _).trans q.symm)⟩,
     i.reverse y.toSmoothInvertible,
   by rw[←h,pullback_comp _ (y.smooth.differentiable (by simp)) (y.smooth_inverse.differentiable (by simp)),
      show _ ∘ y.inverse = id from funext y.right_inv]; exact FramedSurface.pullback_id _⟩

end PointedSurface

def pointedSurface (C : LinkFamily n) (W : FramedSurface) : PointedSurface (Fin n) :=
  ⟨LinearIsotopy.base C, W⟩

lemma CompactIsotopy.agrees {f : ℝ→Space→Space} (d : CompactIsotopy f)
    (p : CompactIsotopy.movesCenters C B f) {c : ℝ} (h : 0 < c) :
  (pointedSurface C W).Equivalent (pointedSurface B (W.pullback (d.ambientInverse c 1))) :=
 ⟨_, ⟨(d.ambientInverse_smooth _).invertible _, (d.ambientInverse_cocompact h).mono fun _ e => e 1⟩,
 fun _ => ⟨_, one_pos, d.agrees_at_vertex p h _⟩, rfl⟩

namespace LinkFamily

lemma SameOrder.at {i : ClosedMap} (e : C.SameOrder B) (v : C.PositiveConicalMovie N W)
    (p : LimitingMovieMap W i) :
   ∃ Z, B.PositiveConicalMovie N Z ∧ (pointedSurface C W).Equivalent (pointedSurface B Z) ∧
     LimitingMovieMap Z i := by
 obtain ⟨f, U, y⟩ := e.forms.extend
 obtain ⟨c, h, r⟩ := ((y.limitingMap_move e.ordered e.1 v p).and self_mem_nhdsWithin).exists
 exact ⟨_, CompactIsotopy.positiveConicalMovie y.toCompactIsotopy v (y.poses e.1) r,
     CompactIsotopy.agrees y.toCompactIsotopy (y.poses e.1) r, h⟩
/-- Comparison for standard μ. -/
theorem PositiveConicalMovie.limitingMap_congr {i : ClosedMap} {V : FramedSurface}
    (v : C.PositiveConicalMovie N W) (u : B.PositiveConicalMovie N V)
 (p : LimitingMovieMap W i)
 (e : C.SameOrder B)
 (d : (pointedSurface C W).Equivalent (pointedSurface B V)) :
 LimitingMovieMap V i := by
 obtain ⟨Z, y, r, m⟩ := e.at v p
 obtain ⟨f, q, t, g⟩ := r.symm.trans d
 change Z.pullback f = V at g; subst V
 exact y.limitingMap_pullback q.toSmoothInvertible q.large t u m

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily
variable {n : ℕ} {C : LinkFamily n} {W : FramedSurface} {N : GenericLink}

def nonpositivePart (W:FramedSurface):Set SpaceTime:={x|x∈W.support∧x.1≤0}

lemma ne_vertex {x} (k : C.ConicalMovie N W) (m : x ∈ W.support) :
    ∀i, x ≠ LinearIsotopy.base C i := by
 rintro i rfl
 exact lt_irrefl (0 : ℝ) (GenericLink.shell ((k.agreesNearVertex i).self_of_nhds.1.mp m)).1

lemma compact_nonpositivePart(k : C.ConicalMovie N W) : IsCompact (nonpositivePart W) := by
 obtain ⟨D, h, j⟩ := k.conicalIsotopy.compact_boundBelow 0
 refine h.of_isClosed_subset (isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_))
   (fun x s => j 0 _ s.1 s.2)
 intro x u
 by_cases e : x ∈ range (LinearIsotopy.base C)
 · obtain ⟨i, rfl⟩ := e
   exact (k.agreesNearVertex i).mono fun _ r w => not_lt.mpr w.2 (GenericLink.shell (r.1.mp w.1)).1
 by_cases g : x ∈ W.support
 · exact (continuousAt_fst.eventually (lt_mem_nhds (not_le.mp fun p => u ⟨g, p⟩) : ∀ᶠ t in 𝓝 x.1,
         0 < t)).mono fun _ x a => not_lt.mpr a.2 x
 exact ((continuousAt_const.prodMk continuousAt_id).eventually
   ((k.regularOffVertices x (fun i r => e ⟨i, r.symm⟩)).away g)).mono fun _ w j => w j.1

lemma exceptional_translations_small (k:C.ConicalMovie N W)(v:Space): GenericProjection.LowerDimensional {q | v∈(fun x:SpaceTime=>x.2+q) '' nonpositivePart W}:=by

 let p := fun z : SpaceTime => (z.1, v-z.2)
 let l :=
   (ContinuousLinearMap.fst ℝ ℝ Space).prod (-(ContinuousLinearMap.snd (R := ℝ) (M₁ := ℝ)
         (M₂ := Space)))
 have pl(z : SpaceTime) : HasFDerivAt p l z := by
    convert hasFDerivAt_fst.prodMk ((hasFDerivAt_const (𝕜 := ℝ) v (show ℝ×Space from z)).sub hasFDerivAt_snd) using 1
    all_goals first | rfl | simp [l]
 have u : Function.Surjective l := fun x => ⟨(x.1, -x.2), Prod.ext rfl (neg_neg _)⟩
 apply (GenericProjection.LowerDimensional.of_local (J := ℝ) (B := p ⁻¹' nonpositivePart W) ?_).mono
 · rintro r ⟨x, m, e⟩
   exact ⟨(x.1, r), show p (x.1, r) ∈ nonpositivePart W from show (x.1, v-r) ∈ nonpositivePart W by rw[←e, add_sub_cancel_right];exact m, rfl⟩
 intro z m
 change p z ∈ nonpositivePart W at m
 have t := k.regularOffVertices _ (ne_vertex k m.1)
 obtain ⟨g, j, y, r⟩ := t.form m.1
 let d := fun x : SpaceTime => g (0, x)

 refine GenericProjection.LowerDimensional.here ((fun x => d x) ∘ p)
    (((j.self_of_nhds.of_le (show (1 : WithTop ℕ∞)≤∞ by simp)).comp (p z)
      (f:=fun x:SpaceTime=>(0,x)) (contDiffAt_const.prodMk contDiffAt_id)).comp z ?_) ?_ ?_ (by simp [TransversePlane])
 · exact (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffAt

 · exact (((continuousAt_const.prodMk (pl z).continuousAt).eventually y)).mono
       fun _ e b => (e.mp (show p _ ∈ W.support from b.1)).trans (y.self_of_nhds.mp m.1).symm
 have o := hasFiberDeriv (j.self_of_nhds.differentiableAt (by simp))
 rw[r.self_of_nhds m.1] at o
 rw [(o.comp z (pl z)).fderiv]
 exact (t.rank m.1).comp u

def avoidsNonpositivePart (C : LinkFamily n) (W : FramedSurface) : Prop :=
  Disjoint (Prod.snd '' nonpositivePart W) (range C.centers)

lemma exists_separated_movie (k : C.ConicalMovie N W) :
  ∃Z, C.ConicalMovie N Z ∧ (pointedSurface C W).Equivalent (pointedSurface C Z) ∧
    avoidsNonpositivePart C Z := by
 let X := LinearIsotopy.base C
 have s : IsOpen (range X)ᶜ := (finite_range _).isClosed.isOpen_compl
 obtain ⟨b, L, h, _, e, v, l, o⟩ := exists_cutoff (compact_nonpositivePart k) (s.mem_nhdsSet.mpr (by
   rintro x ⟨m, _⟩ ⟨j, r⟩;exact ne_vertex k m j r.symm))
 let H := fun (p : Space×SpaceTime) => ((0 : ℝ), b p.2 • p.1)
 have m := SmoothInvertible.supported (q := (0 : Space)) (F := H) (by unfold H;fun_prop)
     (fun x => by simp [H]) v (fun y x g => by simp [H, o x g])

 obtain ⟨r, d, g⟩ :=
   mem_closure_iff_nhds.mp ((GenericProjection.LowerDimensional.all
         fun i => exceptional_translations_small k (C.centers i)).dense 0) _ m
 change SmoothInvertible _ at d
 let f := fun x => x+H (r, x)
 have y : f=ᶠ[cocompact SpaceTime]id := by
    filter_upwards [v.compl_mem_cocompact] with x n
    simp [f, H, o x n]
 have u : AgreesWithDilations X X f := fun i => by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [v.isClosed.isOpen_compl.eventually_mem
       (show X i ∉ L from fun p => l p ⟨i, rfl⟩)] with z x
    simp [f, H, o z x, centeredDilation]

 let z : SmoothInvertible.CompactlySupported d.inverse :=
   ⟨d.symm, y.mono fun x q => d.bijective.1 ((d.right_inv x).trans q.symm)⟩
 refine ⟨_, k.move (Equiv.refl _) (fun _ => rfl) d.symm z.large (u.reverse d),
   ⟨_, z, u.reverse d, rfl⟩, disjoint_left.mpr ?_⟩
 rintro a ⟨x, h, i⟩ ⟨j, p⟩
 apply g
 have w : (d.inverse x).1 = x.1 :=
   (show (f (d.inverse x)).1 = (d.inverse x).1 from add_zero _).symm.trans
      (congrArg Prod.fst (d.right_inv x))
 have a0 : d.inverse x ∈ nonpositivePart W := ⟨h.1, w.trans_le h.2⟩
 refine mem_iUnion.mpr ⟨j, _, a0, ?_⟩
 change (d.inverse x).2+r = C.centers _
 have q := congrArg Prod.snd (show f (d.inverse x) = x from d.right_inv _)
 simpa [f, H, (eventually_nhdsSet_iff.mp e _ a0).self_of_nhds, i.trans p.symm] using q

lemma exists_positive_movie (k : C.ConicalMovie N W) (a : avoidsNonpositivePart C W) :
 ∃Z, C.PositiveConicalMovie N Z ∧ (pointedSurface C W).Equivalent (pointedSurface C Z) := by
 let B := nonpositivePart W
 have c := compact_nonpositivePart k
 obtain ⟨u, m⟩ := (c.image continuous_fst).bddBelow
 obtain ⟨b, L, h, z, v, l, x, y⟩ :=
   exists_cutoff (isCompact_Icc (a := u) (b := 0) |>.prod (c.image continuous_snd))
     ((finite_range (LinearIsotopy.base C)).isClosed.isOpen_compl.mem_nhdsSet.mpr (by
       intro q w;rintro ⟨j, rfl⟩;exact disjoint_left.mp a w.2 (mem_range_self j)))
 let H := fun (p : ℝ×SpaceTime) => (p.1 * b p.2, (0 : Space))
 obtain ⟨d, g, n⟩ := ((show ∃ᶠ t : ℝ in 𝓝 0, 0 < t from frequently_gt_nhds _).and_eventually
     (SmoothInvertible.supported (F := H) (q := 0) (by unfold H;fun_prop)
      (fun x=>by simp [H]) l (fun q t m=>by simp [H,y _ m]))).exists
 obtain ⟨q, j⟩ : ∃q : ℕ, 0 < u+q*d := by
      obtain ⟨q, e⟩ := exists_nat_gt (-u/d)
      exact ⟨q, by rw[div_lt_iff₀ g] at e; linarith⟩
 let f := fun x => x+H (d, x)
 let F := f^[q]
 have t : SmoothInvertible F := by
   unfold F;clear j;induction q
   · exact SmoothInvertible.id
   rw[Function.iterate_succ];rename_i i ih
   exact SmoothInvertible.mul (g := f) ih n

 have eq(p)(e : p ∉ L) : F p = p := Function.iterate_fixed (f := f) (by simp [f, H, y _ e]) q
 have i : AgreesWithDilations (LinearIsotopy.base C) (LinearIsotopy.base C) F := fun i => by
      refine ⟨1, one_pos, ?_⟩
      filter_upwards [l.isClosed.isOpen_compl.eventually_mem
        (show LinearIsotopy.base C i ∉ L from fun m => x m (mem_range_self _))] with p a
      rw[eq _ a];simp [centeredDilation]

 have big : t.inverse=ᶠ[cocompact SpaceTime]id := by
   filter_upwards [l.compl_mem_cocompact] with z b
   exact t.bijective.1 ((t.right_inv z).trans (eq z b).symm)
 refine ⟨_, ⟨k.move (Equiv.refl _) (fun _ => rfl) t.symm big (i.reverse t),
    fun p r => ?_⟩, ⟨_, ⟨t.symm, big⟩, i.reverse t, rfl⟩⟩

 let S := t.inverse p
 let G := fun x => f^[x] S
 have l(M : ℕ) : 0 < (G M).1 ∨
     ((G M).2 ∈ Prod.snd '' B ∧ u+M*d ≤ (G M).1) := by
   induction M with
   | zero=>
      by_cases h : S.1 > 0
      · exact .inl h
      have i : S ∈ B := ⟨r, not_lt.mp h⟩
      right
      exact ⟨mem_image_of_mem _ i, by rw[Nat.cast_zero, zero_mul, add_zero];exact m (mem_image_of_mem _ i)⟩

   | succ M ih=>
     rw [show G (M+1) = f (G M) from Function.iterate_succ_apply' ..]
     by_cases e : 0 < (G M).1
     · exact .inl (show 0 < (G M).1+d*b _ from add_pos_of_pos_of_nonneg e (mul_nonneg g.le (z _).1))
     obtain ⟨p, u'⟩ := ih.resolve_left e
     have w := mul_nonneg (Nat.cast_nonneg M) g.le
     have d' := (eventually_nhdsSet_iff.mp v (G M) ⟨⟨by linarith, not_lt.mp e⟩, p⟩).self_of_nhds
     right
     exact ⟨by simpa [f, H] using p, by simp [f, H, d']; linarith⟩

 nth_rw 1 [←(t.right_inv p)]
 exact (l q).elim id (fun h => j.trans_le h.2)

lemma ConicalMovie.exists_positiveConicalMovie (k : C.ConicalMovie N W) :
  ∃Z, C.PositiveConicalMovie N Z ∧ (pointedSurface C W).Equivalent (pointedSurface C Z) := by
   obtain ⟨V, y, i, f⟩ := exists_separated_movie k
   obtain ⟨_, m, j⟩ := exists_positive_movie y f
   exact ⟨_, m, i.trans j⟩

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

abbrev LocatedLink := GenericLink × Space

def concatenatedWord(List_ : List GenericLink) : ClosedWord :=
 match List_ with
 | [] => emptyWord
 | p::s=>(closedWord p.curve).cat (concatenatedWord s)

lemma concatenatedWord_append (l r : List GenericLink) :
    concatenatedWord (l++r) = (concatenatedWord l).cat (concatenatedWord r) := by
 induction l
 · rfl
 rename_i x l ih
 simp only [List.cons_append, concatenatedWord, ih]
 exact Eq.symm (Word.cat_assoc ..)

namespace LocatedLink

def cone (u : LocatedLink) := (u.1.Cone u.2)

def cones (l : List LocatedLink) := (l.map cone).sum

lemma zeroOffSupport_cones (l) : (cones l).ZeroOffSupport := by
 induction l with
 | nil=>exact fun _ _=>rfl
 | cons a l ih=>unfold cones; simp only [List.map_cons,List.sum_cons]; exact (GenericLink.zeroOffSupport_cone _ _).add ih

def x (v : LocatedLink) := v.2.1

def before (u v : LocatedLink) := u.x < v.x

lemma mem_cones {l : List LocatedLink} {x : SpaceTime} :
    x ∈ (cones l).support ↔ ∃i ∈ l, x ∈ i.cone.support := by
 induction l
 · simp [cones];exact notMem_empty _
 rename_i a l ih
 rw [show cones (a::l) = a.cone+cones l from List.sum_cons, FramedSurface.support_add, mem_union,
     ih]
 simp

lemma localizes_near_centers {l : List LocatedLink} {U : Set ℝ} (w : ∀i ∈ l, U∈𝓝 i.x) :
 ∀ᶠ t in 𝓝 (0 : ℝ), ∀v ∈ ((cones l).slice t).support, v.1 ∈ U := by
 induction l
 · exact Eventually.of_forall fun _ _ h => (Set.notMem_empty _ h).elim

 rename_i a s ih
 filter_upwards [ih (fun _ h => w _ (List.mem_cons_of_mem _ h)), a.1.locally_contained
    ((show Tendsto Prod.fst (𝓝 a.2) (𝓝 a.x) from continuousAt_fst) (w _ (List.mem_cons_self ..)))]
    with t b c v h
 rw [show cones (a::s) = a.cone+cones s by simp [cones]] at h
 cases h with
 | inr h=>exact b _ h
 | inl h=>obtain ⟨_,j,y,z⟩:=GenericLink.shell h;exact c ⟨j,y,z.symm⟩

lemma exists_separator {a : LocatedLink} {l : List LocatedLink} (e : ∀i ∈ l, before a i) :
    ∃x : ℝ, a.x < x ∧ ∀i ∈ l, x < i.x := by
 induction l
 · exact ⟨_, lt_add_one _, fun _ h => (List.not_mem_nil h).elim⟩
 rename_i b l ih
 obtain ⟨u, p, g⟩ := ih (fun _ m => e _ (List.mem_cons_of_mem _ m))
 obtain ⟨v, h, k⟩ := exists_between (show a.x < b.x from e _ (List.mem_cons_self))
 exact ⟨min u v, lt_min p h, fun _ t => by
   cases List.mem_cons.mp t with
   | inl y=>rw [y]; exact lt_of_le_of_lt (min_le_right ..) k
   | inr y=>exact lt_of_le_of_lt (min_le_left ..) (g _ y)⟩

lemma identity_on_cone (u : LocatedLink) (a b : ℝ) (p : 0 < a) (q : a < b) :
 ClosedMovieMap u.cone a b (MovieMap.identity (closedWord u.1.curve)) := by
 have y := ClosedMovieMap.constantMovie u.1.zeroOffSupport u.1.regular u.1.generic q
 have j := (y.isotopy_invariant (PathCondition.adjust (s := fun s => s⁻¹) (f := fun s => -s⁻¹ • u.2)
      y.admissible (fun _ i => inv_pos.mpr (p.trans_le i.1))
      ?_ ?_).symm)
 · exact j.agreeAtTime (fun t i => ((lt_mem_nhds (p.trans_le i.1)) : ∀ᶠ z in 𝓝 t,
         0 < z).mono fun _ h => (GenericLink.agrees_with_movingLink h).symm)
 all_goals intro t i;filter_upwards [show ∀ᶠ y in 𝓝 t, 0 < y from lt_mem_nhds (p.trans_le i.1)] with y b
 all_goals have := b.ne';fun_prop

end LocatedLink

lemma ClosedMovieMap.empty (a b) (x : a < b) :
    ClosedMovieMap 0 a b (MovieMap.identity emptyWord) := by
 have y(t) : FramedSurface.genericSlice 0 t :=
   fun _ => ⟨fun _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim⟩
 have w :=
   ClosedMovieMap.identity_of_constant (W := 0) (fun _ _ => RegularSlice.zero) x (fun _ _ => y _)
     (fun _ _ => rfl)
 have e : ClosedReading ((0 : FramedSurface).slice a) emptyWord :=
   ⟨(0 : ℝ), 1, fun _ h => (notMem_empty _ h).elim, (empty_elementaryStrip
      (eq_empty_of_forall_notMem fun _ h => notMem_empty _ h.1) zero_lt_one).reads⟩
 rwa[← e.eq_closedWord] at w

namespace LocatedLink

lemma identity_on_cones (l : List LocatedLink) (s : l.Pairwise before) :
 ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀a b, 0 < a→a < b→b ≤ t→
 ClosedMovieMap (cones l) a b (MovieMap.identity (concatenatedWord (l.map Prod.fst))) := by
 induction l
 · exact Eventually.of_forall fun _ a b _ e _ => ClosedMovieMap.empty _ _ e
 rename_i h l ih
 obtain ⟨u, v, w⟩ := exists_separator (List.pairwise_cons.mp s).1
 let Y := eventually_Ioc ((localizes_near_centers (l := [h]) (U := Iio u)
       (fun _ t=>by simp at t; exact t.symm ▸ gt_mem_nhds v)).filter_mono nhdsWithin_le_nhds)
 let Z := eventually_Ioc ((localizes_near_centers (l := l) (U := Ioi u)
       (fun _ t => lt_mem_nhds (w _ t))).filter_mono nhdsWithin_le_nhds)
 filter_upwards [Y, Z, ih (List.pairwise_cons.mp s).2] with t i j k a b v w e
 have y := ClosedMovieMap.row (m := u)
   (GenericLink.zeroOffSupport_cone _ _) (zeroOffSupport_cones _)
   (identity_on_cone h _ _ v w) (k a b v w e)
   (fun x r => i _ ⟨v.trans_le r.1.1, r.1.2.trans e⟩ _ (by rw [show cones [h] = cone h by simp [cones]]; exact r.2))
   (fun x r => j _ ⟨v.trans_le r.1.1, r.1.2.trans e⟩ _ r.2)
 rw[List.map_cons, concatenatedWord, show cones _ = cone h+cones l by simp [cones]]
 rw[MovieMap.horizontal_identity] at y; exact y

end LocatedLink

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily
variable {n : ℕ} {C : LinkFamily n} {N : GenericLink} {W : FramedSurface}

def locatedLinks(C : LinkFamily n) : List LocatedLink :=
  List.ofFn (fun i => (C.links i, C.centers i))

abbrev OrderedCenters(C : LinkFamily n) := StrictMono (fun i => (C.centers i).1)

lemma cones_locatedLinks (C : LinkFamily n) :
    LocatedLink.cones C.locatedLinks = C.cones ∧ C.locatedLinks.map Prod.fst =
      List.ofFn C.links := by
 simp [LocatedLink.cones, locatedLinks, List.sum_ofFn, cones, LocatedLink.cone, Function.comp_def]

theorem ends {i : ClosedMap} (h : C.PositiveConicalMovie N W) (q : C.OrderedCenters)
    (k : LimitingMovieMap W i) :
 i.source = concatenatedWord (List.ofFn C.links) ∧ i.target = closedWord N.curve := by
 have v : C.locatedLinks.Pairwise LocatedLink.before := List.pairwise_ofFn.mpr q

 obtain ⟨t, j, r⟩ := ((LocatedLink.identity_on_cones _ v).and self_mem_nhdsWithin).exists
 obtain ⟨a, e, f, y⟩ := (k.and (h.agrees_near_zero.filter_mono nhdsWithin_le_nhds |>.and
       (Ioo_mem_nhdsGT (show 0 < t from r) :
           ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 t))).exists
 obtain ⟨b, g, p, u⟩ :=
   (e.and (h.toConicalMovie.conicalIsotopy.agrees_atTop.and (eventually_gt_atTop 0))).exists

 have m := (j a t y.1 y.2 le_rfl).ends.1
 rw[(cones_locatedLinks ..).1, (cones_locatedLinks ..).2] at m
 have w := (LocatedLink.identity_on_cone (N, 0) b (b+1) u (lt_add_one _)).ends.1
 rw[g.ends.1, g.ends.2, f.ends, (p 0).ends]
 exact ⟨m.symm, w.symm⟩

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {N : GenericLink} {W Z : FramedSurface} {l r : List LocatedLink}

structure OrderedCones (l : List LocatedLink) (N : GenericLink) (W : FramedSurface) : Prop where
   ordered : l.Pairwise LocatedLink.before
   zeroOffSupport : W.ZeroOffSupport
   regularOffVertices (x)(free : ∀i ∈ l, x ≠ GenericLink.vertex i.2) : FramedLocus.RegularAt (fun _ : ℝ => framedLocus W) 0 x
   agreesNearVertex (i)(m : i ∈ l) : ∀ᶠ x in 𝓝 (GenericLink.vertex i.2), W.AgreeAt i.cone x
   agreesAtInfinity : ∀ᶠ x in cocompact SpaceTime, W.AgreeAt (N.Cone 0) x

structure PositiveOrderedCones (l : List LocatedLink) (N : GenericLink) (W : FramedSurface) :
    Prop extends OrderedCones l N W where
   positive (x)(p : x ∈ W.support) : 0 < x.1

namespace LinkFamily
variable {n : ℕ} {C : LinkFamily n}

lemma orderedCones (s : C.ConicalMovie N W) (q : C.OrderedCenters) :
    OrderedCones C.locatedLinks N W :=
 ⟨List.pairwise_ofFn.mpr q, s.zeroOffSupport,
   fun _ h => s.regularOffVertices _ (fun _ => h _ (List.mem_ofFn.mpr ⟨_, rfl⟩)),
   fun i h=>by obtain ⟨k,g⟩:=List.mem_ofFn.mp h;rw[←g];exact s.agreesNearVertex k,
   s.agreesAtInfinity⟩

lemma PositiveConicalMovie.positiveOrderedCones (s : C.PositiveConicalMovie N W)
    (q : C.OrderedCenters) :
    PositiveOrderedCones C.locatedLinks N W :=
  ⟨orderedCones s.toConicalMovie q, s.positive⟩

end LinkFamily

lemma OrderedCones.pack (s : OrderedCones l N W) :
    ∃n, ∃C : LinkFamily n, C.locatedLinks = l ∧ C.OrderedCenters ∧ C.ConicalMovie N W := by

 have t : StrictMono (LocatedLink.x ∘ l.get) :=
   (List.pairwise_ofFn (R := LocatedLink.before) (f := l.get)).mp
    (by rw[List.ofFn_get];exact s.ordered)
 let C : LinkFamily l.length := ⟨fun i => (l.get i).1, fun i => (l.get i).2, t.injective⟩
 exact ⟨_, C, List.ofFn_get _, t, s.zeroOffSupport,
    fun _ g => s.regularOffVertices _ (by intro _ h;obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h;exact g i),
    fun i => s.agreesNearVertex _ (List.get_mem _ _), s.agreesAtInfinity⟩

lemma PositiveOrderedCones.exists_orderedFamily(s : PositiveOrderedCones l N W) :
    ∃n, ∃C : LinkFamily n, C.locatedLinks = l ∧ C.OrderedCenters ∧ C.PositiveConicalMovie N W := by
 obtain ⟨_, C, h, j, k⟩ := s.toOrderedCones.pack;exact ⟨_, C, h, j, k, s.positive⟩

def LocatedLink.concatenatedWord (l : List LocatedLink) := Projection.concatenatedWord (l.map Prod.fst)

lemma PositiveOrderedCones.ends {i : ClosedMap} (s : PositiveOrderedCones l N W)
    (p : LimitingMovieMap W i) :
    i.source = LocatedLink.concatenatedWord l ∧ i.target = closedWord N.curve := by
 obtain ⟨_, C, rfl, h, j⟩ := s.exists_orderedFamily
 rw [LocatedLink.concatenatedWord, C.cones_locatedLinks.2]
 exact LinkFamily.ends j h p

lemma PositiveOrderedCones.exists_limitingMap(s : PositiveOrderedCones l N W) :
    ∃i, LimitingMovieMap W i := by
 obtain ⟨_, C, rfl, h, j⟩ := s.exists_orderedFamily;exact j.exists_limitingMap

def matchesLocatedLink(f : SpaceTime→SpaceTime) (x y : LocatedLink) : Prop :=
 x.1 = y.1 ∧ ∃k : ℝ, 0 < k ∧ f=ᶠ[𝓝 (GenericLink.vertex y.2)]GenericLink.zoom y.2 x.2 k

lemma LinkFamily.successive_of {n} {C B : LinkFamily n}
 (s : C.OrderedCenters)(t : B.OrderedCenters)

 (d : C.links = B.links) : C.SameOrder B := ⟨d, fun _ _ g => t (s.lt_iff_lt.mp g)⟩

lemma PositiveOrderedCones.limitingMap_pullback {f : SpaceTime→SpaceTime}
 (s : PositiveOrderedCones l N W)(t : PositiveOrderedCones r N (W.pullback f))
 (d : SmoothInvertible.CompactlySupported f)
 (h : List.Forall₂ (matchesLocatedLink f) l r){i : ClosedMap}(p : LimitingMovieMap W i) :
 LimitingMovieMap (W.pullback f) i := by

 obtain ⟨n, C, rfl, on, a⟩ := s.exists_orderedFamily;obtain ⟨k, D, rfl, on', b⟩ := t.exists_orderedFamily
 obtain rfl:n=k:=by simpa [LinkFamily.locatedLinks] using h.length_eq
 have t(i) : matchesLocatedLink f (C.links i, C.centers i) (D.links i, D.centers i) := by
   rcases i with ⟨i, a⟩;simpa [LinkFamily.locatedLinks] using
     (List.forall₂_iff_get.mp h).2 i (by simpa[LinkFamily.locatedLinks]) (by simpa[LinkFamily.locatedLinks])
 refine a.limitingMap_congr b p (LinkFamily.successive_of on on' (funext fun _ => (t _).1))
    ⟨_, d, fun i => (t i).2, rfl⟩

lemma OrderedCones.exists_positiveOrderedCones (w : OrderedCones l N W) :
 ∃g : SpaceTime→SpaceTime, SmoothInvertible.CompactlySupported g ∧
   (∀u ∈ l, matchesLocatedLink g u u) ∧
   PositiveOrderedCones l N (W.pullback g) := by

 obtain ⟨_, C, rfl, d, u⟩ := w.pack
 obtain ⟨_, v, f, h, e, r⟩ := u.exists_positiveConicalMovie
 refine ⟨_, h, ?_, r.symm ▸ v.positiveOrderedCones d⟩
 intro _ y
 obtain ⟨i, rfl⟩ := List.mem_ofFn.mp y
 exact ⟨rfl, e i⟩

end

end OAI.Geometry.Skein.Projection
