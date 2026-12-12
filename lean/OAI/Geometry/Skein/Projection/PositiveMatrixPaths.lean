import OAI.Geometry.Skein.Projection.ConeCharts

/-!
Paths of positive-determinant matrices give compactly supported changes of coordinates near
prescribed points.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace MatrixPaths

section
open Matrix.SpecialLinearGroup Matrix
open scoped BigOperators

variable {ι : Type} [Fintype ι][DecidableEq ι]
local notation "tr" => Matrix.SpecialLinearGroup.transvection

lemma diagonal_factorization {i j : ι} (h : i ≠ j) {a : ℝ} (n : a ≠ 0) :
   diag2n h a n = tr h (a-1)*tr h.symm 1*tr h (a⁻¹-1)*tr h.symm (-a) := by
 ext x y
 simp only [SpecialLinearGroup.coe_mul, transvection_coe, diag2n_coe, mul_add, add_mul]

 simp [h, h.symm, one_apply, Matrix.single_apply, diagonal_apply]
 grind

/-- GL⁺(P) smooth arc. -/
def PositivePath (f : SpaceTime→L[ℝ]SpaceTime) : Prop :=
  ∃A : ℝ→SpaceTime→L[ℝ]SpaceTime, ContDiff ℝ ∞ A ∧
    A 0 = 1 ∧ A 1 = f ∧ ∀t ∈ unitSegment, 0 < (A t).det

variable {A B : SpaceTime→L[ℝ]SpaceTime}

lemma PositivePath.mul(a : PositivePath A) (b : PositivePath B) : PositivePath (A ∘L B) := by
 obtain ⟨f, y, h, z, k⟩ := a;obtain ⟨g, u, t, m, p⟩ := b
 refine ⟨_, y.clm_comp u, by rw[h, t];rfl, by rw[z, m], fun s e => ?_⟩
 show 0 < LinearMap.det ((f s).toLinearMap.comp (g s).toLinearMap)
 rw [LinearMap.det_comp]; exact mul_pos (k s e) (p s e)

open LinearMap

lemma specialLinear_path (b : Module.Basis ι ℝ SpaceTime)[Nontrivial ι]
    (M : SpecialLinearGroup ι ℝ) :
   PositivePath (toContinuousLinearMap (Matrix.toLinAlgEquiv b M.val)) := by
 let L := Matrix.toLinAlgEquiv b
 let Q(m : Matrix ι ι ℝ) := toContinuousLinearMap (L m)
 let w(g : SpecialLinearGroup ι ℝ) := PositivePath (Q g.val)
 have u(f g) : w f→w g→w (f*g) := by
    simp only [w, Q, coe_mul, map_mul];exact PositivePath.mul
 have h(i j : ι)(z : i ≠ j)(r : ℝ) : w (tr z r) := by
    let E := Q (single i j r)
    have v(t : ℝ) : 1+t • E = Q (tr z (t*r)).val := by
      show 1+t • toContinuousLinearMap (L _) = toContinuousLinearMap (L _)
      rw [transvection_coe]

      rw [show single i j (t*r)= t • single i j r by ext; simp;grind,
         map_add, map_smul, map_one]
      rfl
    refine ⟨fun t => 1+t • E, by fun_prop, by simp, by simpa using v 1, fun t _ => ?_⟩
    dsimp only;rw[v t]
    show 0 < LinearMap.det (L _)
    rw[←det_toMatrix b, show toMatrix b b (L (tr z (t*r)).val) =
        (tr z (t*r)).val from L.symm_apply_apply _,
       (tr z (t*r)).property]
    norm_num
 refine diagonal_transvection_induction' w _ ?_ h u
 intro i j p r e
 rw[diagonal_factorization p e]
 exact u _ _ (u _ _ (u _ _ (h ..) (h ..)) (h ..)) (h ..)

end

lemma exists_positivePath {A : SpaceTime→L[ℝ]SpaceTime} (p : 0 < A.det) : PositivePath A := by
 let d:=√(√(A.det))
 have j : 0 < d := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr p)
 let B := d⁻¹ • A
 classical
 have dim:Module.finrank ℝ SpaceTime=4:=by simp [SpaceTime,Space,TransversePlane]
 let b := Module.finBasisOfFinrankEq ℝ SpaceTime dim

 have h : LinearMap.det B.toLinearMap = 1 := by
   change LinearMap.det (d⁻¹ • A.toLinearMap) = _
   rw [LinearMap.det_smul, dim, show (4 : ℕ) = 2*2 from rfl, pow_mul, inv_pow,
      Real.sq_sqrt (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt p.le]
   exact inv_mul_cancel₀ p.ne'
 have k : PositivePath B := by
   have l := specialLinear_path b ⟨_, (LinearMap.det_toMatrix b _).trans h⟩
   change PositivePath (LinearMap.toContinuousLinearMap ((Matrix.toLinAlgEquiv b)
         ((Matrix.toLinAlgEquiv b).symm _))) at l
   rw [AlgEquiv.apply_symm_apply] at l
   exact l
 have i : PositivePath (d • (1 : SpaceTime→L[ℝ]SpaceTime)) := by

    refine ⟨fun t => (1-t+t*d) • 1, by fun_prop, by simp, by simp, fun t e => ?_⟩
    show 0 < LinearMap.det ((1-t+t*d) • (1 : Module.End ℝ SpaceTime))
    rw [LinearMap.det_smul, map_one, mul_one]
    apply pow_pos
    rcases e.1.eq_or_lt with E|E; · rw [←E];norm_num
    nlinarith [e.2, mul_pos E j]
 have E : (d • (1 : SpaceTime→L[ℝ]SpaceTime)) ∘L B = A := by
   apply ContinuousLinearMap.ext;intro x;exact smul_inv_smul₀ j.ne' _
 exact E ▸ i.mul k

end MatrixPaths

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LocallyInvertible

lemma smoothNear_comp {E D R : Type}[NormedAddCommGroup E][NormedAddCommGroup D][NormedAddCommGroup
      R]
  [NormedSpace ℝ E][NormedSpace ℝ D][NormedSpace ℝ R]
  {f : E→D}{g : D→R}{x : E}
  (v : SmoothNear g (f x))(w : SmoothNear f x) :
    SmoothNear (g∘f) x := ((w.self_of_nhds.continuousAt.eventually v).and w).mono fun _
      i => i.1.comp _ i.2

variable {f : SpaceTime→SpaceTime} {x : SpaceTime}

lemma prod_id (n : LocallyInvertible f x) (t : ℝ) :
  LocallyInvertible (fun y : ℝ×SpaceTime => (y.1, f y.2)) (t, x) := by
 refine ⟨(smoothNear_comp (f := Prod.snd) n.smoothNear
       (Eventually.of_forall fun _ => contDiffAt_snd)).mono fun _ y =>
      contDiffAt_fst.prodMk y, ?_⟩
 erw [(hasFDerivAt_fst.prodMk (n.differentiableAt.hasFDerivAt.comp (t, x) hasFDerivAt_snd)).fderiv]
 rintro ⟨u, v⟩;obtain ⟨w, p⟩ := n.surjective_deriv v
 exact ⟨(u, w), Prod.ext rfl p⟩

def pos(f : SpaceTime→SpaceTime) (x : SpaceTime) := 0 < (fderiv ℝ f x).det

end LocallyInvertible

namespace MatrixPaths
open scoped Function
open IsotopyExtension

variable {ι : Type}

private def rule (K : Set SpaceTime) (h : IsCompact K) : Constraints ι ℝ SpaceTime where
 compactSets _ := ({0} : Set ℝ) ×ˢ K
 compact _ := isCompact_singleton.prod h
 region := univ
 isOpen := isOpen_univ
 directions _:=⊤

lemma path [Fintype ι] {K : Set SpaceTime} (k : IsCompact K)
   {f : ℝ→ι→SpaceTime→SpaceTime}
   (j : ∀t ∈ unitSegment, ∀i x, x ∈ K→ SmoothNear (fun z : ℝ×SpaceTime => f z.1 i z.2) (t, x))
   (n : ∀t ∈ unitSegment, ∀i x, x ∈ K→ LocallyInvertible (f t i) x)
   (e : ∀t ∈ unitSegment, ∀i, InjOn (f t i) K)
   (p : ∀t ∈ unitSegment, Pairwise (Disjoint on fun i => f t i '' K)) :
   ∃g : AmbientHomeomorph, SmoothInvertible.CompactlySupported g ∧ ∀i, g ∘
     f 0 i =ᶠ[𝓝ˢ K] f 1 i := by
 let C := fun t (i : ι) (_ : ℝ) => f t i
 let r : Constraints ι ℝ SpaceTime := rule K k
 have v(t)(u : t ∈ unitSegment) : LocalIsotopy r C t := by
   refine ⟨⟨fun i x a => (n _ u _ _ a.2).prod_id _, ?_, fun _ => subset_univ _, ?_⟩,
     fun i x a => LocallyInvertible.smoothNear_comp (x := (t, x)) (f := fun z : ℝ×(ℝ×SpaceTime) => (z.1, z.2.2)) (j t u i x.2 a.2)
        (Eventually.of_forall fun _ => contDiffAt_fst.prodMk contDiffAt_snd.snd),
     fun _ _ _ => Eventually.of_forall fun _ => Submodule.mem_top⟩
   · intro i x hx y hy m
     exact Prod.ext (show (DiffeomorphismFamily.act (C t i) x).1 =
         (DiffeomorphismFamily.act (C t i) y).1 from congrArg Prod.fst m)
       (e _ u i hx.2 hy.2 (congrArg Prod.snd m))

   intro i j h
   apply Set.disjoint_left.mpr
   rintro _ ⟨x, a, rfl⟩ ⟨y, b, m⟩
   exact Set.disjoint_left.mp (p _ u h)
     ⟨_, a.2, rfl⟩ ⟨_, b.2, congrArg Prod.snd m⟩
 obtain ⟨g, ⟨V, w, _, z, h, _⟩, l⟩ :=
   connect isPreconnected_Icc v (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
 refine ⟨(h.invertible 0).homeomorph, ⟨h.invertible _, Eventually.mono
       (w.image continuous_snd).compl_mem_cocompact fun x y => z (0, x) fun q => y
       (mem_image_of_mem _ q)⟩, ?_⟩
 intro i;apply eventually_nhdsSet_iff.mpr
 intro x j
 exact (continuousAt_const.prodMk continuousAt_id).eventually (eventually_nhdsSet_iff.mp (l i)
     (0, x) ⟨rfl, j⟩)

/-- Prescribe positively oriented germs simultaneously at finitely many points. -/
lemma extend {n : ℕ}
  {X : Fin n→SpaceTime}(i : Function.Injective X)
  {G : Fin n→SpaceTime→SpaceTime}
  (w : Function.Injective (fun u => G u (X u)))
  (k : ∀u, LocallyInvertible (G u) (X u))
  (p : ∀u, LocallyInvertible.pos (G u) (X u)) :
  ∃g : AmbientHomeomorph, SmoothInvertible.CompactlySupported g ∧ ∀u,
    (g : SpaceTime→SpaceTime) =ᶠ[𝓝 (X u)] (G u) := by

 let J := fun u => fderiv ℝ (G u) (X u)
 choose A v h m l using fun u => exists_positivePath (p u)

 obtain ⟨c, y, u, r, s, _⟩ :=
   LinearIsotopy.exists_injective_homotopy (y := fun j (_ : ℝ) => X j) (d := fun j _ => G j (X j))
      (fun _ => contDiff_const) (fun _ => contDiff_const)
      (fun _ => i) (fun _ => w)
      (g := fun _ => 1) contDiff_const (by simp)

 let f t i (x : SpaceTime) := c i (t, 0)+A i t x+t • (G i (x+X i)-G i (X i)-J i x)

 have y(t i) : SmoothNear (fun z : ℝ×SpaceTime => f z.1 i z.2) (t, 0) := by
     have e := v i
     filter_upwards [((continuousAt_snd (p := (t, 0))).add continuousAt_const).eventually
       (show SmoothNear (G i) (0+X i) by simpa using (k i).smoothNear)] with z n
     unfold f
     apply ContDiffAt.add
     · fun_prop
     fun_prop
 have o(t i): f t i 0=c i (t,0):=by simp [f]
 have t : ∀t ∈ unitSegment, ∀i, LocallyInvertible (f t i) 0 := by
   intro t d i
   have n : HasFDerivAt (f t i) (A i t) 0 := by
       have g : HasFDerivAt (fun x : SpaceTime => G i (x+X i)) (J i) 0 := by
          exact ((show HasFDerivAt (G i) (J i)
                ((0 : SpaceTime)+X i) by simpa using (k i).differentiableAt.hasFDerivAt).comp
              (0 : SpaceTime) (f := fun x => x+X i)
                 ((hasFDerivAt_id _).add_const _))
       convert! (((A i t).hasFDerivAt (x := 0)).const_add (c i (t, 0))).add
          (((g.sub_const (G i (X i))).sub (J i).hasFDerivAt).const_smul t) using 1
       simp

   exact ⟨LocallyInvertible.smoothNear_comp (f := fun x => (t, x)) (y t i)
            (Eventually.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id),
      by rw[n.fderiv];exact (LocallyInvertible.det_ne_zero_iff_surjective _).mp (l i t d).ne'⟩
 have z := path (f := f) (K := {0}) isCompact_singleton
    (fun a _ i x hx => by rw[mem_singleton_iff.mp hx];exact y _ _)
    (fun a d i x hx => by rw[mem_singleton_iff.mp hx];exact t _ d _)
    (fun _ _ _ => injOn_singleton _ _)
    (fun a d i j e => by
       simp only [Function.onFun, image_singleton, o]
       exact disjoint_singleton.2 ((u _).ne e))
 obtain ⟨b, m', z⟩ := z
 refine ⟨_, m', ?_⟩
 intro i
 have l : Tendsto (fun x => x-X i) (𝓝 (X i)) (𝓝 0) := by
    simpa [ContinuousAt] using! ((continuousAt_id (x := X i)).sub continuousAt_const
        (g := fun _ => X i))
 filter_upwards [l.eventually (eventually_nhdsSet_iff.mp (z i).eventually 0 rfl)] with x e

 rw [Function.comp_apply] at e
 dsimp [f] at e
 rw [h, m, r, s] at e
 rw [zero_smul, add_zero, one_smul] at e
 have T :
     b x = G i (X i)+fderiv ℝ (G i) (X i) (x-X i)+(G i x-G i (X i)- fderiv ℝ (G i) (X i)
         (x-X i)) := by
      rw [sub_add_cancel, one_apply_eq_self, add_comm (X i), sub_add_cancel] at e; exact e
 rw [T];abel

end MatrixPaths

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma SmoothInvertible.CompactlySupported.multiply {a b : AmbientHomeomorph}
    (x : SmoothInvertible.CompactlySupported a) (y : SmoothInvertible.CompactlySupported b) :
    SmoothInvertible.CompactlySupported ((a*b : AmbientHomeomorph) : SpaceTime→SpaceTime) :=
   ⟨x.mul y.toSmoothInvertible, (x.large.eventually.and y.large.eventually).mono
     fun _ z=>by rw[Homeomorph.mul_apply,z.2];exact z.1⟩

lemma SmoothInvertible.CompactlySupported.reverse {a : AmbientHomeomorph}
    (x : SmoothInvertible.CompactlySupported a) :
    SmoothInvertible.CompactlySupported a.symm :=
   ⟨LocallyInvertible.smoothInvertible (by intro y;obtain ⟨_, rfl⟩ := a.surjective y;exact (x.locallyInvertible _).inverse), x.large.eventually.mono fun t z => a.injective (by rw[a.apply_symm_apply]; exact z.symm)⟩

lemma invertible_dilation {r : ℝ} (n : r ≠ 0) : SmoothInvertible (fun x : SpaceTime => r • x) :=
   (show dilation r (0 : SpaceTime) = _ from funext fun _ => add_zero _) ▸ dilation.f n
     (0 : SpaceTime)

namespace MatrixPaths

lemma extends_near_origin {f : SpaceTime→SpaceTime} (n : LocallyInvertible f 0)
    (p : LocallyInvertible.pos f 0) :
   ∃g : AmbientHomeomorph, SmoothInvertible.CompactlySupported g ∧
     (g : SpaceTime→SpaceTime) =ᶠ[𝓝 0]f := by
   obtain ⟨_, h, a⟩ := extend
     (n := 1) (X := fun _ => 0) (G := fun _ => f)
      (fun _ _ _ => Subsingleton.elim ..) (fun _ _ _ => Subsingleton.elim ..)
        (fun _ => n) (fun _ => p)
   exact ⟨_, h, a 0⟩

variable {K : Set SpaceTime}

lemma shrink {f : SpaceTime→SpaceTime} (s : IsCompact K) (a : ∀r ∈ unitSegment, ∀x ∈ K, r • x ∈ K)
   (n : ∀x ∈ K, LocallyInvertible f x)
   (w : Set.InjOn f K)
   {r : ℝ}(e : r ∈ Ioc 0 1) :
      ∃g : AmbientHomeomorph, SmoothInvertible.CompactlySupported g ∧ ∀ᶠ x in 𝓝ˢ K, g (f x) =
        f (r • x) := by

   let R := fun t => t*r+(1-t)
   have o(t)(i : t ∈ unitSegment) : R t ∈ Ioc (0 : ℝ) 1 := by
     unfold R
     refine ⟨?_, by nlinarith [mul_nonneg i.1 (sub_nonneg.mpr e.2)]⟩
     rcases i.1.eq_or_lt with y|y
     · rw[←y]; norm_num
     nlinarith [i.2, mul_pos y e.1]
   have c(t)(u : t ∈ unitSegment) : MapsTo (R t • ·) K K :=
     fun x hx => a _ ⟨(o _ u).1.le, (o _ u).2⟩ _ hx
   obtain ⟨g, h, b⟩ := path (f := fun t (_ : Unit) x => f (R t • x)) s
      (fun t u _ x z => LocallyInvertible.smoothNear_comp (f := fun y : ℝ×SpaceTime => R y.1 • y.2) (x := (t, x)) (n _ (c t u z)).smoothNear
         (Eventually.of_forall fun _=> by dsimp [R];fun_prop))
      (fun t u _ x z => (n _ (c t u z)).comp ((invertible_dilation (o _ u).1.ne').locallyInvertible _))
      (fun t u _ => w.comp ((invertible_dilation (o _ u).1.ne').bijective.1.injOn) (c t u))

      (fun _ _ _ _ y => (y (Subsingleton.elim ..)).elim)
   exact ⟨_, h, (b ()).mono fun x e => by simpa [R] using e⟩

lemma extends_near_compact {f : SpaceTime→SpaceTime} (z : (0 : SpaceTime) ∈ K) (s : IsCompact K)
    (a : Convex ℝ K)
 (n : ∀x ∈ K, LocallyInvertible f x)(p : LocallyInvertible.pos f 0)
 (inj : InjOn f K) :
 ∃g : AmbientHomeomorph, SmoothInvertible.CompactlySupported g ∧
   (g : SpaceTime→SpaceTime) =ᶠ[𝓝ˢ K]f := by
 obtain ⟨g, v, e⟩ := extends_near_origin (n _ z) p
 have h(t)(i : t ∈ unitSegment) : ∀x ∈ K, t • x ∈ K := fun _ y => by
    simpa using a z y (sub_nonneg.mpr i.2) i.1 (sub_add_cancel _ _)
 have j : ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ x in 𝓝ˢ K, g (t • x) = f (t • x) := by
   obtain ⟨_, u, _, w, r⟩ :=
     exists_product_neighborhood (P := fun y => g (y.1 • y.2) = f (y.1 • y.2))
     (isCompact_singleton (x := (0 : ℝ))) s
     (by intro t y x _;rw[mem_singleton_iff.mp y]
         exact (((continuousAt_fst.smul (continuousAt_snd (p:=(0,x))) : Tendsto (fun z:ℝ×SpaceTime=>z.1 • z.2) _ _)).eventually (p:=fun y=>g y=f y)) (show ∀ᶠ y in 𝓝 ((0:ℝ) • x),_ by rwa [zero_smul]))
   exact (eventually_nhdsSet_iff.mp u 0 rfl).mono fun t i => Eventually.mono w fun _ y => r _ i _ y
 obtain ⟨d, t, m⟩ := ((j.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT zero_lt_one : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1)).exists
 obtain ⟨b, w, j⟩ := shrink s h n inj (show d ∈ _ from ⟨m.1, m.2.le⟩)

 obtain ⟨l, r, q⟩ := shrink s h (f := id) (fun _ _ => LocallyInvertible.id)
     Function.injective_id.injOn (show d ∈ _ from ⟨m.1, m.2.le⟩)
 refine ⟨b.symm * (g*l), w.reverse.multiply (v.multiply r), ?_⟩
 filter_upwards [t, q, j] with x u y r
 change l x = d • x at y
 rw [Homeomorph.mul_apply, Homeomorph.mul_apply, y, u, ←r, b.symm_apply_apply]

end MatrixPaths

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LocalHomeomorphisms

open scoped Function
/-- Paste a finite family of disjoint compactly supported homeomorphisms. -/
lemma glue_disjoint {ι : Type}[Fintype ι] {K : ι→Set SpaceTime} (k : ∀i, IsCompact (K i))
    (s : Pairwise (Disjoint on K)) {F : ι→AmbientHomeomorph}
    (v : ∀i, ∀x ∉ K i, F i x = x) :
   ∃f : AmbientHomeomorph, (∀i, (f : SpaceTime→SpaceTime) =ᶠ[𝓝ˢ (K i)]F i) ∧
      (∀x, (∀i, x ∉ K i)→(f : SpaceTime→SpaceTime) =ᶠ[𝓝 x]id) ∧
        (f : SpaceTime→SpaceTime)=ᶠ[cocompact SpaceTime]id := by
  let r := fun x => x+∑i, (F i x-x)
  have off : ∀x, (∀i, x ∉ K i) → r x = x := fun x i => add_eq_left.mpr (Finset.sum_eq_zero
     fun j _ => sub_eq_zero.mpr (v _ _ (i j)))
  have m : r=ᶠ[cocompact SpaceTime]id :=
     Eventually.mono (isCompact_iUnion k).compl_mem_cocompact fun _ y => off _ fun _ h => y (mem_iUnion.mpr ⟨_, h⟩)
  have a(i) : r=ᶠ[𝓝ˢ (K i)]F i := by
     apply eventually_nhdsSet_iff.mpr
     intro x h

     have g : ∀ᶠ y in 𝓝 x, ∀j, j ≠ i→F j y-y = 0 := eventually_all.mpr fun j => by
       by_cases b : j = i
       · exact Eventually.of_forall fun _ h => (h b).elim
       exact ((k j).isClosed.isOpen_compl.eventually_mem (Set.disjoint_left.mp
             (s (Ne.symm b)) h)).mono
          fun y e _ => sub_eq_zero.mpr (v j y e)
     filter_upwards [g] with y j
     rw[show r y = _ from show r y = y+∑i, (F i y-y) from rfl,
       Fintype.sum_eq_single i j, add_sub_cancel]

  have d(x)(e : ∀i, x ∉ K i) : r=ᶠ[𝓝 x]id := (eventually_all.mpr fun i =>
     (show ∀ᶠ y in _, y ∉ K i from (k i).isClosed.isOpen_compl.eventually_mem (e i))).mono off
  have e(x) : LocallyHomeomorphic r x := by
    by_cases h : ∀i, x ∉ K i
    · exact LocallyHomeomorphic.ambientHomeomorph (g := 1) (d x h)
    push Not at h; obtain ⟨j, h⟩ := h; exact LocallyHomeomorphic.ambientHomeomorph (eventually_nhdsSet_iff.mp (a j) _ h)
  obtain ⟨p, i⟩ := global_homeomorph (g := 1) e m
  rw[i] at a d m
  exact ⟨p, a, d, m⟩

end LocalHomeomorphisms

variable {f g : AmbientHomeomorph}

lemma LocallyInvertible.pos_id (x : SpaceTime) : LocallyInvertible.pos _root_.id x := by
   rw [LocallyInvertible.pos, fderiv_id]
   exact (show (0 : ℝ) < 1 from zero_lt_one).trans_eq LinearMap.det_id.symm

def PositiveAtInfinity (f : AmbientHomeomorph) : Prop :=
  ∃g : AmbientHomeomorph, SmoothInvertible g ∧ (∀x, LocallyInvertible.pos g x) ∧
    (f : SpaceTime→SpaceTime)=ᶠ[cocompact SpaceTime]g

lemma SmoothInvertible.pos {f : SpaceTime→SpaceTime} (w : SmoothInvertible f) {x : SpaceTime}
    (e : LocallyInvertible.pos f x) (y : SpaceTime) :
    LocallyInvertible.pos f y := by
  let m := fun z => (fderiv ℝ f z).det
  have h : Continuous m :=
    ContinuousLinearMap.continuous_det.comp (w.smooth.continuous_fderiv (by simp))
  by_contra i
  obtain ⟨z, l⟩ := intermediate_value_univ y x h
    (show 0 ∈ Icc (m y) (m x) from ⟨le_of_not_gt i, e.le⟩)
  exact (LocallyInvertible.det_ne_zero_iff_surjective _).mpr (w.surjective_fderiv z) l

lemma SmoothInvertible.CompactlySupported.pos {f : SpaceTime→SpaceTime}
    (w : SmoothInvertible.CompactlySupported f) (y : SpaceTime) :
    LocallyInvertible.pos f y := by
 obtain ⟨x, h⟩ := (eventually_nhds_cocompact w.large).exists
 exact SmoothInvertible.pos w.toSmoothInvertible (x := x)
    (show 0 < _ by rw[(show f=ᶠ[𝓝 _]_root_.id from h).fderiv_eq]; exact LocallyInvertible.pos_id _) _

lemma SmoothInvertible.pos_inv (k : SmoothInvertible f) (i : ∀x, LocallyInvertible.pos f x)
    (x : SpaceTime) :
    LocallyInvertible.pos f.symm x := by
 obtain ⟨z, rfl⟩ := f.surjective x

 have h : 0 < (fderiv ℝ f.symm (f z) ∘L fderiv ℝ f z).det := by
    have g :=
      fderiv_comp z (k.locallyInvertible z).inverse.differentiableAt
        (k.locallyInvertible z).differentiableAt
    rw[show (fun x => f.symm x) ∘ f = _root_.id from funext f.symm_apply_apply] at g
    rw [←g];exact LocallyInvertible.pos_id _
 change 0 < LinearMap.det ((fderiv ℝ f.symm _).toLinearMap.comp _) at h
 rw [LinearMap.det_comp] at h
 exact pos_of_mul_pos_left h (le_of_lt (i z))

lemma LocallyInvertible.pos_comp {f g : SpaceTime→SpaceTime} {x} (a : LocallyInvertible f (g x))
    (b : LocallyInvertible g x)
    (c : LocallyInvertible.pos f (g x))(d : LocallyInvertible.pos g x) : LocallyInvertible.pos
      (f ∘ g) x := by
 rw [LocallyInvertible.pos, fderiv_comp x a.differentiableAt b.differentiableAt]
 change 0 < LinearMap.det ((fderiv ℝ f _).toLinearMap.comp _)
 rw [LinearMap.det_comp]
 exact mul_pos c d

lemma PositiveAtInfinity.mul (a : PositiveAtInfinity f) (b : PositiveAtInfinity g) :
    PositiveAtInfinity (f*g) := by
 obtain ⟨u, i, j, k⟩ := a;obtain ⟨v, m, y, e⟩ := b
 exact ⟨u*v, i.mul m, fun x => LocallyInvertible.pos_comp (f := u) (g := v) (i.locallyInvertible _)
     (m.locallyInvertible _) (j _) (y _),
    ((Tendsto.eventually v.map_cocompact.le k.eventually).and e.eventually).mono
       fun x d=>by rw[Homeomorph.mul_apply,d.2,d.1];rfl⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace MatrixPaths
variable {n : ℕ}

lemma post_pos (x y : SpaceTime) : LocallyInvertible.pos (translation x) y := by
   have d : HasFDerivAt (translation x) (ContinuousLinearMap.id ℝ SpaceTime) y :=
     (hasFDerivAt_id _).add_const _
   rw [LocallyInvertible.pos, d.fderiv]
   exact (show (0 : ℝ) < 1 from zero_lt_one).trans_eq LinearMap.det_id.symm

open scoped Function

private def vertex (d : ℝ) (i : Fin n) : Space := (d*(i.val : ℝ), 0)

lemma exists_disjoint_placements {K : Set SpaceTime} (k : IsCompact K) (n : ℕ) :
   ∃Y : Fin n→Space, StrictMono (fun i => (Y i).1) ∧
     Pairwise (Disjoint on fun i => translation (GenericLink.vertex (Y i)) '' K) := by
   obtain ⟨r, i, v⟩ := ((k.image continuous_snd.fst).isBounded).subset_ball_lt (0 : ℝ) 0
   let Y := vertex (n := n) (r+r)
   have h(m j)(p : m < j) : (Y m).1+r ≤ (Y j).1-r := by
      have e : m.val + 1 ≤ j.val := p
      simp [Y, vertex]
      have E:(m.val:ℝ)+1 ≤j.val:=by exact_mod_cast e
      nlinarith
   refine ⟨Y, fun _ _ p => by linarith[h _ _ p], ?_⟩
   intro a b e; apply Set.disjoint_left.mpr
   rintro _ ⟨x, u, rfl⟩ ⟨y, w, t⟩

   have j : y.2.1 + (Y b).1 = x.2.1+(Y a).1 := congrArg (fun z => z.2.1) t
   have l:∀z∈K,|z.2.1|<r:=fun z h=> by simpa using v (Set.mem_image_of_mem (fun z:SpaceTime=>z.2.1) h)
   have B := abs_lt.mp (l y w);have A := abs_lt.mp (l x u)
   rcases lt_or_gt_of_ne e with d|d
   · linarith [h _ _ d]
   linarith[h _ _ d]

lemma exists_ordered_charts
    (T : Fin n→ConeChart)(i : Function.Injective (fun k => (T k).vertex))
    (v : ∀j, PositiveAtInfinity (T j).chart)(B : ConeChart)(p : PositiveAtInfinity B.chart) :
   ∃l : List LocatedLink, l.Pairwise LocatedLink.before ∧ ∃f : AmbientHomeomorph,
     MatchesCharts f (List.ofFn T) (l.map LocatedLink.translatedChart) B
     (standardChart B.link) := by

 obtain ⟨U, I, L, J⟩ := p
 choose u d m z using v

 let g := fun j => (u j).symm * (T j).chart
 choose K k q using fun j => mem_cocompact.mp (z j)
 let R : Set SpaceTime := insert 0 (⋃j, K j)
 have w : IsCompact R := (isCompact_iUnion k).insert 0
 obtain ⟨Y, e, b⟩ := exists_disjoint_placements w n

 let r := fun j => translation (GenericLink.vertex (Y j))
 let l := fun j => ((T j).link, Y j)
 have j0(j) : GenericLink.vertex (Y j) ∈ r j '' R :=
    ⟨0, by simp [R], zero_add _⟩
 obtain ⟨h, W, E, H⟩ := LocalHomeomorphisms.glue_disjoint
   (K := fun j => r j '' R)
   (fun j => w.image (r j).continuous) b
   (F := fun j => r j * g j * (r j).symm)

   (by
      intro j x a
      have t : (T j).chart ((r j).symm x) = u j ((r j).symm x) :=
         q j (fun g => a ⟨_, Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, g⟩), (r j).apply_symm_apply x⟩)
      simp [g, t])

 have a(j) : (h ∘ r j : SpaceTime→SpaceTime) =ᶠ[𝓝 0] r j ∘ g j := by

    have q : (r j) 0 ∈ r j '' R := Set.mem_image_of_mem _ (mem_insert ..)
    filter_upwards [((r j).continuous.continuousAt (x := 0)).eventually
        (eventually_nhdsSet_iff.mp (W j).eventually _ q)]
       with z t
    rw [Function.comp_apply, t];simp

 have rE : ∀j, SmoothInvertible (r j).symm ∧ ∀x, LocallyInvertible.pos (r j).symm x := by
    intro j
    refine ⟨LocallyInvertible.smoothInvertible ?_, (translation_smoothInvertible _).pos_inv ?_⟩
    · intro x;obtain ⟨_, rfl⟩ := (r j).surjective x;exact ((translation_smoothInvertible _).locallyInvertible _).inverse
    exact post_pos _

 -- Final transform via germ extension.
 let X := fun j => h (r j 0)
 let G := fun j => (u j ∘ (r j).symm : SpaceTime→SpaceTime)
 have D(j) : SmoothInvertible (U.symm ∘ G j) := by
    have k : SmoothInvertible U.symm := LocallyInvertible.smoothInvertible (by intro x; obtain ⟨_, rfl⟩ := U.surjective x;exact (I.locallyInvertible _).inverse)
    exact k.mul ((d j).mul (rE j).1)

 have eval(j) : G j (X j) = (T j).vertex := by
    dsimp only [X, G]

    change G j ((h ∘r j) 0) = _
    rw [(a _).eq_of_nhds]
    simp [G, Function.comp, g, ConeChart.vertex]
 obtain ⟨F, Z, s⟩ := extend (n := n) (X := X)
    (G := fun j => U.symm ∘ G j)
    (by intro j k y
        exact e.injective (by
           have p := congrArg (fun y : SpaceTime => y.2.1) (h.injective y)
           simpa [r, translation, GenericLink.vertex] using p))
    (by simp_rw [Function.comp_apply, eval];exact U.symm.injective.comp i)
    (fun j => (D j).locallyInvertible _)
    (fun j => LocallyInvertible.pos_comp (f := U.symm) (g := G j)
       (by obtain ⟨x, b⟩ := U.surjective (G j (X j));rw[←b];exact (I.locallyInvertible _).inverse)
       (((d j).mul (rE j).1).locallyInvertible _) (I.pos_inv L _)
       (LocallyInvertible.pos_comp (f := u j) (g := (r j).symm) ((d j).locallyInvertible _) ((rE j).1.locallyInvertible _) (m _ _) ((rE j).2 _)))

 refine ⟨List.ofFn l, List.pairwise_ofFn.mpr e, U*(F*h), ?_, rfl, ?_, ?_⟩
 · rw[List.map_ofFn]
   suffices v :
       ∀j, ConeChart.Matches ((U*(F*h) : AmbientHomeomorph) : SpaceTime→SpaceTime) (T j)
         (LocatedLink.translatedChart (l j)) by
     refine List.forall₂_iff_get.mpr ⟨by simp, ?_⟩
     intro j i k
     simpa using (v (⟨j, by simpa using i⟩ : Fin n))
   intro j
   refine ⟨rfl, 1, one_pos, ?_⟩
   have v : Continuous (h ∘ r j) := h.continuous.comp (r j).continuous
   filter_upwards [(a j).eventually, v.continuousAt.eventually (s j).eventually] with z u p
   change U (F ((h ∘ r j) z)) = _
   rw[p, u]
   simp [G, g]
 · filter_upwards [J.eventually, H.eventually, Z.large.eventually] with t j q m
   change U (F (h t)) = B.chart t
   rw[q, id_eq, m]
   exact j.symm

 intro x skip
 have A : LocallyInvertible h x := by
    by_cases t : ∀j, x ∉ r j '' R
    · exact LocallyInvertible.id.congr (E x t)
    push Not at t
    obtain ⟨j, t⟩ := t

    have b : (r j).symm x ≠ 0 := by
       intro p
       apply skip _ (List.mem_map.mpr ⟨l j, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩)
       exact (r j).symm_apply_eq.mp p

    have n : LocallyInvertible (g j) ((r j).symm x) := by
       refine LocallyInvertible.comp (f := (u j).symm) (g := (T j).chart) ?_
         ((T j).locallyInvertible _ b)
       obtain ⟨z, p⟩ := (u j).surjective ((T j).chart ((r j).symm x)); rw [←p]
       exact ((d j).locallyInvertible _).inverse
    exact (((((translation_smoothInvertible _).locallyInvertible _).comp n).comp
          ((rE j).1.locallyInvertible x))).congr (eventually_nhdsSet_iff.mp (W j).eventually x t)
 exact LocallyInvertible.comp (f := U) (g := F ∘ h) (I.locallyInvertible _)
   ((Z.locallyInvertible _).comp A)

end MatrixPaths

lemma ConicalSurface.exists_surfaceMap {l B W} (s : ConicalSurface l B W)
    (t : ∀i ∈ l, PositiveAtInfinity i.chart) (w : PositiveAtInfinity B.chart) :
    ∃p, SurfaceMap l B W p := by
   have r : (List.ofFn l.get).Pairwise (fun a b => a.vertex ≠ b.vertex) :=
      (List.ofFn_get l).symm ▸ s.distinct_vertices
   obtain ⟨k, y, g, v⟩ := MatrixPaths.exists_ordered_charts l.get
      (fun i j h => by
         rcases lt_trichotomy i j with m|m|m
         · exact (List.pairwise_ofFn.mp r m h).elim
         · exact m
         exact (List.pairwise_ofFn.mp r m h.symm).elim)
      (fun j => t _ (List.get_mem ..)) B w
   exact SurfaceMap.exists_map s ((List.ofFn_get l) ▸ v) y

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma ConeEquivalence.perm {f : AmbientHomeomorph} {l q s r B D W Z}
   (y : List.Perm r s)
   (a : ConeEquivalence f l r B D W Z)
   (h : List.Forall₂ (ConeChart.Matches f) q s) : ConeEquivalence f q s B D W Z :=
  ⟨⟨h, a.output_eq, a.agreesAtInfinity, fun _ i => a.toMatchesCharts.locallyInvertible _ fun _
        e => i _ (y.mem_iff.mp e)⟩, a.pull⟩

section
universe u
variable {ι : Type u} {α : Type u}

lemma forall₂_split {q : ι→α→Prop} {l r : List ι} {s : List α}
 (w : List.Forall₂ q (l++r) s) :
    ∃l' r', s = l'++r' ∧ List.Forall₂ q l l' ∧ List.Forall₂ q r r' := by
    induction l generalizing s with
    | nil=>exact ⟨[],_,rfl,.nil,w⟩
    | cons a l ih=>
      rw[List.cons_append] at w
      cases w with
      | cons v y=>
        obtain ⟨l', r', rfl, u, i⟩ := ih y
        exact ⟨_::l', r', rfl, .cons v u, i⟩

lemma charge_split {q : ι→α→Prop} {l r : List ι} {x : ι} {s : List α}
 (w : List.Forall₂ q (l++x::r) s) :
   ∃l' y r', s = l'++y::r' ∧ List.Forall₂ q l l' ∧ q x y ∧ List.Forall₂ q r r' := by
    obtain ⟨l', _, rfl, v, j⟩ := forall₂_split w

    cases j; exact ⟨_, _, _, rfl, v,‹_›,‹_›⟩

end

def insertMap {α : Type} (l r : List α) (k : α→GenericLink) (j : ClosedMap) : ClosedMap :=
   (MovieMap.identity (concatenatedWord (l.map k))).horizontalComp
     (j.horizontalComp (MovieMap.identity (concatenatedWord (r.map k))))

lemma SurfaceMap.swap {c d : ConeChart} {l r : List ConeChart} {W B p}
 (a : SurfaceMap (l++c::d::r) B W p) :
   ∃j, SwapsFactors (closedWord d.link.curve) (closedWord c.link.curve) j ∧
    SurfaceMap (l++d::c::r) B W ((insertMap l r ConeChart.link j).vcomp p) := by

 obtain ⟨s, Z, f, o, k, h⟩ := a
 have m := List.forall₂_map_right_iff.mp k.inputs
 obtain ⟨t, c', b, rfl, yC, x, v⟩ := charge_split m
 cases v with
 | @cons d d' r q v z =>
  have k' := k.perm
    ((List.Perm.append_left t (List.Perm.swap d' c' _)).map LocatedLink.translatedChart)
    (q := l++d::c::r)
    (List.forall₂_map_right_iff.mpr (List.rel_append yC (.cons v (.cons x z))))

  obtain ⟨g, e, u, w, m, n, n', l', j, C, J⟩ := ConeSwap.swapped o h
  have s' := matches_translatedCharts (f := e.homeomorph) e n' B.link

  refine ⟨j,by rw [v.1,x.1];exact C,_,_,_,
     l', k'.mul ⟨s', fun x => PullsBackAt.pullback (e.locallyInvertible _)⟩, ?_⟩
  unfold insertMap
  rw [map_eq_of_forall₂ yC _ Prod.fst fun _ _ a => a.1, map_eq_of_forall₂ z _ Prod.fst fun _ _
      a => a.1]
  exact J

end

end OAI.Geometry.Skein.Projection
