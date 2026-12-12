import OAI.Geometry.Skein.Projection.TimeChange

/-!
Place disjoint scaled copies of generic links at centers with distinct first coordinates.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {W Z : FramedSurface} {a b l r m t : ℝ} {u v : ClosedMap}

lemma RegularMovie.constantFamily {J : Type}[NormedAddCommGroup J][NormedSpace ℝ J]
    (h : AdmissibleMovie W a b) {j : J} :
 RegularMovie (fun _ : J => W) j a b :=
 RegularMovie.pull (σ := fun _ : ℝ => W) (p := j) (r := fun _ => 0) h
   (Eventually.of_forall fun _ => contDiffAt_const)

lemma exists_tiled_isotopy (z : W.ZeroOffSupport) (h : ClosedMovieMap W a b u)
    (i : l < r)(p : Encloses W a b l r) :
 ∃σ : ℝ→FramedSurface, (∀q, (σ q).ZeroOffSupport) ∧
  (∀q ∈ unitSegment, RegularMovie σ q a b ∧ Encloses (σ q) a b l r)
  ∧ σ 0 = W ∧ TiledMap true (σ 1) a b l r u := by
 obtain ⟨Θ, _, _, _, f, c, n, ⟨K, y, w⟩, s, d⟩ := exists_genericPerturbation isCompact_Icc
    (B := unitSegment) (σ := fun _ => W) (fun _ _ => RegularMovie.constantFamily h.admissible)
    (isOpen_Ioo.preimage (X := ℝ×ℝ) (f := Prod.snd) continuous_snd)
    (preimage_mono (subset_refl (Ioo _ _)))

 let Y := fun j => W.pullback (f j 0)
 have q:Y (0:Θ)=W:=by simp [Y,n,FramedSurface.pullback_id]
 have x : ∀ᶠ j in 𝓝 (0 : Θ), RegularMovie Y j a b :=
   s.mono fun j k => (RegularMovie.constantFamily (j := j) h.admissible).pullback_spatial
      (c.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
      (k.invertible _ zero_mem_unitSegment) (k.fixedOutside _) ⟨K, y, Eventually.of_forall fun u => w _ _⟩
 let bnd := Encloses.eventually_encloses (q.symm ▸ p) x.self_of_nhds.regularSlab
 obtain ⟨θ, k, m⟩ := (d.and_eventually (UpperCompactAt.near_uniform
   (P := fun (j : Θ) (p : ℝ) => RegularMovie Y (p • j) a b ∧ Encloses (Y (p • j)) a b l r) isCompact_Icc
   (fun v _ => ((continuousAt_snd (p := ((0 : Θ), v))).smul continuousAt_fst).eventually
        (smul_zero (A := Θ) v ▸ x.and bnd)))).exists
 let σ := fun t : ℝ => Y (t • θ)
 have e:σ 0=W:=by simp [σ,q]
 have j(t)(g : t ∈ unitSegment) : RegularMovie σ t a b :=
    (m t g).1.pull (r := fun x => x • θ) (Eventually.of_forall fun _ => contDiffAt_id.smul contDiffAt_const)
 have r' : (movieCondition a b).ConnectedBy W (σ 1) := ⟨σ, j, e, rfl⟩
 have N := FramedSurface.genericMovie (j _ one_mem_unitSegment).span (W := σ 1)
     (by dsimp only [σ];rw [one_smul]; exact fun t g => k.projectableTime _ zero_mem_unitSegment t g)
     (j _ one_mem_unitSegment) rfl
 let d' : Encloses (σ 1) a b l r := (m 1 one_mem_unitSegment).2
 have R := boundaryStrands_of_empty_fiber (vacancy_right d'.2)
 have L := boundaryStrands_of_empty_fiber (vacancy_left d'.1)
 have g : AdmitsSubdivision (σ 1) a b l r :=
   ⟨⟨N.span,i,L.regularSide,R.regularSide,(show FramedSurface.genericOn (σ 1) a l r from fun _ _=>N.first _).ten,
       (show FramedSurface.genericOn (σ 1) b l r from fun _ _ => N.last _).ten⟩,
    fun _ _=>N.first _,fun _ _=>N.last _,
    fun _ h => (N.often _ h).mono fun _ k _ _ => k _, fun t u => N.all t u _ _⟩

 obtain ⟨_, _, f, x⟩ := exists_tiling (j _ one_mem_unitSegment).regularSlab g
 cases R.boundary_eq x.realizesMap.east N.span.le
 cases L.boundary_eq x.realizesMap.west N.span.le
 let b' : ClosedTiling true (σ 1) a b f := ⟨_, _, d', x⟩
 refine ⟨σ, fun x => z.etch _, fun x i => ⟨j x i, (m x i).2⟩, e,
    x.eqv (((b'.closedMovieMap r'.symm.first).isotopy_invariant r').unique h)⟩

lemma reparam_id_spec {x : ℝ}
 (e : ∀z, ((t, x, z) ∈ Z.support ↔ (t, x, z) ∈ W.support) ∧ ((t, x, z) ∈ Z.support →
       Z.conormal (t, x, z) = W.conormal (t, x, z)) ) :
 ∀z, ((t, x, z) ∈ Z.support ↔ (AffineTime.one t, x, z) ∈ W.support) ∧
  ((t, x, z) ∈ Z.support → Z.conormal (t, x, z) = W.conormal (AffineTime.one t, x,
        z) ∘L AffineTime.derivative AffineTime.one.scale) := by
 intro z;refine ⟨(e z).1, fun m => ?_⟩
 rw[(e z).2 m]
 change _ = _ ∘L AffineTime.derivative 1
 have r : AffineTime.derivative 1 = ContinuousLinearMap.id ..:=by
    unfold AffineTime.derivative;rw[one_smul];rfl
 rw[r];rfl

variable {J : Type} [NormedAddCommGroup J][NormedSpace ℝ J] {σ τ : J→FramedSurface} {p : J}

lemma RegularSlab.missing (h : RegularSlab σ p a b) (u : t ∈ Icc a b) (x) (k : (σ p).fiber t x=∅) :
   ∀ᶠ y in 𝓝 x, ∀z, (t, y, z) ∉ (σ p).support := by
   have j : UpperCompactAt (fun y => (σ p).fiber t y) x :=
     (h _ u).upperCompactFiber x |>.back (fun v => ((p, t), v))
       (continuousAt_const.prodMk continuousAt_id)
   exact (j.eventually_subset isOpen_empty (le_of_eq k)).mono fun _ h _ m => notMem_empty _ (h m)

lemma RegularSlab.leftJoin {l} (h : RegularSlab τ p a b) (e : left_void (τ p) a b m)
    (b' : (τ p).ZeroOffSupport) :
  AffineTime.one.AgreesAfterReparam (Z.join (τ p)) Z a b l m := by
 constructor
 intro t i x j
 exact (h.missing i x (vacancy_left (show left_void _ _ _ x from fun _ u => j.2.trans_lt (e _ u)) _
       i)).mono fun v k =>
   reparam_id_spec fun z => ⟨or_iff_left (k z), fun _ => by
      change Z.conormal _+(τ p).conormal _ = _
      rw[b' _ (k z), add_zero]⟩

lemma RegularSlab.rightJoin {r} (h : RegularSlab σ p a b) (e : right_void (σ p) a b m)
    (b' : (σ p).ZeroOffSupport) :
  AffineTime.one.AgreesAfterReparam ((σ p).join Z) Z a b m r := by
 constructor
 intro t i x j
 exact (h.missing i x (vacancy_right (show right_void _ _ _ x from fun _ u => (e _ u).trans_le j.1)
       _ i)).mono fun v k =>
   reparam_id_spec fun z => ⟨or_iff_right (k z), fun _ => by
      change (σ p).conormal _ + Z.conormal _ = _
      rw[b' _ (k z), zero_add]⟩

lemma RegularMovie.disjoint_union
 (x : RegularMovie σ p a b)(y : RegularMovie τ p a b)
 (z : ∀ᶠ j in 𝓝 p, (σ j).ZeroOffSupport ∧ (τ j).ZeroOffSupport)
 (h : right_void (σ p) a b m)(k : left_void (τ p) a b m) :
 RegularMovie (fun j => (σ j).join (τ j)) p a b := by
 have f(t)(v : t ∈ Icc a b)(s : (σ p).genericSlice t)(u : (τ p).genericSlice t) :
    ((σ p).join (τ p)).genericSlice t := by
    intro r
    rcases le_total r m with i|i
    · exact FramedCurve.generic_of_agreement (L := (σ p).slice t) (s _)
        ((y.regularSlab.leftJoin k z.self_of_nhds.2).leaves v (left_mem_Icc.mpr i))
    exact FramedCurve.generic_of_agreement (u _)
      ((x.regularSlab.rightJoin h z.self_of_nhds.1).leaves v (right_mem_Icc.mpr i))
 exact ⟨fun t e => (x.regularSlab _ e).disjoint_union (y.regularSlab _ e) z
       (disjoint_left.mpr fun _ j n => (h _ ⟨e, j⟩).not_ge (k _ ⟨e, n⟩).le), x.span,
    f a (left_mem_Icc.mpr x.span.le) x.begin y.begin,
    f b (right_mem_Icc.mpr x.span.le) x.end_ y.end_⟩

lemma ClosedMovieMap.row
    (z : W.ZeroOffSupport)(v' : Z.ZeroOffSupport)(x : ClosedMovieMap W a b u)(y :
        ClosedMovieMap Z a b v)
    (h : right_void W a b m)(k : left_void Z a b m) :
    ClosedMovieMap (W.join Z) a b (u.horizontalComp v) := by

 let e := RegularMovie.regularSlab x.admissible
 let d := RegularMovie.regularSlab y.admissible
 obtain ⟨l, _, _, i, _⟩ := Encloses.exists_bounds e
 obtain ⟨_, r, _, _, j⟩ := Encloses.exists_bounds d
 obtain ⟨s, p₀, p, rfl, g⟩ := exists_tiled_isotopy z x (l := min l (m-1)) (r := m)
    (lt_of_le_of_lt (min_le_right ..) (by simp : m-1 < m)) ⟨fun _ n => (min_le_left ..).trans_lt (i _ n), h⟩
 obtain ⟨t, q₀, q, rfl, g'⟩ := exists_tiled_isotopy v' y (l := m) (r := max r (m+1))
   (lt_of_lt_of_le (by simp : m < m+1) (le_max_right ..)) ⟨k, fun _ e => (j _ e).trans_le (le_max_left ..)⟩
 refine ⟨(s 1).join (t 1), ⟨fun v => (s v).join (t v), fun v n =>
     (p v n).1.disjoint_union (q v n).1 (Eventually.of_forall fun x => ⟨p₀ _, q₀ _⟩)
        (p v n).2.2 (q v n).2.1, rfl, rfl⟩,
     _, _, ?_, (((q _ one_mem_unitSegment).1.regularSlab.leftJoin (q _ one_mem_unitSegment).2.1 (q₀ _)).tiledMap g).row
               (((p _ one_mem_unitSegment).1.regularSlab.rightJoin (p _ one_mem_unitSegment).2.2 (p₀ _)).tiledMap g') ⟩
 constructor
 · intro x e
   exact Or.elim e.2 (fun h => (p _ one_mem_unitSegment).2.1 _ ⟨e.1, h⟩)
      (fun h => g.wide.trans ((q _ one_mem_unitSegment).2.1 _ ⟨e.1, h⟩))
 intro x e
 exact Or.elim e.2 (fun h => ((p _ one_mem_unitSegment).2.2 _ ⟨e.1, h⟩).trans g'.wide)
      (fun h => (q _ one_mem_unitSegment).2.2 _ ⟨e.1, h⟩)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace FramedSurface

instance : Add FramedSurface := ⟨join⟩

instance : Zero FramedSurface := ⟨⟨∅, 0⟩⟩

theorem support_add (W Z : FramedSurface) : (W+Z).support = W.support∪Z.support := rfl

theorem conormal_union(W Z : FramedSurface) :
    W+Z = ⟨W.support∪Z.support, W.conormal+Z.conormal⟩ := rfl

instance : AddCommMonoid FramedSurface where
 add_assoc w t z := by simp [conormal_union,union_assoc,add_assoc]
 zero_add w:= by simp only [conormal_union,show (0:FramedSurface)=⟨∅,0⟩ from rfl];simp
 add_zero w:= by simp only [conormal_union,show (0:FramedSurface)=⟨∅,0⟩ from rfl];simp
 add_comm w z:= by simp [conormal_union,union_comm,add_comm]
 nsmul := nsmulRec

theorem ZeroOffSupport.add {W Z : FramedSurface} (b : W.ZeroOffSupport) (c : Z.ZeroOffSupport) :
    (W+Z).ZeroOffSupport :=
  fun _ h => (by
   change W.conormal _+Z.conormal _ = _
   rw[b _ (fun x => h (.inl x)), c _ (fun x => h (.inr x)), zero_add])

variable {ι : Type}

theorem mem_support_sum(S : Finset ι) (f : ι→FramedSurface) (p) :
    p ∈ (∑i ∈ S, f i).support ↔ ∃i ∈ S, p ∈ (f i).support := by
 classical
 induction S using Finset.induction_on <;> simp_all [support_add, show (0 : FramedSurface) = ⟨∅, 0⟩ from rfl]

lemma ZeroOffSupport.sum (S : Finset ι) (f : ι→FramedSurface) (g : ∀i, (f i).ZeroOffSupport) :
  ZeroOffSupport (∑i ∈ S, f i) := by
 classical
 induction S using Finset.induction_on with
 | empty=>simp;exact fun _ _=>rfl
 | insert _ _ h ih=>rw [Finset.sum_insert h];exact (g _).add ih

lemma conormal_sum_eq_single (S : Finset ι) (f : ι→FramedSurface) (g : ∀i, (f i).ZeroOffSupport) (k)
    (u : k ∈ S) (x)
     (j : ∀i ∈ S, i ≠ k→x ∉ (f i).support) : (∑i ∈ S, f i).conormal x = (f k).conormal x := by
 classical
 rw[←Finset.add_sum_erase S _ u]
 change (f k).conormal x + (∑ i ∈ S.erase k, f i).conormal x = _
 rw [ZeroOffSupport.sum _ _ g _ ((FramedSurface.mem_support_sum _ _ _).not.mpr ?_), add_zero]
 rintro ⟨i, v, d⟩;rw[Finset.mem_erase] at v; exact j i v.2 v.1 d

lemma pullback_add (W Z : FramedSurface) (f : SpaceTime→SpaceTime) :
    (W+Z).pullback f = W.pullback f+Z.pullback f := rfl

lemma pullback_zero (f : SpaceTime→SpaceTime) : (0 : FramedSurface).pullback f = 0 := rfl

end FramedSurface

variable {ι J : Type} [NormedAddCommGroup J][NormedSpace ℝ J] {p : J} {t : ℝ}

lemma RegularSlice.zero : RegularSlice (fun _ : J => (0 : FramedSurface)) p t :=
 ⟨ ⟨isCompact_empty, fun _ _ => Eventually.of_forall fun _ => empty_subset _⟩,
   fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩

lemma RegularSlice.sum {σ : ι→J→FramedSurface} (S : Finset ι) (c : ∀i, RegularSlice (σ i) p t)
 (z : ∀ᶠ b in 𝓝 p, ∀i, (σ i b).ZeroOffSupport)
 (d : Pairwise fun i j => Disjoint ((σ i p).slice t).support ((σ j p).slice t).support) :
 RegularSlice (fun y=>∑i ∈ S, σ i y) p t := by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using (RegularSlice.zero (p:=p) (t:=t))
 | insert i F h k=>
   simp only [Finset.sum_insert h]
   refine (c i).disjoint_union k (z.mono fun a v => ⟨v _, FramedSurface.ZeroOffSupport.sum _ _ v⟩)
     ?_
   refine disjoint_left.mpr fun x v u => ?_
   obtain ⟨j, p, q⟩ := (FramedSurface.mem_support_sum _ _ _).mp u
   refine disjoint_left.mp (d (show i ≠ j from ?_)) v q
   exact fun e => h (e ▸ p)

section
variable [Fintype ι] {W : ι→FramedSurface}

lemma FramedSurface.genericSlice_sum
   (z : ∀i, (W i).ZeroOffSupport)
   (k : ∀i, IsCompact ((W i).slice t).support)
   (g : ∀i, (W i).genericSlice t)
   (c : ∀x, ∀i j,¬RegularFiber ((W i).slice t).curve x→¬RegularFiber ((W j).slice t).curve x→i = j)
   (y : ∀x, ∀i j p q, (x, p) ∈ ((W i).slice t).support → (x, q) ∈ ((W j).slice t).support → p.1 =
       q.1 → i = j) :
    genericSlice (∑i, W i) t := by
 have f(i v)(h : v ∈ ((W i).slice t).support) :
     ((∑j, W j).slice t).conormal v = ((W i).slice t).conormal v :=
   congrArg (ContinuousLinearMap.comp · _) (conormal_sum_eq_single _ _ z i (Finset.mem_univ _) _
     (fun j _ e p => e (y v.1 _ _ _ _ p h rfl)))
 intro x
 refine FramedCurve.generic_of_separated_union _ _ (fun i => g i x) ?_ ?_ (y x) (c x)
 · intro p v;obtain ⟨j, _, m⟩ := (mem_support_sum _ _ _).mp v;exact ⟨j, m⟩
 intro i p q
 refine ⟨f i _ q, fun b => ?_⟩
 obtain ⟨m, r, v, a⟩ := ((g i x).fold _ q b).2.1
 rw [←f _ _ q] at a
 refine ⟨_, r, ?_, a⟩
 have u : ∀j, ∀ᶠ u in 𝓝 (x, p), u ∈ ((W j).slice t).support → i = j := by
   intro j
   by_cases e : i = j
   · exact Eventually.of_forall fun _ _ => e
   exact (((k j).isClosed.isOpen_compl).eventually_mem (fun r => e (y x _ _ _ _ q r rfl))).mono
      fun _ m v => (m v).elim
 filter_upwards [v, eventually_all.mpr u] with z m n h
 obtain ⟨j, _, d⟩ := (mem_support_sum _ _ _).mp h
 cases n j d
 rw[f _ _ d, m d]

lemma OrientedCurve.exists_point {x : ℝ} {S : OrientedCurve} (n:¬RegularFiber S x) :
    ∃p, (x, p) ∈ S.support := by
 by_contra! d
 exact n ⟨_, Fin.elim0, sorted_empty (eq_empty_of_forall_notMem d) (x := x) (S := S)⟩

end

lemma GenericLink.zeroOffSupport_constantMovie (M : GenericLink) :
    (constantMovie M.curve).ZeroOffSupport :=
  fun _ n=> by change M.curve.conormal _ ∘L _=_;rw[M.zeroOffSupport _ n];rfl

def movingLink (M : GenericLink) (s : ℝ→ℝ) (f : ℝ→Space) : FramedSurface :=
  (constantMovie M.curve).adjust (fun x => (s x)⁻¹) (fun x => -(s x)⁻¹ • f x)

lemma support_movingLink {M : GenericLink} {s : ℝ→ℝ} {f : ℝ→Space}
    (u : s t ≠ 0){x : Space} :
    (t, x) ∈ (movingLink M s f).support ↔ ∃v ∈ M.curve.support, x = s t • v + f t := by
 change (s t)⁻¹ • x + -(s t)⁻¹ • f t ∈ M.curve.support ↔ _
 constructor
 · intro h;exact ⟨_, h, by simp [smul_add, smul_smul, u]⟩
 rintro ⟨v, n, rfl⟩
 simpa [smul_add, smul_smul, u] using n

lemma movingLink_zeroOffSupport (M) (s) (f) : (movingLink M s f).ZeroOffSupport :=
  M.zeroOffSupport_constantMovie.etch _

lemma RegularSlice.constant {M : GenericLink} {t : ℝ} {p : J} :
    RegularSlice (fun _ : J => constantMovie M.curve) p t :=
 (RegularMovie.constantFamily (j := p) (ClosedMovieMap.admissible
       (ClosedMovieMap.constantMovie M.zeroOffSupport M.regular M.generic
         (lt_add_one t)))).regularSlab _
     (left_mem_Icc.mpr (lt_add_one t).le)

lemma SmoothNear.inverse {s : J→ℝ→ℝ}
 (n : SmoothNear (Function.uncurry s) (p, t))(u : s p t ≠ 0) :
 SmoothNear (fun z : J×ℝ => (s z.1 z.2)⁻¹) (p, t) :=
 (n.and (n.self_of_nhds.continuousAt.eventually (isOpen_ne.mem_nhds u))).mono fun _ i => i.1.inv i.2

lemma RegularSlice.movingLink [FiniteDimensional ℝ J] {M : GenericLink} {s : J→ℝ→ℝ} {f : J→ℝ→Space}
 (v : s p t ≠ 0)(w : SmoothNear (Function.uncurry s) (p, t))(e : SmoothNear (Function.uncurry f)
     (p, t)) :
 RegularSlice (fun q => movingLink M (s q) (f q)) p t :=
 constant.adjust (s := fun q z => (s q z)⁻¹)
   (inv_ne_zero v) (w.inverse v) ((e.and (w.inverse v)).mono fun _ i => i.2.neg.smul i.1)

lemma generic_movingLink [FiniteDimensional ℝ J] {M : GenericLink} {s : J→ℝ→ℝ} {f : J→ℝ→Space}
 (v : s p t ≠ 0)(w : SmoothNear (Function.uncurry s) (p, t))(e : SmoothNear (Function.uncurry f)
     (p, t)) :
 (movingLink M (s p) (f p)).genericSlice t := by
 rw [FramedSurface.genericSlice, movingLink, slice_spatialDilation (s := fun q z => (s q z)⁻¹)
    (f := fun q z => -(s q z)⁻¹ • f q z) (w.inverse v)
    ((e.and (w.inverse v)).mono fun _ i => i.2.neg.smul i.1),
    slice_constantMovie]
 exact FramedCurve.generic_dilation (inv_ne_zero v) _ M.generic

lemma AgreeAtTime.add {S T U W : FramedSurface}
    (e : AgreeAtTime S T t)(j : AgreeAtTime U W t) : AgreeAtTime (S+U) (T+W) t :=
 fun _ => ⟨or_congr (e _).1 (j _).1, congrArg₂ (·+·) (e _).2 (j _).2⟩

lemma AgreeAtTime.sum (J : Finset ι) {f g : ι→FramedSurface}
    (i : ∀b, AgreeAtTime (f b) (g b) t) : AgreeAtTime (∑i ∈ J, f i) (∑i ∈ J, g i) t := by
 classical
 induction J using Finset.induction_on with
 | empty=>simp;exact fun _=>⟨Iff.rfl,rfl⟩
 | insert a S h e=>rw[Finset.sum_insert h,Finset.sum_insert h];exact (i _).add e

lemma AgreeAtTime.etch {W : FramedSurface} {f g : SpaceTime→SpaceTime}
    (v : ∀x, f=ᶠ[𝓝 (t, x)]g) :
    AgreeAtTime (W.pullback f) (W.pullback g) t := by
  intro x
  simp only [FramedSurface.pullback, mem_preimage]
  rw[show f (t, x) = _ from (v _).self_of_nhds, (v _).fderiv_eq];simp

lemma AgreeAtTime.flash (M : GenericLink)
    {s r : ℝ→ℝ}{f g : ℝ→Space}
    (h : s=ᶠ[𝓝 t]r)(k : f=ᶠ[𝓝 t]g) :
    AgreeAtTime (movingLink M s f) (movingLink M r g) t :=
 AgreeAtTime.etch fun _ => (continuousAt_fst.eventually (h.and k)).mono fun y d =>
   Prod.ext rfl (congrArg₂ (fun s f => dilation s⁻¹ (-s⁻¹ • f) y.2) d.1 d.2)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

structure LinkFamily(n : ℕ) where
 links : Fin n→GenericLink
 centers : Fin n→Space
 distinct_x : Function.Injective (fun i => (centers i).1)

namespace LinkFamily
variable {n : ℕ} (C : LinkFamily n)

abbrev TransverseCenters(n : ℕ) := Fin n→TransversePlane

def centerWith(i : Fin n) (y : TransverseCenters n) : Space := ((C.centers i).1, y i)

def copySupport(r : ℝ) (p : TransverseCenters n) (i : Fin n) : Set Space :=
  (dilation r (C.centerWith i p)) '' (C.links i).curve.support

lemma copySupport_upperCompactAt {r p} (i) :
    UpperCompactAt (fun z : ℝ×TransverseCenters n => C.copySupport z.1 z.2 i) (r, p) := by
 have c := GenericLink.regular (C.links i)
 let h := fun z : (ℝ×TransverseCenters n)×Space => z.1.1 • z.2 + C.centerWith i z.1.2
 have f:Continuous h:=by unfold h centerWith;fun_prop
 refine ⟨c.1.image (f.comp (continuous_const.prodMk continuous_id)), fun {U} o i => ?_⟩
 exact (UpperCompactAt.near_uniform (P := fun y z => h (y, z) ∈ U) c.1 fun z k =>
      f.continuousAt.eventually (o.eventually_mem (i (mem_image_of_mem _ k)))).mono
   (by rintro y q _ ⟨u, v, rfl⟩;exact q u v)

def movingSum (r : ℝ→ℝ) (w : ℝ→TransverseCenters n) : FramedSurface :=
 ∑i : Fin n, movingLink (C.links i) r (C.centerWith i ∘ w)

lemma zeroOffSupport_movingSum (r) (w) : (C.movingSum r w).ZeroOffSupport :=
  FramedSurface.ZeroOffSupport.sum _ _ fun _ => movingLink_zeroOffSupport _ _ _

def ProjectedSupport (i : Fin n) (u : ℝ) : Set ℝ :=
  (fun x : Space => u*x.1+(C.centers i).1)''(C.links i).curve.support

def DisjointProjections (u : ℝ) :=
  Pairwise fun i j => Disjoint (C.ProjectedSupport i u) (C.ProjectedSupport j u)

lemma mem_projectedSupport {u x i p} (h : x ∈ C.copySupport u p i) :
    x.1 ∈ C.ProjectedSupport i u := by
   obtain ⟨v, d, rfl⟩ := h;exact ⟨_, d, rfl⟩

lemma projectedSupport_shrinks(i : Fin n) {U : Set ℝ} (u : U∈𝓝 (C.centers i).1) :
   ∀ᶠ z in 𝓝 (0 : ℝ), C.ProjectedSupport i z ⊆ U := by
   exact (UpperCompactAt.near_uniform (P := fun z x => z*x.1+(C.centers i).1 ∈ U)
       (C.links i).regular.1
     (fun v _ => ((continuousAt_fst.mul continuousAt_snd.fst (x := ((0 : ℝ), v))).add continuousAt_const).eventually
      (show U∈𝓝 _ by convert u; simp))).mono
      (by rintro z e _ ⟨_, j, rfl⟩; exact e _ j)

lemma locally_disjoint_projections : ∀ᶠ z in 𝓝 (0 : ℝ), C.DisjointProjections z := by
 unfold DisjointProjections Pairwise
 refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
 by_cases h : i = j
 · exact Eventually.of_forall fun _ k => (k h).elim
 obtain ⟨K, L, o, p, e, w, d⟩ := t2_separation (C.distinct_x.ne h)
 exact ((C.projectedSupport_shrinks i (o.mem_nhds e)).and (C.projectedSupport_shrinks j
       (p.mem_nhds w))).mono fun _ m _ => d.mono m.1 m.2

variable {t : ℝ} {r : ℝ→ℝ} {w : ℝ→TransverseCenters n}

lemma support_movingLink (v : r t ≠ 0) (i) :
 ((movingLink (C.links i) r (C.centerWith i ∘ w)).slice t).support = C.copySupport (r t) (w t) i :=
   Set.ext fun _ => (Projection.support_movingLink v).trans
     (exists_congr fun _ => and_congr Iff.rfl eq_comm)

lemma mem_movingSum (v : r t ≠ 0) (x) :
 (t, x) ∈ (C.movingSum r w).support ↔ ∃i, x ∈ C.copySupport (r t) (w t) i := by
  unfold movingSum;rw[FramedSurface.mem_support_sum]
  refine exists_congr fun _ => ?_
  rw[←C.support_movingLink v];simp; rfl

def Avoids(r : ℝ) (w : TransverseCenters n) (S : Set Space) : Prop :=
  ∀i, Disjoint S (C.copySupport r w i)

variable {J : Type}[NormedAddCommGroup J][NormedSpace ℝ J][FiniteDimensional ℝ J]
 {ρ : J→ℝ→ℝ}{u : J→ℝ→TransverseCenters n}{p : J}

omit [FiniteDimensional ℝ J] in
lemma smoothNear_center(i : Fin n) (f : SmoothNear (Function.uncurry u) (p, t)) :
   SmoothNear (Function.uncurry fun q => C.centerWith i ∘ u q) (p, t) :=
 f.mono fun _ h => contDiffAt_const.prodMk ((contDiff_pi.mp (contDiff_id (E := TransverseCenters n))
       i).contDiffAt.comp _ h)

lemma regularSlice_movingSum
    (v : ρ p t ≠ 0)
    (s : C.DisjointProjections (ρ p t))
    (e : SmoothNear (Function.uncurry ρ) (p, t))
    (f : SmoothNear (Function.uncurry u) (p, t)) :
  RegularSlice (fun q => C.movingSum (ρ q) (u q)) p t := by
 refine RegularSlice.sum (σ := fun i q => movingLink (C.links i) (ρ q) (C.centerWith i ∘ u q)) _
    (fun i => RegularSlice.movingLink (M := C.links i) (f := fun q => C.centerWith i ∘ u q) v e (C.smoothNear_center i f))
    (Eventually.of_forall fun _ _ => movingLink_zeroOffSupport _ _ _) ?_
 intro i j h
 rw[ C.support_movingLink v, C.support_movingLink v]
 exact disjoint_left.mpr fun _ n m => disjoint_left.mp (s h) (C.mem_projectedSupport n)
   (C.mem_projectedSupport m)

lemma generic_movingSum
    (v : ρ p t ≠ 0)
    (s : C.DisjointProjections (ρ p t))
    (e : SmoothNear (Function.uncurry ρ) (p, t))
    (f : SmoothNear (Function.uncurry u) (p, t)) :
   (C.movingSum (ρ p) (u p)).genericSlice t := by
 refine FramedSurface.genericSlice_sum (W := fun i => movingLink (C.links i) (ρ p)
     (C.centerWith i ∘ u p))
   (fun _ => movingLink_zeroOffSupport _ _ _)
   (fun i => (RegularSlice.movingLink (M := C.links i) (f := fun q => C.centerWith i ∘ u q) v e (C.smoothNear_center i f)).upperCompact.compact)
   (fun i => generic_movingLink (M := C.links i) (f := fun q => C.centerWith i ∘ u q) v e (C.smoothNear_center i f)) ?_ ?_
 · intro x i j a b
   obtain ⟨d, h⟩ := OrientedCurve.exists_point a
   obtain ⟨z, k⟩ := OrientedCurve.exists_point b
   by_contra m
   exact disjoint_left.mp (s m)
       (C.mem_projectedSupport (p := u p t) (x := (x, d)) (by rw [←C.support_movingLink v (w := u p) i];exact h))
      (C.mem_projectedSupport (p := u p t) (x := (x, z)) (by rw[←C.support_movingLink v (w := u p) j];exact k))
 intro x i j d z h k _
 by_contra m
 exact disjoint_left.mp (s m)
       (C.mem_projectedSupport (p := u p t) (x := (x, d)) (by rw [←C.support_movingLink v (w := u p) i];exact h))
      (C.mem_projectedSupport (p := u p t) (x := (x, z)) (by rw[←C.support_movingLink v (w := u p) j];exact k))

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily
variable {n : ℕ} (C : LinkFamily n)

def AddMovingLinks(E : FramedSurface) (s : ℝ→ℝ) (p : ℝ→TransverseCenters n) := E+C.movingSum s p

variable {J : Type}[NormedAddCommGroup J][NormedSpace ℝ J][FiniteDimensional ℝ J]
 {ρ : J→ℝ→ℝ}{u : J→ℝ→TransverseCenters n}{p : J}
 {σ : J→FramedSurface}{t : ℝ}

lemma AddMovingLinks.regularSlice (v : ρ p t ≠ 0) (w : C.DisjointProjections (ρ p t))
   (e : SmoothNear (Function.uncurry ρ) (p, t))(f : SmoothNear (Function.uncurry u) (p, t))
   (c : RegularSlice σ p t)(d : ∀ᶠ j in 𝓝 p, (σ j).ZeroOffSupport)
   (y : C.Avoids (ρ p t) (u p t) ((σ p).slice t).support) :
   RegularSlice (fun q => C.AddMovingLinks (σ q) (ρ q) (u q)) p t := by
 refine c.disjoint_union (C.regularSlice_movingSum v w e f) (d.mono fun _ h => ⟨h,
       C.zeroOffSupport_movingSum _ _⟩) (disjoint_left.mpr ?_)
 intro x m n
 obtain ⟨i, h⟩ := (C.mem_movingSum v x).mp n
 exact disjoint_left.mp (y i) m h

def SeparatedInY(d : ℝ) (y : TransverseCenters n) (L : FramedCurve) : Prop :=
 ∀i, (∀v ∈ C.copySupport d y i, ∀x ∈ L.support, v.2.1 ≠ x.2.1) ∧
    ∀t ∈ C.ProjectedSupport i d, RegularFiber L.curve t

lemma AddMovingLinks.pure (v : ρ p t ≠ 0) (w : C.DisjointProjections (ρ p t))
   (e : SmoothNear (Function.uncurry ρ) (p, t))(f : SmoothNear (Function.uncurry u) (p, t))
   (c : RegularSlice σ p t)(d : (σ p).ZeroOffSupport)(x : (σ p).genericSlice t)
   (y : C.SeparatedInY (ρ p t) (u p t) ((σ p).slice t)) :
   (C.AddMovingLinks (σ p) (ρ p) (u p)).genericSlice t := by
 let h := fun i : Bool => if i then σ p else C.movingSum (ρ p) (u p)
 have a t' r (k : (t', r) ∈ ((h false).slice t).curve.support) :
    RegularFiber ((h true).slice t).curve t' :=
    let m := (C.mem_movingSum v (t', r)).mp k
    (y m.choose).2 _ (C.mem_projectedSupport m.choose_spec)
 have b t' r g (k : (t', r) ∈ ((h false).slice t).support)
     (l : (t', g) ∈ ((h true).slice t).support) :
     r.1 ≠ g.1 :=
    let m := (C.mem_movingSum v (t', r)).mp k
    (y m.choose).1 _ m.choose_spec _ l

 rw [show C.AddMovingLinks (σ p) (ρ p) (u p)=∑i, h i by simp [h, AddMovingLinks]]
 apply FramedSurface.genericSlice_sum (ι := Bool)
 · rintro (_|_);exact C.zeroOffSupport_movingSum _ _;exact d
 · rintro (_|_); exact (C.regularSlice_movingSum v w e f).upperCompact.compact;exact c.upperCompact.compact
 · rintro (_|_);exact C.generic_movingSum v w e f;exact x
 · rintro x (_|_) (_|_) p q
   · rfl
   · exact (q (a _ _ (OrientedCurve.exists_point p).choose_spec)).elim
   · exact (p (a _ _ (OrientedCurve.exists_point q).choose_spec)).elim
   exact rfl
 rintro x (_|_) (_|_) p q h i d
 · rfl
 · exact (b _ _ _ h i d).elim
 · exact (b _ _ _ i h d.symm).elim
 exact rfl

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma surjective_frame {M : Frame} (L : Space→L[ℝ]ℝ) (p : L (tangent M) ≠ 0) :
    Function.Surjective M := by
  have r := (LinearMap.injective_iff_surjective (f := (L.prod M).toLinearMap)).mp
     (fun y z g => sub_eq_zero.mp (
      (show ∀x, (L.prod M) x = 0 → x = 0 from fun x h => by
        have e := ker_vector_parallel (w := x) (show M x = _ from congrArg Prod.snd h) L
        rw[show L x = 0 from congrArg Prod.fst h, zero_smul] at e
        exact (smul_eq_zero.mp e).resolve_left p) (y-z) (by rw [map_sub];exact sub_eq_zero.mpr g)))
  intro x;obtain ⟨y, e⟩ := r (0, x); exact ⟨_, congrArg Prod.snd e⟩

theorem pullback_comp {f g : SpaceTime→SpaceTime}
    (W : FramedSurface)(m : Differentiable ℝ f)(n : Differentiable ℝ g) :
    (W.pullback f).pullback g = W.pullback (f ∘ g) := by
 unfold FramedSurface.pullback
 refine congr (congrArg FramedSurface.mk rfl) ?_
 funext x
 rw[fderiv_comp _ (m _) (n _)]
 rfl

lemma pullback_constantMovie {L : FramedCurve} {f : SpaceTime→SpaceTime} (c : Differentiable ℝ f) :
  (constantMovie L).pullback f = pullbackMovie L (Prod.snd ∘ f) := by
 unfold constantMovie pullbackMovie FramedSurface.pullback
 refine congr (congrArg FramedSurface.mk rfl) ?_
 funext x
 rw[fderiv_comp _ differentiableAt_snd (c _)]
 rfl

def freezeTime(a : ℝ) (x : SpaceTime) : SpaceTime := (a, x.2)

lemma pullback_freezeTime(a) (W : FramedSurface) :
    W.pullback (freezeTime a) = constantMovie (W.slice a) := by
 unfold constantMovie FramedSurface.pullback pullbackMovie
 refine congr (congrArg FramedSurface.mk rfl) (funext fun x => ?_)
 unfold freezeTime
 rw[ ((hasFDerivAt_const a x).prodMk hasFDerivAt_snd).fderiv,
       hasFDerivAt_snd.fderiv]
 rfl

lemma regular_of_slice {J : Type}[NormedAddCommGroup J][NormedSpace ℝ J]
  {σ : J→FramedSurface}{p : J}{t : ℝ}
  (s : RegularSlice σ p t)
  (n : (σ p).genericSlice t) : ((σ p).slice t).regular := by
   refine ⟨s.upperCompact.compact, ?_⟩
   intro v
   have k := s.genericFiberAt v.1 (n _)

   refine ⟨fun i => (continuousAt_snd (p := ((0 : ℝ), v))).eventually
       (s.upperCompact.compact.isClosed.isOpen_compl.eventually_mem i), fun i => ?_, ?_
      ⟩

   · by_cases h : vx (((σ p).slice t).conormal v) = 0
     · exact surjective_frame ((ContinuousLinearMap.fst ..) ∘L ContinuousLinearMap.snd ..)
         ((k.generic.fold _ i h).1)
     exact surjective_frame (ContinuousLinearMap.fst ..) h
   intro i
   exact FramedLocus.LocalEquations.pull (r := fun _ => (p, t)) (σ := framedSurface ∘
       framedSlices σ)
     (Eventually.of_forall fun _ => contDiffAt_const) (k.locallyImplicit _ i)

lemma FramedCurve.surjective_slice_conormal {W : FramedSurface} {t : ℝ} {v : Space}
    (e : W.genericSlice t) (s : v ∈ (W.slice t).support) :
  Function.Surjective ((W.slice t).conormal v) := by
 by_cases q : vx ((W.slice t).conormal v) = 0
 · exact surjective_frame ((ContinuousLinearMap.fst ..) ∘L ContinuousLinearMap.snd ..)
     (((e _).fold _ s q).1)
 exact surjective_frame (ContinuousLinearMap.fst ..) q

def scaleTime (u : ℝ) (p : SpaceTime) : SpaceTime := (u*p.1, p.2)

lemma slice_scaleTime(t : ℝ) (z : ℝ) (W : FramedSurface) :
  (W.pullback (scaleTime z)).slice t = W.slice (z*t) := by
 unfold scaleTime FramedSurface.slice FramedSurface.pullback
 refine congr (congrArg FramedCurve.mk rfl) (funext fun v => ?_)
 dsimp only
 rw [((hasFDerivAt_fst.const_mul z).prodMk hasFDerivAt_snd).fderiv]
 exact ContinuousLinearMap.ext fun _=> by simp

variable {t u : ℝ} {W : FramedSurface}

lemma RegularSlice.scaleTime {σ : ℝ→FramedSurface} {p} (h : RegularSlice σ p (p*t))
    (e : (σ p).genericSlice (p*t)) :
 RegularSlice (fun x => (σ x).pullback (scaleTime x)) p t := by
 obtain ⟨K, m, n⟩ := h.upperCompact.locally_compact_bound
 let b := Projection.scaleTime
 refine RegularSlice.of_framedLocus (fun v => ?_)
      ⟨K, m, ((continuousAt_fst (p := (p, t))).prodMk (continuousAt_fst.mul continuousAt_snd)).eventually n⟩
 have c:ContDiff ℝ ∞ (Function.uncurry b):=by unfold b Projection.scaleTime; fun_prop
 refine ⟨fun r => (continuousAt_fst.prodMk (c.continuous.continuousAt (x := (p, t, v)))).eventually
     ((h.framedLocus v).away r), fun r y => ?_, fun r => ((h.framedLocus v).form r).pullback (p := p) (x := (t, v)) (r := id)
      (l := b) (Eventually.of_forall fun _ => contDiffAt_id)
         (Eventually.of_forall fun _ => c.contDiffAt)⟩

 obtain ⟨i, j⟩ := FramedCurve.surjective_slice_conormal e r y
 refine ⟨(0, i), ?_⟩

 exact show (Projection.framedLocus _).conormal _ _ =
   _ from (show (((σ p).pullback (Projection.scaleTime p)).slice t).conormal v i = y from slice_scaleTime t p
     (σ p) ▸ j)

end

end OAI.Geometry.Skein.Projection
