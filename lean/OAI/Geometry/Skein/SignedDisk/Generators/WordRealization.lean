import OAI.Geometry.Skein.SignedDisk.Generators.PlanarCriterion
import OAI.Geometry.Skein.SignedDisk.MovieMap.Connectors
import OAI.Geometry.Skein.TangleWord

/-!
Words of elementary diagrams can be realized by collared tangles with prescribed ends.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open TangleWord
open Projection Lee.Diagram
open Lee.Diagram.Position Real

def PlanarLeaf (L : FramedCurve) : Prop :=
  ∀ v ∈ L.support, v.2.2 = 0 ∧ L.conormal v (0, 0, 1) = (0, 1)

variable {n : ℕ} {a b : ℝ} {f : ℝ→ℝ}

set_option maxHeartbeats 700000 in
private lemma planarLeafLoop (i : Position n) (R : Endpoints (n+2)) (x : Orientations n)
    (y : Orientations (n+2)) (a : CupDirections i x y)
    (h : FoldProfile ((R.coord (bot i) - R.coord (top i))/2) f) : ∃ L P, PlanarLeaf L ∧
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
  have «over» x (e : 0 ≤ f x) (v : TransversePlane) : v ∈ N.fiber x ↔ v = S x ∨ v = Q x := by
    rw [show v ∈ N.fiber x ↔ _ from K (w := (x, v))]
    dsimp
    have h0 := sq_sqrt e
    constructor
    · rintro ⟨a, b⟩
      by_cases t : v.1 < m
      · exact Or.inl (Prod.ext (show v.1 = m-√(f x) by nlinarith [sqrt_nonneg (f x)]) b)
      exact Or.inr (Prod.ext (show v.1 = m+√(f x) by nlinarith [sqrt_nonneg (f x)]) b)
    rintro (rfl|rfl) <;> dsimp [S,Q] <;> exact ⟨by nlinarith,rfl⟩
  have s0 {z' : ℝ} (e : 0 ≤ f z') := («over» z' e (S z')).mpr (Or.inl rfl)
  have s1 {z' : ℝ} (e : 0 ≤ f z') := («over» z' e (Q z')).mpr (Or.inr rfl)
  have eq (z') (e : 0 ≤ f z') : L.fiber z' = range (P z') := by
    ext v; rw [show v ∈ L.fiber _ ↔ (z', v) ∈ M.support ∨ v ∈ N.fiber _ from mem_union, mEq,
               «over» _ e, mem_insertPair]; tauto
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
  have sand : PlanarLeaf L := by
    rintro ⟨z, v⟩ p
    rcases mem_union.mp p with p|p
    · obtain ⟨j, rfl⟩ := (mEq ..).mp p
      exact ⟨rfl, by rw [seg];simp [strandConormal_apply]⟩
    exact ⟨(K.mp p).2, by rw [n _ _ p];simp [foldConormal_apply]⟩
  refine ⟨L, P, sand, { r with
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
      rcases («over» _ l.ge v).mp p with rfl|rfl <;> simp [S,Q,l]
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

lemma planarLeafBoth (i : Position n) (R : Endpoints (n+2)) (x : Orientations n)
    (y : Orientations (n+2)) (w : CupDirections i x y) (p : a < b) :
    (∃ L, PlanarLeaf L ∧ Realizes L a b (R.deletePair i) R (singletonWord (Step.cup i x y w))) ∧
       (∃ M, PlanarLeaf M ∧ Realizes M a b R (R.deletePair i)
           (singletonWord (Step.cap i x y w))) := by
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
  · obtain ⟨L, P, sand, s⟩ := planarLeafLoop i R x y w t
    obtain ⟨S, T, u, v⟩ := s.exists_foldLimits d0.ne d1.ne' z m j
    exact ⟨L, sand, { s.toIsRegular with
      generic := s.generic
      reads := ElementaryStrip.reads (.box (SingularFiber.mk d0 d1 S T v) u)
      left_collar := fun x p => (eventually_lt_nhds (p.trans_lt d0)).mono (fun x u => s.agree_of_neg _ (l x u))
      right_collar := fun x q => s.agree_at_endpoint x (h _ q) } ⟩
  have u : FoldProfile d (-f) := ⟨v, t.smooth.neg, t', fun x p => by
    rw [deriv.neg]; exact neg_ne_zero.mpr (t.deriv_ne_zero x (by simpa using p))⟩
  obtain ⟨L, P, sand, s⟩ := planarLeafLoop i R x y w u
  obtain ⟨S, T, u, v⟩ := s.exists_foldLimits d1.ne' d0.ne (by simp [z])
     (fun x p n => neg_lt_zero.mpr (j x p n)) (fun x p n => neg_pos.mpr (m x p n))
  exact ⟨L, sand, { s.toIsRegular with
    generic := s.generic
    reads := ElementaryStrip.reads (.box (SingularFiber.mk d0 d1 T S v) u)
    right_collar := fun x p => (eventually_gt_nhds (d1.trans_le p)).mono (fun x u => s.agree_of_neg _ (neg_lt_zero.mpr (r x u)))
    left_collar := fun x p => s.agree_at_endpoint x ((show -f=ᶠ[_] -(fun _ : ℝ => -(d^2)) from EventuallyEq.neg (k x p)).mono
          (fun z t => Eq.trans t (show -(-(d^2)) = d^2 from neg_neg _))) } ⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open MovieMap TangleWord

variable {A B C : OrientedBoundary}

private def quarterTurn : TransversePlane →L[ℝ] TransversePlane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-(ContinuousLinearMap.fst ℝ ℝ ℝ))

private lemma quarterTurn_bij : Bijective quarterTurn :=
  have l : LeftInverse (fun z => (-z.2, z.1)) quarterTurn := by
    intro x; simp [quarterTurn]
  ⟨l.injective, fun z => ⟨(-z.2, z.1), by simp [quarterTurn]⟩⟩

variable {L : FramedCurve} {x : Word A B} {P : Endpoints A.n} {R : Endpoints B.n}

private def rotatedFrame (L : FramedCurve) : ConormalField Space :=
  fun v => quarterTurn.comp (L.conormal v)

private lemma body (h : IsRegular L) : MovieMap.support (rotatedFrame L) = L.support := by
  ext v
  constructor
  · intro m
    contrapose! m
    change ¬ rotatedFrame L v ≠ 0
    rw [rotatedFrame, h.zeroOffSupport v m]; exact not_not.mpr (ContinuousLinearMap.ext fun _ => map_zero quarterTurn)
  · intro m
    exact surj_ne (quarterTurn_bij.2.comp ((h.regularAt v).rank m))

private lemma regular_rotatedFrame (h : IsRegular L) : RegularField (rotatedFrame L) := by
  intro t v
  have g : FramedLocus.RegularAt (fun _ : ℝ => framedSurface L) t v :=
    (h.regularAt v).pull (r := fun _ => 0) (smoothNear_of_contDiff contDiff_const)
  simp only [fabric, body h]
  refine ⟨g.away, fun m => quarterTurn_bij.2.comp (g.rank m), fun m => ?_⟩
  obtain ⟨f, c, e, d⟩ := g.form m
  refine ⟨quarterTurn ∘ f, c.mono (fun _ b => quarterTurn.contDiff.contDiffAt.comp _ b),
    e.mono (fun _ b =>
      b.trans (map_eq_zero_iff _ quarterTurn_bij.1).symm), ?_⟩
  filter_upwards [d, c] with z p q u
  have k : DifferentiableAt ℝ (fun v => f (z.1, v)) z.2 :=
    (q.differentiableAt (by simp)).comp (f := fun v => (z.1, v)) _
      (by fun_prop)
  exact (quarterTurn.hasFDerivAt.comp _ k.hasFDerivAt).fderiv.trans
    (congrArg (quarterTurn.comp ·) (p u))

private lemma cut_quarterTurn (a b : TransversePlane) :
    det (quarterTurn a) (quarterTurn b) = det a b := by
  simp [quarterTurn, det]; ring

private lemma vx_here (L : FramedCurve) (v) : vx (rotatedFrame L v) = vx (L.conormal v) :=
  cut_quarterTurn _ _

private lemma view_here (h : IsRegular L) :
    (curveData (rotatedFrame L)).curve = L.curve :=
  congrArg₂ OrientedCurve.mk (body h)
    (funext fun v => congrArg signOption (vx_here L v))

private lemma sharp_here (h : IsRegular L) (a : ℝ)
    (d : L.GenericAt a) : (curveData (rotatedFrame L)).GenericAt a := by
  let M := curveData (rotatedFrame L)
  have sect : M.fiber a = L.fiber a :=
    congrArg (fun p : OrientedCurve => p.fiber a) (view_here h)
  have ex (v) : vx (M.conormal v) = vx (L.conormal v) := vx_here _ _
  have ey (v) : vy (M.conormal v) = vy (L.conormal v) := cut_quarterTurn _ _
  have ez (v) : vz (M.conormal v) = vz (L.conormal v) := cut_quarterTurn _ _
  have slope (v) : M.slope v = L.slope v := by
    rw [FramedCurve.slope, FramedCurve.slope, ex, ey]
  change M.GenericAt a
  constructor
  · intro v
    rw [sect, ex, ey]
    intro m n
    obtain ⟨u, ⟨f, p, b, k⟩, w, r⟩ := d.fold _ m n
    refine ⟨u, ⟨f, p, ?_, ?_⟩, ?_, ?_⟩
    · have eq : M.support = L.support := body h
      rw [eq]
      exact b.mono fun _ i j => (i j).trans (ex _).symm
    · rwa [tangent, ex, ey, ez]
    · intro z hz i; rw [ex]; exact w z hz i
    · unfold FramedCurve.separated; rw [sect]; exact r
  · intro v w; rw [sect, slope, slope]; exact d.crossing v w

private def footFrame (A : OrientedBoundary) (P : Endpoints A.n) : ConormalField TransversePlane :=
  restrict (rotatedFrame (parallelStrands A P)) 0

private lemma footFrame_pos (i) :
    footFrame A P (P.point i) = quarterTurn.comp (TangleWord.orient (A.directions i)) := by
  ext
  all_goals simp [footFrame, MovieMap.restrict, rotatedFrame, conormal_parallelStrands, quarterTurn, strandConormal_apply, TangleWord.orient_apply]

private lemma ray_off (A : OrientedBoundary) (P : Endpoints A.n) (u) {q} (n : q ∉ range P.point) :
    (parallelStrands A P).conormal (u, q) = 0 :=
  isBraid_parallel.isRegular.zeroOffSupport _ (show q ∉ (parallelStrands A P).curve.fiber
      u from points_parallelStrands.symm ▸ n)

private lemma hem_footFrame (u) :
    IsProductAt (rotatedFrame (parallelStrands A P)) u (footFrame A P) := by
  intro v
  by_cases h : v ∈ range P.point
  · obtain ⟨i, rfl⟩ := h
    rw [footFrame_pos, rotatedFrame, conormal_parallelStrands]
    exact ContinuousLinearMap.ext fun w => by
      simp [strandConormal_apply, TangleWord.orient_apply]
  rw [footFrame, MovieMap.restrict, rotatedFrame, rotatedFrame, ray_off _ _ _ h, ray_off _ _ _ h]; rfl

private lemma footFrame_eq (A : OrientedBoundary) (P : Endpoints A.n) :
    MovieMap.support (footFrame A P) = range P.point := by
  ext q
  rw [← (hem_footFrame 0).mem, body (L := parallelStrands A P) isBraid_parallel.isRegular]
  change q ∈ (parallelStrands A P).curve.fiber _ ↔ _
  rw [points_parallelStrands]

private lemma footFrame_root (A : OrientedBoundary) (P : Endpoints A.n) :
    HasBoundary (footFrame A P) A := by
  refine ⟨_, footFrame_eq A P, P.sorted, fun i => ?_⟩
  rw [footFrame_pos, det_plane]
  change if _ then 0 < det (quarterTurn (TangleWord.orient _ _))
    (quarterTurn (TangleWord.orient _ _)) else
    det (quarterTurn (TangleWord.orient _ _)) (quarterTurn (TangleWord.orient _ _)) < 0
  rw [cut_quarterTurn]
  cases A.directions i <;> norm_num [TangleWord.orient_apply, det, orientationSign]

private lemma from_bar {u} (h : AgreeOnFiber L (parallelStrands A P) u) :
    IsProductAt (rotatedFrame L) u (footFrame A P) :=
  fun v => (congrArg (quarterTurn.comp ·) (h v).conormal_eq).trans (hem_footFrame u v)

private lemma footFrame_w (h : Realizes L (-1) 1 P R x) :
    restrict (rotatedFrame L) (-1) = footFrame A P :=
  (from_bar (h.left_collar _ le_rfl).self_of_nhds).eq

private lemma footFrame_e (h : Realizes L (-1) 1 P R x) :
    restrict (rotatedFrame L) 1 = footFrame B R :=
  (from_bar (h.right_collar _ le_rfl).self_of_nhds).eq

private lemma tangleFamily_here (h : Realizes L (-1) 1 P R x) :
    TangleFamily (fun _ : ℝ => rotatedFrame L) := by
  refine ⟨⟨regular_rotatedFrame h.toIsRegular, ?_⟩, ?_⟩
  · refine ⟨_, ((finite_range P.point).isCompact.union
        (finite_range R.point).isCompact).union
        (h.reads.compact.image continuous_snd), ?_⟩
    rintro _ ⟨v, q⟩ n
    rcases le_total v (-1) with i|i
    · exact Or.inl (Or.inl (footFrame_eq A P ▸
        (from_bar (h.left_collar v i).self_of_nhds).mem.mp n))
    rcases le_total 1 v with j|j
    · exact Or.inl (Or.inr (footFrame_eq B R ▸
        (from_bar (h.right_collar v j).self_of_nhds).mem.mp n))
    rw [body h.toIsRegular] at n
    exact Or.inr ⟨_, ⟨n, mem_uIcc.mpr (Or.inl ⟨i, j⟩)⟩, rfl⟩

  · obtain ⟨⟨a, b⟩, ⟨i, j⟩, p⟩ := (nhds_basis_Ioo _).mem_iff.mp (h.left_collar _ le_rfl)
    obtain ⟨⟨c, d⟩, ⟨k, l⟩, q⟩ := (nhds_basis_Ioo _).mem_iff.mp (h.right_collar _ le_rfl)
    refine ⟨max (-b) c, max_lt (neg_lt.mp j) k, ?_, ?_⟩
    · intro _ v e; rw [footFrame_w h]
      apply from_bar
      rcases le_total v (-1) with f|f
      · exact (h.left_collar _ f).self_of_nhds
      exact p ⟨i.trans_le f, by simpa using e.trans_le (neg_le_neg (le_max_left ..))⟩
    · intro _ v e; rw [footFrame_e h]
      apply from_bar
      rcases le_total 1 v with f|f
      · exact (h.right_collar _ f).self_of_nhds
      exact q ⟨(le_max_right ..).trans_lt e, f.trans_lt l⟩

def FlatBoundary (s : ConormalField TransversePlane) : Prop :=
  ∀ v ∈ MovieMap.support s, MovieMap.Blackboard (s v) ∧ v.2 = 0

private lemma footFrame_flatBoundary (A : OrientedBoundary) (P : Endpoints A.n) :
    FlatBoundary (footFrame A P) := by
  intro v m
  rw [footFrame_eq] at m
  obtain ⟨i, rfl⟩ := m
  rw [footFrame_pos]
  exact ⟨by simp [MovieMap.Blackboard, quarterTurn, TangleWord.orient_apply], rfl⟩

private lemma exists_tangle_of_realizes (h : Realizes L (-1) 1 P R x) :
    ∃ X : Tangle A B, ReadsWord X x ∧ FlatBoundary X.leftEnd ∧ FlatBoundary X.rightEnd ∧
      (PlanarLeaf L → PlanarFramed X) := by
  let X : Tangle A B :=
    ⟨rotatedFrame L, tangleFamily_here h,
      (footFrame_w h).symm ▸ footFrame_root A P,
      (footFrame_e h).symm ▸ footFrame_root B R⟩
  have hw : X.leftEnd = footFrame A P := footFrame_w h
  have he : X.rightEnd = footFrame B R := footFrame_e h
  refine ⟨X, ⟨(fun u => sharp_here h.toIsRegular _ (h.generic _)), ?_⟩,
    hw.symm ▸ footFrame_flatBoundary _ _, he.symm ▸ footFrame_flatBoundary _ _, ?_⟩
  · rw [show X.leaf.curve = L.curve from view_here h.toIsRegular]
    exact h.reads
  · intro k
    unfold PlanarFramed Generators.Blackboard
    rw [show MovieMap.support X.field = L.support from body h.toIsRegular]
    refine ⟨fun v m => (k v m).1, fun v m => ?_⟩
    change 0 < (quarterTurn (L.conormal v _)).1 ∧ (quarterTurn (L.conormal v _)).2 = 0
    rw [(k v m).2]
    simp [quarterTurn]

/-- `Tangle` realizing a word. -/
lemma exists_flat_ends (x : Word A B) :
    ∃ X : Tangle A B, ReadsWord X x ∧ FlatBoundary X.leftEnd ∧ FlatBoundary X.rightEnd := by
  obtain ⟨_, h⟩ := exists_realization x (.standard _) (.standard _) (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨X, n, l, r, _⟩ := exists_tangle_of_realizes h
  exact ⟨X, n, l, r⟩

lemma exists_flat_ends_turn (s : Step A B) (ns : NoncrossingStep s) :
    ∃ X : Tangle A B, ReadsWord X (singletonWord s) ∧
      FlatBoundary X.leftEnd ∧ FlatBoundary X.rightEnd ∧ PlanarFramed X := by
  have p : (-1:ℝ) < 1 := by norm_num
  cases s with
  | cup i x y e =>
    obtain ⟨_, s, h⟩ := (planarLeafBoth i (.standard _) x y e p).1
    obtain ⟨X, n, l, r, k⟩ := exists_tangle_of_realizes h
    exact ⟨X, n, l, r, k s⟩
  | cap i x y e =>
    obtain ⟨_, s, h⟩ := (planarLeafBoth i (.standard _) x y e p).2
    obtain ⟨X, n, l, r, k⟩ := exists_tangle_of_realizes h
    exact ⟨X, n, l, r, k s⟩
  | cross => exact ns.elim

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

lemma flatBoundary_z {s} (h : FlatBoundary s) {a : PlanarRescaling} (e : a.z.center = 0) :
    FlatBoundary (a.dot s) := by
  intro v m
  obtain ⟨c, z⟩ := h _ (a.support_dot.mp m)
  refine ⟨c.comp a.inv, ?_⟩
  rw [← a.at_read v]
  change a.z.atX _ = _
  simp [Scale.atX, z, e]

lemma PlanarFramed.place {X : Tangle A B} (h : PlanarFramed X) {a : PlanarRescaling}
    (e : a.z.center = 0) : PlanarFramed (X.place a) := by
  constructor
  · rintro ⟨x, v⟩ m
    have z : (a.read v).2 = 0 := h.1 _ (a.support_strand.mp m)
    change v.2 = _
    rw [← a.at_read v]
    change a.z.atX _ = _
    simp [Scale.atX, z, e]
  · rintro ⟨x, v⟩ m
    have b : MovieMap.Blackboard (restrict X.field x (a.read v)) := h.2 _ (a.support_strand.mp m)
    exact b.comp a.inv

lemma PlanarFramed.fit {X : Tangle A B} (h : PlanarFramed X) (a : Subinterval) :
    PlanarFramed (X.fit a) := by
  constructor
  · rintro ⟨x, v⟩ m; exact h.1 (a.arg (x, v)) (a.support_send.mp m)
  · rintro ⟨x, v⟩ m
    change MovieMap.Blackboard (restrict (a.send X.field) x v)
    rw [Scale.restrict_send]
    exact h.2 _ (a.support_send.mp m)

lemma PlanarFramed.stack {X : Tangle A B} {Y : Tangle B C}
    (h : PlanarFramed X) (k : PlanarFramed Y) (e : X.rightEnd = Y.leftEnd) (a : AdjacentIntervals) :
    PlanarFramed (X.stack Y e a) := by
  have g (x : ℝ) v (m : (x, v) ∈ MovieMap.support (X.stack Y e a).field) :
      v.2 = 0 ∧ MovieMap.Blackboard (restrict (X.stack Y e a).field x v) := by
    unfold MovieMap.restrict
    change (X.stack Y e a).field (x, v) ≠ 0 at m
    rcases (tangle_mate X Y e).either a x with p|p
    · have l := h.fit a.left
      have eq : (X.stack Y e a).field (x, v) = (X.fit a.left).field (x, v) := p v
      rw [eq] at m ⊢
      exact ⟨l.1 _ m, l.2 _ m⟩
    · have l := k.fit a.right
      have eq : (X.stack Y e a).field (x, v) = (Y.fit a.right).field (x, v) := p v
      rw [eq] at m ⊢
      exact ⟨l.1 _ m, l.2 _ m⟩
  exact ⟨fun p m => (g p.1 p.2 m).1, fun p m => (g p.1 p.2 m).2⟩

lemma exists_rescaling_into_openDisk {K : Set TransversePlane} (k : IsCompact K) :
    ∃ a : PlanarRescaling, a.z.center = 0 ∧ MapsTo a.atQ K openDisk := by
  have hz : (0:TransversePlane) ∈ openDisk := by norm_num [openDisk]
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ K, t • v ∈ openDisk :=
    UpperCompactAt.near_uniform k fun v _ =>

      ((continuousAt_fst (p := ((0 : ℝ), v))).smul continuousAt_snd)
        (openDisk_open.mem_nhds (by simpa))
  obtain ⟨t, ht, u⟩ := (h.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  let s : Scale := ⟨t, 0, u⟩
  refine ⟨⟨s, s⟩, rfl, fun v hv => ?_⟩
  rcases v with ⟨x, y⟩
  simpa [PlanarRescaling.atQ, s, Scale.atX, Prod.smul_mk] using ht (x, y) hv

lemma realizeWithFixedEnds {X : Tangle A B} {x} (n : ReadsWord X x)
    (w : FlatBoundary X.leftEnd) (e : FlatBoundary X.rightEnd) :
    ∃ (s : OrderedEnds A) (t : OrderedEnds B) (Y : MovieMap.BasedTangle s.boundary t.boundary),
      PlanarFeet s.boundary ∧ PlanarFeet t.boundary ∧ ReadsWord Y.toTangle x ∧
        (PlanarFramed X → PlanarFramed Y.toTangle) := by
  obtain ⟨K, k, m⟩ := X.tangleFamily.uniformlyBounded
  obtain ⟨a, z, g⟩ := exists_rescaling_into_openDisk k
  let Y := X.place a
  have wet : MapsTo Prod.snd (MovieMap.support Y.field) openDisk := by
    rintro ⟨x, v⟩ h
    change v ∈ _
    rw [← a.at_read v]
    exact g (m 0 (a.support_strand.mp h))
  have l : FlatBoundary Y.leftEnd := flatBoundary_z w z
  have r : FlatBoundary Y.rightEnd := flatBoundary_z e z
  let s : OrderedEnds A := ⟨Y.source, fun _ h => (l _ h).1, fun _ h => wet (support_restrict h)⟩
  let t : OrderedEnds B := ⟨Y.target, fun _ h => (r _ h).1, fun _ h => wet (support_restrict h)⟩

  exact ⟨s, t, ⟨Y, rfl, rfl, wet⟩, fun _ h => (l _ h).2, fun _ h => (r _ h).2,
    n.place resolutionCubes a, fun h => h.place z⟩

lemma wire_via {X : Tangle A B} (h : PreservesOrder X.field A) :
    Nonempty (RegularStrip X.leaf.curve (-1) 1 A) ∧ X.Sharp := by
  let f (x) : Ends A := ⟨_, (h x).1⟩
  have pf : Ends.plot f :=
    X.tangleFamily.toBoundedFamily.restrict (view := id) contDiff_id h.transverseSlice
  have sorted (x) : OrderedFiber X.leaf.curve x A (f x).pts := by
    obtain ⟨v, k⟩ := (h x).1.cutSorted (h.transverseSlice x)
    have a : X.leaf.curve.fiber x = MovieMap.support (f x).field :=
      Set.ext fun _ => (h.transverseSlice x).mem
    exact eq_of_ordered_range k.strictMono_y (f x).increasing
      (by rw [← k.range_eq_fiber, a, (f x).marked]) ▸ k
  have p : (-1:ℝ) < 1 := by norm_num
  refine ⟨⟨⟨⟨_, p.ne, fun i => (Ends.plot.pts pf i).continuous.continuousOn,
      (sorted _).mem, fun x _ _ => sorted x⟩, p, sorted _⟩⟩, fun x => ?_⟩
  have c : RegularFiber X.leaf.curve x := ⟨_, _, sorted x⟩
  exact FramedCurve.generic_of_regular _ _ (regularFiber_params c).1 (regularFiber_params c).2

lemma named_via {X : Tangle A A} (h : PreservesOrder X.field A) :
    ReadsWord X (.nil A) :=
  ⟨(wire_via h).2, (ElementaryStrip.regularStrip (wire_via h).1.some).reads⟩

lemma PlanarFeet.ad (hp : PlanarFeet p) (hq : PlanarFeet q) (e : p.row = q.row) :
    PlanarFramed (connector e).toTangle := by
  have k := connector_good e
  constructor
  · let x := p.orderedEnds rfl
    let y := q.orderedEnds (Boundary.row_eq.mp e).symm
    have d : OrderedEnds.plot (x.blend y) :=
      OrderedEnds.plot.blend (u := fun _ => x) (v := fun _ => y)
        x.plot_const y.plot_const contDiff_id
    rintro ⟨t, v⟩ m
    have s : v ∈ MovieMap.support (x.blend y t).field := by
      rw [connector_eq e rfl (Boundary.row_eq.mp e).symm] at m
      exact (liftField.mem d.regularFamily (z := (t, v))).mp m
    obtain ⟨i, rfl⟩ : v ∈ range (x.blend y t).pts := (x.blend y t).marked ▸ s
    have l : (x.pts i).2 = 0 := hp _ (x.support_pt i)
    have r : (y.pts i).2 = 0 := hq _ (y.support_pt i)
    simp [OrderedEnds.blend_pts, mix, l, r]
  · rintro ⟨t, v⟩ m
    exact k.blackboard _ _ ((k.via _).2 v m)

abbrev BasedTangle (s : OrderedEnds A) (t : OrderedEnds B) :=
  MovieMap.BasedTangle s.boundary t.boundary

lemma exists_rebased_wordRealization {s : OrderedEnds A} {t : OrderedEnds B} {Y : Generators.BasedTangle s t}
    {x : Word A B}
    (n : ReadsWord Y.toTangle x) (s' : OrderedEnds A) (t' : OrderedEnds B) :
    ∃ X : Generators.BasedTangle s' t', ReadsWord X.toTangle x ∧
      (PlanarFeet s.boundary → PlanarFeet t.boundary → PlanarFeet s'.boundary →
          PlanarFeet t'.boundary →
        PlanarFramed Y.toTangle → PlanarFramed X.toTangle) := by
  have l : s'.boundary.row = s.boundary.row := rfl
  have r : t.boundary.row = t'.boundary.row := rfl
  let W := (connector l).stack Y .mid
  have left : ReadsWord (connector l).toTangle (.nil A) := named_via (connector_good l).via
  have right : ReadsWord (connector r).toTangle (.nil B) := named_via (connector_good r).via
  have m : ReadsWord W.toTangle x := left.stack resolutionCubes n ((connector l).meets Y) .mid
  exact ⟨W.stack (connector r) .mid, x.cat_nil ▸ m.stack resolutionCubes right (W.meets _) .mid,
      fun p q p' q' h =>
    ((p'.ad p l).stack h ((connector l).meets Y) .mid).stack (q.ad q' r) (W.meets _) .mid⟩

lemma realize (s : OrderedEnds A) (t : OrderedEnds B) (x : Word A B) :
    ∃ X : Generators.BasedTangle s t, ReadsWord X.toTangle x := by
  obtain ⟨_, n, d, e⟩ := exists_flat_ends x
  obtain ⟨_, _, _, _, _, k, _⟩ := realizeWithFixedEnds n d e
  obtain ⟨_, j, _⟩ := exists_rebased_wordRealization k s t
  exact ⟨_, j⟩

lemma realize_turn {s : OrderedEnds A} {t : OrderedEnds B}
    (ls : PlanarFeet s.boundary) (lt : PlanarFeet t.boundary)
    (u : Step A B) (b : NoncrossingStep u) :
    ∃ X : Generators.BasedTangle s t, ReadsWord X.toTangle (singletonWord u) ∧
      PlanarFramed X.toTangle := by
  obtain ⟨_, n, d, e, f⟩ := exists_flat_ends_turn u b
  obtain ⟨_, _, _, l, r, k, h⟩ := realizeWithFixedEnds n d e
  obtain ⟨_, j, p⟩ := exists_rebased_wordRealization k s t
  exact ⟨_, j, p l r ls lt (h f)⟩

lemma step_atom {u : Step A B} {X : Tangle A B}
    (h : ReadsWord X (singletonWord u)) :
    ∃ c, ∃ f : SingularFiber X.leaf.curve (-1) c 1 A B, RealizesStep u f := by
  have n := StrandGluing.elementary_singleton h.reads
  unfold singletonWord at n
  cases n with
  | box f o => exact ⟨_,f,o⟩

lemma turn_representsColorings {u : Step A B} {X : Tangle A B}
    (h : ReadsWord X (singletonWord u)) (b : NoncrossingStep u)
    {w : BoundaryWeb A B}
    (k : HasSmoothingType (offset u) (smoothingType u (orientedVertex u)) w.diagram) :
    RepresentsColorings X w := by
  obtain ⟨_, _, o⟩ := step_atom h
  exact (representsBand_box o b k).representsColorings

lemma draw_turn {s : OrderedEnds A} {t : OrderedEnds B}
    (ls : PlanarFeet s.boundary) (lt : PlanarFeet t.boundary)
    (u : Step A B) (b : NoncrossingStep u)
    {w : BoundaryWeb A B}
    (k : HasSmoothingType (offset u) (smoothingType u (orientedVertex u)) w.diagram) :
    ∃ X : Generators.BasedTangle s t, PlanarFramed X.toTangle ∧
      RepresentsColorings X.toTangle w := by
  obtain ⟨_, n, h⟩ := realize_turn ls lt u b
  exact ⟨_, h, turn_representsColorings n b k⟩

lemma planarFeet_orderedEnds (A : OrientedBoundary) :
    ∃ s : OrderedEnds A, PlanarFeet s.boundary := by
  obtain ⟨_, n, d, e⟩ := exists_flat_ends (.nil A)
  obtain ⟨_, _, _, l, _⟩ := realizeWithFixedEnds n d e
  exact ⟨_, l⟩

lemma representsColorings_via {X : Tangle A A} (h : PreservesOrder X.field A) :
    RepresentsColorings X (through (ResolutionCube.rowModel.degree A)) :=
  (representsBand_wire (wire_via h).1.some).representsColorings

lemma draw_through {s t : OrderedEnds A}
    (ls : PlanarFeet s.boundary) (lt : PlanarFeet t.boundary) :
    ∃ X : Generators.BasedTangle s t, PlanarFramed X.toTangle ∧ RepresentsColorings X.toTangle
      (through (ResolutionCube.rowModel.degree A)) :=
  ⟨connector rfl, ls.ad lt rfl, representsColorings_via (connector_good (p := s.boundary)
        (q := t.boundary) rfl).via⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators
