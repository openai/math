import OAI.CategoryTheory.BigradedDG.CurvedTwists

/-!
Successive corrections of the curvature and morphism obstructions lift a compatible family of
leading terms.
-/

namespace OAI.CategoryTheory.BigradedDG.Curved

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

open DG OAI.Algebra.LaurentSeriesAtInfinity _root_.CategoryTheory
set_option genInjectivity false

namespace LiftingProblem

/-- Simultaneous lifting of twists and comparisons. -/
structure Node where
  A : DG.DGCat
  P : Potential A
  x : A.Obj

abbrev Node.endom (N : Node) := N.A.homComplex N.x N.x

abbrev Node.twistingCochain (N : Node) := TwistingCochain N.A N.x

variable {I J : Type} {N : I → Node}

abbrev Cochains (N : I → Node) := ∀ i, (N i).twistingCochain

abbrev Ends (N : I → Node) := fun i => (N i).endom

structure CochainMap (N : I → Node) (M : Node) where
  act : Cochains N → M.twistingCochain
  linearPart : ProductChainMap (Ends N) M.endom
  err (s k) : (act s).curvatureDefect M.P k = linearPart.op (fun i => (s i).curvatureDefect (N i).P k)
  delta (s t : Cochains N) (k) :
    ((act t).val - (act s).val) k = linearPart.op (fun i => ((t i).val - (s i).val) k)

variable {M : Node}

lemma CochainMap.err_bd (a : LiftingProblem.CochainMap N M) {s : Cochains N} {n : ℤ}
    (h : ∀ i, Bound ((s i).curvatureDefect (N i).P) n) :
    Bound ((a.act s).curvatureDefect M.P) n :=
  fun k hk => by rw [a.err, show (fun i => (s i).curvatureDefect _ k) = 0 from funext fun i => h i hk, map_zero]

lemma CochainMap.delta_bd (a : LiftingProblem.CochainMap N M) {s t : Cochains N} {n : ℤ}
    (h : ∀ i, Bound ((t i).val - (s i).val) n) :
    Bound ((a.act t).val - (a.act s).val) n :=
  fun k hk => by
    rw [a.delta, show (fun i => ((t i).val - (s i).val) k) = 0 from funext fun i => h i hk,
        map_zero]

variable {A : DG.DGCat} {P : Potential A}

def fixed (x : TwistedObject P) : LiftingProblem.CochainMap N ⟨A, P, x.obj⟩ where
  act _ := x.cochain
  linearPart := ProductChainMap.zero
  err s k := by change x.cochain.curvatureDefect P k = 0; rw [x.mc]; rfl
  delta _ _ _ := by rw [sub_self]; rfl

def unary (i : I) (g : (N i).twistingCochain → M.twistingCochain) (f : Hom (N i).endom M.endom)
    (err : ∀ α, (g α).curvatureDefect M.P = map f.map (α.curvatureDefect (N i).P))
    (delta : ∀ α β, (g α).val - (g β).val = map f.map (α.val - β.val)) :
    LiftingProblem.CochainMap N M where
  act s := g (s i)
  linearPart := ProductChainMap.fromComponent i f
  err s k := by rw [err]; rfl
  delta s t k := by rw [delta]; rfl

def send (i : I) {f : (N i).A ⟶ A} (hf : PreservesPotential (N i).P P f) :
    LiftingProblem.CochainMap N ⟨A, P, f.obj (N i).x⟩ :=
  unary i (TwistingCochain.map f) (f.map _ _) hf.err (fun _ _ => (map_sub (mapSeries f) ..).symm)

def post {W V : Cochain} (t : ProductChainMap (Ends N) W) (f : Hom W V) :
    ProductChainMap (Ends N) V where
  op := f.map.comp t.op
  homogeneous h := f.preservesDegree (t.homogeneous h)
  d x := (f.comm _).symm.trans (congrArg _ (t.d x))
  onCohomology x := mapH f (t.onCohomology x)
  map_class x cx c := by rw [← t.map_class x cx (t.closed cx)]; rfl
  proj x r := by rw [← hom_proj, t.proj]

structure Link (N : I → Node) where
  A : DG.DGCat
  P : Potential A
  x : A.Obj
  y : A.Obj
  src : LiftingProblem.CochainMap N ⟨A, P, x⟩
  dst : LiftingProblem.CochainMap N ⟨A, P, y⟩
  leadingTerm : A.homComplex x y
  gr : leadingTerm ∈ (A.homComplex x y).G 0
  closed : (A.homComplex x y).d leadingTerm = 0

namespace Link

variable (L : Link N)

abbrev homSeries := L.A.homComplex L.x L.y

def test : ProductChainMap (Ends N) L.homSeries :=
  (post L.dst.linearPart (right (L.A.comp L.x L.y L.y) L.gr L.closed)).sub
    (post L.src.linearPart (left (L.A.comp L.x L.x L.y) L.gr L.closed))

structure MorphismSeries where
  val : Algebra.LaurentSeriesAtInfinity L.homSeries
  gr : Homogeneous 0 val
  int : Bound val 0
  head : val 0 = L.leadingTerm

def start : L.MorphismSeries :=
  ⟨single 0 L.leadingTerm, homogeneous_const L.gr,
      bound_single .., by rw [single_eq, ite_eq_left rfl]⟩

def obstruction (s : Cochains N) (p : L.MorphismSeries) :
    Algebra.LaurentSeriesAtInfinity L.homSeries :=
  (L.src.act s).D (L.dst.act s) p.val

lemma obstruction_grd (s : Cochains N) (p : L.MorphismSeries) :
    Homogeneous step (L.obstruction s p) :=
  zero_add step ▸ (L.src.act s).D_grd (L.dst.act s) p.gr

lemma obstruction_ord (s : Cochains N) (p : L.MorphismSeries) : Bound (L.obstruction s p) (-1) := by
  have t := (L.src.act s).D_symbol (L.dst.act s)
  exact (bound_pred_iff (i := 0)).mpr
    ⟨t.bound p.int, (t.top p.int).trans ((congrArg L.homSeries.d p.head).trans L.closed)⟩

lemma test_top {s : Cochains N} {p : L.MorphismSeries} {n}
    (e : ∀ i, Bound ((s i).curvatureDefect (N i).P) n)
    (o : Bound (L.obstruction s p) n) :
    L.homSeries.d (L.obstruction s p n) = L.test.op (fun i => (s i).curvatureDefect (N i).P n) := by
  have bu := L.src.err_bd e; have bv := L.dst.err_bd e
  refine (((L.src.act s).D_symbol (L.dst.act s)).top o).symm.trans ?_
  rw [obstruction, TwistingCochain.D_D _ _ L.P, sub_eq]
  rw [(Symbol.convolutionR _ p.int).top bv, (Symbol.convolutionL _ p.int).top bu,
    p.head, L.src.err, L.dst.err]
  rfl

lemma variation {s t : Cochains N} {p q : L.MorphismSeries} {n}
    (h : ∀ i, Bound ((t i).val - (s i).val) n)
    (k : Bound (q.val - p.val) n) :
    Bound (L.obstruction t q - L.obstruction s p) n ∧
    (L.obstruction t q - L.obstruction s p) n =
      L.homSeries.d ((q.val - p.val) n) + L.test.op (fun i => ((t i).val - (s i).val) n) := by
  obtain ⟨b, e⟩ :=
    TwistingCochain.delta_D_top _ _ _ _ p.gr p.int k (L.src.delta_bd h) (L.dst.delta_bd h)
  exact ⟨b, e.trans (by rw [p.head, L.src.delta, L.dst.delta]; rfl)⟩

end Link

variable {L : J → Link N}

abbrev matrix (L : J → Link N) := fun j => (L j).test

structure Approximation (L : J → Link N) where
  s : Cochains N
  p (j : J) : (L j).MorphismSeries

namespace Approximation

abbrev err (t : Approximation L) (i) := (t.s i).curvatureDefect (N i).P

abbrev obstruction (t : Approximation L) (j) := (L j).obstruction t.s (t.p j)

def start (L : J → Link N) : Approximation L :=
  ⟨fun _ => TwistingCochain.nil _ _, fun j => (L j).start⟩

def SolvesToOrder (t : Approximation L) (n : ℤ) : Prop :=
  (∀ i, Bound (t.err i) n) ∧ (∀ j, Bound (t.obstruction j) n)

lemma ok (t : Approximation L) : t.SolvesToOrder (-1) :=
  ⟨fun _ => TwistingCochain.err_ord _ _, fun _ => Link.obstruction_ord ..⟩

def AgreesToOrder (t u : Approximation L) (n : ℤ) : Prop :=
  (∀ i, Bound ((u.s i).val - (t.s i).val) n) ∧
    (∀ j, Bound ((u.p j).val - (t.p j).val) n)

lemma vary {t u : Approximation L} {n} (h : AgreesToOrder t u n) (i) :
    Bound (u.err i - t.err i) n ∧
    (u.err i - t.err i) n = (N i).endom.d (((u.s i).val - (t.s i).val) n) := by
  rw [err, err, TwistingCochain.delta_err]
  exact ⟨(TwistingCochain.D_symbol ..).bound (h.1 i), (TwistingCochain.D_symbol ..).top (h.1 i)⟩

lemma improve {n} (hn : n ≤ -1) {t : Approximation L} (h : SolvesToOrder t n)
    (k : ProductChainMap.CohomologyBounds (matrix L) (degreeShift n + step)) :
    ∃ u, SolvesToOrder u (n-1) ∧ AgreesToOrder t u n := by
  obtain ⟨x, y, gx, gy, dx, dy⟩ := ProductChainMap.lift_boundary (e := fun i => t.err i n)
    (o := fun j => t.obstruction j n) k
    (fun i => by rw [add_assoc, add_comm]; exact TwistingCochain.err_grd _ _ n)
    (fun j => by rw [add_comm]; exact Link.obstruction_grd ..)
    (fun i => (((t.s i).D_symbol (t.s i)).top (h.1 i)).symm.trans
      (congrArg (fun z => z n) ((t.s i).bianchi _)))
    (fun j => (L j).test_top h.1 (h.2 j))
  have bx i := bound_single n (x i)
  have by' j := bound_single n (y j)
  let u : Approximation L :=
    ⟨fun i => ⟨(t.s i).val - single n (x i),
      (t.s i).grd.sub (homogeneous_single (by rw [add_comm]; exact gx i)),
      (t.s i).ord.sub ((bx i).weaken hn)⟩,
    fun j => ⟨(t.p j).val - single n (y j),
      (t.p j).gr.sub (homogeneous_single (by rw [zero_add]; exact gy j)),
      (t.p j).int.sub ((by' j).weaken (by omega)),
      by rw [sub_eq, by' j (by omega), sub_zero, (t.p j).head]⟩⟩
  have x' i : (t.s i).val - (u.s i).val = single n (x i) := by simp [u]
  have y' j : (t.p j).val - (u.p j).val = single n (y j) := by simp [u]
  have v : u.AgreesToOrder t n :=
    ⟨fun i => by rw [x']; exact bx i, fun j => by rw [y']; exact by' j⟩
  refine ⟨u, ⟨fun i => ?_, fun j => ?_⟩, fun i => (v.1 i).symm, fun j => (v.2 j).symm⟩
  · obtain ⟨b, e⟩ := vary v i
    refine bound_pred_iff.mpr ⟨b.symm.of_sub (h.1 i), ?_⟩
    rw [sub_eq, x', single_eq, ite_eq_left rfl, dx] at e
    exact sub_right_inj.mp (e.trans (sub_zero _).symm)
  · obtain ⟨b, e⟩ := (L j).variation v.1 (v.2 j)
    refine bound_pred_iff.mpr ⟨b.symm.of_sub (h.2 j), ?_⟩
    simp only [sub_eq, x', y', single_eq, ite_eq_left] at e
    exact sub_right_inj.mp ((e.trans (dy j)).trans (sub_zero _).symm)

def Solves (t : Approximation L) : Prop := (∀ i, t.err i = 0) ∧ ∀ j, t.obstruction j = 0

lemma finish {n} (hn : n ≤ -1) {t : Approximation L} (h : SolvesToOrder t n)
    (k : ∀ m ≤ n, ProductChainMap.CohomologyBounds (matrix L) (degreeShift m + step)) :
    ∃ u, u.Solves ∧ t.AgreesToOrder u n := by
  obtain ⟨a, e, ao, an⟩ :=
    exists_approximations (fun j x => SolvesToOrder x j) (fun j x y => AgreesToOrder x y j)
    t h (fun j hj _ ht => improve (hj.trans hn) ht (k _ hj))
  choose x gx bx using fun i => exists_limit _ (fun m => ((a m).s i).grd) (fun m => (an m).1 i)
  choose y gy by' using fun j => exists_limit _ (fun m => ((a m).p j).gr) (fun m => (an m).2 j)
  let u : Approximation L :=
    ⟨fun i => ⟨x i, gx i, ((bx i 0).weaken (by omega)).of_sub (((a 0).s i).ord)⟩,
     fun j => ⟨y j, gy j, ((by' j 0).weaken (by omega)).of_sub (((a 0).p j).int),
       ((by' j 0).coeff_eq (by omega)).trans ((a 0).p j).head⟩⟩
  have v (m : ℕ) : (a m).AgreesToOrder u (n-m) := ⟨fun i => bx i m, fun j => by' j m⟩
  exact ⟨u, ⟨fun i => eq_zero_of_all_bounds n fun m =>
    (vary (v m) i).1.of_sub ((ao m).1 i), fun j => eq_zero_of_all_bounds n fun m =>
    ((L j).variation (v m).1 ((v m).2 j)).1.of_sub ((ao m).2 j)⟩, by simpa [e] using v 0⟩

lemma solve {L : J → Link N} (h : Function.Bijective (ProductChainMap.onProductCohomology
        (matrix L))) :
    ∃ t : Approximation L, t.Solves :=
  let ⟨u, k, _⟩ := finish le_rfl (ok (start L)) (fun _ _ => ProductChainMap.bounds_of_bijective h _)
  ⟨u, k⟩

namespace Solves

def twistedObject {t : Approximation L} (h : t.Solves) (i) : TwistedObject (N i).P :=
  ⟨(N i).x, t.s i, h.1 i⟩

def atCochainMap {t : Approximation L} (h : t.Solves) (a : LiftingProblem.CochainMap N M) :
    TwistedObject M.P :=
  ⟨M.x, a.act t.s, ext fun k => by
    rw [a.err, show (fun i => (t.s i).curvatureDefect _ k) = 0 by
      funext i; exact congrArg (fun z => z k) (h.1 i), map_zero]; rfl⟩

theorem edge {t : Approximation L} (h : t.Solves) (j) :
    ∃ x : cls false (h.atCochainMap (L j).src) (h.atCochainMap (M := ⟨_, _, (L j).y⟩) (L j).dst),
      Morita.Homogeneous 0 x ∧ specialize x = (L j).homSeries.cl _ (L j).closed := by
  let D := diff (h.atCochainMap (L j).src) (h.atCochainMap (M := ⟨_, _, (L j).y⟩) (L j).dst)
  exact ⟨(D.chain false).cl (D.pack (t.p j).gr (t.p j).int.allowedPole)
    (D.closed.mpr (h.2 j)), Cochain.cl_G _ _ (D.mem_pack _ _),
    Cochain.cl_congr _ (t.p j).head⟩

end Solves
end Approximation

lemma test_h (L : Link N) (a) :
    L.test.onCohomology a =
      (Morita.IndexedCategory.ofCategory L.A).mul (L.dst.linearPart.onCohomology a)
        (L.homSeries.cl _ L.closed) -
      (Morita.IndexedCategory.ofCategory L.A).mul (L.homSeries.cl _ L.closed)
        (L.src.linearPart.onCohomology a) :=
  congrArg₂ (· - ·)
    (right_h (L.A.comp _ _ _) L.gr L.closed (L.dst.linearPart.onCohomology a))
    (left_h (L.A.comp _ _ _) L.gr L.closed (L.src.linearPart.onCohomology a))

end LiftingProblem

open LiftingProblem
variable {A B : DG.DGCat} {P : Potential A} {Q : Potential B}

lemma PreservesPotential.pull {f : A ⟶ B} (hf : PreservesPotential P Q f) {i : A.Obj}
    {y : TwistedObject Q}
    {e : (Morita.IndexedCategory.ofCategory B).cohomHom (f.obj i) y.obj}
      (g : Morita.Homogeneous 0 e) (w : Morita.IsInvertible e)
    (ff : Function.Bijective (mapH (f.map i i))) :
    ∃ (α : TwistingCochain A i) (mc : α.curvatureDefect P = 0)
      (x : cls false (hf.give ⟨i, α, mc⟩) y), Morita.Homogeneous 0 x ∧ Morita.IsInvertible x ∧
        specialize x = e := by
  obtain ⟨u, gu, cu, rfl⟩ := Cochain.surj_G _ g
  let e := (B.homComplex _ _).cl _ cu
  let N : Unit → Node := fun _ => ⟨A, P, i⟩
  let L : Unit → Link N := fun _ =>
    ⟨B, Q, _, _, send () hf, fixed y, u, gu, cu⟩
  let H := fun a => -((Morita.IndexedCategory.ofCategory B).mul e (mapH (f.map i i) a))
  have hh : Function.Bijective H :=
    (neg_bijective).comp (((invh_iff _).mp w (f.obj i)).comp ff)
  have eq a : ProductChainMap.onProductCohomology (matrix L) a () = H (a ()) := by
    refine (test_h (L ()) a).trans ?_
    change (Morita.IndexedCategory.ofCategory B).mul 0 e - _ = _
    rw [map_zero, LinearMap.zero_apply, zero_sub]; rfl
  have b : Function.Bijective (ProductChainMap.onProductCohomology (matrix L)) := by
    refine ⟨fun a c h => funext fun | () => hh.1 ((eq a).symm.trans ((congrFun h ()).trans (eq c))), fun d => ?_⟩
    obtain ⟨a, ha⟩ := hh.2 (d ())
    exact ⟨fun _ => a, funext fun | () => (eq _).trans ha⟩
  obtain ⟨t, h⟩ := Approximation.solve b
  obtain ⟨x, gx, ex⟩ := h.edge ()
  exact ⟨t.s (), h.1 (), x, gx, conservative gx (ex.symm ▸ w), ex⟩

lemma TwistingCochain.first {i : A.Obj} (α : TwistingCochain A i) (P : Potential A) :
    α.curvatureDefect P (-1) = (A.homComplex i i).d (α.val (-1)) - P.val i := by
  have b := Bound.convolution (A.comp i i i).e α.ord α.ord
  rw [curvatureDefect, sub_eq, add_eq, b (by decide), add_zero, Potential.curvature, single_eq,
      ite_eq_left rfl]
  rfl

lemma TwistedObject.first (x : TwistedObject P) :
    (A.homComplex x.obj x.obj).d (x.cochain.val (-1)) = P.val x.obj := by
  rw [← sub_eq_zero, ← TwistingCochain.first, x.mc]; rfl

lemma TwistedObject.potential (x : TwistedObject P) : P.cls x.obj = 0 :=
  (Cochain.cl_eq0 _ _).mpr ⟨_, x.first⟩

lemma Potential.harvest {i : A.Obj} (h : P.cls i = 0)
    (van : ∀ n < -1, VanishesAt (A.homComplex i i) (degreeShift n + step + step)) :
    ∃ α : TwistingCochain A i, α.curvatureDefect P = 0 := by
  let N : Unit → Node := fun _ => ⟨A, P, i⟩
  let L : Empty → Link N := Empty.elim
  obtain ⟨u, gu, e⟩ := exists_primitive (r := step + degreeShift (-1)) (P.deg i) _ h
  let t : Approximation L := ⟨fun _ => ⟨_, homogeneous_single gu, bound_single ..⟩, fun j => j.elim⟩
  have ok : t.SolvesToOrder (-1-1) := by
    refine ⟨fun | () => bound_pred_iff.mpr ⟨(t.ok.1 _), ?_⟩, fun j => j.elim⟩
    rw [Approximation.err, TwistingCochain.first]
    change (A.homComplex i i).d (single _ u _) - P.val i = 0
    rw [single_eq, ite_eq_left rfl, e, sub_self]
  obtain ⟨t', w, _⟩ := Approximation.finish (by decide) ok (fun n hn =>
    ⟨fun _ g _ => funext fun a => van n (by omega) _ (g a),
     fun _ _ => ⟨0, funext fun j => j.elim⟩⟩)
  exact ⟨t'.s (), w.1 ()⟩

end

end OAI.CategoryTheory.BigradedDG.Curved
