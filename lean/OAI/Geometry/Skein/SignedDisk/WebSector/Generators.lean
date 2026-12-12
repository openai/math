import OAI.Geometry.Skein.SignedDisk.WebSector.DotSites
import OAI.Geometry.Skein.SignedDisk.WebSector.Specialization

/-!
Generating webs and their dot maps control the comparison of functors after specialization.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)
open TangleMovie TangleMovie.Foam
open SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.TwistedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData

section

/-! Dot rigidity at both fibers. -/

variable {a b : BoundaryDegree} {x y : Web a b}

abbrev webObject (x : Web a b) (r : Base) := (webModel a b).web r x

def matrixClass (r : Base) {p} {F : x.Matrix y} (h : IsPolynomialAt p F) :
    ((webModel a b).category r).homComplex x y := ofMatrix r h

lemma matrixClass_mul (r : Base) {z : Web a b} {p q} {F : y.Matrix z} {G : x.Matrix y}
    (u : IsPolynomialAt p F) (v : IsPolynomialAt q G) :
    matrixClass r u ⊚₀ matrixClass r v = matrixClass (x := x) (y := z) r (v.mul u) :=
      ofMatrix_mul _ _

lemma matrixClass_congr (r : Base) {p q} {F G : x.Matrix y}
    (u : IsPolynomialAt p F) (v : IsPolynomialAt q G) (e : p = q) (e' : F = G) :
    matrixClass r u = matrixClass r v := ofMatrix_congr _ _ e e'

lemma matrixClass_smul (r : Base) {p} {F : x.Matrix y} (u : IsPolynomialAt p F) (k : ℂ) :
    matrixClass (x := x) (y := y) r (u.smul k) = k • matrixClass r u := homClass_smul _ _ _

lemma PreservesPositive.survives {F : x.Matrix y} (h : PreservesPositive F) {p} (lt : p < 4)
    (u : IsPolynomialAt p F) (r : Base) : matrixClass r u ≠ 0 := by
  intro z
  cases r with
  | formal =>
    apply h.nonzero
    exact ((evaluate_ofMatrix _).symm.trans (congrArg evaluate z)).trans (map_zero _)
  | special =>
    have := h.nonneg ((homClass_special _).mp z)
    omega

namespace DotSite
variable {r : Base}
variable {ℓ : WebSector.Matching a b} {V : Type} [Fintype V]
variable (w : Components x.diagram ℓ.arc V)

abbrev WebHom (r : Base) (x y : Web a b) := ((webModel a b).category r).homComplex x y

def inclusion (r : Base) (p : Colors V) : WebHom r ℓ.web x :=
  matrixClass r (inDegree_turn ℓ.pairingEquiv w p)

def projection (r : Base) (p : Colors V) : WebHom r x ℓ.web :=
  matrixClass r (inDegree_transpose (inDegree_turn ℓ.pairingEquiv w (ThroughMatching.complement p)))

lemma layers (r : Base) :
    ∑ p, DotSite.inclusion w r p ⊚₀ projection w r p = CategoryTheory.TwistedComplex.unit _ _ := by
  let F (p : Colors V) := ThroughMatching.loopMatrix ℓ.web.diagram w p
  let G p := (F (ThroughMatching.complement p)).transpose
  have hm (p) : IsPolynomialAt 0 (F p * G p) := by
    rw [← show degree p + degree (ThroughMatching.complement p) =
        0 by rw [ThroughMatching.degree_complement, add_neg_cancel]]
    exact (inDegree_transpose (inDegree_turn ℓ.pairingEquiv ..)).mul
      (inDegree_turn ℓ.pairingEquiv ..)
  simp only [DotSite.inclusion, projection, matrixClass_mul]
  refine Eq.trans ?_ (homClass_sum (S := webModel a b) (x := x) (y := x) r _ hm (x.one_inDegree)
    (ThroughMatching.sum_loopMatrix ℓ.pairingEquiv w))
  refine Finset.sum_congr rfl fun p _ => ?_
  exact matrixClass_congr r _ (hm p) (by rw [ThroughMatching.degree_complement, add_neg_cancel]) rfl

lemma layer_ext (u v : WebHom r x y)
    (h : ∀ p, u ⊚₀ DotSite.inclusion w r p = v ⊚₀ DotSite.inclusion w r p) : u = v := by
  rw [← CategoryTheory.TwistedComplex.right u, ← CategoryTheory.TwistedComplex.right v,
      ← layers w r, map_sum, map_sum]
  set_option backward.isDefEq.respectTransparency false in simp only [← assoc, h]

lemma inclusion_toggleDot (n : DotSite x) (i : V)
    (h : ∀ t : x.BinaryColoring, n.read t = w.loop t i)
    (p : Colors V) (hp : p i = false) :
    matrixClass r n.inDegree ⊚₀ DotSite.inclusion w r p = DotSite.inclusion w r
      (toggleDot i p) := by
  unfold DotSite.inclusion
  rw [matrixClass_mul]
  exact matrixClass_congr _ _ _ (by simp [dotCount_toggleDot, hp, add_comm]) (dot_turn n w i h p)

lemma toggleDot_induction (P : Colors V → Prop) (zero : P (undotted V))
    (step : ∀ i p, p i = false → P p → P (toggleDot i p)) (p) : P p := by
  induction p using (measure (fun p : Colors V => (degree p - degree (undotted V)).toNat)).wf.induction with | h p ih
  by_cases h : p = undotted V
  · exact h.symm ▸ zero
  obtain ⟨i, e⟩ := Function.ne_iff.mp h
  change p i ≠ false at e
  have t : p i = true := by simpa using e
  rw [← toggleDot_toggleDot i p]
  apply step _ _ (by simp [toggleDot, t])
  apply ih
  change (degree _ - _).toNat < (degree p - _).toNat
  rw [dotCount_toggleDot, ite_eq_left t]
  have := LeastDegree.dotCount_lt h
  omega

lemma inclusion_low {u : WebHom r ℓ.web x} (h : Homogeneous (qDegree (degree (undotted V))) u) :
    ∃ k : ℂ, u = k • DotSite.inclusion w r (undotted V) := by
  obtain ⟨F, i, rfl⟩ := homClass_of_qDegree h
  let G := ThroughMatching.loopMatrix ℓ.web.diagram w (undotted V)
  have j := inDegree_turn ℓ.pairingEquiv w (undotted V)
  let c := ℓ.pairingEquiv.pairCoordinates w
  have bot : LeastDegree.minDegree c = degree (undotted V) := by
    simp [LeastDegree.minDegree, DiskBasis.degree, degree_undotted]
    omega
  have nz : G ≠ 0 := by
    have hu : G (positive x) (positive ℓ.web) ≠ 0 := by
      unfold G ThroughMatching.loopMatrix
      rw [Matrix.of_apply, ite_eq_left (by rfl)]
      exact monomial_ne_zero _ _
    intro e; apply hu; rw [e]; rfl
  obtain ⟨k, eq⟩ := LeastDegree.proportional c (bot.symm ▸ i) (bot.symm ▸ j) nz
  refine ⟨k, ?_⟩
  unfold DotSite.inclusion
  rw [← matrixClass_smul]
  exact matrixClass_congr _ i _ rfl eq

/-- Dot-centralizer rigidity. -/
theorem SeparatesColors.central {P : DotSite x → Prop} (rich : SeparatesColors P)
    {u : WebHom r x x} (h : Homogeneous 0 u)
    (comm : ∀ n : DotSite x, P n → u ⊚₀ matrixClass r n.inDegree = matrixClass r n.inDegree ⊚₀ u) :
    ∃ k : ℂ, u = k • CategoryTheory.TwistedComplex.unit _ _ := by
  obtain ⟨V, fin, ℓ, ⟨w⟩⟩ := Matching.resolve x
  let := Fintype.ofFinite V
  have hin : Homogeneous (qDegree (degree (undotted V))) (DotSite.inclusion w r (undotted V)) :=
    loc_ofMatrix _
  obtain ⟨k, eq⟩ :=
    inclusion_low w (u := u ⊚₀ _) (zero_add (qDegree (degree (undotted V))) ▸ homogeneous_mul h hin)
  refine ⟨k, layer_ext w _ _ (fun p => ?_)⟩
  erw [map_smul, LinearMap.smul_apply, CategoryTheory.TwistedComplex.left]
  induction p using toggleDot_induction with
  | zero => exact eq
  | step i p hp ih =>
    obtain ⟨n, Pn, ni⟩ := rich.circle w i
    erw [← inclusion_toggleDot w n i ni p hp, ← assoc, comm n Pn, assoc, ih, map_smul]

end DotSite

section

/-- Chain pure h=0. -/
def Concentrated (X : Cochain) : Prop := ∀ ⦃d : Degree⦄ ⦃x : X⦄, Homogeneous d x → d.1 ≠ 0 → x = 0

namespace Concentrated
variable {X Y : Cochain}

lemma d_eq_zero (h : Concentrated X) (x : X) : X.d x = 0 := by
  induction x using X.cx.toGrading.induction with
  | H d x v =>
    by_cases e : d.1 = 0
    · apply h (X.cx.d_mem v)
      simp [step, e]
    · rw [h v e, map_zero]
  | A => rw [map_add]; simp [*]

lemma cl_inj (h : Concentrated X) {x y : X} {dx : X.d x = 0} {dy : X.d y = 0}
    (e : X.cl x dx = X.cl y dy) : x = y := by
  obtain ⟨z, u⟩ := (X.cl_eq ..).mp e
  exact sub_eq_zero.mp (u.symm.trans (h.d_eq_zero _))

lemma vanishes (h : Concentrated X) {d : Degree} {x : Morita.Cohomology X}
    (g : Morita.Homogeneous d x) (nz : d.1 ≠ 0) :
    x = 0 := by
  obtain ⟨x, u, v, rfl⟩ := X.surj_G g
  cases h u nz
  exact X.cl_zero _

lemma tensor (h : Concentrated X) (k : Concentrated Y) :
    Concentrated (CategoryTheory.BigradedDG.tensor X Y) := by
  let L := (CategoryTheory.BigradedDG.tensor X Y).cx.toGrading
  intro d x hx nz
  rw [← L.mem_component.mp hx]
  clear hx
  refine Tensor.ind x (p := fun x => L.proj d x = 0) ?_ ?_
  · intro x y i j u v
    by_cases e : d = i+j
    · subst d
      by_cases a : i.1 = 0
      · rw [k v (by simpa [a] using nz), map_zero, map_zero]
      · rw [h u a, map_zero, LinearMap.zero_apply, map_zero]
    · rw [← L.mem_component.mp ((product X Y).deg u v), L.proj_orthogonal _ _ _ e]
  · intro x y a b; rw [map_add, a, b, add_zero]

end Concentrated

lemma reflect_loc {X Y : Cochain} (f : X →ₗ[ℂ] Y) (inj : Function.Injective f)
    (hf : ∀ ⦃i x⦄, Homogeneous i x → Homogeneous i (f x)) {d x} (g : Homogeneous d (f x)) :
      Homogeneous d x := by
  let L := X.cx.toGrading
  let M := Y.cx.toGrading
  apply L.mem_component.mpr
  apply inj
  refine Eq.trans ?_ (M.mem_component.mp g)
  clear g
  induction x using L.induction with
  | H i x v =>
    by_cases e : d = i
    · subst d; rw [L.mem_component.mp v, M.mem_component.mp (hf v)]
    · conv_lhs => rw [← L.mem_component.mp v, L.proj_orthogonal _ _ _ e, map_zero]
      rw [← M.mem_component.mp (hf v), M.proj_orthogonal _ _ _ e]
  | A => simp [*]

lemma local_of_degree {S : Morita.BundledCategory} {x y : S} {u : S.homComplex x y} {d}
    (h : Homogeneous d (inclusionMap u)) : Homogeneous d u :=
  reflect_loc inclusionMap inclusionMap_bij.1 (fun _ _ => homogeneous_inclusionMap) h

theorem concentrated_web {S : WebModel} {r : Base} (x y : S.Obj) :
    Concentrated ((S.complexes r).homComplex (S.web r x) (S.web r y)) := by
  intro d u h nz
  obtain ⟨u, rfl⟩ := inclusionMap_bij.2 u
  rcases exists_homClass (local_of_degree h) with rfl|⟨p,_,_,rfl,_⟩
  · exact map_zero _
  · exact absurd rfl nz

end

/-- Generator criterion of rigidity. -/
def ScalarCenter {S T : Morita.BundledCategory} (F : S ⥤₀ T) : Prop :=
  ∃ (I : Type) (g : I → S),
    S.Generates g ∧
    (∀ i j, Concentrated (S.homComplex (g i) (g j))) ∧
    (∀ i j, Concentrated (T.homComplex (F.obj (g i)) (F.obj (g j)))) ∧
    ∀ u : ∀ i, T.cohomology (F.obj (g i)) (F.obj (g i)),
      (∀ i, Morita.Homogeneous 0 (u i)) →
      (∀ i j (x : S.cohomology (g i) (g j)),
        u j ⋄ Morita.BundledCategory.StrictFunctor.mapCohomology F x = Morita.BundledCategory.StrictFunctor.mapCohomology F x ⋄ u i) →
      ∃ k : ℂ, ∀ i, u i = k • T.one _

abbrev WebComplexes (a b : BoundaryDegree) (r : Base) := (webModel a b).complexes r

variable {r : Base} {S T : Morita.BundledCategory}

/-- Identification on generators with webs. -/
structure GeneratingWebs (F : S ⥤₀ WebComplexes a b r) where
  Index : Type
  generator : Index → S
  web : Index → Web a b
  layout : ∀ i, ChainIso _ (webObject (web i) r) (F.obj (generator i))

namespace GeneratingWebs
variable {F : S ⥤₀ WebComplexes a b r} (A : GeneratingWebs F)

def InImage {i j : A.Index} {p} {m : (A.web i).Matrix (A.web j)} (h : IsPolynomialAt p m) : Prop :=
  ∃ u : S.homComplex (A.generator i) (A.generator j), Homogeneous (qDegree p) u ∧
    (A.layout j).val ⊚₀ inclusionMap (matrixClass r h) = map F u ⊚₀ (A.layout i).val

def LowDegreeLink (i j : A.Index) : Prop :=
  ∃ p < 4, ∃ (m : (A.web i).Matrix (A.web j)) (h : IsPolynomialAt p m), PreservesPositive m ∧
    A.InImage h

structure RigidityCriterion : Prop where
  generates : S.Generates A.generator
  concentrated : ∀ i j, Concentrated (S.homComplex (A.generator i) (A.generator j))
  separates : ∀ i, DotSite.SeparatesColors (fun n : DotSite (A.web i) => A.InImage n.inDegree)
  connected : ∀ i j, Relation.EqvGen A.LowDegreeLink i j

lemma concentrated_out (i j : A.Index) :
    Concentrated ((WebComplexes a b r).homComplex (F.obj (A.generator i))
        (F.obj (A.generator j))) := by
  intro d u h nz
  let p := A.layout i
  let q := A.layout j
  have h' := homogeneous_mul q.grInv (homogeneous_mul h p.gr)
  rw [add_zero, zero_add] at h'
  have eq := concentrated_web _ _ h' nz
  rw [← CategoryTheory.TwistedComplex.right u, ← p.val_inv, ← assoc, ← q.val_inv_assoc (u ⊚₀ p.val),
      eq]
  simp

variable {A}

lemma inImage_one (A : GeneratingWebs F) (i : A.Index) :
    A.InImage (i := i) (j := i) (A.web i).one_inDegree := by
  refine ⟨CategoryTheory.TwistedComplex.unit _ _, homogeneous_unit _ _, ?_⟩
  change (A.layout i).val ⊚₀ inclusionMap (CategoryTheory.TwistedComplex.unit _ _) = _
  erw [inclusionMap_unit, map_unit, CategoryTheory.TwistedComplex.left,
      CategoryTheory.TwistedComplex.right]

lemma InImage.rescale {i j : A.Index} {p q} {m n : (A.web i).Matrix (A.web j)}
    {h : IsPolynomialAt p m} {k : IsPolynomialAt q n} (hp : A.InImage h)
    (e : p = q) (u : ℂˣ) (eq : m = (u : ℂ) • n) : A.InImage k := by
  subst q m
  obtain ⟨v, g, z⟩ := hp
  refine ⟨(u : ℂ)⁻¹ • v, Submodule.smul_mem _ _ g, ?_⟩
  change _ ⊚₀ inclusionMap (matrixClass _ (k.smul _)) = _ at z
  rw [matrixClass_smul, map_smul, map_smul] at z
  rw [map_smul, map_smul, LinearMap.smul_apply, ← z, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]

open DotSite

lemma scalar_chain (cert : A.RigidityCriterion)
    (u : ∀ i, (WebComplexes a b r).homComplex (F.obj (A.generator i)) (F.obj (A.generator i)))
    (gr : ∀ i, Homogeneous 0 (u i))
    (comm : ∀ i j (v : S.homComplex (A.generator i) (A.generator j)), u j ⊚₀ map F v =
        map F v ⊚₀ u i) :
    ∃ k : ℂ, ∀ i, u i = k • CategoryTheory.TwistedComplex.unit _ _ := by
  have ex (i) : ∃ f : WebHom r (A.web i) (A.web i), Homogeneous 0 f ∧
      (A.layout i).val ⊚₀ inclusionMap f = u i ⊚₀ (A.layout i).val := by
    obtain ⟨f, h⟩ := inclusionMap_bij.2 ((A.layout i).inv ⊚₀ u i ⊚₀ (A.layout i).val)
    refine ⟨f, local_of_degree ?_, ?_⟩
    · rw [h]
      exact homogeneous_mul (A.layout i).grInv (homogeneous_mul (gr i) (A.layout i).gr)
    · rw [h, ChainIso.val_inv_assoc]
  choose f gf hf using ex
  have cm (i j : A.Index) {p} {m : (A.web i).Matrix (A.web j)} (h : IsPolynomialAt p m)
      (pay : A.InImage h) :
      f j ⊚₀ matrixClass r h = matrixClass r h ⊚₀ f i := by
    obtain ⟨v, _, eq⟩ := pay
    apply inclusionMap_bij.1
    erw [inclusionMap_mul, inclusionMap_mul]
    let t := A.layout j
    rw [← t.inv_val_assoc (inclusionMap (f j) ⊚₀ _), ← t.inv_val_assoc (_ ⊚₀ inclusionMap (f i))]
    apply congrArg
    dsimp only [t]
    rw [← assoc, hf, assoc, eq, ← assoc, comm, assoc, ← hf,
      ← assoc, ← eq, assoc]
  choose k hk using fun i => (cert.separates i).central (gf i)
    (fun n pn => cm i i n.inDegree pn)
  have agree i j (e : Relation.EqvGen A.LowDegreeLink i j) : k i = k j := by
    induction e with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel i j edge =>
      obtain ⟨p, lt, m, h, hit, pay⟩ := edge
      have eq := cm i j h pay
      erw [hk, hk, map_smul, LinearMap.smul_apply, CategoryTheory.TwistedComplex.left, map_smul,
          CategoryTheory.TwistedComplex.right] at eq
      apply sub_eq_zero.mp
      exact (smul_eq_zero.mp (show (k i-k j) • matrixClass r h = 0 by
        rw [sub_smul, eq, sub_self])).resolve_right (hit.survives lt h r)
  by_cases h : Nonempty A.Index
  · refine ⟨k h.some, fun i => ?_⟩
    erw [agree _ i (cert.connected ..), ← CategoryTheory.TwistedComplex.right (u i),
        ← (A.layout i).val_inv,
      ← assoc, ← hf, hk, map_smul, inclusionMap_unit, map_smul, CategoryTheory.TwistedComplex.right, map_smul, LinearMap.smul_apply]
  · exact ⟨0, fun i => (h ⟨i⟩).elim⟩

theorem RigidityCriterion.scalarCenter (cert : A.RigidityCriterion) : ScalarCenter F := by
  refine ⟨_, A.generator, cert.generates, cert.concentrated, A.concentrated_out, ?_⟩
  intro u gr comm
  choose w gw dw hw using fun i => Cochain.surj_G _ (gr i)
  have cm i j (v : S.homComplex (A.generator i) (A.generator j)) :
      w j ⊚₀ map F v = map F v ⊚₀ w i := by
    have dv := (cert.concentrated _ _).d_eq_zero v
    have eq := comm i j ((S.homComplex ..).cl v dv)
    rw [← hw, ← hw] at eq
    let X := (WebComplexes a b r).homComplex (F.obj (A.generator i)) (F.obj (A.generator j))
    have map_cl : Morita.BundledCategory.StrictFunctor.mapCohomology F ((S.homComplex ..).cl v dv) =
        X.cl (map F v) ((A.concentrated_out _ _).d_eq_zero _) := mapH_cl _ _
    rw [map_cl, Morita.IndexedCategory.mul, Morita.IndexedCategory.mul, Pairing.H_cl,
        Pairing.H_cl] at eq
    exact (A.concentrated_out _ _).cl_inj eq
  obtain ⟨k, hk⟩ := scalar_chain cert w gw cm
  refine ⟨k, fun i => ?_⟩
  rw [← hw]
  exact (Cochain.cl_congr _ (hk i)).trans (Cochain.cl_smul ..)

end GeneratingWebs

def DotRigid (F : S ⥤₀ WebComplexes a b r) : Prop := ∃ A : GeneratingWebs F, A.RigidityCriterion

theorem DotRigid.scalarCenter {F : S ⥤₀ WebComplexes a b r} (h : DotRigid F) : ScalarCenter F := by
  obtain ⟨_, p⟩ := h
  exact p.scalarCenter

open OAI.CategoryTheory.DGCat

theorem generates_box {I J : Type*} {g : I → S} {k : J → T}
    (u : S.Generates g) (v : T.Generates k) :
    (S.tensorProduct T).Generates (fun p : I × J => (g p.1, k p.2)) := by
  let l (y : T) : S ⥤₀ S.tensorProduct T :=
    DGFunctor.comp
      (DGFunctor.tensor (DGFunctor.id S.underlying.toCategory) (TensorUnit.point T.underlying.toCategory y))
      (DGFunctor.rightUnitorInv _)
  let h (x : S) : T ⥤₀ S.tensorProduct T :=
    DGFunctor.comp
      (DGFunctor.tensor (TensorUnit.point S.underlying.toCategory x) (DGFunctor.id T.underlying.toCategory))
      (DGFunctor.leftUnitorInv _)
  rintro M a ⟨x, y⟩
  exact v (M.resR (h x)) (fun j =>
    u (M.resR (l (k j))) (fun i => a (i, j)) x) y

lemma eqv_step_map {X Y : Type} {R : X → X → Prop} {Q : Y → Y → Prop}
    (f : X → Y) (h : ∀ i j, R i j → Q (f i) (f j))
    {i j} (e : Relation.EqvGen R i j) :
    Relation.EqvGen Q (f i) (f j) := by
  induction e with
  | rel => exact .rel _ _ (h _ _ ‹_›)
  | refl => exact .refl _
  | symm _ _ _ t => exact .symm _ _ t
  | trans _ _ _ _ _ t s => exact .trans _ _ _ t s

theorem matching_generates (a b : BoundaryDegree) (r : Base) :
    (WebComplexes a b r).Generates (fun ℓ : WebSector.Matching a b => webObject ℓ.web r) := by
  apply decomposition_generates (S := webModel a b) Matching.web
  intro x
  obtain ⟨V, fin, ℓ, ⟨w⟩⟩ := Matching.resolve x
  let := Fintype.ofFinite V
  exact ⟨{
    Part := Colors V
    summand := fun _ => ℓ
    inclusion := fun p => ThroughMatching.loopMatrix _ w p
    projection := fun p => (ThroughMatching.loopMatrix _ w (ThroughMatching.complement p)).transpose
    degree := fun p => ⟨_, inDegree_turn ℓ.pairingEquiv w p, by
      have h := inDegree_transpose (inDegree_turn ℓ.pairingEquiv w (ThroughMatching.complement p))
      rw [ThroughMatching.degree_complement] at h
      exact h⟩
    total := ThroughMatching.sum_loopMatrix ℓ.pairingEquiv w
  }⟩

abbrev idle (S : Morita.BundledCategory) : S ⥤₀ S := DGFunctor.id _

theorem DotRigid.id (a b : BoundaryDegree) (r : Base) : DotRigid (idle (WebComplexes a b r)) := by
  let A : GeneratingWebs (idle (WebComplexes a b r)) := {
    Index := WebSector.Matching a b
    generator := fun ℓ => webObject ℓ.web r
    web := Matching.web
    layout := fun _ => .refl _ _
  }
  have pay (i j : A.Index) {p} {m : (A.web i).Matrix (A.web j)} (h : IsPolynomialAt p m) :
      A.InImage h := by
    refine ⟨inclusionMap (matrixClass r h), homogeneous_inclusionMap (loc_ofMatrix _), ?_⟩
    change CategoryTheory.TwistedComplex.unit _ _ ⊚₀ _ =
      inclusionMap _ ⊚₀ CategoryTheory.TwistedComplex.unit _ _
    rw [CategoryTheory.TwistedComplex.left, CategoryTheory.TwistedComplex.right]
  refine ⟨A, matching_generates a b r, fun _ _ => concentrated_web _ _, ?_, ?_⟩
  · intro i s t w read
    exact DotSite.separatesColors _ _ w (fun n _ => read n (pay _ _ _))
  · intro i j
    refine eqv_step_map (fun i : WebSector.Matching a b => (i : A.Index)) ?_
      (Matching.adjacent_connected i j)
    rintro u v ⟨p, bnd, m, h, g⟩
    exact ⟨p, by omega, m, h, g, pay _ _ _⟩

abbrev unitCategory : OAI.CategoryTheory.BigradedDG.Morita.BundledCategory := ⟨Unit, Morita.scalarAlgebra⟩

abbrev throughFunctor (a : BoundaryDegree) (r : Base) : unitCategory ⥤₀ WebComplexes a a r :=
  TensorUnit.point (WebComplexes a a r).underlying.toCategory (webObject (WebSector.through a) r)

theorem DotRigid.throughFunctor (a : BoundaryDegree) (r : Base) :
    DotRigid (throughFunctor a r) := by
  refine ⟨{
    Index := Unit
    generator := fun _ => ()
    web := fun _ => WebSector.through a
    layout := fun _ => .refl _ _
  }, ?_, ?_, ?_, ?_⟩
  · rintro M h ⟨⟩; exact h ()
  · intro i j d x g nz
    exact TensorUnit.eq_zero_of_degree_ne_zero (by rintro rfl; exact nz rfl) g
  · exact fun _ _ _ h _ => through_ext h
  · rintro ⟨⟩ ⟨⟩; exact .refl _

end

/-! Rigidity for disk layouts. -/
variable {a b c d s t : BoundaryDegree} {S T : Morita.BundledCategory} {r : Base}
variable {F : S ⥤₀ WebComplexes a b r} {G : T ⥤₀ WebComplexes c d r}
variable (B : BinaryOp (webModel a b) (webModel c d) (webModel s t))

abbrev BinaryOp.composePair
    (F : S ⥤₀ WebComplexes a b r) (G : T ⥤₀ WebComplexes c d r) :
    S.tensorProduct T ⥤₀ WebComplexes s t r :=
  comp (B.onComplexes r) (tensorFunctor F G)

lemma BinaryOp.composePair_map {i i' : S} {j j' : T} (f : S.homComplex i i')
    (g : T.homComplex j j') :
    map (B.composePair F G) (f ⊗₀ g) = map (B.onComplexes r) (map F f ⊗₀ map G g) :=
  congrArg (map (B.onComplexes r)) (map_tensorFunctor ..)

namespace GeneratingWebs

variable (L : GeneratingWebs F) (R : GeneratingWebs G)

def composePair : GeneratingWebs (B.composePair F G) where
  Index := L.Index × R.Index
  generator v := (L.generator v.1, R.generator v.2)
  web v := B.obj (L.web v.1) (R.web v.2)
  layout v := (componentIso₂ (B.gradedCategory r) _ _).trans <|
    ChainIso.map (B.onComplexes r) ((L.layout v.1).outer (R.layout v.2))

lemma relay_inImage {x x' : Web a b} {y y' : Web c d}
    {p q} {m : x.Matrix x'} {n : y.Matrix y'}
    (u : IsPolynomialAt p m) (v : IsPolynomialAt q n) :
    (componentIso₂ (B.gradedCategory r) x' y').val ⊚₀ inclusionMap (matrixClass r (x := B.obj x y)
        (y := B.obj x' y') (B.inDegree u v)) =
      map (B.onComplexes r) (inclusionMap (matrixClass r u) ⊗₀ inclusionMap (matrixClass r v)) ⊚₀
        (componentIso₂ (B.gradedCategory r) x y).val := by
  have e : map (B.gradedCategory r) (matrixClass r u ⊗₀ matrixClass r v) =
      matrixClass r (x := B.obj x y) (y := B.obj x' y') (B.inDegree u v) := B.onHom_ofMatrix _ _
  rw [← e]
  exact componentIso₂_map (B.gradedCategory r) (matrixClass r u) (matrixClass r v)

private lemma glue {U : Morita.BundledCategory} (H : S.tensorProduct T ⥤₀ U)
    {a a' x x' : S} {b b' y y' : T} {c c' : U}
    (l : ChainIso S a x) (l' : ChainIso S a' x')
    (r : ChainIso T b y) (r' : ChainIso T b' y')
    (u : U.homComplex c (H.obj (a, b))) (v : U.homComplex c' (H.obj (a', b')))
    (A : S.homComplex a a') (B : T.homComplex b b') (X : S.homComplex x x') (Y : T.homComplex y y')
    (C : U.homComplex c c') (Z : U.homComplex (H.obj (x, y)) (H.obj (x', y'))) {p q : Degree}
    (ga : Homogeneous p A) (gy : Homogeneous q Y)
    (e : l'.val ⊚₀ A = X ⊚₀ l.val)
    (f : r'.val ⊚₀ B = Y ⊚₀ r.val)
    (g : v ⊚₀ C = map H (A ⊗₀ B) ⊚₀ u)
    (h : Z = map H (X ⊗₀ Y)) :
    (map H (l'.val ⊗₀ r'.val) ⊚₀ v) ⊚₀ C =
      Z ⊚₀ (map H (l.val ⊗₀ r.val) ⊚₀ u) := by
  rw [assoc, g, h, ← assoc, ← map_mul,
    mul_tensor r'.gr ga, zero_koszulSign, one_smul, e, f]
  conv_rhs =>
    rw [← assoc, ← map_mul, mul_tensor gy l.gr, koszulSign_zero, one_smul]

private lemma loc_square' {i j : S} {k l : T} {p q}
    {f : S.homComplex i j} {g : T.homComplex k l} (hf : Homogeneous (qDegree p) f)
      (hg : Homogeneous (qDegree q) g) :
    Homogeneous (qDegree (p+q)) (f ⊗₀ g) :=
  (qDegree_add p q).symm ▸ CategoryTheory.TwistedComplex.homogeneous_tensor hf hg

lemma inImage_composePair {i i' : L.Index} {j j' : R.Index}
    {p q} {m : (L.web i).Matrix (L.web i')}
    {n : (R.web j).Matrix (R.web j')} {u : IsPolynomialAt p m} {v : IsPolynomialAt q n}
    (h : L.InImage u) (k : R.InImage v) :
    (composePair B L R).InImage (i := (i, j)) (j := (i', j')) (B.inDegree u v) := by
  obtain ⟨f, lf, ef⟩ := h
  obtain ⟨g, lg, eg⟩ := k
  refine ⟨f ⊗₀ g, loc_square' lf lg, ?_⟩
  exact glue (B.onComplexes r) (L.layout i) (L.layout i') (R.layout j) (R.layout j')
    (componentIso₂ (B.gradedCategory r) (L.web i) (R.web j)).val
    (componentIso₂ (B.gradedCategory r) (L.web i') (R.web j')).val
    (inclusionMap (matrixClass r u)) (inclusionMap (matrixClass r v)) (map F f) (map G g)
    _ (map (B.composePair F G) (f ⊗₀ g))
    (homogeneous_inclusionMap (loc_ofMatrix (S := webModel a b) (x := L.web i) (y := L.web i') u))
    (homogeneous_map G lg) ef eg (relay_inImage B u v)
    (B.composePair_map f g)

lemma lowDegreeLink_pair (P : Restrictions B) {i i' : L.Index} {j j' : R.Index}
    {p q} {m : (L.web i).Matrix (L.web i')}
    {n : (R.web j).Matrix (R.web j')} {u : IsPolynomialAt p m} {v : IsPolynomialAt q n}
    (lt : p+q < 4)
    (gm : PreservesPositive m) (gn : PreservesPositive n) (h : L.InImage u) (k : R.InImage v) :
    (composePair B L R).LowDegreeLink (i, j) (i', j') :=
  ⟨_, lt, _, _, P.preservesPositive gm gn p q, inImage_composePair B L R h k⟩

theorem rigidityCriterion_composePair (P : Restrictions B) (h : L.RigidityCriterion)
    (k : R.RigidityCriterion) :
    (composePair B L R).RigidityCriterion := by
  refine ⟨generates_box h.generates k.generates, fun i j => (h.concentrated i.1 j.1).tensor
      (k.concentrated i.2 j.2),
    ?_, ?_⟩
  · rintro ⟨i, j⟩
    refine P.separatesColors (h.separates i) (k.separates j) ?_ ?_
    · intro n hn
      obtain ⟨u, e⟩ := P.dot_l (y := R.web j) n
      exact (inImage_composePair B L R hn (R.inImage_one j)).rescale rfl u e
    · intro n hn
      obtain ⟨u, e⟩ := P.dot_r (x := L.web i) n
      exact (inImage_composePair B L R (L.inImage_one i) hn).rescale rfl u e
  · rintro ⟨i, j⟩ ⟨i', j'⟩
    refine .trans _ (i', j) _ (eqv_step_map (fun s => (s, j)) ?_ (h.connected i i'))
      (eqv_step_map (fun t => (i', t)) ?_ (k.connected j j'))
    · rintro x y ⟨p, lt, m, h, g, t⟩
      exact lowDegreeLink_pair B L R P (by omega) g (.one _) t (R.inImage_one j)
    · rintro x y ⟨p, lt, m, h, g, t⟩
      exact lowDegreeLink_pair B L R P (by omega) (.one _) g (L.inImage_one i') t

end GeneratingWebs

theorem DotRigid.composePair (P : Restrictions B) (f : DotRigid F) (g : DotRigid G) :
    DotRigid (B.composePair F G) := by
  obtain ⟨L, h⟩ := f
  obtain ⟨R, k⟩ := g
  exact ⟨_, GeneratingWebs.rigidityCriterion_composePair B L R P h k⟩

theorem DotRigid.beside (l : s = a+c) (r : t = b+d) (f : DotRigid F) (g : DotRigid G) :
    DotRigid ((beside l r).composePair F G) :=
  DotRigid.composePair _ (restrictionsY ..) f g

open OAI.CategoryTheory.DGCat

theorem dotRigid_print (P : Restrictions B) (r : Base) : DotRigid (B.onComplexes r) := by
  have h := DotRigid.composePair B P (DotRigid.id a b r) (DotRigid.id c d r)
  unfold BinaryOp.composePair at h
  have e : tensorFunctor (idle (WebComplexes a b r)) (idle (WebComplexes c d r)) = idle _ :=
    DGFunctor.tensor_id ..
  rw [e] at h
  exact h

variable (P : T ⥤₀ S) (Q : S ⥤₀ T)

private lemma map_inj (h : comp Q P = idle T)
    {i j : T} : Function.Injective (map P (x := i) (y := j)) := by
  intro u v e
  have s : map (comp Q P) u = map (comp Q P) v :=
    congrArg (map Q) e
  rw [h] at s
  exact s

private lemma concentrated_pull (h : comp Q P = idle T) (k : comp P Q = idle S)
    {i j : S} (a : Concentrated (S.homComplex i j)) :
    Concentrated (T.homComplex (Q.obj i) (Q.obj j)) := by
  intro d u hu nz
  apply map_inj P Q h
  rw [map_zero]
  have b : Concentrated (S.homComplex ((comp P Q).obj i) ((comp P Q).obj j)) :=
    k.symm ▸ (show Concentrated (S.homComplex ((idle S).obj i) ((idle S).obj j)) from a)
  exact b (homogeneous_map P hu) nz

private lemma dotRigid_reduction (h : comp Q P = idle T) (k : comp P Q = idle S)
    (G : T ⥤₀ WebComplexes a b r) (f : DotRigid (comp G Q)) :
    DotRigid G := by
  obtain ⟨A, w⟩ := f
  let B : GeneratingWebs G := {
    Index := A.Index
    generator := fun i => Q.obj (A.generator i)
    web := A.web
    layout := A.layout
  }
  have lift (i j : A.Index) {p} {m : (A.web i).Matrix (A.web j)}
      (o : IsPolynomialAt p m) (t : A.InImage o) : B.InImage (i := i) (j := j) o := by
    obtain ⟨u, hu, eq⟩ := t
    exact ⟨map Q u, homogeneous_map _ hu, eq⟩
  refine ⟨B, ?_, fun i j => concentrated_pull P Q h k (w.concentrated i j), ?_, ?_⟩
  · intro M v x
    have eq : Q.obj (P.obj x) = x := congrArg (fun f => f.obj x) h
    rw [← eq]
    exact w.generates (M.resR Q) v (P.obj x)
  · intro i x y west read
    exact w.separates i _ _ west (fun n u => read n (lift _ _ _ u))
  · intro i j
    refine eqv_step_map id ?_ (w.connected i j)
    rintro x y ⟨p, lt, m, o, g, u⟩
    exact ⟨p, lt, m, o, g, lift _ _ _ u⟩

theorem DotRigid.pre_iso (h : comp Q P = idle T) (k : comp P Q = idle S)
    (f : DotRigid F) : DotRigid (comp F P) :=
  dotRigid_reduction P Q h k _ (by
    change DotRigid (comp F (comp P Q))
    rw [k]
    exact f)

end

end OAI.Geometry.Skein.SignedDisk.WebSector
