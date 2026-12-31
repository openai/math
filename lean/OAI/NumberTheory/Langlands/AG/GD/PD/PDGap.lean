module

public import OAI.NumberTheory.Langlands.AG.GD.Crystal
import OAI.NumberTheory.Langlands.AG.Trivial

/-!
# Collision control by an affine line

To norm a relatively nonvanishing section of a line pulled to a proper space,
we want to multiply *distinct values*, and for this we need that collisions
can be avoided. We find a fiber such that:

* the closure of a pairwise-distinct locus, over this fiber, stays distinct;
* and values have bounded cardinality on that fiber.

Work over a suitable affine open; on the relative square consider
1 minus ratio of sections. Properness and avoidance of 1 give a polynomial
constraint. Apply it away from zero, then use closure; choose a fiber with
constant coefficient nonzero.

Main conclusion: `gap_tile`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function _root_.CategoryTheory Space QC

set_option autoImplicit false

namespace PD

open Langlands

namespace Gap

open Polynomial

/-- In a relative affine line, if the part in question excludes zero
and its closure is not everything, find an equation with constant
nonvanishing somewhere on the base. -/
private lemma avoid {A : Type} [CommRing A] (D : Set (PrimeSpectrum A[X]))
    (h : ∀ y ∈ D, X ∉ y.asIdeal) {z} (hz : z ∉ closure D) :
    ∃ (p : A[X]) (x : PrimeSpectrum A),
      p.coeff 0 ∉ x.asIdeal ∧ ∀ y ∈ closure D, p ∈ y.asIdeal := by
  let S : Set A[X] := {p | p ∉ z.asIdeal ∧ ∀ y ∈ D, p ∈ y.asIdeal}
  have n : S.Nonempty := by
    obtain ⟨_,⟨p,rfl⟩,a,b⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      hz isClosed_closure.isOpen_compl
    exact ⟨p,a,fun y hy => by_contra fun e => b e (subset_closure hy)⟩
  obtain ⟨p,⟨a,b⟩,m⟩ := (InvImage.wf degree wellFounded_lt).has_min S n
  have c : closure D ⊆ (PrimeSpectrum.basicOpen p : Set _)ᶜ :=
    closure_minimal (fun y hy e => e (b y hy))
      (PrimeSpectrum.basicOpen p).2.isClosed_compl
  suffices ∃ x : PrimeSpectrum A, p.coeff 0 ∉ x.asIdeal from
    ⟨p, this.choose, this.choose_spec, fun _ hy => by_contra (c hy)⟩
  by_contra! r
  have e (y : PrimeSpectrum A[X]) : X * p.divX ∈ y.asIdeal ↔ p ∈ y.asIdeal := by
    have t : C (p.coeff 0) ∈ y.asIdeal := r (PrimeSpectrum.comap C y)
    rw [← y.asIdeal.add_mem_iff_left t, X_mul_divX_add]
  exact m p.divX ⟨fun d => a ((e z).mp (Ideal.mul_mem_left _ _ d)), fun y hy =>
    (y.isPrime.mem_or_mem ((e y).mpr (b y hy))).resolve_left (h y hy)⟩
    (degree_divX_lt (by rintro rfl; exact a (Ideal.zero_mem _)))

variable {k : Type} [Field k] {Y : Space k} {A : CommAlgCat.{0} k}
    (f : Y ⟶ Spec A) (u : (unit Y).Sec)

private abbrev Aff (A : CommAlgCat.{0} k) := CommAlgCat.of k A[X]

private def graph : Y ⟶ Spec (Aff A) where
  app y := CommAlgCat.ofHom (eval₂AlgHom (f.app y).hom (u.eval y) (fun _ => .all ..))
  naturality {B B'} φ y := by
    change (_ : Aff A ⟶ B') = _
    rw [f.naturality, ← u.naturality φ rfl]
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro p
    exact (hom_eval₂ p (f.app y).hom.toRingHom φ.hom.toRingHom (u.eval y)).symm

private lemma graph_closed (h : UniversallyClosed f) : UniversallyClosed (graph f u) := by
  let i : A ⟶ Aff A := CommAlgCat.ofHom CAlgHom
  have e : graph f u ≫ Spec.map i = f := by
    ext B y
    change (_ : A ⟶ B) = _
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    exact eval₂_C (x := (u.eval y : B)) (f := (f.app y).hom.toRingHom)
  exact UniversallyClosed.of_comp (by rwa [e]) (separated (Spec.map i))

private def pts : Y.Pt → PrimeSpectrum A[X] := (ptSpec _) ∘ ptMap (graph f u)

variable {K : Type} [Field K] [Algebra k K]

private lemma test (y : Y (CommAlgCat.of k K)) (p : A[X]) :
    p ∈ (pts f u (point y ⊥)).asIdeal ↔
    p.eval₂ (f.app y).hom.toRingHom (u.eval y) = (0 : K) := Iff.rfl

private lemma miss (a : (Spec A).Pt)
    (h : ∀ {L : Type} [Field L] [Algebra k L] (y : Y (CommAlgCat.of k L)), (u.eval y : L) ≠ 1) :
    ∃ z, z ∉ range (pts f u) := by
  refine ⟨PrimeSpectrum.comap (evalRingHom (1 : A)) (ptSpec _ a), ?_⟩
  rintro ⟨y,e⟩
  induction y using Pt.inductionField
  rename_i y
  have t : X - C 1 ∈ (pts f u (point y ⊥)).asIdeal := by
    rw [e]
    simp
  rw [test, eval₂_sub, eval₂_X, eval₂_C, map_one, sub_eq_zero] at t
  exact h y t

/-- A relative regular function avoiding 1, on a proper space over
a nonempty affine, on some fiber: its nonzero locus specializes
without becoming zero; it takes boundedly many values. -/
lemma scalar (c : UniversallyClosed f) (a : (Spec A).Pt) (D : Set Y.Pt)
    (m : ∀ {L : Type} [Field L] [Algebra k L] (y : Y (CommAlgCat.of k L)), (u.eval y : L) ≠ 1)
    (d : ∀ {L : Type} [Field L] [Algebra k L] (y : Y (CommAlgCat.of k L)),
      point y ⊥ ∈ D ↔ (u.eval y : L) ≠ 0) :
    ∃ x, ∃ n : ℕ,
      (∀ y ∈ closure D, ptMap f y = x → y ∈ D) ∧
      ∀ {L : Type} [Field L] [Algebra k L] (z : Spec A (CommAlgCat.of k L)),
        point z ⊥ = x → ∀ r (ys : Fin r → _), (∀ i, f.app (ys i) = z) →
        Injective (fun i => (u.eval (ys i) : L)) → r ≤ n := by
  obtain ⟨z,hz⟩ := miss f u a m
  have t : IsClosed (range (pts f u)) :=
    ((ptSpec _).isClosedMap.comp (graph_closed f u c).isClosedMap).isClosed_range
  have b : z ∉ closure (pts f u '' D) :=
    fun e => hz (closure_minimal (image_subset_range ..) t e)
  obtain ⟨p,x,h,l⟩ := avoid _ (by
    rintro _ ⟨y,i,rfl⟩
    induction y using Pt.inductionField
    rw [test, eval₂_X]
    exact (d _).mp i) b
  have maps := (mapsTo_image (pts f u) D).closure ((ptSpec _).continuous.comp (continuous_ptMap _))
  refine ⟨(ptSpec _).symm x,p.natDegree + 1,?_,?_⟩
  · intro y i e
    induction y using Pt.inductionField
    rename_i y
    rw [d]
    intro v
    have root := (test f u y p).mp (l _ (maps i))
    rw [v, eval₂_at_zero] at root
    rw [ptMap_point, ← (ptSpec _).injective.eq_iff, Homeomorph.apply_symm_apply] at e
    apply h
    rw [← e]
    exact root
  · intro L _ _ z e r ys g j
    let φ : A →+* L := z.hom.toRingHom
    have q : Polynomial.map φ p ≠ 0 := by
      intro eq
      rw [← (ptSpec _).injective.eq_iff, Homeomorph.apply_symm_apply] at e
      apply h
      rw [← e]
      change φ (p.coeff 0) = 0
      rw [← coeff_map, eq, coeff_zero]
    by_contra! many
    apply mul_ne_zero q X_ne_zero
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ j ?_ ?_
    · intro i
      rw [eval_mul, eval_X, mul_eq_zero, ← eval₂_eq_eval_map]
      by_cases v : (u.eval (ys i) : L) = 0
      · exact .inr v
      left
      have root := (test f u (ys i) p).mp
        (l _ (maps (subset_closure ((d _).mpr v))))
      rw [g] at root
      exact root
    · rw [Fintype.card_fin, natDegree_mul q X_ne_zero, natDegree_X]
      exact (Nat.add_le_add_right natDegree_map_le _).trans_lt many

end Gap

variable {k : Type} [Field k] {X Y Z : Space k} {A : CommAlgCat.{0} k}
    {G : GD X} {f : Y ⟶ X} (L : ELine G)

open Crystal

private lemma divide {t : Sections f L} (s : Sections f L) (j : Z ⟶ Y)
    (h : range (ptMap j) ⊆ t.nonvanishing) :
    ∃ u : (unit Z).Sec, ∀ {B : CommAlgCat.{0} k} (z : Z B) {x} (e : f.app (j.app z) = x),
      (u.eval z : B) • t.evalOver (j.app z) e =
        t.evalOver (j.app z) e - s.evalOver (j.app z) e := by
  have e : (t.pull j).nonvanishing = univ := by
    rw [t.nonvanishing_pull (L.isLine.isBundle.pull f)]
    exact preimage_eq_univ_iff.mpr h
  let g := (t.pull j).hom
  have : IsIso g := Sec.isIso_hom_of_univ (L := (L.val.pull f).pull j) _ e
  let r := (t-s).pull j
  let u := r.map (CategoryTheory.inv g)
  have eq : u.map g = r := by
    unfold u
    rw [← Sec.map_comp, IsIso.inv_hom_id, Sec.map_id]
  refine ⟨u, fun z x hx => ?_⟩
  cases hx
  exact congrArg (·.eval z) eq

private lemma pair (s t : Sections f L)
    {i : Spec A ⟶ X} (o : OpenImm i) (a : (Spec A).Pt) (c : UniversallyClosed f)
    (h : ptMap f ⁻¹' range (ptMap i) ⊆ s.nonvanishing ∩ t.nonvanishing) :
    ∃ x, ∃ n : ℕ,
      (∀ y ∈ closure (t-s).nonvanishing, ptMap f y = x → y ∈ (t-s).nonvanishing) ∧
      ∀ {K : Type} [Field K] [Algebra k K] (z : X (CommAlgCat.of k K)),
        point z ⊥ = x → ∀ r (ys : Fin r → _) (e : ∀ b, f.app (ys b) = z),
        (∀ b d, t.evalOver _ (e b) = t.evalOver _ (e d)) →
        Injective (fun b => s.evalOver _ (e b)) → r ≤ n := by
  let j := pb.fst f i
  have sq := pb.isPullback f i
  have m (p) : ptMap j p ∈ s.nonvanishing ∩ t.nonvanishing :=
    h ⟨ptMap (pb.snd f i) p, by rw [← ptMap_comp, ← sq.w, ptMap_comp]⟩
  obtain ⟨u,e⟩ := divide L s j (t := t) (by rintro _ ⟨p,rfl⟩; exact (m p).2)
  have d {B} (z : pb f i B) :
      (u.eval z : B) • t.eval (j.app z) = (t-s).eval (j.app z) := e z rfl
  obtain ⟨x,n,g,b⟩ := Gap.scalar _ u (c.pb_snd i) a (ptMap j ⁻¹' (t-s).nonvanishing) (by
    intro K _ _ z w
    have l := (m (point z ⊥)).1
    have v := d z
    change (u.eval z : CommAlgCat.of k K) = 1 at w
    rw [w, one_smul, Sec.eval_sub] at v
    rw [ptMap_point, Sec.nonvanishing_field] at l
    exact l (by simpa using v.symm)) (by
    intro K _ _ z
    have l := (m (point z ⊥)).2
    rw [ptMap_point, Sec.nonvanishing_field] at l
    rw [mem_preimage, ptMap_point, Sec.nonvanishing_field, ← d, ne_eq, smul_eq_zero]
    exact not_congr (or_iff_left l))
  refine ⟨ptMap i x,n,?_,?_⟩
  · intro y m p
    obtain ⟨z,rfl,w⟩ := sq.exists_pt _ _ p
    exact g z ((o.pb_fst f).isOpenMap.preimage_closure_subset_closure_preimage m) w
  · intro K _ _ z p r ys v ht hs
    obtain ⟨w,l⟩ := o.exists_lift_point z
      (fun q => ⟨x, p.symm.trans (congrArg _ (Subsingleton.elim ..))⟩)
    let zs (i) : pb f _ (CommAlgCat.of k K) := ⟨(ys i, w), (v i).trans l.symm⟩
    refine b w (o.injective (by rw [ptMap_point,l,p])) r zs (fun _ => rfl) ?_
    have q (i) : s.evalOver _ (v i) =
        t.evalOver _ (v i) - (u.eval (zs i) : CommAlgCat.of k K) • t.evalOver _ (v i) :=
      (sub_sub_cancel _ _).symm.trans (congrArg (_ - ·) (e (zs i) (v i)).symm)
    intro i j hij
    change u.eval (zs i) = u.eval (zs j) at hij
    exact hs (by beta_reduce; rw [q, q, hij, ht i j])

variable (s : Sections f L)

section
variable {g : Z ⟶ X} {i j : Z ⟶ Y} (e : i ≫ f = g) (d : j ≫ f = g)

def apart : Set Z.Pt :=
  (Sec.along _ _ e s - Sec.along _ _ d s).nonvanishing

lemma apart_test {K : Type} [Field K] [Algebra k K] (z : Z (CommAlgCat.of k K))
    {x} (b : g.app z = x) :
    point z ⊥ ∈ apart L s e d ↔
      s.evalOver (i.app z) ((congrArg (·.app z) e).trans b) ≠
      s.evalOver (j.app z) ((congrArg (·.app z) d).trans b) := by
  cases b
  rw [apart, Sec.nonvanishing_field, Sec.eval_sub, sub_ne_zero, Sec.eval_along, Sec.eval_along]
  rfl

end

/-- Over x: a bound on distinct values, and noncollision on specialization
for distinct pairs. -/
structure GapAt (L : ELine G) (s : Sections f L) (x : X.Pt) (n : ℕ) : Prop where
  apart_closed {Z : Space k} {g : Z ⟶ X} {i j : Z ⟶ Y} (e : i ≫ f = g) (d : j ≫ f = g) :
    ∀ z ∈ closure (apart L s e d), ptMap g z = x → z ∈ apart L s e d
  bound {K : Type} [Field K] [Algebra k K] {z : X (CommAlgCat.of k K)} (p : point z ⊥ = x)
    {r} (ys : Fin r → _) (e : ∀ i, f.app (ys i) = z) :
    Injective (fun i => s.evalOver _ (e i)) → r ≤ n

private lemma along_preimage (U : Set X.Pt) (h : ptMap f ⁻¹' U ⊆ s.nonvanishing)
    {g : Z ⟶ X} {i : Z ⟶ Y} (e : i ≫ f = g) :
    ptMap g ⁻¹' U ⊆ (Sec.along _ _ e s).nonvanishing := by
  cases e
  change _ ⊆ (s.pull i).nonvanishing
  rw [s.nonvanishing_pull (L.isLine.isBundle.pull f)]
  intro z m
  rw [mem_preimage,ptMap_comp] at m
  exact h m

set_option backward.isDefEq.respectTransparency.types false in
lemma gap {i : Spec A ⟶ X} (o : OpenImm i) (a : (Spec A).Pt) (c : UniversallyClosed f)
    (h : ptMap f ⁻¹' range (ptMap i) ⊆ s.nonvanishing) :
    ∃ x n, GapAt L s x n := by
  have e := (pb.isPullback f f).w
  obtain ⟨x,n,m,b⟩ := pair L (Sec.along _ _ rfl s) (Sec.along _ _ e s)
    o a ((c.pb_snd f).comp c)
    (subset_inter (along_preimage L s _ h _) (along_preimage L s _ h _))
  refine ⟨x,n,?_,?_⟩
  · intro Z g i j d r
    let v := pb.lift i j (d.trans r.symm)
    have w : v ≫ pb.snd f f ≫ f = g := r
    have l : apart L s d r = ptMap v ⁻¹' apart L s e rfl := by
      ext z
      induction z using Pt.inductionField
      rename_i z
      rw [mem_preimage, ptMap_point, apart_test L s d r z rfl,
        apart_test L s e rfl (v.app z) (x := g.app z) (congrArg (·.app z) w)]
      rfl
    rw [l]
    intro z k p
    exact m _ (((mapsTo_preimage _ _).closure (continuous_ptMap _)) k)
      (by rw [← ptMap_comp,w,p])
  · intro K _ _ z p r ys d j
    rcases r.eq_zero_or_pos with rfl | hr
    · exact Nat.zero_le _
    let o : Fin r := ⟨0,hr⟩
    refine b z p r (fun i => ⟨(ys o, ys i), (d o).trans (d i).symm⟩) (fun i => d i) ?_ ?_
    · intro i j
      rw [Sec.evalOver_along, Sec.evalOver_along]
      rfl
    · simp only [Sec.evalOver_along]
      exact j

lemma gap_tile [TileAPI k] {H : GD Y} {F : Map H G f}
    (b : G.TileBase) (t : G.Tiled) (c : F.Cart) (u : UniversallyClosed f)
    (v : (L.pull F).sheaf.Inv s) {x} (p : G.PrincipalPoint x)
    (w : ∀ y, ptMap f y = x → y ∈ s.nonvanishing) :
    ∃ z n, GapAt L s z n := by
  obtain ⟨_,a⟩ := t
  have h := (L.pull F).isLine.isBundle
  obtain ⟨U,m,l,d⟩ := a.inside b p (c.image (v.stable h).compl).compl
    (u.isClosedMap _ (s.isOpen_nonvanishing h).isClosed_compl).isOpen_compl
    (by rintro ⟨y,n,e⟩; exact n (w y e))
  obtain ⟨q,-⟩ := (range_ptMap_onSet U).symm.subset m
  obtain ⟨n,r,-,e,B,⟨j⟩⟩ := l.quasi.ample_one.cover q
  obtain ⟨z,-⟩ := (range_ptMap_onSet _).symm.subset e
  have o : OpenImm r.away.ι :=
    openImm_onSet (r.isOpen_nonvanishing (Line.isLine _).isBundle)
  refine gap L s (((OpenImm.of_isIso j.hom).comp o).comp (openImm_onSet l.isOpen))
    (ptMap j.inv z) u ?_
  rintro y ⟨a,k⟩
  rw [ptMap_comp] at k
  exact by_contra fun g => d ((range_ptMap_onSet U).subset (mem_range_self _)) ⟨y,g,k.symm⟩

end PD
end OAI.NumberTheory.Langlands.AG.GD
