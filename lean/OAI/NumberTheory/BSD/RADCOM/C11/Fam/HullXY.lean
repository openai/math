module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Hull
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Splitter
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Coeff
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Affine

/-!
# Smaller hulls on coordinates

Over the actor ring consider elliptic points. Whether such a point is
finite is reflected under passing to a larger actor ring (with the
same action on the smaller ring and both actions reflecting units).
Consequently, among finite points, having coordinates in the smaller
actor ring persists under linear combinations that are finite.

This also applies with membership in an inverse-closed subring
containing scalars. Indeed this is itself an actor hull.

We apply this to construct splitters: in unimodularly complementary
directions the edge algebras (on the corresponding coordinates) generate
the full actor algebra up to inverses. This bypasses explicit chart
changes along the Euclidean algorithm.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG AG.Space C11EC CategoryTheory

namespace FiniteXY

variable {A B : Type} [CommRing A] [Algebra KB A] [CommRing B] [Algebra KB B]

theorem of_map (ff : (Spec KB A).FF) (φ : A →ₐ[KB] B)
    (refl : ∀ a, IsUnit (φ a) → IsUnit a) {p : Spec KB A ⟶ M}
    (h : FiniteXY (Spec.map φ ≫ p)) : FiniteXY p := by
  let z := p.comap (Curve.aux.sz KB)
  let f := Spec.map φ
  have hz : z ∈ (theta.pull p).sects := theta.comap_mem p (Curve.aux.sz_mem KB)
  have hu : IsUnit (f.comap z) := (Fn.isUnit_iff _).mpr fun x => h x
  obtain ⟨s,hs⟩ := ff.line (-(theta.pull p))
  have hr : z * s ∈ (Spec KB A).Reg := by
    simpa [Line.mem_zero] using Line.mul_mem hz hs.1
  let a := Spec.coeff (z * s)
  have ha : Spec.coord KB A a = z * s := Spec.coord_coeff hr
  have hb : IsUnit (Spec.coord KB B (φ a)) := by
    change IsUnit (f.comap (Spec.coord KB A a))
    rw [ha, map_mul]
    exact hu.mul (hs.unit.map _)
  have ua := refl _ ((Spec.isUnit_coord_iff KB _).mp hb)
  have uz : IsUnit z := isUnit_of_mul_isUnit_left (ha ▸ ua.map (Spec.coord KB A) : IsUnit (z * s))
  exact fun _ x => (Fn.isUnit_iff _).mp uz x

theorem lift (φ : A →ₐ[KB] B) (inj : Function.Injective φ)
    {p : Spec KB B ⟶ M} (hp : FiniteXY p)
    (hx : xcoord p ∈ Set.range φ) (hy : ycoord p ∈ Set.range φ) :
    ∃ q, Spec.map φ ≫ q = p := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  have h : Curve.aux.On x y := by
    apply inj
    rw [map_pow,map_add,map_add,map_pow,map_mul,map_intCast,map_intCast,hx,hy]
    exact hp.on
  let q := C11.affXY x y h
  have g : FiniteXY q := finiteXY_affXY ..
  refine ⟨q, (g.map φ).ext hp ?_ ?_⟩
  · rw [g.map_x, show xcoord q = x from xcoord_affXY .., hx]
  · rw [g.map_y, show ycoord q = y from ycoord_affXY .., hy]

end FiniteXY

variable {C : Sheet} [C.Linear KB] [C.Linear ℂ] {W : C.Ob}

namespace Actor
variable {r : Actor W}

/-- A generating set whose hull contains complex scalars. -/
@[expose] def HasScalars (r : Actor W) (s : Set r.A) : Prop :=
  ∀ z : ℂ, ∃ a, FromInv s a ∧ r.act a = algebraMap ℂ W.End z

variable [C.Tower KB ℂ] [C.Length] [C.Ranked]

theorem Strong.subhull (h : r.Strong) (s : Set r.A) :
    ∃ b : Actor W, b.Hull (r.act '' s) ∧ ∃ φ : b.A →ₐ[KB] r.A,
      (∀ x, r.act (φ x) = b.act x) ∧
      Function.Injective φ ∧ (∀ x, IsUnit (φ x) → IsUnit x) ∧ s ⊆ Set.range φ := by
  have comm : ∀ x ∈ r.act '' s, ∀ y ∈ r.act '' s, Commute x y := by
    rintro _ ⟨x,-,rfl⟩ _ ⟨y,-,rfl⟩
    exact (Commute.all ..).map _
  obtain ⟨b,hb⟩ := exists_hull _ comm
  have all : r.act '' s ∪ Set.range (algebraMap ℂ W.End) ⊆ Set.range r.act := by
    rintro _ (⟨x,-,rfl⟩|⟨z,rfl⟩)
    · exact ⟨_,rfl⟩
    · exact h.scal _
  obtain ⟨φ,hφ⟩ := h.lift b.act fun x => (hb.fromInv x).mem_range r.act h.refl all
  refine ⟨b,hb,φ,hφ,fun x y e => hb.inj ?_,fun x hx => hb.refl x ?_,?_⟩
  · rw [← hφ, ← hφ, e]
  · rw [← hφ]; exact hx.map _
  · intro x hx
    obtain ⟨y,e⟩ := hb.mem ⟨x,hx,rfl⟩
    exact ⟨y,h.inj ((hφ _).trans e)⟩

theorem Strong.fromInv_linear (h : r.Strong) {s : Set r.A} (hs : r.HasScalars s)
    {p q t : Spec KB r.A ⟶ M} (hp : FiniteXY p) (hq : FiniteXY q)
    (up : FromInv s (xcoord p) ∧ FromInv s (ycoord p))
    (uq : FromInv s (xcoord q) ∧ FromInv s (ycoord q))
    (m n : ℤ) (e : m • p + n • q = t) (ht : FiniteXY t) :
    FromInv s (xcoord t) ∧ FromInv s (ycoord t) := by
  obtain ⟨b,hb,φ,hφ,inj,refl,mem⟩ := h.subhull s
  have gen (x : b.A) : FromInv s (φ x) := by
    have sub : ∀ y ∈ r.act '' s ∪ Set.range (algebraMap ℂ W.End),
        ∃ z, FromInv s z ∧ r.act z = y := by
      rintro _ (⟨z,hz,rfl⟩ | ⟨z,rfl⟩)
      · exact ⟨_,.of hz,rfl⟩
      · exact hs _
    obtain ⟨z,g,hz⟩ := (hb.fromInv x).lift r.act h.refl sub
    rwa [h.inj ((hφ x).trans hz.symm)]
  obtain ⟨p,rfl⟩ := hp.lift φ inj (up.1.mem_range φ refl mem) (up.2.mem_range φ refl mem)
  obtain ⟨q,rfl⟩ := hq.lift φ inj (uq.1.mem_range φ refl mem) (uq.2.mem_range φ refl mem)
  rw [← Hom.comp_zsmul, ← Hom.comp_zsmul, ← Hom.comp_add] at e
  subst t
  have g := ht.of_map b.ff φ refl
  rw [g.map_x, g.map_y]
  exact ⟨gen _,gen _⟩

end Actor

namespace Op

variable [C.Tower KB ℂ] [C.Length] [C.Ranked]

theorem minimal_edge {X : Space KB} {I : Type} (P : Op W X)
    (hp : P.actor.Strong) (π : X ⟶ mp I)
    (fin : ∀ i, FiniteXY ((P.y ≫ π) ≫ axis i)) :
    ∃ e : P.Edge π, (P.edge e).Minimal := by
  let p := P.y ≫ π
  let s := Set.range (fun i => xcoord (p ≫ axis i)) ∪
    Set.range (fun i => ycoord (p ≫ axis i))
  obtain ⟨b,hb,φ,hφ,inj,refl,mem⟩ := hp.subhull s
  choose q hq using fun i =>
    (fin i).lift φ inj (mem (Or.inl ⟨i,rfl⟩)) (mem (Or.inr ⟨i,rfl⟩))
  have he : Spec.map φ ≫ axes q = p := axes_ext hq
  let e : P.Edge π := ⟨(b.op (axes q)).toSpot, φ, he⟩
  have f (i) : FiniteXY (q i) := FiniteXY.of_map b.ff φ refl (by rw [hq]; exact fin i)
  refine ⟨e, minimal_iff.mpr ⟨f, ?_⟩⟩
  have hx : (P.edge e).ax = P.act ∘ (fun i => xcoord (p ≫ axis i)) := by
    funext i
    change P.act (φ (xcoord (q i))) = P.act (xcoord (p ≫ axis i))
    rw [← (f i).map_x φ, hq]
  have hy : (P.edge e).ay = P.act ∘ (fun i => ycoord (p ≫ axis i)) := by
    funext i
    change P.act (φ (ycoord (q i))) = P.act (ycoord (p ≫ axis i))
    rw [← (f i).map_y φ, hq]
  have b_eq : (P.edge e).actor = b := by
    change ({ b with act := P.act.comp φ } : Actor W) = b
    rw [show P.act.comp φ = b.act from DFunLike.ext _ _ hφ]
  rw [hx, hy, b_eq, Set.range_comp, Set.range_comp, ← Set.image_union]
  exact hb

theorem row_edge {X : Space KB} (P : Op W X) (hp : P.actor.Strong) (π : X ⟶ M)
    (fin : FiniteXY (P.y ≫ π)) :
    ∃ e : P.Edge π, (P.edge e).actor.Hull
      {P.act (xcoord (P.y ≫ π)), P.act (ycoord (P.y ≫ π))} := by
  let f := axes (fun _ : Unit => π)
  obtain ⟨e,h⟩ := P.minimal_edge hp f (fun _ => fin)
  have compat : Spec.map e.map.φ ≫ (e.spot.y ≫ axis ()) = P.y ≫ π := by
    rw [← Category.assoc, e.map.compat]; rfl
  refine ⟨⟨e.spot.restrict (axis ()), e.map.φ, compat⟩, ?_⟩
  have hk := h.hull
  rw [Set.range_unique, Set.range_unique] at hk
  erw [← compat, (h.finite ()).map_x, (h.finite ()).map_y, ← Set.singleton_union]
  exact hk

section
variable {X Y : Space KB} {P : Op W X} {π : X ⟶ Y} {e : P.Edge π}

omit [C.Tower KB ℂ] [C.Length] [C.Ranked] in
theorem edge_finite (h : (P.edge e).actor.Strong)
    (f : Y ⟶ M) (fin : FiniteXY ((P.y ≫ π) ≫ f)) : FiniteXY (e.spot.y ≫ f) :=
  FiniteXY.of_map e.spot.ff e.map.φ (fun a ha => h.refl a (ha.map P.act))
    (by rw [← Category.assoc, e.map.compat]; exact fin)

omit [C.Tower KB ℂ] in
private theorem edge_units (h : (P.edge e).actor.Strong) {s}
    (sub : e.units ⊆ s) (a : e.spot.A) : FromInv s (e.map.φ a) := by
  obtain ⟨u,v,rfl⟩ : ∃ u v : e.spot.Aˣ, a = u - (v : e.spot.A) := h.units_sub a
  rw [map_sub, sub_eq_add_neg]
  exact (.add (.of (sub ⟨u,rfl⟩)) (.neg (.of (sub ⟨v,rfl⟩))))

omit [C.Tower KB ℂ] in
private theorem edge_scalars (h : (P.edge e).actor.Strong) {s}
    (sub : e.units ⊆ s) : P.actor.HasScalars s := by
  intro z
  obtain ⟨a,e⟩ := h.scal z
  exact ⟨_,edge_units h sub a,e⟩

omit [C.Tower KB ℂ] in
private theorem edge_u_xy (h : (P.edge e).actor.Strong) {s}
    (sub : e.units ⊆ s) (f : Y ⟶ M) (fin : FiniteXY ((P.y ≫ π) ≫ f)) :
    FromInv s (xcoord ((P.y ≫ π) ≫ f)) ∧ FromInv s (ycoord ((P.y ≫ π) ≫ f)) := by
  have g := edge_finite h f fin
  rw [← e.map.compat, Category.assoc, g.map_x, g.map_y]
  exact ⟨edge_units h sub _,edge_units h sub _⟩

end

private theorem combo {A : Type*} [AddCommGroup A] (u v : Fin 2 → ℤ)
    (hd : IsUnit (u 0 * v 1 - u 1 * v 0)) (x : Fin 2 → A) (j : Fin 2) :
    ∃ m n : ℤ,
      m • (u 0 • x 0 + u 1 • x 1) + n • (v 0 • x 0 + v 1 • x 1) = x j := by
  let k : ℤ := ↑(hd.unit⁻¹)
  have h : k * (u 0 * v 1 - u 1 * v 0) = 1 := hd.unit.inv_mul
  fin_cases j
  · refine ⟨k * v 1, -k * u 1, ?_⟩
    change (_ = x 0)
    conv_rhs => rw [← one_smul ℤ (x 0), ← h]
    module
  · refine ⟨-k * v 0, k * u 0, ?_⟩
    change (_ = x 1)
    conv_rhs => rw [← one_smul ℤ (x 1), ← h]
    module

variable {I : Type} {P : Op W (mp (I × Fin 2))}

private theorem gen_pick (h : P.Minimal) (u v : I → Fin 2 → ℤ)
    (hd : ∀ i, IsUnit (u i 0 * v i 1 - u i 1 * v i 0))
    (fu : ∀ i, FiniteXY ((P.y ≫ pick u) ≫ axis i))
    (fv : ∀ i, FiniteXY ((P.y ≫ pick v) ≫ axis i))
    (e : P.Edge (pick u)) (f : P.Edge (pick v))
    (he : (P.edge e).actor.Strong) (hf : (P.edge f).actor.Strong) :
    GenInv (e.units ∪ f.units) := by
  let s := e.units ∪ f.units
  have hs : P.actor.HasScalars s := edge_scalars he Set.subset_union_left
  have xy (k : I × Fin 2) : FromInv s (xcoord (P.y ≫ axis k)) ∧
      FromInv s (ycoord (P.y ≫ axis k)) := by
    obtain ⟨i,j⟩ := k
    obtain ⟨m,n,hm⟩ := combo (u i) (v i) (hd i)
      (fun l => P.y ≫ axis (i,l)) j
    refine h.strong.fromInv_linear hs (fu i) (fv i)
      (edge_u_xy he Set.subset_union_left _ (fu i))
      (edge_u_xy hf Set.subset_union_right _ (fv i)) m n ?_ (h.finite _)
    simp only [Category.assoc, pick_axis, Hom.comp_add, Hom.comp_zsmul]
    exact hm
  refine h.hull.gen s ?_ hs
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact ⟨_,(xy i).1,rfl⟩
  · exact ⟨_,(xy i).2,rfl⟩

theorem Minimal.splitter (h : P.Minimal)
    (fin : ∀ u : I → Fin 2 → ℤ, (∀ i, IsCoprime (u i 0) (u i 1)) →
      ∀ i, FiniteXY ((P.y ≫ pick u) ≫ axis i)) :
    ∃ s : P.Splitter, ∀ u : I → Fin 2 → ℤ,
      (∀ i, IsCoprime (u i 0) (u i 1)) → (P.edge (s.edge u)).Minimal := by
  have (u : I → Fin 2 → ℤ) : ∃ e : P.Edge (pick u),
      (∀ i, IsCoprime (u i 0) (u i 1)) → (P.edge e).Minimal := by
    by_cases g : ∀ i, IsCoprime (u i 0) (u i 1)
    · obtain ⟨e,he⟩ := P.minimal_edge h.strong _ (fin u g)
      exact ⟨e,fun _ => he⟩
    · exact ⟨P.selfEdge _,fun k => (g k).elim⟩
  choose e he using this
  refine ⟨⟨e,?_⟩,he⟩
  intro u v hd
  have ju i : IsCoprime (u i 0) (u i 1) := by
    let k : ℤ := ↑((hd i).unit⁻¹)
    refine ⟨k * v i 1, -k * v i 0, ?_⟩
    convert (hd i).unit.inv_mul using 1
    simp only [IsUnit.unit_spec, k]
    ring
  have jv i : IsCoprime (v i 0) (v i 1) := by
    let k : ℤ := ↑((hd i).unit⁻¹)
    refine ⟨-k * u i 1, k * u i 0, ?_⟩
    convert (hd i).unit.inv_mul using 1
    simp only [IsUnit.unit_spec, k]
    ring
  exact gen_pick h u v hd (fin u ju) (fin v jv) _ _
    (he u ju).strong (he v jv).strong

omit [C.Tower KB ℂ] [C.Length] [C.Ranked] in
theorem edge_act_xy {X : Space KB} {P : Op W X} {π : X ⟶ mp I}
    {e : P.Edge π} (h : (P.edge e).Minimal) (i : I) :
    (P.edge e).ax i = P.act (xcoord ((P.y ≫ π) ≫ axis i)) ∧
    (P.edge e).ay i = P.act (ycoord ((P.y ≫ π) ≫ axis i)) := by
  have f : FiniteXY (e.spot.y ≫ axis i) := h.finite i
  rw [← e.map.compat, Category.assoc, f.map_x, f.map_y]
  exact ⟨rfl,rfl⟩

end Op
end OAI.NumberTheory.BSD.RADCOM.C11
