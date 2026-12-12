module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Valuations
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Paths
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen
import Mathlib.Topology.Baire.LocallyCompactRegular
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-!
# Generic analytic specialization on a covering
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Analytic AG Set Filter Mahler

variable {D : Type} [TopologicalSpace D] [Plots D]
  {X : Type} [Var X] [QForm X] {ι : Type}

def Specializes (u : D → X) (f : D → ι → ℂ) :=
  ∃ (x : D) (p : D → SpecPlace),
    (∀ᶠ y in comap u (qnhds (u x)), ∀ i, (p y).Maps (f x i) (f y i)) ∧
    Absorbs (fld (u x))
      (map (fun y => (p y).dom.toSubring) (comap u (qnhds (u x))))

variable {u : D → X} {f : D → ι → ℂ}

omit [TopologicalSpace D] [Plots D] in
lemma of_open_specializes {W : Set X} [Fact (ZLC W)] [Fact (Defined W)]
    (h : ZO W) (s : Specializes (fun y : u ⁻¹' W => (⟨u y.val,y.property⟩ : W))
      (f ∘ Subtype.val)) : Specializes u f := by
  obtain ⟨x,p,b,a⟩ := s
  let v (y : u ⁻¹' W) : W := ⟨u y.val,y.property⟩
  have eq := qmorph_val.map_qnhds h.openImm_val (x := v x)
  have e : map Subtype.val (comap v (qnhds (v x))) = comap u (qnhds (u x.val)) := by
    conv_lhs => rw [← comap_map Subtype.val_injective (f:=qnhds (v x)),eq,comap_comap]
    change map Subtype.val (comap (u ∘ Subtype.val) _) = _
    rw [← comap_comap,map_comap_of_mem]
    rw [Subtype.range_val]
    exact preimage_mem_comap (h.mem_qnhds Fact.out x.property)
  let P := Function.extend Subtype.val p (fun _ => p x)
  have t (y : u ⁻¹' W) : P y.val = p y := Subtype.val_injective.extend_apply ..
  refine ⟨x.val,P,?_⟩
  rw [← e, map_map, eventually_map]
  have : fld (u x.val) = fld (v x) := qmorph_val.fld_eq Subtype.val_injective (v x)
  rw [this]
  simp only [Function.comp_def,t]
  exact ⟨b,a⟩

variable [CManifold D] [T2Space D] [PathConnectedSpace D] [Countable ι]

private lemma affine_specializes [_root_.AlgebraicGeometry.IsAffine (qmodel X).X]
    (hu : ∀ x, HolAt u x) (hf : ∀ i x, HolAt (fun y => f y i) x) : Specializes u f := by
  obtain ⟨κ,_,v,i,q⟩ := exists_closedImm_q (X:=X)
  have := HasBump.locallyCompactSpace D
  let g x := Sum.elim (f x) (v (u x))
  have hg (j) (x) : HolAt (fun y => g y j) x := by
    cases j with
    | inl j => exact hf j x
    | inr j => exact ((q.apply j).morph.holAt _).comp (hu x)
  obtain ⟨x,hx⟩ := (dense_of_mem_residual (residual_place hg)).nonempty
  choose p h using hx
  refine ⟨x,p, .of_forall fun y j => ?_,
    absorbs_chart _ u q i.imm.injective x (fun y a => ?_)⟩
  · simpa [g] using h y (MvPolynomial.X (.inl j))
  · simpa [MvPolynomial.aeval_rename,g,Function.comp_def] using
      h y (MvPolynomial.rename Sum.inr a)

lemma specializes [_root_.AlgebraicGeometry.Smooth (model X).π]
    (hu : ∀ x, HolAt u x) (cover : IsCoveringMap u)
    (hf : ∀ i x, HolAt (fun y => f y i) x) : Specializes u f := by
  let x : D := Classical.ofNonempty
  obtain ⟨W,_,_,h,hx,-,a⟩ := exists_affine_open_q
    (show univ ∈ qnhds (u x) from univ_mem)
  have o := h.isOpen.preimage cover.continuous
  have := cManifold_subtype o
  have := isPathConnected_iff_pathConnectedSpace.mp (h.path_cover cover ⟨x,hx⟩)
  refine of_open_specializes h (affine_specializes (fun y => ?_) (fun i y => ?_))
  · exact ((hu _).comp regAt_subtype_val).subtype_mk _
  · exact (hf i _).comp regAt_subtype_val

variable [_root_.AlgebraicGeometry.Smooth (model X).π]
variable {m : Type} [Countable m]

/-- Let the analytic vector functions `g y` share a line for fixed `y`, and
have no common zero. Assume an arithmetic restriction (`tidy`) on their
ratios. Then some function does not vanish above some qbar-defined open. -/
lemma pivot {g : D → ι → m → ℂ}
    (hu : ∀ x, HolAt u x) (cover : IsCoveringMap u)
    (hg : ∀ i j x, HolAt (fun y => g y i j) x)
    (ne : ∀ x, ∃ i, g x i ≠ 0)
    (tidy : ∀ x i, g x i ≠ 0 → ∃ a : ι → ℂ,
      (∀ j, g x j = a j • g x i) ∧
      ∀ L, Absorbs (fld (u x)) L → ∀ᶠ R in L, ∀ j, a j ∈ R) :
    ∃ (i : ι) (W : Set X), W.Nonempty ∧ ZO W ∧ Defined W ∧
      ∀ y, u y ∈ W → g y i ≠ 0 := by
  obtain ⟨x,p,map,b⟩ := specializes (f := fun y (z : ι × m) => g y z.1 z.2)
    hu cover (fun _ => hg _ _)
  obtain ⟨i,hi⟩ := ne x
  obtain ⟨a,e,t⟩ := tidy x i hi
  obtain ⟨U,hU,h⟩ := map.and (eventually_map.mp (t _ b))
  obtain ⟨W,sub,o,d,hx⟩ := mem_qnhds.mp hU
  refine ⟨i,W,⟨_,hx⟩,o,d,fun y hy z => ?_⟩
  obtain ⟨m,da⟩ := h (show y ∈ u ⁻¹' U from sub hy)
  obtain ⟨j,n⟩ := ne y
  apply n; funext k
  have ma := (p y).maps_eval (da j)
  have v := ma.mul (m (i,k))
  change (p y).Maps (a j * g x i k) (_ * g y i k) at v
  rw [← smul_eq_mul,← Pi.smul_apply,← e,z,Pi.zero_apply,mul_zero] at v
  exact (m (j,k)).unique v

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
