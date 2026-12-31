module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Alg
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Properness via the universal convergent family

Given any ultrafilter, take the ring B of families of complex numbers converging
along the ultrafilter. This witnesses any converging family in a scheme analytification
as a specialization of a universal family in B. Also it tests properness:
a family in X over B lying over the universal one gets an algebraic specialization
if the structure map is closed. Any coordinate a in an affine chart through that
specialization must be bounded on the family: otherwise 1/a converges to 0 and thus
defines an element of B, giving a contradiction upon specialization.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

namespace Ultra

open NumberTheory.Langlands

variable {I : Type} (l : Ultrafilter I)
variable {A : Type} [CommRing A] [Algebra ℂ A]

def ring : Subalgebra ℂ (I → ℂ) where
  carrier := { a | ∃ z, Tendsto a l (𝓝 z) }
  add_mem' := by
    rintro _ _ ⟨x, h⟩ ⟨y, g⟩
    exact ⟨_, h.add g⟩
  mul_mem' := by
    rintro _ _ ⟨x, h⟩ ⟨y, g⟩
    exact ⟨_, h.mul g⟩
  algebraMap_mem' _ := ⟨_, tendsto_const_nhds⟩

def lim (x : ring l) : ℂ := x.property.choose

lemma tends (x : ring l) : Tendsto x.val l (𝓝 (lim l x)) :=
  x.property.choose_spec

lemma lim_eq {x : ring l} {z} (h : Tendsto x.val l (𝓝 z)) : lim l x = z :=
  tendsto_nhds_unique (tends l x) h

def limHom : ring l →ₐ[ℂ] ℂ where
  toFun := lim l
  map_one' := lim_eq _ tendsto_const_nhds
  map_zero' := lim_eq _ tendsto_const_nhds
  map_add' x y := lim_eq _ ((tends l x).add (tends l y))
  map_mul' x y := lim_eq _ ((tends l x).mul (tends l y))
  commutes' _ := lim_eq _ tendsto_const_nhds

abbrev Base := ofAlg (ring l)

def center : An (Base l) := (values _).symm (limHom l)

def eval (i : I) : An (Base l) :=
  (values _).symm ((Pi.evalAlgHom ℂ _ i).comp (ring l).val)

lemma tends_eval : Tendsto (eval l) l (𝓝 (center l)) :=
  tendsto_value.mpr (tends l)

lemma extend (x : I → An (ofAlg A))
    (h : ∀ a, ∃ z, Tendsto (fun i ↦ (x i).value a) l (𝓝 z)) :
    ∃ f : Base l ⟶ ofAlg A, map f ∘ eval l = x := by
  let φ := (AlgHom.pi (fun i ↦ (x i).value)).codRestrict (ring l) h
  exact ⟨spAlg φ, rfl⟩

public lemma has_limit (x : I → An (ofAlg A))
    (h : ∀ a, ∃ z, Tendsto (fun i ↦ (x i).value a) l (𝓝 z)) :
    ∃ y, Tendsto x l (𝓝 y) := by
  obtain ⟨f, rfl⟩ := extend l x h
  exact ⟨_, (continuous f).continuousAt.tendsto.comp (tends_eval l)⟩

lemma t2 : T2Space (An (ofAlg A)) := (isEmbedding_spec _).t2Space

lemma select {Y : Type*} {p : I → Y → Prop} (h : ∀ᶠ i in l, ∃ y, p i y) :
    ∃ y : I → Y, ∀ᶠ i in l, p i (y i) := by
  classical
  obtain ⟨_, y, _⟩ := h.exists
  refine ⟨fun i ↦ if e : ∃ z, p i z then e.choose else y, ?_⟩
  filter_upwards [h] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

lemma witness (hs : IsScheme X.left) {x : I → An X} {z}
    (h : Tendsto x l (𝓝 z)) :
    ∃ f : Base l ⟶ X, map f (center l) = z ∧ map f ∘ eval l =ᶠ[l] x := by
  obtain ⟨A, g, hg, v, rfl⟩ := through hs z
  have e := open_embedding hg
  obtain ⟨y, hy⟩ := select l (p := fun i w ↦ map g w = x i)
    (h.eventually (e.isOpen_range.eventually_mem (Set.mem_range_self v)))
  have t := e.tendsto_nhds_iff.mpr (h.congr' (EventuallyEq.symm hy))
  obtain ⟨f, rfl⟩ := extend l y (fun a ↦ ⟨_, tendsto_value.mp t a⟩)
  have := t2 (A := A)
  exact ⟨f ≫ g, congrArg (map g) (tendsto_nhds_unique
    ((continuous f).continuousAt.tendsto.comp (tends_eval l)) t), hy⟩

lemma separate (s : Set I) (h : s ∈ (l : Filter I)) :
    ∃ W : Set (Base l).left.Pt,
      IsOpen W ∧ (center l).pt ∈ W ∧
      ∀ i, (eval l i).pt ∈ W → i ∈ s := by
  classical
  let x (i : I) := if i ∈ s then (1 : ℂ) else 0
  have t : Tendsto x l (𝓝 1) :=
    tendsto_const_nhds.congr' (eventuallyEq_of_mem h (fun _ hi ↦ (ite_eq_left hi).symm))
  let b : ring l := ⟨x, 1, t⟩
  refine ⟨(toSpec _) ⁻¹' (PrimeSpectrum.basicOpen b), (PrimeSpectrum.basicOpen b).2.preimage
    (toSpec _).continuous, ?_, ?_⟩
  · change lim l b ≠ 0
    rw [lim_eq l t]
    exact one_ne_zero
  · intro i hi
    change x i ≠ 0 at hi
    exact of_not_not fun n ↦ hi (ite_eq_right n)

variable (f : X ⟶ Base l)

lemma specializes (c : IsClosedMap (ptMap f.left))
    (x : I → An X) (h : map f ∘ x =ᶠ[l] eval l) :
    ∃ z : X.left.Pt, ptMap f.left z = (center l).pt ∧
      Tendsto (pt ∘ x) l (𝓝 z) := by
  let s := pt '' (x '' {i | map f (x i) = eval l i})
  obtain ⟨z, hz, ez⟩ : (center l).pt ∈ ptMap f.left '' closure s := by
    refine (c _ isClosed_closure).mem_of_tendsto
      (continuous_pt.continuousAt.tendsto.comp (tends_eval l)) ?_
    filter_upwards [h] with i hi
    exact ⟨_, subset_closure ⟨_, ⟨i, hi, rfl⟩, rfl⟩, congrArg pt hi⟩
  refine ⟨z, ez, tendsto_nhds.mpr fun U u zu ↦ Ultrafilter.frequently_iff_eventually.mp ?_⟩
  intro n
  obtain ⟨W, w, cw, H⟩ := separate l _ n
  obtain ⟨_, ⟨hu, hw⟩, _, ⟨i, hi, rfl⟩, rfl⟩ := mem_closure_iff.mp hz _
    (u.inter (w.preimage (continuous_ptMap f.left))) ⟨zu, show ptMap f.left z ∈ W from ez.symm ▸ cw⟩
  exact H i (by rw [← hi]; exact hw) hu

lemma inv_limit {w : I → ℂ} (h : ¬ ∃ z, Tendsto w l (𝓝 z)) :
    Tendsto (fun i ↦ (w i)⁻¹) l (𝓝[≠] 0) := by
  apply tendsto_inv₀_cobounded'.comp
  rw [Metric.cobounded_eq_cocompact]
  intro s hs
  obtain ⟨t, c, e⟩ := mem_cocompact.mp hs
  have nt : t ∉ (l.map w : Filter ℂ) := by
    intro m
    obtain ⟨z, _, hz⟩ := isCompact_iff_ultrafilter_le_nhds.mp c (l.map w) (le_principal_iff.mpr m)
    exact h ⟨_, hz⟩
  exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr nt) e

lemma specialize_limit (φ : ofAlg A ⟶ Base l) (x : I → An (ofAlg A))
    (h : map φ ∘ x =ᶠ[l] eval l) {z}
    (e : ptMap φ.left z = (center l).pt)
    (t : Tendsto (pt ∘ x) l (𝓝 z)) :
    ∃ y, Tendsto x l (𝓝 y) := by
  obtain ⟨g, rfl⟩ := spAlg_surjective φ
  refine has_limit l x (fun a ↦ Classical.byContradiction fun n ↦ ?_)
  have w := inv_limit l n
  let b : ring l := ⟨_, 0, w.mono_right nhdsWithin_le_nhds⟩
  have mem : g b ∈ ((toSpec A) z).asIdeal := by
    have : b ∈ ((toSpec _) (ptMap (spAlg g).left z)).asIdeal := by
      rw [e]
      exact lim_eq l (x := b) (w.mono_right nhdsWithin_le_nhds)
    change b ∈ (ptSpec _ (ptMap (Spec.map (CommAlgCat.ofHom g.toRingHom.toIntAlgHom)) z)).asIdeal at this
    rw [ptSpec_ptMap] at this
    exact this
  have rel : a * g b - 1 ∈ ((toSpec A) z).asIdeal := by
    have S := (PrimeSpectrum.basicOpen (a * g b - 1)).2.isClosed_compl
    apply of_not_not
    refine S.mem_of_tendsto ((toSpec A).continuous.continuousAt.tendsto.comp t) ?_
    filter_upwards [h, w.eventually self_mem_nhdsWithin] with i hi wne
    apply not_not.mpr
    apply (mem_pt (x i) _).mpr
    have val : (x i).value (g b) = ((x i).value a)⁻¹ :=
      congrArg (fun z ↦ z.value b) hi
    change ((x i).value a)⁻¹ ≠ 0 at wne
    have nz : (x i).value a ≠ 0 := by simpa using wne
    rw [map_sub, map_mul, val, map_one, mul_inv_cancel₀ nz, sub_self]
  exact ((toSpec A) z).isPrime.1 (Ideal.eq_top_of_isUnit_mem _
    (by simpa using (((toSpec A) z).asIdeal.sub_mem
      (((toSpec A) z).asIdeal.mul_mem_left a mem) rel)) isUnit_one)

lemma lifts (c : IsClosedMap (ptMap f.left))
    (hs : IsScheme X.left)
    (x : I → An X) (h : map f ∘ x =ᶠ[l] eval l) :
    ∃ y, Tendsto x l (𝓝 y) ∧ map f y = center l := by
  obtain ⟨z, e, t⟩ := specializes l f c x h
  obtain ⟨A, g, o, v, rfl⟩ := through_pt hs z
  have evt : ∀ᶠ i in l, x i ∈ Set.range (map g) := by
    rw [range_map_open o]
    exact t.eventually (o.isOpen.eventually_mem (Set.mem_range_self v))
  obtain ⟨w, hw⟩ := select l evt
  have tov : Tendsto (pt ∘ w) l (𝓝 v) := by
    apply o.pt.tendsto_nhds_iff.mpr
    exact t.congr' ((EventuallyEq.symm hw).fun_comp pt)
  obtain ⟨y, ty⟩ := specialize_limit l (g ≫ f) w
    (((show map g ∘ w =ᶠ[l] x from hw).fun_comp (map f)).trans h)
    (by rw [Over.comp_left, ptMap_comp]; exact e) tov
  have tl := ((continuous g).continuousAt.tendsto.comp ty).congr' hw
  have : T2Space (An (Base l)) := t2
  exact ⟨_, tl, tendsto_nhds_unique ((continuous f).continuousAt.tendsto.comp tl)
    ((tends_eval l).congr' h.symm)⟩

lemma pb_exists {Z W : Over (spec ℂ)} (u : X ⟶ Y) (v : W ⟶ Y)
    (p : Z ⟶ X) (q : Z ⟶ W) (sq : IsPullback p.left q.left u.left v.left)
    (x : An X) (w : An W) (e : map u x = map v w) :
    ∃ z, map p z = x ∧ map q z = w := by
  obtain ⟨z, h, k⟩ := sq.exists_app x.val w.val (congrArg val e)
  exact ⟨⟨z, by rw [← Over.w p, comp_app, h, x.over]⟩, An.ext h, An.ext k⟩

lemma rel (u : X ⟶ Y) (s : IsScheme Y.left) (r : Representable u.left)
    (c : UniversallyClosed u.left)
    (x : I → An X) (y : An Y) (h : Tendsto (map u ∘ x) l (𝓝 y)) :
    ∃ z, map u z = y ∧ Tendsto x l (𝓝 z) := by
  obtain ⟨v, rfl, e⟩ := witness l s h
  let Z := Over.mk (pb.snd u.left v.left ≫ (Base l).hom)
  let q : Z ⟶ Base l := Over.homMk _ rfl
  let p : Z ⟶ X := Over.homMk (pb.fst ..) <| by
    change pb.fst u.left v.left ≫ X.hom = pb.snd _ _ ≫ _
    rw [← Over.w u, ← Category.assoc, pb.condition, Category.assoc, Over.w]
  have sq : IsPullback p.left q.left u.left v.left := pb.isPullback ..
  have we : p ≫ u = q ≫ v := Over.OverMorphism.ext sq.w
  obtain ⟨z, hz⟩ := select l <| e.mono fun i hi ↦ pb_exists u v p q sq _ _ hi.symm
  obtain ⟨a, t, g⟩ := lifts l q (c sq) (r sq) z (hz.mono fun _ h ↦ h.2)
  refine ⟨map p a, ?_, ((continuous p).continuousAt.tendsto.comp t).congr'
    (hz.mono fun _ h ↦ h.1)⟩
  change map (p ≫ u) a = _
  rw [we, map_comp, Function.comp_apply, g]

end Ultra

/-- Universal closedness implies properness on complex points. -/
public theorem proper {f : X ⟶ Y} (s : IsScheme Y.left) (r : Representable f.left)
    (c : UniversallyClosed f.left) : IsProperMap (map f) :=
  isProperMap_iff_ultrafilter.mpr
    ⟨continuous _, fun {l y} h ↦ Ultra.rel l f s r c id y h⟩

end OAI.AlgebraicGeometry.Langlands.Betti.An
