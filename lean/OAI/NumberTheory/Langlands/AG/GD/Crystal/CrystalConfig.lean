module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull
public import OAI.NumberTheory.Langlands.AG.GD.CartTarget
public import OAI.NumberTheory.Langlands.AG.Affine
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.Geom
public import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Equivariant Cartesian powers for norm descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD.Crystal

open Langlands

open Set Function _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {F : Map H G f}
  {A : CommAlgCat.{0} k}

section
variable (h : F.Cart)

def raise (a : G.arr A) (y : Y A) (e : G.src.app a = f.app y) : H.arr A :=
  (h.sq.exists_app a y e).choose

@[simp] lemma raise_arr (a : G.arr A) (y : Y A) (e) :
    F.arr.app (raise h a y e) = a := (h.sq.exists_app a y e).choose_spec.1

@[simp] lemma raise_src (a : G.arr A) (y : Y A) (e) :
    H.src.app (raise h a y e) = y := (h.sq.exists_app a y e).choose_spec.2

lemma raise_in {B} (φ : A ⟶ B) (a : G.arr A) (y : Y A) {e e'} :
    raise h (G.arr.map φ a) (Y.map φ y) e' = H.arr.map φ (raise h a y e) :=
  h.sq.app_ext (by simp) (by simp)

lemma raise_comp (a b : G.arr A) (y : Y A) {j e e' d} :
    raise h (G.comp a b j) y e' =
      H.comp (raise h a y e) (raise h b (H.tgt.app (raise h a y e)) d) (by simp) :=
  h.sq.app_ext (by simp) (by simp)

def action : G.Action f where
  act a y e := H.tgt.app (raise h a y e)
  app_act _ _ _ := by rw [← F.tgt, raise_arr]
  act_map φ a y e := by rw [raise_in h φ a y (e := e)]; simp
  act_id x y e := by
    have t : raise h (G.id.app x) y e = H.id.app y :=
      h.sq.app_ext (by simpa using congrArg G.id.app e) (by simp)
    rw [t]; exact H.tgt_id y
  act_comp a b y _ e := by
    rw [raise_comp h a b y (e := e), H.tgt_comp]

def via : (action h).gd.arr ⟶ H.arr where
  app a := raise h a.val.1 a.val.2 a.2
  naturality _ _ := raise_in ..

def raised : Map (action h).gd H (𝟙 _) where
  arr := via h
  src a := raise_src h a.val.1 a.val.2 a.2
  tgt _ := rfl
  comp _ _ _ := by
    apply h.sq.app_ext
    · simp [via]; rfl
    · simp [via]; rfl

end

structure Arm {Z : Space k} {I : GD Z} {g : Z ⟶ X} (F : Map H G f) (P : Map I G g) where
  π : Z ⟶ Y
  map : Map I H π
  comm : π ≫ f = g
  arr : map.arr ≫ F.arr = P.arr

namespace Arm
variable {W Z : Space k} {I : GD Z} {J : GD W}
  {g : Z ⟶ X} {P : Map I G g} (i : Arm F P)

lemma at_obj (x : Z A) : f.app (i.π.app x) = g.app x := congrArg (·.app x) i.comm
lemma at_arr (a : I.arr A) :
    F.arr.app (i.map.arr.app a) = P.arr.app a := congrArg (·.app a) i.arr

def along {u} (U : Map J I u) : Arm F (U.trans P) where
  π := u ≫ i.π
  map := U.trans i.map
  comm := by rw [Category.assoc, i.comm]
  arr := by change (_ ≫ _) ≫ _ = _; rw [Category.assoc, i.arr]; rfl

def head (h : F.Cart) (P : Map I G g) :
    Arm F (((action h).pull P).map.trans P) where
  π := pb.fst f g
  map := ((action h).equivariant_pull P).map.trans (raised h)
  comm := (pb.isPullback ..).w
  arr := by
    ext B a
    exact raise_arr h (P.arr.app a.val.1) a.val.2.val.1 (by rw [P.src, a.2, a.val.2.2]; rfl)

end Arm

structure Power (F : Map H G f) (n : ℕ) where
  Z : Space k
  I : GD Z
  g : Z ⟶ X
  base : Map I G g
  cart : base.Cart
  finiteMap : FiniteMap g
  leg : Fin n → Arm F base

namespace Power
variable {n : ℕ} (P : Power F n)

def tuple (z : P.Z A) : Fin n → Y A := fun i => (P.leg i).π.app z

lemma over (z : P.Z A) (i) : f.app (P.tuple z i) = P.g.app z :=
  (P.leg i).at_obj z

def Full : Prop := ∀ {B} (x : X B) (y : Fin n → Y B), (∀ i, f.app (y i) = x) →
  ∃ z, P.g.app z = x ∧ P.tuple z = y

lemma exists_full [ChartedAPI k] (cx : Charted X) (cy : Charted Y) (h : F.Cart)
    (hf : FiniteMap f) (n : ℕ) :
    ∃ P : Power F n, P.Full ∧ Charted P.Z := by
  induction n with
  | zero =>
    exact ⟨⟨X, G, _, refl _, cart_refl _, .of_isIso _, Fin.elim0⟩, fun x _ _ =>
      ⟨x, rfl, funext fun i => Fin.elim0 i⟩,cx⟩
  | succ n ih =>
    obtain ⟨P,hP,c⟩ := ih
    let Q := (action h).pull P.base
    refine ⟨⟨_,_,_, Q.map.trans P.base, Q.cart.trans P.cart,
      (hf.pb_snd _).comp P.finiteMap,
      Fin.cons (Arm.head h P.base) fun i => (P.leg i).along Q.map⟩, ?_, cy.pb c cx _ _⟩
    intro B x y e
    obtain ⟨z,ez,t⟩ := hP x (fun i => y i.succ) (fun i => e _)
    refine ⟨⟨(y 0,z),(e _).trans ez.symm⟩,ez,funext fun i => ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun t i

end Power

def Splits (f : Y ⟶ X) : Prop :=
  ∀ {Z} (i j : Z ⟶ Y), i ≫ f = j ≫ f → ∃ U, IsClosed U ∧
    ∀ {K : Type} [Field K] [Algebra k K] (z : Z (CommAlgCat.of k K)),
      point z ⊥ ∈ U ↔ i.app z ≠ j.app z

lemma splits (h : OpenImm (diagonal f)) : Splits f := by
  intro Z i j e
  let p := pb.lift _ _ e
  refine ⟨ptMap p ⁻¹' (range (ptMap (diagonal f)))ᶜ,
    h.isOpen.isClosed_compl.preimage (continuous_ptMap _), ?_⟩
  intro K _ _ z
  rw [mem_preimage, ptMap_point, mem_compl_iff, ne_eq, not_iff_not]
  constructor
  · intro m
    obtain ⟨y,t⟩ := h.exists_lift_point (p.app z) (fun q => Subsingleton.elim ⊥ q ▸ m)
    exact (congrArg (pb.fst f f).app t.symm).trans (congrArg (pb.snd f f).app t)
  · intro m
    refine ⟨point (i.app z) ⊥, ?_⟩
    rw [ptMap_point]
    exact congrArg (point · ⊥) (Subtype.ext (Prod.ext rfl m))

lemma Splits.square {Z W : Space k} {g : Z ⟶ W} (h : Splits f)
    (u : Z ⟶ Y) (v : W ⟶ X) [Mono u] (e : u ≫ f = g ≫ v) : Splits g := by
  intro _ i j t
  obtain ⟨U,c,m⟩ := h (i ≫ u) (j ≫ u)
    (by rw [Category.assoc, Category.assoc, e, ← Category.assoc, t, Category.assoc])
  refine ⟨U,c,?_⟩
  intro _ _ _ z
  rw [m, comp_app, comp_app, ne_eq, (app_injective u).eq_iff]

lemma Arm.distinct (h : F.Cart) (s : Splits f)
    {Z} {I : GD Z} {g : Z ⟶ X} {P : Map I G g} (i j : Arm F P) :
    ∃ U, IsClosed U ∧ I.Stable U ∧
      ∀ {K : Type} [Field K] [Algebra k K] (z : Z (CommAlgCat.of k K)),
        point z ⊥ ∈ U ↔ i.π.app z ≠ j.π.app z := by
  obtain ⟨U,c,m⟩ := s i.π j.π (i.comm.trans j.comm.symm)
  refine ⟨U,c,?_,m⟩
  intro t; induction t using Pt.inductionField
  rename_i a
  rw [ptMap_point, ptMap_point, m, m, ne_eq, ne_eq, not_iff_not,
    ← i.map.src, ← j.map.src, ← i.map.tgt, ← j.map.tgt]
  have e := (i.at_arr a).trans (j.at_arr a).symm
  exact ⟨fun p => congrArg _ (h.sq.app_ext e p), fun p => congrArg _ (h.tgtCart.app_ext e p)⟩

lemma Power.distinct {n} (P : Power F n) (h : F.Cart) (s : Splits f) :
    ∃ U, IsClosed U ∧ P.I.Stable U ∧
      ∀ {K : Type} [Field K] [Algebra k K] (z : P.Z (CommAlgCat.of k K)),
        point z ⊥ ∈ U ↔ Injective (P.tuple z) := by
  choose U c t m using fun i j => Arm.distinct h s (P.leg i) (P.leg j)
  refine ⟨⋂ i, ⋂ j, ⋂ (_ : i ≠ j), U i j, isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => c i j, .iInter fun i => .iInter fun j => .iInter fun _ => t i j, ?_⟩
  intro _ _ _ z
  simp only [mem_iInter, m]
  exact ⟨fun p _ _ => not_imp_not.mp (p _ _), fun p _ _ => p.ne⟩

/-! ### Spaces of distinct configurations and the degree stratum -/

namespace Power
variable {n : ℕ} (P : Power F n)

structure Distinct : Prop where
  reduced : Reduced P.Z
  inj {K : Type} [Field K] [Algebra k K] (z : P.Z (CommAlgCat.of k K)) :
    Injective (P.tuple z)
  all {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K)) (y) :
    (∀ i, f.app (y i) = x) → Function.Injective y → ∃ z, P.g.app z = x ∧ P.tuple z = y

lemma exists_distinct [ChartedAPI k] (b : G.TileBase) (h : F.Cart)
    (hf : FiniteMap f) (s : Splits f) (cy : Charted Y) (n : ℕ) :
    ∃ P : Power F n, P.Distinct := by
  obtain ⟨P,full,c⟩ := exists_full b.obj cy h hf n
  obtain ⟨U,t,d,m⟩ := P.distinct h s
  have a := (b.pull P.base P.cart c).cart_red d t.isLocallyClosed
  refine ⟨⟨_,_,_, (P.I.redMap U).trans P.base, a.trans P.cart,
    (c.red_closed t).finiteMap.comp P.finiteMap, fun i => (P.leg i).along _⟩, reduced_red _, ?_, ?_⟩
  · rintro _ _ _ ⟨z,hz⟩; exact (m z).mp ((mem_red_iff z).mp hz _)
  · intro _ _ _ x y e i
    obtain ⟨z,hz,rfl⟩ := full x y e
    exact ⟨⟨z, (mem_red_iff z).mpr fun q => Subsingleton.elim ⊥ q ▸ (m z).mpr i⟩,hz,rfl⟩

end Power

section Fiber
variable {K : Type} [Field K] [Algebra k K]
  (x : X (CommAlgCat.of k K))

lemma finite_fiber (h : FiniteMap f) : Finite {y // f.app y = x} := by
  have sq := pb.isPullback f (ofPoint x)
  obtain ⟨B,⟨e⟩⟩ := h.affine sq
  let l := e.hom ≫ pb.fst _ _
  let r := e.hom ≫ pb.snd _ _
  let φ := r.app (𝟙 B)
  have sq' : IsPullback l (Spec.map φ) f (ofPoint x) := by
    rw [show Spec.map φ = r from ofPoint_app_id _]
    exact sq.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [l]) (by simp [r]) (by simp) (by simp)
  let : Algebra K B := φ.hom.toRingHom.toAlgebra
  have : Module.Finite K B := h.ring sq'
  choose g m n using fun y : {y // f.app y = x} =>
    sq'.exists_app y.val (𝟙 _) (by simpa using y.property)
  let v (y) : B →ₐ[K] K := { (g y).hom with
    commutes' a := congrArg (fun ψ => ψ.hom a) (n y) }
  refine Finite.of_injective v fun y z t => ?_
  have p : g y = g z := by
    change (_ : B ⟶ CommAlgCat.of k K) = _
    ext a
    exact congrArg (fun ψ => ψ a) t
  exact Subtype.ext (by rw [← m y, ← m z, p])

lemma lift_geom [IsAlgClosed K] (h : FiniteMap f)
    (m : point x ⊥ ∈ range (ptMap f)) : ∃ y, f.app y = x := by
  obtain ⟨t,ht⟩ := (range_ptMap_ofPoint x).symm.subset ⟨⊥,rfl⟩
  obtain ⟨q,e⟩ := h.finiteType.locallyFiniteType.exists_lift_geom (ofPoint x) t (by rwa [ht])
  refine ⟨q.app (𝟙 _), ?_⟩
  erw [← comp_app, e, ofPoint_app, map_id]

end Fiber

namespace Power

lemma degree (F : Map H G f) (h : FiniteMap f)
    {x} (hx : x ∈ range (ptMap f)) :
    ∃ n, 0 < n ∧ (∀ P : Power F n, P.Distinct → x ∈ range (ptMap P.g)) ∧
      (∀ Q : Power F (n+1), Q.Distinct → x ∉ range (ptMap Q.g)) := by
  obtain ⟨K,_,_,_,y,rfl⟩ :
      ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (y : X (CommAlgCat.of k K)), point y ⊥ = x := by
    clear hx
    induction x using Pt.inductionField with
    | point L z =>
      exact ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance,
        X.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k L _)) z,
        (point_map ..).trans (congrArg _ (Subsingleton.elim ..))⟩
  let D := {z // f.app z = y}
  obtain ⟨z,e⟩ := lift_geom y h hx
  have : Nonempty D := ⟨⟨z,e⟩⟩
  have : Finite D := finite_fiber y h
  let := Fintype.ofFinite D
  refine ⟨_, Fintype.card_pos (α := D), ?_, ?_⟩
  · intro P a
    let t := (Fintype.equivFin D).symm
    obtain ⟨u,q,-⟩ := a.all y _ (fun i => (t i).property) (Subtype.val_injective.comp t.injective)
    exact ⟨point u ⊥, by rw [ptMap_point, q]⟩
  · intro Q a m
    obtain ⟨u,q⟩ := lift_geom y Q.finiteMap m
    have := Fintype.card_le_of_injective
      (fun i => (⟨_,(Q.over u i).trans q⟩ : D))
      (fun _ _ r => a.inj u (congrArg Subtype.val r))
    simp [D] at this

variable {n : ℕ} {P : Power F n} {Q : Power F (n+1)}

lemma Distinct.complete (h : P.Distinct) (g : Q.Distinct)
    {K : Type} [Field K] [Algebra k K] (z : P.Z (CommAlgCat.of k K))
    (m : point (P.g.app z) ⊥ ∉ range (ptMap Q.g))
    (y) (e : f.app y = P.g.app z) : y ∈ range (P.tuple z) := by
  by_contra r
  obtain ⟨u,q,-⟩ := g.all _ (Fin.cons y (P.tuple z))
    (Fin.cases e (P.over z)) (Fin.cons_injective_iff.mpr ⟨r,h.inj z⟩)
  exact m ⟨point u ⊥, by rw [ptMap_point, q]⟩

lemma Distinct.perm (h : P.Distinct) (g : Q.Distinct)
    {K : Type} [Field K] [Algebra k K] (z w : P.Z (CommAlgCat.of k K))
    (e : P.g.app z = P.g.app w)
    (m : point (P.g.app z) ⊥ ∉ range (ptMap Q.g)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, P.tuple z i = P.tuple w (σ i) := by
  choose a t using fun i => h.complete g w (e ▸ m) _ ((P.over z i).trans e)
  have r : Function.Injective a :=
    fun _ _ p => h.inj z (by rw [← t, p, t])
  exact ⟨.ofBijective a ⟨r,Finite.surjective_of_injective r⟩, fun i => (t i).symm⟩

end Power
end OAI.NumberTheory.Langlands.AG.GD.Crystal
