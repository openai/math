module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.MV
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Fiber
public import Mathlib.Topology.Sets.Opens

/-! A small API for presheaves of (nonnegative cochain) complexes on opens. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti
open EtaleTheory TopologicalSpace

structure Port (X : Type*) [TopologicalSpace X] where
  obj : Opens X → Cx
  res {U V} : V ≤ U → (obj U).Hom (obj V)
  id (U i x) : (res (le_refl U)).f i x = x
  comp {U V W} (h : V ≤ U) (k : W ≤ V) (i x) :
    (res k).f i ((res h).f i x) = (res (k.trans h)).f i x

namespace Port

variable {X : Type*} [TopologicalSpace X] (P Q : Port X)
variable {U V W : Opens X}

@[simp] lemma idH (U i x) : (P.res (le_refl U)).H i x = x := by
  induction x using Cx.induction
  exact Cx.cls_congr _ (P.id ..)

lemma compH (h : V ≤ U) (k : W ≤ V) (i x) :
    (P.res k).H i ((P.res h).H i x) = (P.res (k.trans h)).H i x := by
  induction x using Cx.induction
  exact Cx.cls_congr _ (P.comp ..)

structure Good : Prop where
  empty (i) : Subsingleton ((P.obj ⊥).X i)
  mv (U V : Opens X) : Cx.MV (P.res (le_sup_left (a := U) (b := V))) (P.res le_sup_right)
    (P.res inf_le_left) (P.res inf_le_right)

def DiesNear (K : Set X) (i : ℕ) {U} (x : (P.obj U).H i) : Prop :=
  ∃ (V : Opens X) (h : V ≤ U), K ⊆ V ∧ (P.res h).H i x = 0

def ZeroNear (K : Set X) : Prop :=
  ∀ i ⦃U : Opens X⦄, K ⊆ U → ∀ x : (P.obj U).H i, P.DiesNear K i x

lemma zeroNear_univ : P.ZeroNear Set.univ ↔ (P.obj ⊤).Acyclic := by
  constructor
  · intro h i
    refine ⟨fun x y => sub_eq_zero.mp ?_⟩
    obtain ⟨V,r,l,e⟩ := h i (U := ⊤) (subset_refl _) (x - y)
    obtain rfl : V = ⊤ := top_unique l
    rwa [idH] at e
  · intro h i U l x
    exact ⟨⊤, l, subset_refl _, (h i).allEq _ _⟩

structure Hom where
  app (U : Opens X) : (P.obj U).Hom (Q.obj U)
  nat {U V : Opens X} (h : V ≤ U) (i x) :
    (app V).f i ((P.res h).f i x) = (Q.res h).f i ((app U).f i x)

namespace Hom
variable {P Q} (f : P.Hom Q)

lemma natH (h : V ≤ U) (i x) :
    (f.app V).H i ((P.res h).H i x) = (Q.res h).H i ((f.app U).H i x) :=
  Cx.comm_H (f.nat h) i x

structure QINear (K : Set X) : Prop where
  inj (i) {U : Opens X} : K ⊆ U → ∀ x, (f.app U).H i x = 0 → P.DiesNear K i x
  surj (i) {U : Opens X} : K ⊆ U → ∀ x, ∃ (V : Opens X) (h : V ≤ U),
    K ⊆ V ∧ ∃ y, (f.app V).H i y = (Q.res h).H i x

lemma qiNear_of_basis {K : Set X}
    (h : ∀ U : Opens X, K ⊆ U → ∃ V ≤ U, K ⊆ V ∧ (f.app V).QI) :
    f.QINear K := by
  constructor
  · intro i U u x hx
    obtain ⟨V,r,v,d⟩ := h U u
    exact ⟨V,r,v,(d i).1 (by rw [natH,hx,map_zero,map_zero])⟩
  · intro i U u x
    obtain ⟨V,r,v,d⟩ := h U u
    exact ⟨V,r,v,(d i).2 _⟩

def fiber : Port X where
  obj U := (f.app U).fiber
  res {U V} h := (f.app U).mapFiber (f.app V) (P.res h) (Q.res h) (f.nat h)
  id U i x := Prod.ext (P.id ..) (by cases i; rfl; exact Q.id ..)
  comp h k i x := Prod.ext (P.comp ..) (by cases i; rfl; exact Q.comp ..)

lemma qiNear_iff (K : Set X) : f.QINear K ↔ f.fiber.ZeroNear K := by
  constructor
  · intro h i U u x
    obtain ⟨V,r,v,eq⟩ := h.inj i u ((f.app U).outFiber.H i x)
      (((f.app U).exact_out i).apply_apply_eq_zero _)
    have e : (f.app V).outFiber.H i ((f.fiber.res r).H i x) = 0 :=
      ((f.app U).out_map _ _ _ (f.nat r) i x).trans eq
    cases i with
    | zero =>
      exact ⟨V,r,v,(f.app V).out_injective (e.trans (map_zero _).symm)⟩
    | succ i =>
      obtain ⟨y,hy⟩ := ((f.app V).exact_fiber i _).mp e
      obtain ⟨W,s,w,z,hz⟩ := h.surj i v y
      refine ⟨W,s.trans r,w,?_⟩
      rw [← compH _ r s, ← hy]
      exact ((f.app V).map_loop _ _ _ (f.nat s) i y).trans
        (((f.app W).exact_loop i _).mpr ⟨z,hz⟩)
  · intro h
    constructor
    · intro i U u x e
      obtain ⟨x,rfl⟩ := ((f.app U).exact_out i _).mp e
      obtain ⟨V,r,v,d⟩ := h i u x
      refine ⟨V,r,v,((f.app U).out_map _ _ _ (f.nat r) i x).symm.trans ?_⟩
      exact (congrArg _ d).trans (map_zero _)
    · intro i U u x
      obtain ⟨V,r,v,d⟩ := h _ u ((f.app U).loop i x)
      refine ⟨V,r,v,((f.app V).exact_loop i _).mp ?_⟩
      exact ((f.app U).map_loop _ _ _ (f.nat r) i x).symm.trans d

lemma qiNear_univ : f.QINear Set.univ ↔ (f.app ⊤).QI :=
  (f.qiNear_iff _).trans (f.fiber.zeroNear_univ.trans (f.app ⊤).qi_fiber.symm)

end Hom

/-- Mayer–Vietoris in a single degree. -/
structure Fine (i : ℕ) : Prop where
  empty : Subsingleton ((P.obj ⊥).X i)
  sep {U V : Opens X} (x y) : (P.res (le_sup_left (a := U) (b := V))).f i x =
    (P.res le_sup_left).f i y →
    (P.res le_sup_right).f i x = (P.res le_sup_right).f i y → x = y
  glue {U V : Opens X} (x y) : (P.res (inf_le_left (a := U) (b := V))).f i x =
    (P.res inf_le_right).f i y →
    ∃ z, (P.res (le_sup_left (b := V))).f i z = x ∧ (P.res le_sup_right).f i z = y
  split {U V : Opens X} (z : (P.obj (U ⊓ V)).X i) :
    ∃ x y, (P.res inf_le_left).f i x - (P.res inf_le_right).f i y = z

lemma good_iff : P.Good ↔ ∀ i, P.Fine i := by
  constructor
  · intro h i
    refine ⟨h.empty i, ?_, ?_, ?_⟩
    · exact fun {U V} x y e f => (h.mv U V i).inj (Prod.ext e f)
    · intro U V x y e
      obtain ⟨z,t⟩ := ((h.mv U V i).exact (x,y)).mp (sub_eq_zero.mpr e)
      exact ⟨z, congrArg Prod.fst t, congrArg Prod.snd t⟩
    · intro U V z
      obtain ⟨p,hp⟩ := (h.mv U V i).surj z
      exact ⟨p.1,p.2,hp⟩
  · intro h
    refine ⟨fun i => (h i).empty, ?_⟩
    intro U V i
    constructor
    · exact fun _ _ e => (h i).sep _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)
    · intro x
      constructor
      · intro e
        obtain ⟨z,a,b⟩ := (h i).glue x.1 x.2 (sub_eq_zero.mp e)
        exact ⟨z,Prod.ext a b⟩
      · rintro ⟨z,rfl⟩
        exact sub_eq_zero.mpr ((P.comp le_sup_left inf_le_left i z).trans
          (P.comp le_sup_right inf_le_right i z).symm)
    · intro z
      obtain ⟨x,y,e⟩ := (h i).split z
      exact ⟨(x,y),e⟩

def shift : Port X where
  obj U := (P.obj U).shift
  res h := (P.res h).shift
  id U i x := by cases i; rfl; exact P.id ..
  comp h k i x := by cases i; rfl; exact P.comp ..

lemma good_shift (p : P.Good) : P.shift.Good := by
  rw [good_iff] at p ⊢
  intro i
  cases i with
  | zero => exact ⟨⟨fun _ _ => rfl⟩,fun _ _ _ _ => rfl,fun _ _ _ => ⟨0,rfl,rfl⟩,fun _ => ⟨0,0,rfl⟩⟩
  | succ i => exact ⟨(p i).empty,(p i).sep,(p i).glue,(p i).split⟩

lemma Hom.good_fiber {P Q : Port X} (f : P.Hom Q) (p : P.Good) (q : Q.Good) : f.fiber.Good := by
  rw [good_iff]
  intro i
  have p := P.good_iff.mp p i
  have q := Q.shift.good_iff.mp (Q.good_shift q) i
  constructor
  · exact ⟨fun _ _ => Prod.ext (p.empty.allEq ..) (q.empty.allEq ..)⟩
  · intro U V x y a b
    exact Prod.ext (p.sep _ _ (congrArg Prod.fst a) (congrArg Prod.fst b))
      (q.sep _ _ (congrArg Prod.snd a) (congrArg Prod.snd b))
  · intro U V x y e
    obtain ⟨z,a,b⟩ := p.glue x.1 y.1 (congrArg Prod.fst e)
    obtain ⟨z',a',b'⟩ := q.glue (U := U) (V := V) x.2 y.2 (congrArg Prod.snd e)
    exact ⟨(z,z'), Prod.ext a a', Prod.ext b b'⟩
  · intro U V z
    obtain ⟨x,y,e⟩ := p.split z.1
    obtain ⟨x',y',e'⟩ := q.split (U := U) (V := V) z.2
    exact ⟨(x,x'),(y,y'),Prod.ext e e'⟩

end Port
end OAI.AlgebraicGeometry.Langlands.Betti
