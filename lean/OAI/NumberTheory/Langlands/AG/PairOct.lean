module

public import OAI.NumberTheory.Langlands.AG.KoszETensor

/-! # Multiplication of stamps in WK, via an octahedron -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace BComplex

namespace Oct

variable {R : Type} [CommRing R] {A B C : BComplex R}
variable (f : Hom A B) (g : Hom B C)

def i : Hom (cone f) (cone (g.comp f)) :=
  coneMap (a := A.id) (b := g) rfl

def p : Hom (cone (g.comp f)) (cone g) :=
  coneMap (a := f) (b := C.id) rfl

def q : Hom (cone g) (cone f).shift :=
  (inCone f).shift.comp (outCone g)

@[simp] lemma i_m (b a) : (i f g).m (b,a) = (g.m b,a) := rfl

def incl : Hom (cone g) (cone (i f g)) where
  m := (LinearMap.inl ..).prodMap (LinearMap.inl ..)
  p_m := by
    rintro k ⟨c,b⟩
    change (cone (i f g)).p k ((c,0),(b,0)) = _
    rw [cone_p,cone_p,cone_p,map_zero,map_zero]; rfl
  d_m := by
    rintro ⟨c,b⟩
    change (cone (i f g)).d ((c,0),(b,0)) =
      ((C.d c + g.m b,0),(-B.d b,0))
    simp
    exact Prod.ext rfl (zero_add 0)


def ret : Hom (cone (i f g)) (cone g) where
  m := ((LinearMap.fst ..).comp (LinearMap.fst ..)).prod
    ((f.m.comp ((LinearMap.snd ..).comp (LinearMap.fst ..))) +
      ((LinearMap.fst ..).comp (LinearMap.snd ..)))
  p_m := by
    rintro k ⟨⟨c,a⟩,b,z⟩
    change (cone g).p k (c,f.m a+b) = _
    rw [cone_p,map_add,f.p_m]; rfl
  d_m := by
    rintro ⟨⟨c,a⟩,b,z⟩
    change (cone g).d (c,f.m a+b) =
      (C.d c + g.m (f.m a) + g.m b, f.m (-A.d a+z) + -(B.d b+f.m z))
    rw [cone_d,map_add,map_add,map_add,map_neg,f.d_m]
    simp [add_assoc]
    exact add_comm ..

lemma retract : (cone (i f g)).id ≈ₕ (incl f g).comp (ret f g) := by
  refine ⟨(0 : _ →ₗ[R] _).prod
    ((0 : _ →ₗ[R] _).prod ((LinearMap.snd ..).comp (LinearMap.fst ..))), ?_, ?_⟩
  · rintro k ⟨⟨c,a⟩,b,z⟩
    change (cone (i f g)).p _ ((0,0),(0,a)) = _
    rw [cone_p,cone_p,cone_p,map_zero,map_zero,map_zero]; rfl
  · rintro ⟨⟨c,a⟩,b,z⟩
    change ((c,a),(b,z)) - ((c,0),(f.m a+b,0)) =
      (cone (i f g)).d ((0,0),(0,a)) + ((0,0),(0,-A.d a+z))
    simp
    change (0,a) = (0,0) + (g.m 0,a) + (0,0); simp


lemma triangle : Triangle (i f g) (p f g) (q f g) := by
  refine ⟨ret f g, ⟨incl f g,(retract f g).symm,?_⟩, ?_, ?_⟩
  · apply rel_ext; rintro ⟨c,b⟩
    exact Prod.ext rfl (by change f.m 0 + b = b; simp)
  · exact rel_ext (fun x => Prod.ext rfl (add_zero _))
  · exact (retract f g).symm.post (outCone _)

end Oct

end BComplex

open CategoryTheory BComplex Mesh
variable {k : Type} [CommRing k]

lemma WPerf.triangle_pair_comp {X : Space k} {F : Arrows X}
    {M N P : MD F.mesh} {m : M.Bun} {n : N.Bun} {p : P.Bun}
    (f : M ⟶ N) (g : N ⟶ P) :
    WPerf.Triangle (WPerf.pair f m n) (WPerf.pair (f ≫ g) m p) (WPerf.pair g n p) := by
  let u := f.single 0
  let v := g.single 0
  refine ⟨⟨fun x => Oct.i (u.app x) (v.app x),fun a => ?_⟩,
    ⟨fun x => Oct.p (u.app x) (v.app x),fun a => ?_⟩,
    (fun x => Oct.q (u.app x) (v.app x)), (fun a => ?_), fun x => Oct.triangle ..⟩
  · exact rel_ext (fun z => Prod.ext (g.nat a z.1) rfl)
  · exact rel_ext (fun z => Prod.ext rfl (f.nat a z.2))
  · exact rel_ext (fun _ => Prod.ext rfl (map_zero (M.map a)))


variable {X : Space k} {G : GD X} (s t : EStamp G)

open scoped TensorProduct

def EStamp.roll : (s.mul t).L.sheaf ⟶ t.L.sheaf :=
  EQC.tensorHom s.e (𝟙 _) ≫ (EQC.tensorLid _).hom

lemma EStamp.roll_e : s.roll t ≫ t.e = (s.mul t).e := by
  apply EQC.hom_ext
  apply QC.hom_ext; intro A x v
  change (s.L.sheaf.val.tensor t.L.sheaf.val).obj x at v
  induction v using QC.tensor_induction with
  | zero => simp
  | add _ _ h i => erw [QC.Hom.app_add,QC.Hom.app_add,h,i]
  | tmul v w => exact t.e.hom.app_smul x (s.e.hom.app x v) w

namespace WPerf

def loop : WPerf X G.steps :=
  pair (s.roll t).md (s.mul t).L.bun t.L.bun

lemma kosz_loop :
    ((koszE s).tensor (line t.L)).Iso (loop s t) :=
  tensor_pair (EQC.cross (.refl _)) (EQC.cross (EQC.tensorLid _))
    _ _ (fun _ _ _ _ => rfl)

lemma triangle_loop :
    WPerf.Triangle (loop s t) (koszE (s.mul t)) (koszE t) := by
  have h : (s.roll t).md ≫ t.e.md = (s.mul t).e.md := congrArg EQC.Hom.md (s.roll_e t)
  unfold koszE; rw [←h]
  exact triangle_pair_comp _ _


private lemma supp_iso {P Q : WPerf X G.steps} (i : P.Iso Q) {u} (h : P.Supp u) : Q.Supp u := by
  intro A a x p hx
  obtain ⟨f,i⟩ := i
  obtain ⟨g,_,e⟩ := i x
  have z : (P.obj x).id ≈ₕ 0 := h a x p hx
  exact e.symm.trans (((z.pre g).post (f.app x)).trans (rel_ext (fun _ => map_zero (f.app x).m)))

end WPerf

lemma WK.koszE_mul {u} (hs : s.supp ⊆ u) (ht : t.supp ⊆ u) :
    koszE (s.mul t) (t := u) (by simp [hs,ht]) =
    mul Set.inter_subset_left (koszE s hs) (LE t.L) + koszE t ht := by
  unfold koszE LE
  have a := WPerf.kosz_loop s t
  rw [mul_of]
  rw [of_iso a _ (WPerf.supp_iso a _)]
  exact of_triangle _ _ _ (WPerf.triangle_loop s t)
  exact ((WPerf.koszE_supp s).mono hs).tensor (WPerf.supp_univ _) Set.inter_subset_left

end OAI.NumberTheory.Langlands.AG
