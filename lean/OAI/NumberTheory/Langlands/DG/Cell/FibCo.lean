module

public import OAI.NumberTheory.Langlands.DG.Chain.GrSplit
public import OAI.NumberTheory.Langlands.DG.DuoInject
public import OAI.NumberTheory.Langlands.DG.Cell.Affine
public import OAI.NumberTheory.Langlands.DG.Weak

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory Diag

variable {L : Shape} {C : DGCat} {D : DGCat} {F : Strict C D}
  {r : L.Hom K}

abbrev over (r : L.Hom K) (x : K.Obj → C.Obj) : L.Obj → C.Obj :=
  reassign r.raw (.id C) x

variable {x y : K.Obj → C.Obj} {n : ℤ}

/-- Raw cochain action of a restriction. -/
def overMap (r : L.Hom K) : Chain (K.Co C x y) (L.Co C (over r x) (over r y)) :=
  bothMap r.raw (.id C)

def pushMap (F : Strict C D) : Chain (K.Co C x y) (K.Co D (push F x) (push F y)) :=
  bothMap K.rid F

theorem val_over (r : L.Hom K) (p : K.Co C x y) {i j} (a : L.edge i j) :
    val (overMap r p) a = val p (r.map a) :=
  val_both r.raw (.id C) p a

theorem val_push (F : Strict C D) (p : K.Co C x y) {i j} (a : K.edge i j) :
    val (pushMap F p) a = F.map (val p a) :=
  val_both K.rid F p a

theorem push_over (F : Strict C D) (r : L.Hom K) (p : K.Co C x y) :
    pushMap F (overMap r p) = overMap r (pushMap F p) :=
  ext_co fun {_ _} a => by rw [val_push,val_over,val_over r (pushMap F p),val_push]

theorem lift_over (m : r.Mono) {p : L.Co C (over r x) (over r y)} (dp : Deg n p) :
    ∃ s : K.Co C x y, Deg n s ∧ overMap r s = p := by
  choose g d e using fun i j => (@r.map i j).split_inj (m.2 i j)
  let A (z : K.Obj × K.Obj) :=
    { f : K.edge z.1 z.2 →ₗ[ℚ] C.hom (x z.1) (y z.2) // OfDeg n f }
  have hn (z) : Nonempty (A z) := ⟨⟨0,fun {_ _} _ => Deg.zero ..⟩⟩
  obtain ⟨t,h⟩ := section_extend (m.1.prodMap m.1) A (fun z =>
    ⟨val (K := L) (f := over r x) (g := over r y) p ∘ₗ g z.1 z.2, fun {_ _} h => dp.val (d z.1 z.2 h)⟩)
  refine ⟨mkCo (fun {i j} => (t (i,j)).1) n (fun i j => (t (i,j)).2),
    deg_co.mpr (fun {i j} => (t (i,j)).2), ext_co ?_⟩
  intro i j a
  rw [val_over,val_mkCo]
  have eq : (t (r.obj i,r.obj j)).1 = val (K := L) (f := over r x) (g := over r y) p ∘ₗ g i j :=
    congrArg Subtype.val (h (i,j))
  rw [eq,LinearMap.comp_apply,e]

theorem lift_push (h : F.Fib) {q : K.Co D (push F x) (push F y)} (dq : Deg n q) :
    ∃ s : K.Co C x y, Deg n s ∧ pushMap F s = q ∧
      ∀ {i j} (a : K.edge i j), val q a = 0 → val s a = 0 := by

  choose f d e using fun i j => (@F.map (x i) (y j)).split_surj (h.surj _ _)
  have Df i j : OfDeg n (f i j ∘ₗ val q) := fun {_ _} h => d i j (dq.val h)
  refine ⟨mkCo _ n Df, deg_co.mpr (fun {_ _} => Df _ _), ext_co ?_,?_⟩
  · intro i j a
    rw [val_push,val_mkCo,LinearMap.comp_apply,e]
  · intro i j a ha
    rw [val_mkCo,LinearMap.comp_apply,ha,map_zero]

theorem lift_corner (m : r.Mono) (h : F.Fib) {p : L.Co C (over r x) (over r y)}
    {q : K.Co D (push F x) (push F y)} (dp : Deg n p) (dq : Deg n q)
    (w : pushMap F p = overMap r q) :
    ∃ s : K.Co C x y, Deg n s ∧ overMap r s = p ∧ pushMap F s = q := by
  obtain ⟨t,dt,rfl⟩ := lift_over m dp
  obtain ⟨s,ds,e,z⟩ := lift_push h (dq.sub ((pushMap F).deg dt))
  have k : overMap r (q - pushMap F t) = 0 := by
    rw [map_sub,← push_over,w,sub_self]
  have l : overMap r s = 0 := by
    refine ext_co fun {_ _} a => ?_
    rw [val_over,map_zero,LinearMap.zero_apply]
    apply z
    rw [← val_over,k,map_zero,LinearMap.zero_apply]
  exact ⟨s+t,ds.add dt,by rw [map_add,l,zero_add],by rw [map_add,e,sub_add_cancel]⟩

theorem lift_points (m : r.Mono) (h : F.Fib) {p : L.Co C (over r x) (over r y)}
    {q : K.Co D (push F x) (push F y)} (dp : Deg n p) (dq : Deg n q)
    (w : pushMap F p = overMap r q)
    (v : ∀ i, C.hom (x i) (y i)) (dv : ∀ i, Deg n (v i))
    (vp : ∀ i, val p (L.point i) = v (r.obj i))
    (vq : ∀ i, val q (K.point i) = F.map (v i)) :
    ∃ s : K.Co C x y, Deg n s ∧ (∀ i, val s (K.point i) = v i) ∧
      overMap r s = p ∧ pushMap F s = q := by
  obtain ⟨s,ds,rfl,rfl⟩ := lift_corner m h dp dq w
  let u i := v i - val s (K.point i)
  have du i : Deg n (u i) :=
    (dv i).sub (by simpa only [add_zero] using ds.val (K.deg_point i))
  have eu i : u (r.obj i) = 0 := by unfold u; rw [← vp,val_over,r.map_point,sub_self]
  have zu i : F.map (u i) = 0 := by unfold u; rw [map_sub,← vq,val_push,sub_self]
  have e : overMap r (K.vertexCo C x y u n du) = 0 := by
    apply ext_co
    intro i j a
    rw [val_over,map_zero,LinearMap.zero_apply]
    induction a using L.edge_induction with
    | add _ _ _ _ p q => rw [map_add,map_add,p,q,zero_add]
    | point => rw [map_smul,r.map_point,map_smul,K.vertexCo_pt,eu,smul_zero]
    | ker _ _ _ _ _ ha => rw [K.vertexCo_ker]; rwa [r.map_eps]

  have z : pushMap F (K.vertexCo C x y u n du) = 0 := by
    apply ext_co
    intro i j a
    rw [val_push,map_zero,LinearMap.zero_apply]
    induction a using K.edge_induction with
    | add _ _ _ _ p q => rw [map_add,map_add,p,q,zero_add]
    | point => rw [map_smul,K.vertexCo_pt,map_smul,zu,smul_zero]
    | ker _ _ _ _ _ ha => rw [K.vertexCo_ker _ _ _ _ ha,map_zero]
  refine ⟨K.vertexCo C x y u n du + s,(K.vertexCo_deg ..).add ds,
    fun i => ?_,by rw [map_add,e,zero_add],by rw [map_add,z,zero_add]⟩
  rw [map_add,LinearMap.add_apply,K.vertexCo_pt]
  exact sub_add_cancel ..

end Cell
end OAI.NumberTheory.Langlands.DG
