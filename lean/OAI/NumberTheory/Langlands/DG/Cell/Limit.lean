module

public import OAI.NumberTheory.Langlands.DG.Cell.Local

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open Filter

variable {C : DGCat} {x y z : K.Obj → C.Obj}

structure Arrives (n : ℤ) (p : ℕ → K.Co C x y) (P : K.Co C x y) : Prop where
  deg : Deg n P
  term (k) : Deg n (p k)
  atEdge {i j} (a : K.edge i j) : ∀ᶠ k in atTop, val (p k) a = val P a

theorem exists_limit {n} (p : ℕ → K.Co C x y) (hp : ∀ k, Deg n (p k))
    (h : ∀ {i j} (a : K.edge i j), ∀ᶠ k in atTop, val (p (k+1)) a = val (p k) a) :
    ∃ P, Arrives n p P := by
  have t (i j) (a : K.edge i j) : ∃ b, ∀ᶠ k in atTop, val (p k) a = b := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp (h a)
    refine ⟨val (p k) a,eventually_atTop.mpr ⟨k, ?_⟩⟩
    intro l le
    induction l,le using Nat.le_induction with
    | base => rfl
    | succ _ le ih => exact (hk _ le).trans ih
  choose f hf using t
  let g i j : K.edge i j →ₗ[ℚ] C.hom (x i) (y j) := {
    toFun := f i j
    map_add' a b := by
      obtain ⟨_,ha,hb,hab⟩ := ((hf _ _ a).and ((hf _ _ b).and (hf _ _ (a+b)))).exists
      rw [← hab,map_add,ha,hb]

    map_smul' q a := by
      obtain ⟨_,ha,hqa⟩ := ((hf _ _ a).and (hf _ _ (q • a))).exists
      rw [← hqa,map_smul,ha]
      rfl }
  have dg (i j) : OfDeg n (g i j) := by
    intro _ a ha
    obtain ⟨k,e⟩ := (hf _ _ a).exists
    change Deg _ (f i j a)
    rw [← e]
    exact (hp k).val ha
  exact ⟨mkCo (g _ _) n dg, deg_co.mpr fun {_ _} => dg _ _,hp,fun _ => hf ..⟩

namespace Arrives

variable {p p' : ℕ → K.Co C x y} {P P' : K.Co C x y} {n : ℤ}

theorem const (h : Deg n P) : Arrives n (fun _ => P) P :=
  ⟨h,fun _ => h,fun _ => .of_forall fun _ => rfl⟩

theorem add (h : Arrives n p P) (h' : Arrives n p' P') :
    Arrives n (fun k => p k + p' k) (P + P') :=
  ⟨h.deg.add h'.deg,fun k => (h.term k).add (h'.term k), fun a =>
    ((h.atEdge a).and (h'.atEdge a)).mono fun _ ⟨e,f⟩ => by
      rw [map_add,LinearMap.add_apply,e,f,map_add,LinearMap.add_apply]⟩

theorem sub (h : Arrives n p P) (h' : Arrives n p' P') :
    Arrives n (fun k => p k - p' k) (P - P') :=
  ⟨h.deg.sub h'.deg,fun k => (h.term k).sub (h'.term k), fun a =>
    ((h.atEdge a).and (h'.atEdge a)).mono fun _ ⟨e,f⟩ => by

      rw [map_sub,LinearMap.sub_apply,e,f,map_sub,LinearMap.sub_apply]⟩

theorem smul (h : Arrives n p P) (r : ℚ) :
    Arrives n (fun k => r • p k) (r • P) :=
  ⟨h.deg.smul _,fun k => (h.term k).smul _, fun a =>
    (h.atEdge a).mono fun _ e => by
      rw [map_smul,LinearMap.smul_apply,e,map_smul,LinearMap.smul_apply]⟩

theorem diff (h : Arrives n p P) :
    Arrives (n+1) (fun k => (K.Co C _ _).d (p k)) ((K.Co C _ _).d P) :=
  ⟨h.deg.d,fun k => (h.term k).d, fun a =>
    ((h.atEdge a).and (h.atEdge ((K.edge _ _).d a))).mono fun k ⟨e,f⟩ => by
      rw [val_d (h.term k),val_d h.deg,e,f]⟩

theorem prod {q : ℕ → K.Co C y z} {Q} {m}
    (g : Arrives m q Q) (h : Arrives n p P) :
    Arrives (m+n) (fun k => conv (q k) (p k)) (conv Q P) := by
  refine ⟨conv_deg g.deg h.deg, fun k => conv_deg (g.term k) (h.term k), ?_⟩
  intro i j a
  have cross' (d : K.duo i j) :
      ∀ᶠ k in atTop, cross n (q k) (p k) i j d = cross n Q P i j d := by
    induction d using Gr.duo_induction with
    | zero => exact .of_forall fun _ => by rw [map_zero,map_zero]
    | add _ _ u v => exact (u.and v).mono fun _ ⟨u,v⟩ => by rw [map_add,u,v,map_add]

    | join _ _ b _ _ c _ =>
      exact ((g.atEdge ((K.edge _ _).signs n b)).and (h.atEdge c)).mono fun _ ⟨u,v⟩ => by
        rw [cross_join,u,v,cross_join]
  exact (cross' (K.delta a)).mono fun k e => by
    rw [val_conv _ (h.term k),e,val_conv _ h.deg]

theorem zero (h : Arrives n p P)
    (e : ∀ {i j} (a : K.edge i j), ∀ᶠ k in atTop, val (p k) a = 0) : P = 0 := by
  refine ext_co fun _ _ a => ?_
  obtain ⟨_,t,s⟩ := ((h.atEdge a).and (e a)).exists
  rw [← t,s,map_zero,LinearMap.zero_apply]

end Arrives

end Cell
end OAI.NumberTheory.Langlands.DG
