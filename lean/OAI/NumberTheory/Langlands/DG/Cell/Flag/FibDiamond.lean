module

public import OAI.NumberTheory.Langlands.DG.Cell.Fib

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory Diag

variable {L : Shape} {C : DGCat} {D : DGCat} {F : Strict C D}
  {r : L.Hom K}

namespace Flag

theorem cycle_over {X Y : C.Obj} (s : Function.Surjective (@F.map X Y))
    (i : X ⟶ Y) (z : D.Z (F.obj X) (F.obj Y)) (e : F.h.map i = D.π z) :
    ∃ u, C.π u = i ∧ F.zmap u = z := by
  obtain ⟨v,rfl⟩ := C.π_surjective i
  rw [F.h_map_π] at e
  obtain ⟨t,ht,dt⟩ := D.π_eq_iff.mp e.symm
  obtain ⟨f,d,p⟩ := F.map.split_surj s
  let u : C.Z X Y := ⟨(C.hom X Y).d (f t) + v.1,
    ((d ht).d).add v.2.1, by
      change (C.hom X Y).d _ = 0
      rw [map_add,Ch.dd,zero_add]; exact v.2.2⟩
  refine ⟨u,C.π_eq_iff.mpr ⟨_,d ht,(add_sub_cancel_right ..).symm⟩,Subtype.ext ?_⟩
  change _ = z.1 - F.map v.1 at dt
  change F.map ((C.hom X Y).d (f t) + v.1) = _
  rw [map_add,← F.map.d,p,dt,sub_add_cancel]

theorem rep_over {X Y : C.Obj} (s : Function.Surjective (@F.map X Y))
    (i : X ≅ Y) (B : Flag D) (p : F.obj X = B.src) (q : F.obj Y = B.tgt)
    (e : F.h.map i.hom ≫ eqToHom q = eqToHom p ≫ D.π B.u) :
    ∃ A : Flag C, X = A.src ∧ Y = A.tgt ∧ go F A = B := by
  obtain ⟨_,_,z,hz⟩ := B
  cases p; cases q

  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id] at e
  obtain ⟨u,a,b⟩ := cycle_over s i.hom z e
  exact ⟨mk X Y u (by rw [a]; infer_instance),rfl,rfl,ext rfl rfl (heq_of_eq b)⟩


theorem fill_corner {S E : DGCat} (P : Strict S C) (Q : Strict S E)
    (F : Strict C D) (G : Strict E D) (w₀ : F.comp P = G.comp Q)
    (surj : ∀ X Y, Function.Surjective (@F.map X Y))
    (fill : ∀ g (A : Flag C) (B : Flag E), P.obj g = A.src → Q.obj g = B.src →
      go F A = go G B → ∃ T : Flag S, g = T.src ∧ go P T = A ∧ go Q T = B)
    (a : C.Obj) (b : E.Obj) (w : F.obj a = G.obj b)
    (u : S.Obj) (i : P.obj u ≅ a) (j : Q.obj u ≅ b)
    (e : F.h.map i.hom ≫ eqToHom w =
      eqToHom (congrArg (fun f => Strict.obj f u) w₀) ≫ G.h.map j.hom) :
    ∃ v, P.obj v = a ∧ Q.obj v = b := by
  obtain ⟨z,ez⟩ := E.π_surjective j.hom
  let B := mk _ _ z (by rw [ez]; infer_instance)
  rw [← ez,Strict.h_map_π] at e
  have p := congrArg (fun f => Strict.obj f u) w₀
  obtain ⟨A,s,t,ab⟩ := rep_over (surj _ _) i (go G B) p w e

  obtain ⟨T,_,ea,eb⟩ := fill u A B s rfl ab
  exact ⟨T.tgt,(congrArg tgt ea).trans t.symm,congrArg tgt eb⟩

end Flag

end Cell
end OAI.NumberTheory.Langlands.DG
