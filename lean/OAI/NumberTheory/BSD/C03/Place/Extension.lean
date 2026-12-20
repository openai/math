module
public import OAI.NumberTheory.BSD.C03.Maps
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Extending natural transformations

For right exact functors out of the arithmetic category it suffices
to construct natural transformations on bundles.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function
namespace OAI.NumberTheory.BSD.AC

variable {A : AC} {D : Stage} {F G : AddFun A.C D} [F.RExact]

private theorem cov (A : AC) (X : A.C.Obj) :
    ∃ (B : A.Bundle) (q : B.obj ⟶ₒ X), Surjective q := by
  obtain ⟨Y,hY,q,hq⟩ := A.exists_cover X
  exact ⟨.mkObj A Y hY,q,hq⟩

/-- Equality on bundles suffices. -/
theorem nat_ext {α β : F.NatTrans G}
    (h : ∀ B : A.Bundle, α.app B.obj = β.app B.obj) :
    α = β := by
  apply AddFun.NatTrans.ext
  funext X
  obtain ⟨B,q,hq⟩ := cov A X
  apply (Hom.cancel_right (F.map_surjective hq)).mp
  rw [α.naturality, β.naturality, h]

theorem natIso_ext {α β : F.NatIso G}
    (h : ∀ B : A.Bundle, α.app B.obj = β.app B.obj) :
    α = β := by
  have he : α.hom = β.hom := nat_ext (by intro B; simp [h])
  apply AddFun.NatIso.ext
  funext X
  exact Iso.ext_hom <| congrArg (fun γ => γ.app X) he

theorem bundle_square {X : A.C.Obj} {B E : A.Bundle} {q : B.obj ⟶ₒ X}
    (hq : Surjective q) (f : E.obj ⟶ₒ X) :
    ∃ (P : A.Bundle) (a : P ⟶ᵦ B) (b : P ⟶ᵦ E),
      Surjective b.obj ∧ q ∘ₒ a.obj = f ∘ₒ b.obj := by
  let l := fst B.obj E.obj
  let r := snd B.obj E.obj
  let U := (q ∘ₒ l - f ∘ₒ r).ker
  let P := Bundle.mkObj A U.sub ((B.free.prod E.free).sub U)
  refine ⟨P, P.ofObj B (l ∘ₒ U.incl), P.ofObj E (r ∘ₒ U.incl), ?_, ?_⟩
  · intro y
    obtain ⟨x,hx⟩ := hq (f y)
    exact ⟨⟨(x,y), Hom.mem_ker.mpr (sub_eq_zero.mpr hx)⟩, rfl⟩
  · apply Hom.ext
    intro z
    have hz := Hom.mem_ker.mp (U.incl_mem z)
    exact sub_eq_zero.mp hz

private theorem factor {X Y Z : D.Obj} {q : X ⟶ₒ Y}
    (hq : Surjective q) (f : X ⟶ₒ Z) (h : q.ker ≤ f.ker) :
    ∃ g : Y ⟶ₒ Z, g ∘ₒ q = f := by
  let e := q.quotIso hq rfl
  refine ⟨f.descend _ h ∘ₒ e.symm.hom, Hom.ext (fun x => ?_)⟩
  have hx : e (q.ker.proj x) = q x := Hom.quotIso_proj ..
  change f.descend q.ker h (e.symm (q x)) = _
  rw [← hx, Iso.symm_apply_apply, Hom.descend_proj]

section
variable (a : (B : A.Bundle) → F.obj B.obj ⟶ₒ G.obj B.obj)
  (nat : ∀ {P B} (f : P ⟶ᵦ B), a B ∘ₒ F.map f.obj = G.map f.obj ∘ₒ a P)
include nat

private theorem extendAt (X : A.C.Obj) :
    ∃ g : F.obj X ⟶ₒ G.obj X,
      ∀ (E : A.Bundle) (f : E.obj ⟶ₒ X), g ∘ₒ F.map f = G.map f ∘ₒ a E := by
  obtain ⟨B,q,hq⟩ := cov A X
  let K := Bundle.mkObj A q.ker.sub (B.free.sub _)
  let i := K.ofObj B q.ker.incl
  have h : i.obj.RExact q := ⟨q.lexact_ker.exact, hq⟩
  have hk : (F.map q).ker ≤ (G.map q ∘ₒ a B).ker := by
    rw [← (F.map_rexact h).exact.range, Hom.range_le_ker, Hom.assoc, nat,
      ← Hom.assoc, ← AddFun.map_comp, h.exact.comp_zero, AddFun.map_zero, Hom.zero_comp]
  obtain ⟨g,hg⟩ := factor (F.map_surjective hq) _ hk
  refine ⟨g, fun E f => ?_⟩
  obtain ⟨P,u,v,hv,he⟩ := bundle_square hq f
  apply (Hom.cancel_right (F.map_surjective hv)).mp
  rw [Hom.assoc, ← AddFun.map_comp, ← he, AddFun.map_comp, ← Hom.assoc, hg,
    Hom.assoc, Hom.assoc (G.map f), nat, nat, ← Hom.assoc, ← AddFun.map_comp,
    he, AddFun.map_comp, Hom.assoc]

def extendNat : F.NatTrans G where
  app X := (extendAt a nat X).choose
  naturality {X Y} f := by
    obtain ⟨B,q,hq⟩ := cov A X
    apply (Hom.cancel_right (F.map_surjective hq)).mp
    rw [Hom.assoc, ← AddFun.map_comp, (extendAt a nat Y).choose_spec,
      AddFun.map_comp, Hom.assoc, Hom.assoc, (extendAt a nat X).choose_spec]

theorem extendNat_app (B : A.Bundle) :
    (extendNat a nat).app B.obj = a B := by
  simpa [extendNat] using (extendAt a nat B.obj).choose_spec B B.obj.id

end

variable [G.RExact]
variable (a : (B : A.Bundle) → F.obj B.obj ≅ₒ G.obj B.obj)
  (nat : ∀ {P B} (f : P ⟶ᵦ B),
    (a B).hom ∘ₒ F.map f.obj = G.map f.obj ∘ₒ (a P).hom)
include nat

private theorem bijective (X : A.C.Obj) :
    Bijective ((extendNat (fun B => (a B).hom) nat).app X) := by
  let α := extendNat (fun B => (a B).hom) nat
  have inv {P B} (f : P ⟶ᵦ B) :
      (a B).symm.hom ∘ₒ G.map f.obj = F.map f.obj ∘ₒ (a P).symm.hom := by
    apply (Hom.cancel_left (a B).bijective.1).mp
    rw [← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp, ← Hom.assoc, nat, Hom.assoc,
      Iso.hom_symm_comp, Hom.comp_id]
  let β := extendNat (fun B => (a B).symm.hom) inv
  have hl : β.comp α = .id F := by
    apply nat_ext
    intro B
    rw [AddFun.NatTrans.comp_app, extendNat_app, extendNat_app, Iso.symm_hom_comp,
      AddFun.NatTrans.id_app]
  have hr : α.comp β = .id G := by
    apply nat_ext
    intro B
    rw [AddFun.NatTrans.comp_app, extendNat_app, extendNat_app, Iso.hom_symm_comp,
      AddFun.NatTrans.id_app]
  exact bijective_iff_has_inverse.mpr ⟨β.app X,
    fun x => congrArg (fun γ => γ.app X x) hl, fun y => congrArg (fun γ => γ.app X y) hr⟩

def extendIso : F.NatIso G where
  app X := ⟨_, bijective a nat X⟩
  naturality := (extendNat (fun B => (a B).hom) nat).naturality

theorem extendIso_app (B : A.Bundle) : (extendIso a nat).app B.obj = a B :=
  Iso.ext_hom (extendNat_app (fun E => (a E).hom) nat B)

end OAI.NumberTheory.BSD.AC
