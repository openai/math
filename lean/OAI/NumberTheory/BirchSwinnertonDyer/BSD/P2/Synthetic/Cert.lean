module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Binary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Insert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Lines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

open Test Box Log

instance positive_H : Positive Pole.H := ⟨by change 0 < Pole.H.width; simp⟩

variable {D : Type*} [Category* D] [Abelian D] [Length D]
variable [Length.Complete C] [SymmetricCategory C]

structure Tabletop (W : Wire C) (f : ℝ) (A : Type) (D : Type*) [Category* D]
    [Abelian D] [Length D] where
  ready : Ready W f
  B : Box A Pole.H ⥤ D
  bench : Proofbench W f B

namespace Tabletop
variable (t : Tabletop W f A D) [Length.Multiplicative C]

instance : Binary t.B := by
  apply binary_local
  intro K _ k
  have h : Rect.BoxLaw 0 (W.rect K).toFunctor :=
    tensor_box (f := fun _ => f) (fun _ => t.ready.lengths)
  exact binary_ofNet ((h.post (t.bench.view k).F).of_iso (t.bench.view k).iso.symm)

abbrev R := End (t.B.obj base)

def rep : Rep t.B t.R where
  emb := RingHom.id _
  inj := fun _ _ e => e
  mem _ := ⟨_,rfl⟩

variable [Finite I] (k : I ↪ A)

abbrev box (u : I → Label W) := ofNet Pole.H (mix u)

abbrev poles (I : Type) : Box I Pole.H ⥤ (I → Pole) :=
  (show Monotone (pole (I := I) (r := Pole.H)) from fun _ _ => id).functor

lemma local_loop {w} (h : IsLoop Pole.H w) :
    ∃ x : End (power W I), (t.bench.view k).emb x = t.rep.loop (h.enter_loop k) ∧
      ∀ u : I → Label W, mixInc u _ ≫ End.coeHom x = h.eval (box u) ≫ mixInc u _ := by
  let s := fun _ : I => t.ready.top
  refine ⟨End.coeEnd (h.eval (box s)), ?_,fun u => ?_⟩
  · let V := t.bench.view k
    let a : (box s ⋙ V.F) ⟶ ofNet Pole.H (net t.B k) :=
      Functor.whiskerLeft (poles I) V.iso.hom
    apply End.coeHom_injective
    have hw : End.coeHom (t.rep.loop (h.enter_loop k)) = (h.enter_loop k).eval t.B :=
      t.rep.emb_loop _
    rw [hw, View.emb_map, Iso.inv_comp_eq]
    change V.F.map (h.eval (box s)) ≫ a.app base ≫ t.B.map (eqToHom (window_base k)) =
      (_ ≫ _) ≫ _
    erw [Valid.map_eval, h.natural_assoc a, eval_loop k t.B h, Category.assoc]
    rfl
  · let a : box u ⟶ box s := Functor.whiskerLeft (poles I) (toTop u)
    exact (h.natural a).symm

lemma cert : t.rep.Cert (coarse _) t.bench.M where
  quick _ _ _ _ _ := trivial
  supported S u h hl := by
    obtain ⟨s,hfin,hus,hS⟩ : ∃ s, s.Finite ∧ u.live ⊆ s ∧ s ⊆ S :=
      ⟨_,u.finite_live,le_rfl,hl⟩
    let := hfin.to_subtype
    let i : s ↪ A := .subtype _
    have hi : Set.range i = s := Subtype.range_val
    obtain ⟨w,hw,rfl⟩ := exists_enter i h (by rwa [hi])
    apply t.bench.M.mono (show Set.range i ⊆ S by rwa [hi])
    obtain ⟨x,hx,h⟩ := t.local_loop i hw
    exact (t.bench.mem i _).mpr ⟨x,fun u => ⟨_, h u⟩,hx⟩

end Tabletop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
