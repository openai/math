module
public import OAI.NumberTheory.BSD.C10.Pair.Curtain
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C10.DSL.Spectator
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.Grid.Complete

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open C09 ShaFiniteness Stage Obj Function

section Append
variable {C : Stage} [C.Tensor] {X X' Y Y' Z Z' : C.Obj}

def left (Z : C.Obj) (U : (X ⊗ₒ Y).Cut) : (X ⊗ₒ Y ⊗ₒ Z).Cut :=
  (X.assoc Y Z).cut (U ⊗ₛ ⊤)

def right (Y : C.Obj) (U : (X ⊗ₒ Z).Cut) : (X ⊗ₒ Y ⊗ₒ Z).Cut :=
  (X.id ⊗ₕ (Z.braid Y).hom).map (left Y U)

theorem left_tens (Z : C.Obj) (u : X.Cut) (v : Y.Cut) :
    left Z (u ⊗ₛ v) = u ⊗ₛ v ⊗ₛ (⊤ : Z.Cut) :=
  map_assoc_tens ..

theorem right_tens (Y : C.Obj) (u : X.Cut) (v : Z.Cut) :
    right Y (u ⊗ₛ v) = u ⊗ₛ (⊤ : Y.Cut) ⊗ₛ v := by
  rw [right, left_tens, Hom.map_tens, Hom.id_map, map_braid_tens]

variable (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z')

theorem left_map (U : (X ⊗ₒ Y).Cut) (hs : Surjective h) :
    (f ⊗ₕ g ⊗ₕ h).map (left Z U) = left Z' ((f ⊗ₕ g).map U) := by
  rw [left, Iso.cut_eq_map, ← (assoc_sq ..).w_map, Hom.map_tens,
    Hom.map_top, Hom.range_eq_top.mpr hs]
  rfl

theorem right_map (U : (X ⊗ₒ Z).Cut) (hs : Surjective g) :
    (f ⊗ₕ g ⊗ₕ h).map (right Y U) = right Y' ((f ⊗ₕ h).map U) := by
  rw [right, right, ← left_map f h g _ hs, ← Hom.comp_map, ← Hom.comp_map,
    Hom.tens_comp_tens, Hom.tens_comp_tens, Hom.comp_id, Hom.id_comp, (braid_sq ..).w]

variable [C.TensorFlat]

theorem left_comap (Z : C.Obj) (U : (X' ⊗ₒ Y).Cut) :
    (f ⊗ₕ (Y ⊗ₒ Z).id).comap (left Z U) = left Z ((f ⊗ₕ Y.id).comap U) := by
  simpa [left, Iso.cut_eq_map, Cut.incR] using Hom.comap_incR f Y.id Z U

theorem right_comap (Y : C.Obj) (U : (X' ⊗ₒ Z).Cut) :
    (f ⊗ₕ (Y ⊗ₒ Z).id).comap (right Y U) = right Y ((f ⊗ₕ Z.id).comap U) := by
  rw [right, through, left_comap, right]

variable [C.TensorVol] [C.Full]

private def cl (e : X ≅ₒ Y) : CompleteLatticeHom X.Cut Y.Cut where
  toFun := e.cut
  map_sSup' := map_sSup e.cut
  map_sInf' := map_sInf e.cut

private def leftCL (X Y Z : C.Obj) :
    CompleteLatticeHom (X ⊗ₒ Y).Cut (X ⊗ₒ Y ⊗ₒ Z).Cut :=
  (cl (X.assoc Y Z)).comp ((X ⊗ₒ Y).rect Z).leftCL

private def rightCL (X Y Z : C.Obj) :
    CompleteLatticeHom (X ⊗ₒ Z).Cut (X ⊗ₒ Y ⊗ₒ Z).Cut :=
  (cl ((Iso.refl X).tens (Z.braid Y))).comp (leftCL X Z Y)

end Append

variable {G : PhaseGroup} {D : Deck G}

section
variable (D) {X Y Z : D.A.N.Obj}

theorem cut_tens (U : X.Cut) (V : Y.Cut) :
    D.A.nG.cut (U ⊗ₛ V) = D.A.nG.cut U ⊗ₛ D.A.nG.cut V := by
  rw [D.A.nG.cut_tens, D.A.nG_tensIso, Iso.symm_refl, Iso.refl_hom]
  exact Hom.id_map _

theorem cut_left (Z : D.A.N.Obj) (U : (X ⊗ₒ Y).Cut) :
    D.A.nG.cut (left Z U) = left (D.A.nG.obj Z) (D.A.nG.cut U) := by
  rw [left, Iso.cut_eq_map, AddFun.cut_map, cut_tens D, AddFun.cut_top]
  rfl

theorem cut_right (Y : D.A.N.Obj) (U : (X ⊗ₒ Z).Cut) :
    D.A.nG.cut (right Y U) = right (D.A.nG.obj Y) (D.A.nG.cut U) := by
  rw [right, AddFun.cut_map, cut_left D, D.A.nG_map_tens, AddFun.map_id]
  rfl

end

namespace Curtain

variable {p : Player D} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def edge (c : Curtain p β) (E : WGraph β) (s : Set β) : c.out.Cut :=
  c.π.map (onSet c.arena E s)

variable (a : Arena p.T α) (c : Curtain p β) (d : Curtain p γ)

theorem edge_on (B : WGraph (α ⊕ β)) (s : Set β) :
    (c.dispatch a).map (onSet (a.pair c.arena) B (Sum.inr '' s)) =
      (⊤ : a.X.Cut) ⊗ₛ c.edge (B.sub Sum.inr) s := by
  have h : onSet (a.pair c.arena) B (Sum.inr '' s) =
      (⊤ : a.X.Cut) ⊗ₛ onSet c.arena (B.sub Sum.inr) s :=
    on_image (a.pair c.arena) B c.arena (B.sub Sum.inr) Sum.inr
      (show CompleteLatticeHom c.arena.X.Cut (a.pair c.arena).X.Cut from
        (a.X.fiber.rect c.base).rightCL) s
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [h, dispatch, Hom.map_tens, Hom.id_map]
  rfl

open Sum

variable (B : WGraph (α ⊕ β ⊕ γ))

theorem left_on :
    ((c.pair d).dispatch a).map
      (onSet (a.pair (c.pair d).arena) B (Set.range (Sum.map id inl))) =
    left d.out (c.read a (B.sub (Sum.map id inl))) := by
  have h : onSet (a.pair (c.pair d).arena) B (Set.range (Sum.map id inl)) =
      left d.base (c.letters a (B.sub (Sum.map id inl))) := by
    refine on_range (a.pair (c.pair d).arena) B (a.pair c.arena)
      (B.sub (Sum.map id inl)) (Sum.map id inl)
      (show CompleteLatticeHom (a.pair c.arena).X.Cut (a.pair (c.pair d).arena).X.Cut from
        leftCL a.X.fiber c.base d.base) (fun _ _ => rfl) ?_
    rintro (i|i) u
    · refine (left_tens d.base (a.K i u) (⊤ : c.base.Cut)).trans ?_
      rw [Cut.top_tens_top]
      rfl
    · exact left_tens d.base (⊤ : a.X.Cut) (c.arena.K i u)
  rw [h, dispatch, pair_π]
  exact left_map _ _ _ _ d.onto

theorem right_on :
    ((c.pair d).dispatch a).map
      (onSet (a.pair (c.pair d).arena) B (Set.range (Sum.map id inr))) =
    right c.out (d.read a (B.sub (Sum.map id inr))) := by
  have h : onSet (a.pair (c.pair d).arena) B (Set.range (Sum.map id inr)) =
      right c.base (d.letters a (B.sub (Sum.map id inr))) := by
    refine on_range (a.pair (c.pair d).arena) B (a.pair d.arena)
      (B.sub (Sum.map id inr)) (Sum.map id inr)
      (show CompleteLatticeHom (a.pair d.arena).X.Cut (a.pair (c.pair d).arena).X.Cut from
        rightCL a.X.fiber c.base d.base) (fun _ _ => rfl) ?_
    rintro (i|i) u
    · refine (right_tens c.base (a.K i u) (⊤ : d.base.Cut)).trans ?_
      rw [Cut.top_tens_top]
      rfl
    · exact right_tens c.base (⊤ : a.X.Cut) (d.arena.K i u)
  rw [h, dispatch, pair_π]
  exact right_map _ _ _ _ c.onto

def partition (port : Bool → Set α) (s : Set (β ⊕ γ)) : Layout α (β ⊕ γ) :=
  ⟨Sum.elim (fun _ => false) (fun _ => true), port, s⟩

variable {port : Bool → Set α} {s : Set (β ⊕ γ)}
variable [p.Full] [ArenaAPI]
variable (h : (partition port s).Coherent B (Sum.elim a.w (c.pair d).w) (c.pair d).q)
include h

theorem read_pair :
    (c.pair d).read a B =
      left d.out (c.read a (B.sub (Sum.map id inl))) ⊓
      right c.out (d.read a (B.sub (Sum.map id inr))) ⊓
      (⊤ : a.X.Cut) ⊗ₛ (c.pair d).edge (B.sub inr) s := by
  have hl : (partition port s).wide false = Set.range (Sum.map id inl) := by
    apply Set.ext
    rintro (_|_|_) <;> simp [Set.mem_range]
    · exact True.intro
    all_goals first | exact rfl | intro h; cases h
  have hr : (partition port s).wide true = Set.range (Sum.map id inr) := by
    apply Set.ext
    rintro (_|_|_) <;> simp [Set.mem_range]
    · exact True.intro
    all_goals first | exact rfl | intro h; cases h
  rw [← left_on, ← right_on, ← edge_on, read]
  apply LeftInverse.injective (Hom.map_comap_of_surjective ((c.pair d).send a))
  rw [Hom.comap_inf, Hom.comap_inf, Hom.comap_map, Hom.comap_map,
    Hom.comap_map, Hom.comap_map, ker_dispatch, ← hl, ← hr]
  exact (h.wide_mask p _).symm

theorem via_pair {X : D.A.G.Obj} (f : X ⟶ₒ a.X.fiber) (hf : Injective f) :
    (c.pair d).via a f B =
      left d.out (c.via a f (B.sub (Sum.map id inl))) ⊓
      right c.out (d.via a f (B.sub (Sum.map id inr))) ⊓
      (⊤ : X.Cut) ⊗ₛ (c.pair d).edge (B.sub inr) s := by
  rw [via, read_pair a c d B h, Hom.comap_inf, Hom.comap_inf,
    Hom.comap_tens_of_injective hf injective_id, Hom.comap_top, Hom.id_comap]
  exact congrArg₂ (· ⊓ ·) (congrArg₂ (· ⊓ ·) (left_comap f d.out _) (right_comap f c.out _)) rfl

end Curtain
end OAI.NumberTheory.BSD.C10.Pair
