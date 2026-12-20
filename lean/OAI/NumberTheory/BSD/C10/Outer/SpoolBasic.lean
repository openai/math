module

public import OAI.NumberTheory.BSD.C10.Outer.Spool
public import OAI.NumberTheory.BSD.Cat.External.Tensor
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Ops

/-!
# Transport of external structure to raw representatives via a spool

`Compatible` asks that the square of four links commutes, for each external.
Then `externalLink` transports all external structure to the image under `P.F`.
For monoidal structure we assume the square is monoidal.
These calculations are independent of ultralimits.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.Spool

variable {C L M : Stage} {ι : Type} [L.Tensor] [M.Tensor]
variable {forget : ι → Ind} {T : Transport (fun _ : Ind => C) L}
variable {P : Carrier L M} {U : Transport (fun _ : ι => C) M}
variable {sq : Square forget (fun _ => .id C) P.F T U}
variable {S : Spool forget T P U}

/-- A compatible spool from a square; supply a piece with its link. -/
def ofSquare (sq : Square forget (fun _ => .id C) P.F T U)
    (x : ι → C.Obj) (l : U.Link x P.piece) : Spool forget T P U where
  piece := x
  link := l
  externalLink E := sq.bottom (fun _ => (AddFun.id C).root _) (P.F.root _) E.link

lemma compatible_ofSquare (sq : Square forget (fun _ => .id C) P.F T U)
    (x : ι → C.Obj) (l : U.Link x P.piece) : (ofSquare sq x l).Compatible sq :=
  fun E => sq.compat_bottom _ _ E.link

namespace Compatible

variable (h : S.Compatible sq)
include h

variable {E D : T.External}

lemma rel_external_map (f : E ⟶ₓ D) :
    (S.externalLink E).relHom (S.externalLink D) (fun i => f.fin (forget i)) (P.F.map f.lim) :=
  ((h E).relHom (h D) f.link (fun _ => (AddFun.id C).root_rel_map _)).mp
    (P.F.root_rel_map _)

lemma rel_external_mapIso (f : E ≅ₓ D) :
    (S.externalLink E).relIso (S.externalLink D) (fun i => f.fin (forget i))
      (P.F.mapIso f.lim) :=
  h.rel_external_map f.hom

lemma rel_external_cut [T.Exact] [U.Exact] (V : E.Cut) :
    (S.externalLink E).relCut (fun i => V.fin (forget i)) (P.F.cut V.lim) :=
  ((h E).relCut V.link (fun _ => AddFun.Link.id_cut _)).mp
    (P.F.root_rel_cut _)

lemma rel_external_pi {κ : Type} [Finite κ] (A : κ → T.External) :
    (S.externalLink (T.pi A)).relIso (.pi fun j => S.externalLink (A j))
      (fun _ => .refl _) (P.F.piIso fun j => (A j).lim) := by
  unfold Link.relIso
  exact Link.rel_pi_of _ _ fun j => h.rel_external_map (External.eval A j)

lemma rel_external_prod (E D : T.External) :
    (S.externalLink (E ×ₓ D)).relIso ((S.externalLink E).prod (S.externalLink D))
      (fun _ => .refl _) (P.F.prodIso E.lim D.lim) := by
  unfold Link.relIso
  exact Link.rel_prod_of _ _ _ (h.rel_external_map (E.fst D)) (h.rel_external_map (E.snd D))

variable [C.Tensor] [T.Monoidal] [U.Monoidal] (hm : sq.IsMonoidal)
include hm

lemma rel_external_unit :
    (S.externalLink T.unit).relIso U.unitLink (fun _ => .refl _) P.F.unitIso := by
  apply ((h T.unit).relIso hm.unit T.unit.link.rel_refl
    (fun _ => (AddFun.id C).unitLink.rel_refl)).mp
  have g := (P.F.root _).rel_change P.F.unitLink
  rw [AddFun.Link.root_change] at g
  exact g

omit h hm in
private lemma root_rel_tens {N N' : Stage} [N.Tensor] [N'.Tensor] (G : AddFun N N') [G.Monoidal]
    (X Y : N.Obj) :
    (G.root (X ⊗ₒ Y)).relIso ((G.root X).tens (G.root Y)) (.refl _) (G.tensIso X Y) := by
  have hi : ((G.root X).tens (G.root Y)).iso = G.tensIso X Y := by
    change (G.tensIso X Y).trans ((Obj.Iso.refl _).tens (.refl _)) = _
    rw [Obj.Iso.refl_tens_refl, Obj.Iso.trans_refl]
  simpa only [AddFun.Link.root_change, hi] using
    (G.root _).rel_change ((G.root X).tens (G.root Y))

lemma rel_external_tens (E D : T.External) :
    (S.externalLink (E ⊗ₓ D)).relIso ((S.externalLink E).tens (S.externalLink D))
      (fun _ => .refl _) (P.F.tensIso E.lim D.lim) :=
  ((h _).relIso (hm.tens (h E) (h D)) (E ⊗ₓ D).link.rel_refl
    (fun _ => root_rel_tens _ _ _)).mp (root_rel_tens _ _ _)

-- As in Accompanies, via fold.
private def fold {n : ℕ} (A : Fin n → T.External) : T.External :=
  ⟨_, _, .fold fun j => (A j).link⟩

private lemma rel_external_fold {n : ℕ} (A : Fin n → T.External) :
    (S.externalLink (fold A)).relIso (.fold fun j => S.externalLink (A j))
      (fun _ => .refl _) (P.F.foldIso fun j => (A j).lim) := by
  induction n with
  | zero => exact h.rel_external_unit hm
  | succ n ih =>
    let B j := A (Fin.succ j)
    exact ((h.rel_external_tens hm (A 0) (fold B)).trans
      ((S.externalLink (A 0)).rel_refl.tens (ih B))).congr fun i =>
        Obj.Iso.refl_tens_refl _ ((fold B).fin (forget i))

lemma rel_external_tensor {κ : Type*} [Finite κ] (A : κ → T.External) :
    (S.externalLink (External.tensor A)).relIso (.tensor fun j => S.externalLink (A j))
      (fun _ => .refl _) (P.F.tensorIso fun j => (A j).lim) := by
  let B := fun j => A (BSD.Cat.enumFin κ j)
  let g : External.tensor A ≅ₓ fold B :=
    ⟨_, _, (Link.rel_packFoldIso fun j => (B j).link).symm⟩
  refine ((h.rel_external_mapIso g).trans ((h.rel_external_fold hm B).trans
    (Link.rel_packFoldIso fun j => S.externalLink (B j)))).congr fun i => ?_
  exact Obj.Iso.symm_trans_self (Obj.packFoldIso fun j => (B j).fin (forget i))

end Compatible

variable [C.Tensor] {E D : T.External}

/-- Arrow acting through the coefficient in a raw representative. -/
def rawMap (S : Spool forget T P U) (I : Idx) (f : E ⟶ₓ D) (i : ι) :
    S.raw I E i ⟶ₒ S.raw I D i :=
  (Obj.tensor _).id ⊗ₕ f.fin (forget i)

lemma Compatible.rel_rawMap [U.Monoidal] (h : S.Compatible sq) (I : Idx) (f : E ⟶ₓ D) :
    (S.linkRaw I E).relHom (S.linkRaw I D) (S.rawMap I f) (P.map I f.lim) :=
  (Link.tensor (fun _ : I => S.link)).rel_id.tens (h.rel_external_map f)

end OAI.NumberTheory.BSD.C10.Spool
