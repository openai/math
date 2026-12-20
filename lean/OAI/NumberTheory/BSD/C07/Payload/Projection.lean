module

public import OAI.NumberTheory.BSD.C07.Payload.Cogen
public import OAI.NumberTheory.BSD.C07.Payload.MosaicAPI
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Detector

/-!
# Constructing the mosaic projector

Fill `MosaicAPI`. At each fitted width conjugate the Board projector by
splitting. This gives a family on the fitted diagonal, natural on axis
steps because the Board projector respects vertical marker actions,
and is identity on the horizontal factor. Thus we can lift to a global
endomorphism.
-/

public section
noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z' J : Scope}
variable (W : Studio κ η Y Z' J) (D : Kit S E G κ)

namespace Kit.Valid

variable {D} {K} (h : D.Valid K)
variable (s : Set (Z G))

include h

theorem masked (a c) : ((W.pair D).board a c).Masked (D.mask (.diag a)) :=
  ⟨h.mask _, h.mask_pkt _ W.B W.w⟩

theorem respects_arrow (z i a b t) :
    (D.mask (.diag a)).Respects (D.mask (.diag b)) (D.act.arrow z i a b t).rf :=
  h.mask_act i _ _ _

theorem boardProj_y (y a b c t) :
    ((W.pair D).yOp y a b c t).fiber ∘ₒ W.boardProj D s a c =
      W.boardProj D s b c ∘ₒ ((W.pair D).yOp y a b c t).fiber :=
  Board.maskProj_naturality ((W.pair D).board a c) (D.mask _) ((W.pair D).board b c) (D.mask _)
    (h.respects_arrow y (W.view.e y) a b t W.B W.w) (Obj.id _) s

end Kit.Valid

theorem Studio.boardProj_z (s : Set (Z G)) (j a c d t) :
    ((W.pair D).zOp j a c d t).fiber ∘ₒ W.boardProj D s a c =
      W.boardProj D s a d ∘ₒ ((W.pair D).zOp j a c d t).fiber :=
  Board.maskProj_naturality ((W.pair D).board a c) (D.mask _) ((W.pair D).board a d) (D.mask _)
    (f := Obj.id _) (by intro _ _; exact (Hom.id_map _).le) ((W.pair D).plainOp j c d t).fiber s

omit [RFClosed] in
private theorem conjugate_square {C : Stage} {X X' A B : C.Obj}
    (e : X ≅ₒ A) (d : X' ≅ₒ B)
    {f : A.End} {g : B.End} {p : X ⟶ₒ X'} {q : A ⟶ₒ B}
    (hp : d.hom ∘ₒ p = q ∘ₒ e.hom)
    (hq : q ∘ₒ f = g ∘ₒ q) :
    d.conj.symm g ∘ₒ p = p ∘ₒ e.conj.symm f := by
  apply (Hom.cancel_left d.injective).mp
  rw [← Hom.assoc, Iso.conj_eq_iff.mp (d.conj.apply_symm_apply g),
    Hom.assoc, hp, ← Hom.assoc d.hom, hp, Hom.assoc,
    Iso.conj_eq_iff.mp (e.conj.apply_symm_apply f), ← Hom.assoc,
    ← Hom.assoc, hq]

theorem Studio.Valid.exists_reads [AmbientAPI] [CoupledActAPI] [ChorusAPI]
    {W : Studio κ η Y Z' J} {D : Kit S E G κ} {K}
    (hw : W.Valid) (hD : D.Valid K) (s : Set (Z G)) :
    ∃ f, W.Reads D s f := by
  have h := hw.pair hD
  have he : (W.pair D).Intertwines (W.pair D).Fit (W.pair D).F.gen (W.pair D).F.gen
      (fun a c hf => (h.split hf).fiber.conj.symm (W.boardProj D s a c)) := by
    constructor
    · intro a b c ha hb y hab t ht
      exact conjugate_square (h.split ha).fiber (h.split hb).fiber
        (congrArg AC.Bundle.Hom.fiber (h.acts.y ha hb hab ht)) (hD.boardProj_y W s y a b c t)
    · intro a c d hc hd j hcd t ht
      exact conjugate_square (h.split hc).fiber (h.split hd).fiber
        (congrArg AC.Bundle.Hom.fiber (h.acts.z hc hd hcd ht)) (W.boardProj_z D s j a c d t)
  obtain ⟨f,hf⟩ := he.lift h h.fit_isTail (fun _ => ⟨_, h.linear.gen, h.linear.gen⟩)
  refine ⟨f, fun {a c} hac => ?_⟩
  rw [hf a c hac]
  exact Iso.conj_eq_iff.mp ((h.split hac).fiber.conj.apply_symm_apply _)

open AG

theorem mosaicAPI [AmbientAPI] [CoupledActAPI] [ChorusAPI]
    [stage.GradeAPI] [stage.SetupAPI] :
    MosaicAPI where
  mosaic hw hD := {
    valid := hw.pair hD
    masked := hD.masked _
    reads := fun s => Studio.reads_proj _ _ s (hw.exists_reads hD s)
    ext := (hw.pair hD).hom_ext (hw.pair hD).fit_isTail
    cut_le hp _ _ he := (hw.pair hD).cut_le hp he
  }

end OAI.NumberTheory.BSD.C07
