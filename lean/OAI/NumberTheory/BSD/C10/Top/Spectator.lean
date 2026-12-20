module

public import OAI.NumberTheory.BSD.C10.Top.Play
public import OAI.NumberTheory.BSD.C10.Seat.Match
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
import OAI.NumberTheory.BSD.C09.Chart.SubquotSq
import OAI.NumberTheory.BSD.C08.Slot.Square
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.C08.Slot.Nary

/-!
# Padding a letter seat by a spectator

In particular, word endomorphisms from the exterior spectator power
act integrally. For this it is convenient to recognize the spectator slot
at the level of an actual span for the interval. Both arrows intertwine
the slot (as a swap), which will automatically tensorize.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Carrier
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {M : Stage} [M.Tensor] {A X G : M.Obj}

private def Carries (Q : A.Subquot X) (a : Slot G A) (x : Slot G X) : Prop :=
  ∃ (Z : M.Obj) (i : Z ⟶ₒ A) (p : Z ⟶ₒ X) (z : Slot G Z),
    Q.Span i p ∧ z.Square a G.id i ∧ z.Square x G.id p

private theorem Carries.tensor [M.TensorVol] [M.Strict] [M.TensorFlat] {I : Type} [Finite I]
    {A X G : I → M.Obj} {Q : ∀ i, (A i).Subquot (X i)}
    {a : ∀ i, Slot (G i) (A i)} {x : ∀ i, Slot (G i) (X i)}
    (h : ∀ i, Carries (Q i) (a i) (x i)) :
    Carries (Subquot.tensor Q) (Slot.tensor a) (Slot.tensor x) := by
  choose Z i p z S l r using h
  refine ⟨_, _, _, Slot.tensor z, Subquot.Span.tensor S, ?_, ?_⟩
  · simpa using Slot.square_tensor l
  · simpa using Slot.square_tensor r

private theorem carries_tens [M.TensorFlat] (Q : A.Subquot X) (G : M.Obj) :
    Carries (Q.tens (.refl G)) (.right ..) (.right ..) :=
  ⟨_, _, _, .right .., Q.canonical.tens (Subquot.span_refl _),
    Slot.square_right .., Slot.square_right ..⟩

section
variable [M.TensorVol] [M.Strict] {Q : A.Subquot X} {a : Slot G A} {x : Slot G X}

private theorem square_post {f : A ⟶ₒ X} (h : a.Square x G.id f)
    {Y : M.Obj} (e : X ≅ₒ Y) :
    a.Square ((Slot.iso e).comp x) G.id (e.hom ∘ₒ f) := by
  have s : Sq (Iso.refl A).hom e.hom f (e.hom ∘ₒ f) := ⟨by simp⟩
  simpa using h.post_iso s

private theorem Carries.along (h : Carries Q a x)
    {B Y : M.Obj} (e : B ≅ₒ A) (d : Y ≅ₒ X) :
    Carries (Q.along e d)
      ((Slot.iso e.symm).comp a) ((Slot.iso d.symm).comp x) := by
  obtain ⟨Z,i,p,z,S,l,r⟩ := h
  exact ⟨_, _, _, z, S.along e d, square_post l _, square_post r _⟩

private theorem Carries.ends (h : Carries Q a x) (f : G.End) :
    Q.Sq Q (a.end f) (x.end f) := by
  by_cases hg : G.id = 0
  · rw [← Hom.comp_id f, hg, Hom.comp_zero, _root_.map_zero, _root_.map_zero]
    exact Subquot.sq_zero ..
  obtain ⟨Z,i,p,z,S,l,r⟩ := h
  have t : Sq f f G.id G.id := .hid _
  exact S.sq S (z.end f) (l.end_sq hg t).flip (r.end_sq hg t).flip

end

variable {N : Stage} [N.Tensor] {P : Carrier N M} {I : Idx}

section
variable [M.TensorVol] [M.Strict]

private theorem weave_end [N.TensorVol] [N.Strict] (ops : P.Ops)
    (s : C11.Shape I) {G E : N.Obj} (p : Slot G E)
    (f : (Obj.tensor (fun _ : s.idx => G)).End) :
    let L := AddFun.Link.tensor (fun _ : s.idx => P.F.root G)
    ((Slot.iso (P.weave I s E)).comp
      (Slot.tensor (fun _ : s.idx => P.outerSlot I p))).end (L.map L f) =
      P.map (.of s.axis) ((Slot.tensor (fun _ : s.idx => p)).end f) := by
  intro L
  let R := P.F.root (Obj.tensor (fun _ : s.idx => E))
  let t := Slot.tensor (fun _ : s.idx => p)
  let r := Slot.right (P.pow (.of s.axis)) (P.F.obj (Obj.tensor (fun _ : s.idx => E)))
  have h := L.rel_slot R t
  have aux : (Slot.iso (P.weave I s E)).comp
      (Slot.tensor (fun _ : s.idx => P.outerSlot I p)) =
      r.comp (L.slot R t) := by
    apply Slot.ext_single
    intro i
    have inj : Function.Injective (s.pick i) := fun _ _ he =>
      congrArg Prod.snd (s.coord.symm.injective he)
    rw [Slot.comp_assoc, Slot.tensor_comp_single, ← Slot.comp_assoc,
      ← ops.slot_weave I s i inj,
      ops.slot_comp_outerSlot, Slot.comp_assoc]
    have hi := h.comp (AddFun.Link.relSlot_single (fun _ : s.idx => P.F.root G) i)
    rw [show t.comp _ = _ from Slot.tensor_comp_single _ i] at hi
    exact congrArg (r.comp) hi.eq
  rw [aux, Slot.comp_end, ← (h.end (L.rel_map L f)).eq]
  dsimp only [r, R]
  rw [Slot.right_end, AddFun.root_map]
  rfl

end

namespace Seat

variable [M.TensorFlat] (S : P.Seat I X) (G : N.Obj)

/-- Extend a seat along an exterior tensor factor. -/
@[implicit_reducible] def pad : P.Seat I (X ⊗ₒ P.F.obj G) where
  coeff := S.coeff ⊗ₒ G
  sub := (S.sub.tens (.refl _)).along (P.boost I _ _).symm (.refl _)
  q := S.q

theorem sq_pad (ops : P.Ops) {f : S.coeff.End} {g : X.End}
    (h : S.sub.Sq S.sub (P.map I f) g) :
    (S.pad G).sub.Sq (S.pad G).sub
      (P.map I (f ⊗ₕ G.id)) (g ⊗ₕ (P.F.obj G).id) := by
  intro x y hxy
  simp only [pad, Subquot.r_along, Iso.refl_apply] at hxy ⊢
  have t : Sq (P.boost I _ _).hom (P.boost I _ _).hom
      (P.map I f ⊗ₕ P.F.map G.id) (P.map I (f ⊗ₕ G.id)) :=
    ⟨(ops.boost_natural I f G.id).symm⟩
  rw [P.F.map_id] at t
  rw [← Iso.hom_apply, t.vinv.w_apply]
  exact h.tens (Subquot.sq_id _) hxy

variable [M.TensorVol] [M.Strict]

theorem pull_pad (ops : P.Ops) (U : X.Cut) :
    (S.pad G).sub.pull (U ⊗ₛ ⊤) =
      (P.slot I I (.refl _) (.left S.coeff G)).cut (S.sub.pull U) := by
  simp only [pad, Subquot.pull_along, Iso.refl_hom, Hom.id_map]
  rw [ops.slot_boost, Slot.comp_cut, Slot.iso_cut, Slot.left_cut, ← Cut.cross_bot,
    Subquot.pull_cross, Subquot.refl_pull, Subquot.refl_pull, Cut.tens_bot, sup_bot_eq,
    Iso.comap_eq_cut, Iso.symm_symm, Iso.cut_eq_map]

private theorem pad_carries (ops : P.Ops) :
    Carries (S.pad G).sub (P.outerSlot I (.right S.coeff G)) (.right ..) := by
  rw [ops.outerSlot_boost]
  simpa [pad] using (carries_tens S.sub (P.F.obj G)).along
    (P.boost I _ _).symm (.refl _)

omit [M.Strict] in
/-- Integrality for arbitrary endomorphisms from the full spectator power. -/
theorem honors_pad [N.TensorVol] [N.Strict] [M.Full] [Nonempty I]
    {π : P.Profile} {a : C11.Atlas (X ⊗ₒ P.F.obj G) I}
    (ops : P.Ops) (m : (S.pad G).Matches π a) :
    Honors a.toScript P.F (P.F.root G) := by
  intro w p hp f L
  let r := Slot.right S.coeff G
  let t := (Slot.iso (P.weave I w.toShape (S.coeff ⊗ₒ G))).comp
    (Slot.tensor (fun _ : w.idx => P.outerSlot I r))
  have c : Carries ((S.pad G).word w).sub t p := by
    have eq : p = (Slot.iso w.repr.symm).comp
        (Slot.tensor (fun _ : w.idx => Slot.right X (P.F.obj G))) := by
      apply Slot.ext_single
      intro i
      rw [hp, Slot.comp_assoc, Slot.tensor_comp_single, ← Slot.comp_assoc]
      rfl
    rw [eq]
    have hh := (Carries.tensor (fun _ : w.idx => S.pad_carries G ops)).along
      (P.weave I w.toShape (S.coeff ⊗ₒ G)).symm w.repr
    rw [Iso.symm_symm] at hh
    exact hh
  have e := c.ends (L.map L f)
  have et : t.end (L.map L f) = _ := weave_end ops w.toShape r f
  rw [et] at e
  exact m.integral _ _ _ e

end Seat
end OAI.NumberTheory.BSD.C10.Carrier
