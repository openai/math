module
public import OAI.NumberTheory.BSD.RADCOM.Mix.ShearIso
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API

/-! The shearing isomorphism intertwines marker literal actions. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet Arr Ob LitMult

variable {T : Tower} {W : Coh} {a : ℕ}
    [T.CoreBridge] [W.Coords] (M : Mix T W a) [M.Core]
    {b : Frame a} {Q R A B d : HMat ℕ} {m : LitMult T.E}

/-- A core system was already interpolated. -/
lemma interpolated : M.Interpolated := by
  have := M.preliminary
  refine ⟨?_, M.integral⟩
  intro b d m hm
  refine ⟨fun _ => M.mult_on .., fun hq hr => M.mult_natural hq hr hm, ?_⟩
  intro A B h
  have hv := h.valid
  have hf : b.front.Fits A d :=
    ⟨hv.ok_front.mpr h.tgt, hv.ok_front.mpr h.src, h.width.on⟩
  have ht := M.mult_tensor hv.apart hf h.rear.fits_zero hm .one
  rw [b.front_rear, add_zero, mul_one, M.mult_marker hf rfl hm, M.mult_one h.rear] at ht
  exact ht

namespace ShearIso

variable {M} {i : ℕ} {v : QRow ℕ} {f : HMat ℕ → W.C.Arr}

local notation "S" => b.shear i v
local notation "Sf" => M.ShearIso b S f

section
omit [T.CoreBridge] [M.Core]

lemma genTyped (g : Sf) (hq : b.OK Q) :
    W.η.arr (f Q) :ₒ M.go b Q ⟶ M.go b (Q.pull S) :=
  W.η.arr_on (g.typed hq)

lemma genNatural (g : Sf) {x} (hq : b.OK Q) (hr : b.OK R) (hx : x ∈ T.H (R-Q)) :
    M.gm b (Q.pull S) (R.pull S) (T.pull S x) ⊚ W.η.arr (f Q) =
      W.η.arr (f R) ⊚ M.gm b Q R x := by
  have := g.typed hq
  have := g.typed hr
  unfold gm obj at *
  rwₒ [← W.η.arr_compT, ← W.η.arr_compT, g.natural hq hr hx]

lemma genBox (g : Sf) (hA : A.PD b.mark) (hB : b.rear.OK B) :
    W.η.arr (f (A+B)) = W.η.arr (W.hpull T.E A S) * (M.go b.rear B).id := by
  rw [g.box hA hB, W.η.arr_mulT, W.η.arr_idT]

end

variable [LitMult.Arithmetic] [Coh.MarkerAPI]

lemma action_box (g : Sf) (h : b.CanShear i v)
    (hf : b.FitBox A B d) (hm : Adm d m) :
    W.η.arr (f (A+B)) ⊚ M.mult b (A+B) d m =
      M.mult b ((A+B).pull S) (d.pull S) (LitMult.pull d S m) ⊚ W.η.arr (f (A+B-d)) := by

  have := M.interpolated
  have h₁ := h.pd_mark hf.src
  have h₂ := h.pd_mark hf.tgt
  have hf' : b.FitBox (A.pull S) B (d.pull S) :=
    ⟨hf.valid, by rw [← HMat.sub_pull]; exact h₁, h₂, hf.rear⟩
  have m₁ : Adm (A-(A-d)) m := by simpa
  rwₒ [add_sub_right_comm, h.pull_add _ hf.rear, M.mult_box hf hm,
    M.mult_box hf' (hm.pull h.integral), g.genBox hf.src hf.rear, g.genBox hf.tgt hf.rear,
    ← HMat.sub_pull, ← comp_mul_comp, ← comp_mul_comp,
    W.hpull_act hf.src hf.tgt m₁ h.integral rfl h₁ h₂, sub_sub_cancel]

variable [T.Laws] [Pen.Laws]

omit [Arithmetic] [Coh.MarkerAPI] in
lemma pull_ext (h : b.CanShear i v) (hq : b.OK Q) (hr : b.OK R) (hle : Q ≤ R)
    {u w X} (hu : u :ₒ X ⟶ M.go b (Q.pull S)) (hw : w :ₒ X ⟶ M.go b (Q.pull S))
    (he : ∀ x ∈ T.H (R-Q),
      M.gm b (Q.pull S) (R.pull S) (T.pull S x) ⊚ u =
      M.gm b (Q.pull S) (R.pull S) (T.pull S x) ⊚ w) :
    u = w := by
  let G := (M.pen b).push W.η
  have fit : Pen.FitsPull b.axes G.supp S := by
    simpa only [G, Pen.push_supp, M.supp hq.valid] using h.fitsPull
  have mem {Q} (k : b.OK Q) : Q ∈ (G.pull b.axes S 0).dom :=
    ⟨k.width, by rw [add_zero]; exact (h.ok k).mem M⟩
  have lex : G.Lex := (M.ex hq.valid).toLex.pushT W.η
  refine (lex.pull fit 0).map_ext (mem hq) (mem hr) hle (X := X) ?_ ?_ ?_
  · rw [Pen.pull_obj, add_zero]; exact hu
  · rw [Pen.pull_obj, add_zero]; exact hw
  · intro x hx; rw [Pen.pull_map, add_zero, add_zero]; exact he x hx

lemma action (g : Sf) (h : b.CanShear i v)
    (hq : b.Fits Q d) (hm : Adm d m) :
    W.η.arr (f Q) ⊚ M.mult b Q d m =
      M.mult b (Q.pull S) (d.pull S) (LitMult.pull d S m) ⊚ W.η.arr (f (Q-d)) := by
  have := M.interpolated
  obtain ⟨A,B,hf,hle⟩ := hq.above_box
  have k := g.genTyped hq.sub
  rw [HMat.sub_pull] at k
  apply pull_ext h hq.ok hf.fits.ok hle
    ((g.genTyped hq.ok).comp (M.mult_on ..))
    ((M.mult_on ..).comp k)
  intro x hx
  have px := T.pull_mem h.fitsPull.allowed hx
  rw [HMat.sub_pull] at px
  rw [← comp_assoc, g.genNatural hq.ok hf.fits.ok hx, comp_assoc,
    M.gm_mult hq hf.fits hm hx, ← comp_assoc, g.action_box h hf hm, comp_assoc,
    ← g.genNatural hq.sub hf.fits.sub (by simpa),
    HMat.sub_pull, HMat.sub_pull]
  rw [← comp_assoc, ← M.gm_mult (h.fits hq) (h.fits hf.fits) (hm.pull h.integral) px,
    comp_assoc]

end ShearIso
end OAI.NumberTheory.BSD.RADCOM.Mix
