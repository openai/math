module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Shorten
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Places
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic

/-!
# Charging a finite set of primes for a shortening

For a regular cut that retains rank. The local kernels already
contribute to loss. In the dual convention a positive cost C permits
the target shifted by −C.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet Coh LitMult OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] [BackAPI]

section
variable {A B : W.C.Ob} {X : W.G.Back.Cut}

omit [BackAPI] in
private lemma unshift (t : ℝ)
    (a : W.Regular ((W.place none).shift t A) X) : W.Regular A X := by
  apply W.regular_of_le
  · simpa only [Coh.H, Place.eta_shift] using a.le
  · apply ((W.place none).reg_shift t).mp
    simpa using a.reg

private lemma cost_shift (t : ℝ) (x : W.Regular A X) :
    W.cost ((W.place none).shift t A) X = W.cost A X + t * len X := by
  rw [cost, cost, Place.d_shift, Place.eta_shift, Place.deg_shift _ _ x.reg,
    W.place_weight,x.len_orth]
  ring

private lemma local_ker {t : ℝ} {q : Nat.Primes} {h : ℝ}
    {f : W.G.Arr} {g : W.C.Arr}
    (hf : W.Integral ((W.place none).shift t B) A f)
    (sp : (W.place q).Specializes h B A f g) :
    g.back.ker ≤
      ((W.place q).bredArr h (W.lift ((W.place none).shift t B) A f).back).ker := by
  have e := W.extended (some q)
  obtain ⟨u,hu,_⟩ := (W.coprime (show some q ≠ none by simp)).shifts e sp.nonneg sp.left t 0
  rw [Place.shift_zero] at hu
  have s := sp.comp hu e
  rw [Arr.comp_id sp.on.src] at s
  rw [Place.bredArr, Arr.front_back, (hf.specializes _ sp.nonneg).unique s, Arr.back_comp]
  exact Arr.ker_le_ker_comp ..

private lemma charge [BackLocal] (x : W.Regular A X) (b : W.Bundle B)
    {g} (hg : g :ₒ A.back ⟶ B.back)
    (dis : X ⊓ (W.Harr g).ker = ⊥)
    (S : Finset Nat.Primes) (h : Nat.Primes → ℝ) (hh : ∀ q, 0 ≤ h q)
    (U : Nat.Primes → W.C.Back.Cut)
    (le : ∀ q, U q ≤ (W.place q).bar (h q) A X)
    (kill : ∀ q, U q ≤ ((W.place q).bredArr (h q) g).ker) :
    ∑ q ∈ S, W.bmass (U q) ≤ W.cost A X - W.cost B ((W.Harr g).map X) := by
  have w := x.charge_many b.regular_bot hg S (fun q => W.place q)
    (fun _ _ _ _ n => W.coprime (by simpa))
    h (fun q _ => hh q) U (fun q _ => le q)
  rw [Arr.comap_bot, dis, W.cost_bot, W.cost_bot, sub_zero, add_zero, bot_sup_eq] at w
  refine le_trans ?_ w
  refine Finset.sum_le_sum fun q _ => ?_
  have z : ((W.place q).bredArr (h q) g).map (U q) = ⊥ := by
    exact le_bot_iff.mp (Arr.map_le_iff_inf_le_comap.mpr (inf_le_left.trans (kill q)))
  rw [z, Place.bar_bot _ (hh q) x.bundle]
  simp [Charge.gap]

end

variable {T : Tower} {a : ℕ} (M : Mix T W a) [M.Action] [BackLocal]

lemma charge_short {b : Frame a} {P d : HMat ℕ} {X : W.G.Back.Cut}
    {m : LitMult T.E} {C : ℝ}
    (x : W.Regular (M.obj b P) X) (fits : b.Fits P d) (good : Good d m C)
    (dis : X ⊓ (M.short b P d m).ker = ⊥)
    (S : Finset Nat.Primes) (h : Nat.Primes → ℝ) (hh : ∀ q, 0 ≤ h q) :
    let A := M.obj b P
    let B := M.obj b (P-d)
    let Y := (M.short b P d m).map X
    let U := fun q : Nat.Primes => (W.place q).bar (h q) A X ⊓ (M.redShort (W.place q) (h q) b P d m).ker
    W.Regular B Y ∧ len Y = len X ∧
      -W.cost A X + ∑ q ∈ S, W.bmass (U q) ≤ -W.cost B Y + C * len X := by
  intro A B Y U
  have same : len Y = len X := by
    have t := (M.short b P d m).len_map_add (U := X) (by rw [M.src_short]; exact x.le)
    simpa [dis] using t
  let D := (W.place none).shift (-C) B
  have hf : W.Integral D A (M.mult b P d m) := by
    simpa using ((M.integral fits good).shift (W.place none) (-C))
  let g := (W.lift D A (M.mult b P d m)).back
  have hg : g :ₒ A.back ⟶ D.back := (W.lift_on ..).back
  have gen : W.Harr g = M.short b P d m := by
    rw [Harr, show g.front = _ from Arr.front_back _, hf.eta_lift]
    rfl
  have t := x.map hf.left hg
  rw [gen] at t
  have y : W.Regular B Y := unshift _ t
  refine ⟨y,same,?_⟩
  have loss := charge x hf.left hg (by rwa [gen]) S h hh U
    (fun _ => inf_le_left)
    (fun q => inf_le_right.trans (local_ker hf (M.spec_mult q (hh q) fits good.adm)))
  rw [gen] at loss
  change _ ≤ W.cost A X - W.cost D Y at loss
  rw [cost_shift _ y,same] at loss
  linarith only [loss]

end OAI.NumberTheory.BSD.RADCOM.Mix
