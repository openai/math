module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpCut
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Equality

/-!
# Sharpness and degree

Sharp isogenies have their loss attained by the reduction at upper
depth. Same for loss on any rational subquotient. Consequently we
get the cost estimates even on arbitrary subquotients.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {v w : W.Place}
  {A B C D : W.C.Ob} {f g i j : W.C.Arr} {d lo hi lo' hi' : ℝ}

variable {X Y X' Y' : W.G.Cut}

theorem sharp_of_defect (hf : W.Isogeny A B f)
    (p : 0 ≤ lo) (l : lo ≤ hi) (lower : f.im ≤ v.power lo B)
    (e : v.defect hi f = W.loss f) :
    v.Sharp A B f lo hi :=
  ⟨hf, p, l, lower,
    (v.defect_eq_loss_iff_of_epi (p.trans l) hf.on.tgt hf.target hf.generic.epi).mp e⟩

namespace Sharp
variable (hf : v.Sharp A B f lo hi)
include hf

theorem defect_eq_loss (u : hi ≤ d) : v.defect d f = W.loss f :=
  v.defect_eq_loss_of_power (hf.hi_nonneg.trans u) hf.on.tgt hf.target (hf.upper_le u)

theorem cutDefect_eq_loss (u : hi ≤ d)
    (hx : W.Reg A X) (hy : W.Reg B Y) (l : Y ≤ (W.η.arr f).map X) :
    v.cutDefect d f X Y = W.cutLoss f X Y :=
  v.cutDefect_eq_loss (hf.hi_nonneg.trans u) hf.on hx hy
    (by rw [hf.generic.mono.ker]; exact bot_le)
    l (hf.defect_eq_loss u)

theorem cutLoss_mem (hx : W.Reg A X) (hy : W.Reg B Y)
    (l : Y ≤ (W.η.arr f).map X) :
    W.cutLoss f X Y ∈ Set.Icc (v.weight * lo * (len X - len Y))
      (v.weight * hi * (len X - len Y)) := by
  have hgap : gap ((W.η.arr f).map X) Y = len X - len Y := by
    rwₒ [gap, inf_of_le_right l, hf.generic.mono.len_map]
  rw [← hf.cutDefect_eq_loss le_rfl hx hy l, ← hgap]
  refine ⟨?_, v.cutDefect_le hf.hi_nonneg hf.on (hx.dom v) (hy.dom v)⟩
  refine le_trans ?_ (v.cutDefect_mono hf.nonneg hf.le hf.on (hx.dom v) (hy.dom v))
  rw [v.cutDefect_eq _ hf.on, hf.redArr_zero hf.nonneg le_rfl]
  simp [Charge.gap]

theorem deg_mem (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    W.deg B Y - W.deg A X ∈ Set.Icc (v.weight * lo * len X) (v.weight * hi * len X) := by
  rw [← e, hf.deg_map_diff hx]
  simpa only [Cut.len_bot, sub_zero] using hf.cutLoss_mem hx hf.target.reg_bot bot_le

theorem deg_interval (hx : W.Reg A X) (hx' : W.Reg A X') (le : X ≤ X')
    (e : (W.η.arr f).map X = Y) (e' : (W.η.arr f).map X' = Y') :
    W.deg B Y' - W.deg A X' - (W.deg B Y - W.deg A X) ∈
      Set.Icc (v.weight * lo * (len X' - len X)) (v.weight * hi * (len X' - len X)) := by
  rwₒ [← e, ← e', hf.deg_map_diff_sub hx hx' le]
  have h := hf.cutLoss_mem hx' (hf.reg_map hx) ((W.η.arr f).map_mono le)
  rwₒ [hf.generic.mono.len_map] at h
  exact h

theorem d_mem :
    W.d B - W.d A ∈ Set.Icc (v.weight * lo * W.r A) (v.weight * hi * W.r A) := by
  have := hf.deg_mem hf.source.reg_full rfl
  rwₒ [map_full, hf.generic.epi.im, (W.η.arr_on hf.on).tgt,
    W.deg_full, W.deg_full] at this
  exact this

theorem deg_eq_ker (u : hi ≤ d)
    (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    W.deg B Y - W.deg A X =
      W.charge (v.spec d A X ⊓ (v.redArr d f).ker) := by
  have p := hf.hi_nonneg.trans u
  rw [← e, hf.deg_map_diff hx, ← hf.cutDefect_eq_loss u hx hf.target.reg_bot bot_le,
    v.cutDefect_eq_inf p hf.on (hx.dom v) (hf.target.reg_bot.dom v),
    v.spec_bot p hf.target, comap_bot, comap_bot, hf.generic.mono.ker,
    inf_bot_eq, v.spec_bot p hf.source, W.charge.zero, sub_zero]

end Sharp

/-! ## Commutative square -/

theorem defect_square
    (m : f.tgt = j.src) (n : i.tgt = g.src)
    (e : (W.η.arr i).Epi) (a : (W.η.arr j).Mono)
    (ri : (v.redArr d i).Epi) (rj : (v.redArr d j).Mono)
    (sq : j ⊚ f = g ⊚ i) :
    v.defect d f = v.defect d g := by
  have len_eq : len (W.η.arr f) = len (W.η.arr g) := by
    rwₒ [← a.len_comp, ← W.η.arr_compT, sq, W.η.arr_compT, e.len_comp]
  have red_eq : W.charge.arr (v.redArr d f) = W.charge.arr (v.redArr d g) := by
    rwₒ [← W.charge.arr_comp_mono rj, ← v.redArr_comp, sq, v.redArr_comp,
      W.charge.arr_comp_epi ri]
  unfold defect
  rw [len_eq]
  exact congrArg _ red_eq

theorem IsSharp.loss_square (hf : v.IsSharp A B f) (hg : v.IsSharp C D g)
    (ti : i :ₒ A ⟶ C) (tj : j :ₒ B ⟶ D)
    (ri : v.LocalEpi i) (rj : v.LocalIso j)
    (sq : j ⊚ f = g ⊚ i) :
    W.loss f = W.loss g := by
  obtain ⟨_,h,f'⟩ := hf
  obtain ⟨_,k,g'⟩ := hg
  have d : 0 ≤ max h k := f'.hi_nonneg.trans (le_max_left ..)
  rw [← f'.defect_eq_loss (le_max_left h k), ← g'.defect_eq_loss (le_max_right h k)]
  exact defect_square (by wt) (by wt)
    (ri.generic ti.tgt g'.source) (rj.generic tj f'.target g'.target).mono
    (ri _ d) (rj _ d).mono sq

theorem IsSharp.d_square (hf : v.IsSharp A B f) (hg : v.IsSharp C D g)
    (ti : i :ₒ A ⟶ C) (tj : j :ₒ B ⟶ D)
    (ri : v.LocalIso i) (rj : v.LocalIso j)
    (sq : j ⊚ f = g ⊚ i) :
    W.d B - W.d A = W.d D - W.d C := by
  rw [← hf.isogeny.loss, ← hg.isogeny.loss]
  exact hf.loss_square hg ti tj ri.localEpi rj sq


/-! ## Single-duration test -/

theorem LocalEpi.of_red (p : 0 < d) (h : (v.redArr d f).Epi) : v.LocalEpi f := by
  rw [v.epi_redArr_criterion d rfl] at h
  have all (n : ℕ) : f.tgt.full ≤ v.power (n • d) f.tgt ⊔ f.im := by
    induction n with
    | zero => rw [zero_smul, power_zero]; exact le_sup_left
    | succ n ih =>
      rw [succ_nsmul, v.power_add (smul_nonneg (Nat.zero_le n) p.le) p.le]
      refine ih.trans (sup_le ?_ le_sup_right)
      calc
        v.power (n • d) f.tgt = v.power (n • d) 1 * f.tgt.full := (v.power_one_mul ..).symm
        _ = _ := congrArg _ h.symm
        _ ≤ _ := by
          rw [Cut.mul_sup_cut]
          exact sup_le_sup le_rfl (v.power_one_mul_le ..)
  intro k nk
  obtain ⟨n,hn⟩ := Archimedean.arch k p
  rw [v.epi_redArr_criterion k rfl]
  exact le_antisymm (sup_le (by wt) (by wt))
    ((all n).trans (sup_le_sup (v.power_anti nk hn _) le_rfl))

theorem LocalIso.of_red (on : f :ₒ A ⟶ B) (a : W.Bundle A) (b : W.Bundle B)
    (p : 0 < d) (h : (v.redArr d f).Iso) : v.LocalIso f := by
  refine (LocalEpi.of_red p h.epi).localIso on a b ?_
  have := (mono_generic_of_red on a b p h.mono).rk_le
  rw [(W.η.arr_on on).src, (W.η.arr_on on).tgt] at this
  exact this

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
