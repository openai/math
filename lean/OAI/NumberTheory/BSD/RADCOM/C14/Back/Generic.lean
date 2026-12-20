module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub

/-! Dual generic rules. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {X Y : W.G.Back.Cut}
variable {f g : W.C.Back.Arr}

@[wt 100] theorem H_eq (A : W.C.Ob) : W.H A = (W.η.ob A).back := rfl
@[simp] theorem front_H (A) : (W.H A).front = W.η.ob A := Ob.front_back _

@[simp] theorem Harr_back (f) : W.Harr f.back = (W.η.arr f).back := by
  rw [Harr, Arr.front_back]

@[simp] theorem front_Harr (f) : (W.Harr f).front = W.η.arr f.front := Arr.front_back _

theorem bHost_iff :
    W.BHost A X ↔ W.Bundle A ∧ X ≤ (W.H A).full :=
  ⟨fun h => ⟨h.bundle, h.le⟩, fun h => ⟨h.1, h.2⟩⟩

theorem regular_iff :
    W.Regular A X ↔ W.BHost A X ∧ W.Reg A ((W.η.ob A).orth X) :=
  ⟨fun h => ⟨h.toBHost, h.reg⟩, fun h => ⟨h.1, h.2⟩⟩

theorem free_iff :
    W.Free A X ↔ W.Regular A X ∧ W.Neutral A ∧ W.cost A X = 0 :=
  ⟨fun h => ⟨h.toRegular, h.neutral, h.cost⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem register_iff :
    W.Register A ↔ W.Neutral A ∧ W.Bundle A ∧ 0 < W.r A :=
  ⟨fun h => ⟨h.neutral, h.bundle, h.pos⟩, fun h => ⟨h.1, h.2.2⟩⟩

attribute [wt_fwd]
  BHost.bundle BHost.le Regular.toBHost Regular.reg
  Free.toRegular Free.neutral Register.neutral Register.bundle Register.pos

@[wt low] theorem bHost_of_le (a : W.Bundle A) (h : X ≤ (W.H A).full) :
    W.BHost A X :=
  ⟨a, h⟩

theorem regular_of_le (h : X ≤ (W.H A).full) (r : W.Reg A ((W.η.ob A).orth X)) :
    W.Regular A X := ⟨⟨r.bundle, h⟩, r⟩

theorem Regular.cost_nonneg {W : Coh} {A X}
    (x : W.Regular A X) (a : W.Neutral A) : 0 ≤ W.cost A X := by
  rw [cost, a.eq]
  exact sub_nonneg.mpr (a.le x.reg)

variable [BackAPI]

@[simp] theorem rk_H (A) : (W.H A).rk = W.r A := Ob.rk_back _

@[simp, wt] theorem src_Harr (f) : (W.Harr f).src = W.H f.src.front := by
  rw [Harr, src_back, W.η.tgt_arr, tgt_front, H]

@[simp, wt] theorem tgt_Harr (f) : (W.Harr f).tgt = W.H f.tgt.front := by
  rw [Harr, tgt_back, W.η.src_arr, src_front, H]

theorem Harr_on (hf : f :ₒ A.back ⟶ B.back) : W.Harr f :ₒ W.H A ⟶ W.H B := by wt

theorem Harr_id (A) : W.Harr A.back.id = (W.H A).id := by
  rw [← back_id, Harr_back, W.η.arr_idT, back_id, H]

theorem Harr_zero (A B) : W.Harr (A.back.zero B.back) = (W.H A).zero (W.H B) := by
  rw [← back_zero_arr, Harr_back, W.η.arr_zeroT, back_zero_arr, H, H]

theorem Harr_add (p : f.Par g) : W.Harr (f + g) = W.Harr f + W.Harr g := by
  rwₒ [Harr, Harr, Harr, front_add, W.η.arr_addT, back_add]

theorem Harr_comp (mid : f.tgt = g.src) :
    W.Harr (g ⊚ f) = W.Harr g ⊚ W.Harr f := by
  rwₒ [Harr, Harr, Harr, front_comp, W.η.arr_compT, back_comp]

theorem exact_Harr (e : Exact f g) : Exact (W.Harr f) (W.Harr g) :=
  (exact_back ..).mpr <| W.η.exact_arrT <| (exact_front ..).mpr e

@[wt] theorem mono_Harr (e : f.Mono) : (W.Harr f).Mono :=
  (mono_back _).mpr <| W.η.epi_arrT <| (epi_front _).mpr e

@[wt] theorem epi_Harr (e : f.Epi) : (W.Harr f).Epi :=
  (epi_back _).mpr <| W.η.mono_arrT <| (mono_front _).mpr e

@[wt] theorem iso_Harr (e : f.Iso) : (W.Harr f).Iso :=
  (iso_back _).mpr <| W.η.iso_arrT <| (iso_front _).mpr e

section Strict
variable [W.Strict]

@[wt] theorem H_mul (A B) : W.H (A * B) = W.H A * W.H B := by
  rwₒ [H, H, H, W.η.ob_mul, Ob.back_mul]

@[simp, wt] theorem H_one : W.H 1 = 1 := by rw [H, W.η.ob_one, Ob.back_one]
@[simp, wt] theorem H_plus (A B) : W.H (A ⊞ B) = W.H A ⊞ W.H B := by
  rw [H, H, H, W.η.ob_plusT, Ob.back_plus]
@[simp, wt] theorem H_zero : W.H 0 = 0 := by rw [H, W.η.ob_zero, Ob.back_zero]

theorem Harr_mul (f g) : W.Harr (f * g) = W.Harr f * W.Harr g := by
  rwₒ [Harr, Harr, Harr, Arr.front_mul, W.η.arr_mul, Arr.back_mul]

theorem Harr_swap (A B) : W.Harr (A.back.swap B.back) = (W.H A).swap (W.H B) := by
  rwₒ [← back_swap, Harr_back, W.η.arr_swap, back_swap, H, H]

@[wt] theorem apart_H (p : A.Apart B) : (W.H A).Apart (W.H B) := by
  rw [Apart, ← Harr_swap, p.back.swap, ← Ob.back_mul, Harr_id, H_mul]

end Strict

@[simp] theorem cost_bot (A) : W.cost A ⊥ = 0 := by
  rw [cost, orth_bot, deg_full, sub_self]

theorem orth_full_H (A) : (W.η.ob A).orth (W.H A).full = ⊥ := Ob.orth_full _

variable {W}

theorem BHost.perp_orth (h : W.BHost A X) :
    (W.η.ob A).perp ((W.η.ob A).orth X) = X :=
  Ob.perp_orth h.le

theorem BHost.len_orth (h : W.BHost A X) :
    len ((W.η.ob A).orth X) = W.r A - len X :=
  Ob.len_orth h.le

theorem BHost.host (h : W.BHost A X) : W.Host A ((W.η.ob A).orth X) :=
  ⟨h.bundle, orth_le ..⟩

theorem Bundle.cost_full (a : W.Bundle A) : W.cost A (W.H A).full = W.d A := by
  rw [cost, orth_full_H, a.deg_bot, sub_zero]

theorem Reg.regular_perp {P} (r : W.Reg A P) : W.Regular A ((W.η.ob A).perp P) :=
  W.regular_of_le (perp_le ..) (by rwa [orth_perp r.le])

theorem Reg.cost_perp {P} (r : W.Reg A P) :
    W.cost A ((W.η.ob A).perp P) = W.d A - W.deg A P := by
  rw [cost, orth_perp r.le]

@[wt] theorem Bundle.regular_bot (a : W.Bundle A) : W.Regular A ⊥ :=
  W.regular_of_le bot_le (by rw [orth_bot]; exact a.reg_full)

@[wt] theorem Bundle.regular_full (a : W.Bundle A) : W.Regular A (W.H A).full :=
  W.regular_of_le le_rfl (by rw [orth_full_H]; exact a.reg_bot)

namespace Regular

@[wt] theorem inf (x : W.Regular A X) (y : W.Regular A Y) :
    W.Regular A (X ⊓ Y) :=
  W.regular_of_le (by wt) (by rw [orth_inf]; exact x.reg.sup y.reg)

@[wt] theorem sup (x : W.Regular A X) (y : W.Regular A Y) :
    W.Regular A (X ⊔ Y) :=
  W.regular_of_le (by wt) (by rw [orth_sup]; exact x.reg.inf y.reg)

theorem map (x : W.Regular A X) (b : W.Bundle B) (hf : f :ₒ A.back ⟶ B.back) :
    W.Regular B ((W.Harr f).map X) := by
  refine W.regular_of_le (by wt) ?_
  have h : W.η.arr f.front :ₒ W.η.ob B ⟶ W.η.ob A := by wt
  rw [Harr, h.orth_map]
  exact x.reg.comap b hf.front_eq

theorem comap (y : W.Regular B Y) (a : W.Bundle A) (hf : f :ₒ A.back ⟶ B.back) :
    W.Regular A ((W.Harr f).comap Y) := by
  refine W.regular_of_le (by wt) ?_
  have h : W.η.arr f.front :ₒ W.η.ob B ⟶ W.η.ob A := by wt
  rw [Harr, h.orth_comap]
  exact y.reg.map a hf.front_eq

theorem submod (x : W.Regular A X) (y : W.Regular A Y) :
    W.cost A (X ⊓ Y) + W.cost A (X ⊔ Y) ≤ W.cost A X + W.cost A Y := by
  rw [cost, cost, cost, cost, orth_inf, orth_sup]
  linarith only [W.supermod x.reg y.reg]

theorem map_submod (x : W.Regular A X) (y : W.Regular B Y)
    (hf : f :ₒ A.back ⟶ B.back) :
    W.cost A (X ⊓ (W.Harr f).comap Y) + W.cost B (Y ⊔ (W.Harr f).map X) ≤
      W.cost A X + W.cost B Y := by
  have h : W.η.arr f.front :ₒ W.η.ob B ⟶ W.η.ob A := by wt
  rw [cost, cost, cost, cost, orth_inf, orth_sup, Harr, h.orth_map, h.orth_comap]
  linarith only [W.map_supermod hf.front_eq y.reg x.reg]

theorem cost_map_le (x : W.Regular A X) (b : W.Bundle B)
    (hf : f :ₒ A.back ⟶ B.back) :
    W.cost A (X ⊓ (W.Harr f).ker) + W.cost B ((W.Harr f).map X) ≤ W.cost A X := by
  simpa only [comap_bot, bot_sup_eq, cost_bot, add_zero] using x.map_submod b.regular_bot hf

theorem cost_map_of_mono (x : W.Regular A X)
    (hf : f :ₒ A.back ⟶ B.back) (m : f.Mono) :
    W.cost B ((W.Harr f).map X) = W.cost A X := by
  have h : W.η.arr f.front :ₒ W.η.ob B ⟶ W.η.ob A := by wt
  rw [cost, cost, Harr, h.orth_map, x.reg.deg_comap_of_epi hf.front_eq m.front,
    W.d_epi_eq hf.front_eq m.front, add_sub_add_right_eq_sub]

end Regular

theorem Bundle.regular_im (b : W.Bundle B) (t : f.tgt = B.back) :
    W.Regular B (W.Harr f).im := by
  refine W.regular_of_le (by wt) ?_
  have h : (W.η.arr f.front).src = W.η.ob B := by wt
  rw [Harr, ← h, orth_im]
  exact b.reg_ker (by wt)

theorem Bundle.regular_ker (a : W.Bundle A) (s : f.src = A.back) :
    W.Regular A (W.Harr f).ker := by
  refine W.regular_of_le (by wt) ?_
  have h : (W.η.arr f.front).tgt = W.η.ob A := by wt
  rw [Harr, ← h, orth_ker]
  exact a.reg_im (by wt)

theorem Bundle.cost_im_of_mono (a : W.Bundle A)
    (hf : f :ₒ A.back ⟶ B.back) (m : f.Mono) :
    W.cost B (W.Harr f).im = W.d A := by
  rw [← map_full (W.Harr_on hf).src, a.regular_full.cost_map_of_mono hf m, a.cost_full]

theorem Bundle.closed_cost [W.Metric] (a : W.Bundle A) :
    IsClosed {p : W.G.Back.Cut × ℝ | W.Regular A p.1 ∧ W.cost A p.1 ≤ p.2} := by
  let z : W.G.Back.Cut × ℝ → W.G.Cut × ℝ :=
    fun p => ((W.η.ob A).orth p.1, W.d A - p.2)
  have hz : Continuous z :=
    ((continuous_orth _).comp continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hle : IsClosed {p : W.G.Back.Cut × ℝ | p.1 ≤ (W.H A).full} :=
    isClosed_le continuous_fst continuous_const
  convert hle.inter ((Metric.closed a).preimage hz) using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    regular_iff, bHost_iff, a, true_and, z, cost, and_assoc]
  rw [tsub_le_iff_left, tsub_le_iff_right]

omit [BackAPI] in
theorem Bundle.cost_bdd [W.Metric] (a : W.Bundle A) :
    ∃ c, ∀ ⦃X⦄, W.Regular A X → c ≤ W.cost A X := by
  obtain ⟨c, hc⟩ := Metric.bdd a
  exact ⟨W.d A - c, fun _ x => sub_le_sub_left (hc x.reg) _⟩

section
variable (W)

theorem binc_on (A X) : W.binc A X :ₒ (W.bpre A X).back ⟶ A.back :=
  (proj_on ..).back

theorem bproj_on (A X) : W.bproj A X :ₒ A.back ⟶ (W.bpost A X).back :=
  (incl_on ..).back

theorem shortExact_binc (A X) : ShortExact (W.binc A X) (W.bproj A X) :=
  (shortExact_back ..).mpr (Ob.shortExact ..)

@[simp, wt] theorem src_binc (A X) : (W.binc A X).src = (W.bpre A X).back :=
  (W.binc_on ..).src

@[simp, wt] theorem tgt_binc (A X) : (W.binc A X).tgt = A.back :=
  (W.binc_on ..).tgt

@[simp, wt] theorem mono_binc (A X) : (W.binc A X).Mono :=
  (W.shortExact_binc ..).mono

@[simp, wt] theorem src_bproj (A X) : (W.bproj A X).src = A.back :=
  (W.bproj_on ..).src

@[simp, wt] theorem tgt_bproj (A X) : (W.bproj A X).tgt = (W.bpost A X).back :=
  (W.bproj_on ..).tgt

@[simp, wt] theorem epi_bproj (A X) : (W.bproj A X).Epi :=
  (W.shortExact_binc ..).epi

end
namespace Regular

section
omit [BackAPI]

@[wt] theorem bpre (x : W.Regular A X) : W.Bundle (W.bpre A X) :=
  x.reg.saturated.bundle

@[wt] theorem bpost (x : W.Regular A X) : W.Bundle (W.bpost A X) :=
  x.bundle.sub _

theorem d_bpre (x : W.Regular A X) : W.d (W.bpre A X) = W.cost A X :=
  W.d_quot x.reg.sat_le

theorem d_bpost (x : W.Regular A X) : W.d (W.bpost A X) = W.d A - W.cost A X := by
  rw [cost, sub_sub_cancel]
  exact W.d_sub x.reg.sat_le

end

variable [W.Strict]

theorem Harr_binc (x : W.Regular A X) :
    W.Harr (W.binc A X) = (W.H A).incl X := by
  rw [binc, Coh.proj, Harr_back, W.η.arr_projT x.reg.sat_le,
    back_proj, x.reg.eta_sat, x.perp_orth, H]

theorem Harr_bproj (x : W.Regular A X) :
    W.Harr (W.bproj A X) = (W.H A).proj X := by
  rw [bproj, inc, Harr_back, W.η.arr_inclT x.reg.sat_le,
    back_incl, x.reg.eta_sat, x.perp_orth, H]

@[wt 1500] theorem H_bpre (x : W.Regular A X) :
    W.H (W.bpre A X) = (W.H A).sub X := by
  rw [← src_incl, ← x.Harr_binc, src_Harr, src_binc, Ob.front_back]

@[wt 1500] theorem H_bpost (x : W.Regular A X) :
    W.H (W.bpost A X) = (W.H A).quot X := by
  rw [← tgt_proj, ← x.Harr_bproj, tgt_Harr, tgt_bproj, Ob.front_back]

theorem r_bpre (x : W.Regular A X) : W.r (W.bpre A X) = len X := by
  rw [← rk_H, x.H_bpre, rk_sub x.le]

theorem r_bpost (x : W.Regular A X) :
    W.r (W.bpost A X) = W.r A - len X := by
  rw [← rk_H, x.H_bpost, rk_quot x.le, rk_H]

theorem im_Harr_binc (x : W.Regular A X) :
    (W.Harr (W.binc A X)).im = X := by
  rw [x.Harr_binc, im_incl x.le]

theorem ker_Harr_bproj (x : W.Regular A X) :
    (W.Harr (W.bproj A X)).ker = X := by
  rw [x.Harr_bproj, ker_proj x.le]

omit [W.Strict] in
theorem cost_comap_bproj (x : W.Regular A X) (y : W.Regular (W.bpost A X) Y) :
    W.cost A ((W.Harr (W.bproj A X)).comap Y) = W.cost A X + W.cost (W.bpost A X) Y := by
  let f := (W.bproj A X).front
  have hf : f :ₒ W.bpost A X ⟶ A := by unfold f; wt
  have h : W.η.arr f :ₒ W.η.ob (W.bpost A X) ⟶ W.η.ob A := by wt
  have hs : W.Saturated A f.im := by
    unfold f
    rw [bproj, Arr.front_back, inc, im_incl x.reg.sat_le]
    exact x.reg.saturated
  change W.cost A ((W.η.arr f).back.comap Y) = _
  rw [cost, h.orth_comap, y.reg.deg_map_of_mono hf (by unfold f; wt) hs,
    show W.cost (W.bpost A X) Y = W.d (W.bpost A X) - _ from rfl, x.d_bpost, ← add_sub_assoc, add_sub_cancel]

/-! ### Saturated arrows in strictly normalized coordinates -/

theorem map_incl (x : W.Regular A X) (y : W.Regular (W.bpre A X) Y) :
    W.Regular A (((W.H A).incl X).map Y) := by
  rw [← x.Harr_binc]
  exact y.map x.bundle (by wt)

theorem comap_incl (x : W.Regular A X) (y : W.Regular A Y) :
    W.Regular (W.bpre A X) (((W.H A).incl X).comap Y) := by
  rw [← x.Harr_binc]
  exact y.comap x.bpre (by wt)

theorem map_proj (x : W.Regular A X) (y : W.Regular A Y) :
    W.Regular (W.bpost A X) (((W.H A).proj X).map Y) := by
  rw [← x.Harr_bproj]
  exact y.map x.bpost (by wt)

theorem comap_proj (x : W.Regular A X) (y : W.Regular (W.bpost A X) Y) :
    W.Regular A (((W.H A).proj X).comap Y) := by
  rw [← x.Harr_bproj]
  exact y.comap x.bundle (by wt)

theorem cost_map_incl (x : W.Regular A X) (y : W.Regular (W.bpre A X) Y) :
    W.cost A (((W.H A).incl X).map Y) = W.cost (W.bpre A X) Y := by
  rwₒ [← x.Harr_binc, y.cost_map_of_mono]

theorem cost_comap_proj (x : W.Regular A X) (y : W.Regular (W.bpost A X) Y) :
    W.cost A (((W.H A).proj X).comap Y) = W.cost A X + W.cost (W.bpost A X) Y := by
  rw [← x.Harr_bproj, x.cost_comap_bproj y]

theorem cost_comap_incl (x : W.Regular A X) (y : W.Regular A Y) :
    W.cost (W.bpre A X) (((W.H A).incl X).comap Y) = W.cost A (X ⊓ Y) := by
  rw [← x.cost_map_incl (x.comap_incl y), map_comap, im_incl x.le]

theorem cost_map_proj (x : W.Regular A X) (y : W.Regular A Y) :
    W.cost (W.bpost A X) (((W.H A).proj X).map Y) = W.cost A (X ⊔ Y) - W.cost A X := by
  have e := x.cost_comap_proj (x.map_proj y)
  rw [comap_map, ker_proj x.le, src_proj, inf_of_le_left y.le] at e
  rw [e, add_sub_cancel_left]

/-! ### Tensor -/

theorem im_binc_mul (x : W.Regular A X) (y : W.Regular B Y) :
    (W.Harr (W.binc A X * W.binc B Y)).im = X * Y := by
  rw [Harr_mul, im_mul, x.im_Harr_binc, y.im_Harr_binc]

@[wt] theorem mul (x : W.Regular A X) (y : W.Regular B Y) :
    W.Regular (A*B) (X*Y) := by
  rw [← x.im_binc_mul y]
  exact (x.bundle.mul y.bundle).regular_im (by wt)

theorem cost_mul (x : W.Regular A X) (y : W.Regular B Y) :
    W.cost (A*B) (X*Y) = len X * W.cost B Y + W.cost A X * len Y := by
  rwₒ [← x.im_binc_mul y, (x.bpre.mul y.bpre).cost_im_of_mono (m :=
    (W.mono_binc ..).rmul (W.mono_binc ..)), W.d_mul x.bpre, x.r_bpre, y.r_bpre, x.d_bpre, y.d_bpre]

end Regular

/-! ### Free cuts -/

omit [BackAPI] in
theorem Regular.free (x : W.Regular A X) (a : W.Neutral A) (c : W.cost A X ≤ 0) :
    W.Free A X :=
  ⟨x, a, c.antisymm (x.cost_nonneg a)⟩

@[wt] theorem Neutral.free_bot (a : W.Neutral A) : W.Free A ⊥ :=
  ⟨a.bundle.regular_bot, a, W.cost_bot _⟩

@[wt] theorem Neutral.free_full (a : W.Neutral A) : W.Free A (W.H A).full :=
  ⟨a.bundle.regular_full, a, a.bundle.cost_full.trans a.eq⟩

theorem Clear.free_perp {P} (h : W.Clear A P) : W.Free A ((W.η.ob A).perp P) :=
  ⟨h.reg.regular_perp, h.neutral, by rw [h.reg.cost_perp, h.neutral.eq, h.eq, sub_self]⟩

namespace Free

omit [BackAPI] in
theorem clear (x : W.Free A X) : W.Clear A ((W.η.ob A).orth X) := by
  refine ⟨x.reg, x.neutral, ?_⟩
  have h := x.cost
  rw [Coh.cost, x.neutral.eq, sub_eq_zero] at h
  exact h.symm

@[wt] theorem inf (x : W.Free A X) (y : W.Free A Y) : W.Free A (X ⊓ Y) := by
  refine (x.toRegular.inf y.toRegular).free x.neutral ?_
  linarith only [x.toRegular.submod y.toRegular, x.cost, y.cost,
    (x.toRegular.sup y.toRegular).cost_nonneg x.neutral]

@[wt] theorem sup (x : W.Free A X) (y : W.Free A Y) : W.Free A (X ⊔ Y) := by
  refine (x.toRegular.sup y.toRegular).free x.neutral ?_
  linarith only [x.toRegular.submod y.toRegular, x.cost, y.cost, (x.inf y).cost]

theorem map (x : W.Free A X) (b : W.Neutral B) (hf : f :ₒ A.back ⟶ B.back) :
    W.Free B ((W.Harr f).map X) := by
  refine (x.toRegular.map b.bundle hf).free b ?_
  linarith only [x.cost, x.cost_map_le b.bundle hf,
    (x.toRegular.inf (x.bundle.regular_ker hf.src)).cost_nonneg x.neutral]

theorem comap (y : W.Free B Y) (a : W.Neutral A) (hf : f :ₒ A.back ⟶ B.back) :
    W.Free A ((W.Harr f).comap Y) := by
  refine (y.toRegular.comap a.bundle hf).free a ?_
  have h := a.bundle.regular_full.map_submod y.toRegular hf
  rw [inf_of_le_right (show (W.Harr f).comap Y ≤ _ by wt),
    (y.sup (a.free_full.map y.neutral hf)).cost, a.free_full.cost, y.cost,
    add_zero, add_zero] at h
  exact h

end Free

theorem neutral_of_cost (a : W.Bundle A) (d : W.d A = 0)
    (pos : ∀ ⦃Z⦄, W.Regular A Z → 0 ≤ W.cost A Z) : W.Neutral A := by
  refine neutral_iff.mpr ⟨a, d, fun _ r => ?_⟩
  simpa only [r.cost_perp, d, sub_nonneg] using pos r.regular_perp

theorem Free.neutral_bpre (x : W.Free A X) : W.Neutral (W.bpre A X) := by
  refine neutral_of_cost x.bpre (x.d_bpre.trans x.cost) fun _ z => ?_
  rw [← z.cost_map_of_mono (W.binc_on A X) (W.mono_binc ..)]
  exact (z.map x.bundle (by wt)).cost_nonneg x.neutral

theorem Free.neutral_bpost (x : W.Free A X) : W.Neutral (W.bpost A X) := by
  refine neutral_of_cost x.bpost (by rw [x.d_bpost, x.neutral.eq, x.cost, sub_self]) fun _ z => ?_
  have h := (z.comap x.bundle (W.bproj_on A X)).cost_nonneg x.neutral
  rwa [x.cost_comap_bproj z, x.cost, zero_add] at h

-- Not wt rules. In typical contexts know Regular but not Free.

theorem Neutral.closed_free [W.Metric] (a : W.Neutral A) :
    IsClosed {X | W.Free A X} := by
  convert a.bundle.closed_cost.preimage
    (continuous_id'.prodMk (continuous_const (y := (0 : ℝ)))) using 1
  ext X
  exact ⟨fun x => ⟨x.toRegular, x.cost.le⟩, fun h => h.1.free a h.2⟩

/-! ### Mass on torsion -/

@[simp] theorem bmass_full_back (W : Coh) (A) : W.bmass A.back.full = W.d A :=
  W.charge.back_obj A

theorem bmass_orth {U} (h : U ≤ A.back.full) :
    W.bmass U = W.d A - W.charge (A.orth U) :=
  W.charge.back_eval h

theorem Tor.strict_back (a : W.Tor A) : W.bmass.Strict A.back.full := by
  intro U u V v h
  rw [bmass_orth u, bmass_orth v]
  apply sub_lt_sub_left
  apply a.strict (orth_le ..) (orth_le ..)
  exact lt_of_le_of_ne (A.orth_anti h.le) ((orth_inj v u).not.mpr h.ne.symm)

theorem Tor.bmass_rmul_full (a : W.Tor A) {U} (hu : U ≤ A.back.full) (b : W.Bundle B) :
    W.bmass (U ⊛ B.back.full) = W.bmass U * W.r B := by
  rw [bmass_orth (rmul_le_back hu le_rfl), W.d_mul' A b, a.r_eq,
    orth_rmul_full hu, W.charge_mul_full (orth_le ..) b, a.cut (orth_le ..),
    Cut.len_bot, bmass_orth hu, zero_mul, zero_add, zero_add, sub_mul]

theorem Tor.bmass_full_rmul (b : W.Tor B) {V} (a : W.Bundle A) (hv : V ≤ B.back.full) :
    W.bmass (A.back.full ⊛ V) = W.r A * W.bmass V := by
  rw [bmass_orth (rmul_le_back le_rfl hv), W.d_mul a, b.r_eq,
    orth_full_rmul A hv, W.charge_full_mul a (orth_le ..), b.cut (orth_le ..),
    Cut.len_bot, bmass_orth hv, mul_zero, add_zero, add_zero, mul_sub]

end OAI.NumberTheory.BSD.RADCOM.Coh
