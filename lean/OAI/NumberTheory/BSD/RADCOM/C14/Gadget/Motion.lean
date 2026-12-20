module

public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Scaled
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Register

/-!
# Motion estimates for controlled shifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.ShaFiniteness Sheet NFlag

namespace C14.Gadget
open OAI.NumberTheory.HeckeWeil.Information

variable {W : Coh} [W.Metric]

variable {p : Param} {G α β : Type} (g : Gadget W p G)

@[simp, wt] theorem host_flag : g.flag.host = W.H g.sep := rfl

variable [AddCommGroup G] (b : g.book.Enc α)

structure Mark (m : W.G.Back.NFlag) : Prop where
  test : W.TestF b.box m
  fixed (f) : (g.shift b f).act (m.rr (W.H g.sep)) = m.rr (W.H g.sep)

attribute [wt_fwd] Mark.test

def motion (m : W.G.Back.NFlag) (f : α → G) : ℝ :=
  ((g.shift b f).act (m * g.flag)).d₁ (m * g.flag)

variable [W.Strict] [BackAPI] [Coh.Book.Enc.Laws g.book]
  {m n : W.G.Back.NFlag}

theorem motion_comp (hm : m.host = W.H b.box) (f k) :
    ((g.shift b (fun a => f a + k a)).act (m * g.flag)).d₁
      ((g.shift b f).act (m * g.flag)) =
    g.motion b m k := by
  rwₒ [g.shift_add, Arr.act_comp, (g.iso_shift b f).push.d₁]
  rfl

theorem motion_add (hm : m.host = W.H b.box) (f k) :
    g.motion b m (fun a => f a + k a) ≤ g.motion b m f + g.motion b m k := by
  rw [add_comm, ← motion_comp g b hm f k]
  unfold motion
  exact d₁_triangle (by wt) (by wt)

theorem motion_compare (e : W.Register g.sep)
    (hm : m.host = W.H b.box) (hn : n.host = W.H b.box) (f) :
    g.motion b m f ≤ g.motion b n f + 2 * n.d₁ m := by
  unfold motion
  refine (d₁_triangle (y := (g.shift b f).act (n * g.flag)) (by wt) (by wt)).trans ?_
  refine (add_le_add le_rfl (d₁_triangle (y := n * g.flag) (by wt) (by wt))).trans ?_
  have hr : 0 < g.flag.host.rk := by rw [host_flag, W.rk_H]; exact e.pos
  rwₒ [(g.iso_shift b f).push.d₁, d₁_mul_right _ hr, d₁_mul_right _ hr,
    d₁_comm]
  exact le_of_eq (by ring)

variable {g b}

theorem Mark.add (hm : g.Mark b m) (hn : g.Mark b n) : g.Mark b (m+n) where
  test := hm.test.add hn.test
  fixed f := by
    rwₒ [(push_rr (W.H b.box) _).add, (g.iso_shift b f).push.add,
      hm.fixed, hn.fixed]

theorem Mark.smul (hm : g.Mark b m) (c : ℝ) : g.Mark b (c • m) where
  test := hm.test.smul _
  fixed f := by
    rwₒ [(push_rr (W.H b.box) _).smul, (g.iso_shift b f).push.smul,
      hm.fixed]

theorem Mark.motion (hm : g.Mark b m) (hn : g.Mark b n) (f) :
    g.motion b (m+n) f ≤ g.motion b n f := by
  unfold Gadget.motion
  rwₒ [← rr_add_mul, host_flag, (g.iso_shift b f).push.add, hm.fixed]
  refine (d₁_add (by wt) (by wt) (by wt)).trans ?_
  rw [d₁_self, zero_add]

theorem Mark.split (hm : g.Mark b m) (hn : g.Mark b n) (f k) :
    g.motion b (m+n) (fun a => f a + k a) ≤ g.motion b m f + g.motion b n k := by
  refine (motion_add g b (by wt) f k).trans (add_le_add ?_ (hm.motion hn k))
  rwₒ [NFlag.add_comm]
  exact hn.motion hm f

variable [W.TensorCompat]
variable {τ : ℝ}

omit [W.Strict] [BackAPI] in
@[wt_fwd] theorem Good.sep (h : g.Good τ) : W.Register g.sep :=
  g.u.register.mul h.aux

theorem Good.mark (h : g.Good τ) (b : g.book.Enc α) {t : α → β}
    (ht : Uniform t) (l : Levels) :
    g.Mark b ((b.read t).rnd l) where
  test := (b.freeF_read ht).rnd l
  fixed f := by
    have e : 0 < (W.H g.sep).rk := by rw [W.rk_H]; exact h.sep.pos
    rwₒ [(push_rr_one (W.H b.box) e).rnd, (g.iso_shift b f).push.rnd,
      g.shift_read b f ht]

/-- A mark close to a reading also moves little. -/
theorem Good.motion_le (h : g.Good τ) (hτ : 1/p.L ≤ τ)
    (stable : g.Stable β τ) (b : g.book.Enc α) {t : α → β}
    (ht : Uniform t) (f : β → G)
    (hm : m.host = W.H b.box) (near : (b.read t).d₂ m ≤ 1 / p.L^3) :
    g.motion b ((p.L / 2) • m) (f ∘ t) ≤ 1.5 * τ := by
  have hp : 0 ≤ p.L / 2 := by money
  refine (motion_compare g b h.sep (by wt)
    (n := (p.L / 2) • b.read t) (by wt) _).trans ?_
  rwₒ [d₁_smul _ hp]
  refine (add_le_add (show g.motion .. ≤ τ from stable b ht f) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((d₁_le_d₂ ..).trans near) hp) (by norm_num))).trans ?_
  money only [hτ]

end C14.Gadget
end OAI.NumberTheory.BSD.RADCOM
