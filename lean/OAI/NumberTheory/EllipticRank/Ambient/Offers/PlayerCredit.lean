module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Price
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open DeskTheory

namespace Params
variable (z : Params) {p : HPrime} {s : Slot}

/-- Error normalized by area -/
@[internal] def lint (s p) :=
  z.load (z.sepBill s p) * (p.log * (2*z.bar) + 1/z.n) * (z.k.dg * hexp (-z.n))

lemma lint_tiny (hp : z.Has p) (hs : z.Live s) : z.lint s p =ₐ[z.G.v] 0 := by
  have x : z.k.dg * hexp (-z.n) = hexp (-(z.n - hlog z.k.dg)) := by
    have l : 0 < z.k.dg := by trop
    standardize with l; rw [neg_sub,Real.exp_sub,Real.exp_log l,Real.exp_neg,div_eq_mul_inv]
  unfold lint; rw [x]
  have r := z.fits.log_dg
  trop [inv_large (z.n - hlog z.k.dg) (by trop),z.sepBill_le s p]

variable [PrismAPI]

lemma lint_scale (s p) :
    z.lint s p * z.area = ★[A := z.atlas p,L := z.L,m := z.sepBill s p](A.lint L m) := by
  astd
  have pos : (0:ℝ) < n := by positivity
  rw [Atlas.lint,Atlas.lanesSale,ell]
  push_cast; field_simp

@[internal] def dusk : z.Pulse p := ★[A := z.atlas p](A.dusk)

lemma dusk_long (c : z.Cell p) : z.rhythm 1 c ≤ z.dusk c := by
  have pos : 0 ≤ z.bar := by trop
  astd with pos; simpa using a₀.dusk_long pos c

@[internal] def voucher (s : Slot) (p : HPrime) :=
  z.vol (z.plain (p := p) s) (z.berth s .sep) - z.lint s p

lemma voucher_est (hp : z.Has p) (hs : z.Live s) :
    z.voucher s p =ₐ[z.G.v] s.t * s.nu * z.k.diff p / 2 := by
  have lo : z.plain (p := p) s ≤ z.berth s .sep :=
    z.berth_shape Mode.sep.shape_min (by simp) s
  rw [voucher, ← z.debt_eq lo]
  trop only [z.debt_sep hp hs,z.lint_tiny hp hs]

lemma sale_voucher (hp : z.Has p) (hs : z.Live s) :
    ★[k := z.k, L := z.L, f := z.finite, t := z.kit, n := z.n,
      bar := z.bar, m := z.sepBill s p, cash := z.voucher s p * z.area](
      letI := @Fintype.ofFinite _ f
      ∀ (S : Scene) (g : Setup k.K S), Laws g →
        Sale.Discount g t s.toBand (s.m n) p (L := L) 0 (2*bar*n) m cash) := by
  have note := z.note_zero (p := p) s
  have pos : 0 ≤ z.bar := by trop
  have l : s.b ≤ z.bar := by trop
  have pk : z.berth s .sep ≤ (z.ballast (z.sepBill s p)).pen.pull (z.plain (p := p) s) := by
    rw [← Rod.adjoint,Wind.send,← berth_twist]
    exact z.berth_sep s
  have ud : z.berth s .sep ≤ (z.gust z.dusk).pen.pull (z.plain (p := p) s) :=
    (Rod.adjoint ..).mp ((z.gust_anti z.dusk_long _).trans
      (z.one_inward hp hs (by trop) (by trop)))
  have e : z.voucher s p * z.area =
      z.tab (z.req (z.plain (p := p) s) (z.berth s .sep)) * z.area -
      ★[B := z.atlas p,L := z.L,m := z.sepBill s p](B.lint L m) := by
    rw [voucher,total_req,sub_mul,z.lint_scale]
  have ar : z.area ≠ 0 := by trop
  astd with note pos l pk ud e ar
  rw [div_mul_cancel₀ _ ar] at e
  intro S g laws
  refine a₀.discount pos l kit ?_ note le_rfl ?_ pk ud e.le
  · exact fun _ _ _ => isIntegral_zero
  · intro c x hx
    exact Submodule.zero_mem (a₀.berth («I» := L) s ⟨0,0⟩ c)

end Params
end OAI.NumberTheory.RankCircuits.Square
