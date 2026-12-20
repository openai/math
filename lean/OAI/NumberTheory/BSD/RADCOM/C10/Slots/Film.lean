module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Pixel
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Shine
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic

/-!
# Pixel ticket

*Apply the star at intermediate display.* Its checkpoint meets
every external target Q in precisely a difference of V pressures.
In particular Q = full computes its length.
Equivalently this computes the distance from Q to the checkpoint
(after amplifying Q with checkpoint coefficient).

*Pay equals H clamp at checkpoint (rescaled).* Now change from
checkpoint to Q (amplified). The pressure comparison has slack
equal to precisely the distance computed above (times m). So
we get the ticket lower bound.

Uniformity in pixels: same V query, same variance, same stage
extension and checkpoint term throughout.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR Cfg

variable {ι : Type} [Fintype ι]

namespace TicketBound

section
variable {X : Type*} [ValLat X] (H V : Deg X ℝ) (p : Pens ι X) (w m : ℝ)

-- combine two pushes
theorem checkpoint (Q : X) :
    V.P (p.push (2*m) Q) (w+m) = V.clamped p w Q Q m + m * len Q := by
  rw [Deg.clamped, sub_add_cancel]
  refine V.P_loss_congr (fun _ _ => ?_)
  rw [Pens.loss_push, Pens.loss_push, Pens.loss_push]
  ring

-- For Q and amplified Q', and z the checkpoint
theorem compare [OrderBot X] [LenZero X] (hm : 0 ≤ m)
    (H' : Deg X ℝ) (h : H'.Feasible) (p' : Pens ι X) (Q Q' z : X)
    (lQ : len Q' = 2*m * len Q)
    (amp : H'.P (p'.push (2*m) Q') (w+m) = 2*m * H.P (p.push (2*m) Q) (w+m))
    (lz : V.P p (w+m) - V.P (p.push (2*m) ⊥) (w+m) = len z)
    (lzQ : V.P (p.push (2*m) Q) (w+m) - V.P (p.push (2*m) ⊥) (w+m) = len (z ⊓ Q')) :
    2*m * dueReplay H V p w m Q ≤ H'.clamped p' w z z m := by
  rw [V.P_push_bot, show w+m - 2*m = w-m by ring] at lz lzQ
  have hs := h.P_push_change p' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm) Q' z (w+m)
  rw [amp, checkpoint, checkpoint, gap_eq, inf_comm, lQ, ← lz, ← lzQ,
    checkpoint] at hs
  unfold dueReplay
  linear_combination hs

end

variable [TensorPressureTheory]

theorem pay {D : Coh} [D.Strict] [D.Metric] [D.TiltCompat]
    {A B L : D.C.Ob} {X M : D.G.Ob}
    (ha : D.Form A X) (hb : D.Form B X)
    (hl : D.Form L M) (hn : D.Neutral L)
    {p : Pens ι D.G.Cut} (hp : p.Nonneg) (ht : ∀ i, p.tgt i ≤ X.full)
    {w m val : ℝ} (hm : 0 < m) (hr : M.rk = 2*m)
    {z Q : D.G.Cut} (hz : z ≤ (X*M).full) (hQ : Q ≤ X.full)
    (star : ∀ T, T = Q ∨ T = X.full →
      (D.D B).P (p.push (2*m) T) (w+m) -
        (D.D B).P (p.push (2*m) ⊥) (w+m) = len (z ⊓ T * M.full))
    (paid : (D.D (A*L)).clamped (p.map (· * M.full)) w z z m = 2*m * val) :
    dueReplay (D.D A) (D.D B) p w m Q ≤ val := by
  have pos : 0 < 2*m := by positivity
  rw [← mul_le_mul_iff_right₀ pos, ← paid]
  apply compare _ _ _ _ _ hm.le _ (ha.mul hl).bundle.good.feasible _ _ (Q * M.full)
  · rw [Cut.len_mul hQ le_rfl, M.len_full, hr, mul_comm]
  · have ht' : ∀ i, (p.push (2*m) Q).tgt i ≤ (D.η.ob A).full := by
      rw [ha.eta]
      rintro (i|i)
      · exact ht i
      · exact hQ
    have hi := (ha.bundle.P_mul_full hl.bundle (hp.push pos.le Q) ht').neutral hn (w+m)
    rwa [hl.r, hr, hl.eta, Pens.map_push] at hi
  · have hv : ∀ ⦃x⦄, (D.D B).Reg x → x ≤ X.full := by
      rw [← hb.eta]
      exact fun x h => (show D.Reg B x from h).le
    have hs := star X.full (.inr rfl)
    rwa [Deg.P_push_host _ _ hv, ← Ob.full_mul, inf_eq_left.mpr hz] at hs
  · exact star Q (.inl rfl)

end TicketBound

variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Strict] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
    {ext : Φ.Link → Pack F L} {N : Rig F L ρ}
    {Ω : Samples} {g : SiteGeo Ω} {t : Telescope g} {C : Type} [Fintype C]

namespace Lens
variable (lens : Lens ext N)

/-- Star certificate for all-lit V, at intermediate geometry.
Fixed variance from spot geometry. -/
theorem checkpoint (t : Telescope g) (y : Φ.Link) (x : QCol C)
    {p : Pens ι (Term s (g.P.repeat C) y.src)} (hp : p.Nonneg)
    {w m : ℝ} (hm : 0 < m) (hmw : m < w) :
    ∃ (l : Φ.Link)
      (Z : Term s (t.first.new.P.repeat C) (y.src * l.src)),
      l.src.rk = 2*m ∧
      ∀ (b : Pixel G F L Φ t C), b.Lit lens → ∀ q, q ≤ (b.e.src * y.src).full →
        let δ := b.δ ext y (allV x)
        let p' := p.map (b.yield y)
        let Q := (b.e*y).cut q
        δ.P (p'.push (2*m) Q) (w+m) - δ.P (p'.push (2*m) ⊥) (w+m) =
          len (b.beam t.second.step (y*l) Z ⊓ Q * l.tgt.full) := by
  obtain ⟨u,a,ha,hp',hv⟩ := t.vertical (G := G) U s x
  have hp₀ := hp.map (·.lift (t.first.step.pe.repeat C))
  obtain ⟨l,Z,hl,hZ⟩ := lens.star y u hp₀ ha (by positivity)
    (by linarith only [hmw] : 2*m < w+m)
  refine ⟨l,Z,hl,?_⟩
  intro b hb q hq
  exact hZ (b.view t.second.step) (hb.glow (allV x)) (hb.view_weighs _)
    (field_legal ..) (hp' _) (Telescope.glow_v _ _) (hv _) q hq

variable [TensorPressureTheory]
  [D.Strict] [D.Metric] [D.TiltCompat]
  [Φ.Total] [Φ.LengthPreserving] [s.PPRank]

/-- Readings and ticket. -/
public theorem films (hneut : ∀ l, D.Neutral (ext l).tgt)
    (t : Telescope g) (C : Type) [Fintype C] (y : Φ.Link)
    (r : ℝ) (hr : 0 < r) : lens.Films t C y r hr where
  host _ := Pixel.yield_host _ y
  len hb := hb.yield_len y hr
  pressure hb := hb.yield_P y hr
  price hb := hb.yield_price y hr
  ticket x _ _ _ _ _ hp hm hmw := by
    obtain ⟨l,Z,hk,hZ⟩ := lens.checkpoint t y x hp hm hmw
    have hl : 0 < l.src.rk := hk.symm ▸ mul_pos (by norm_num) hm
    refine ⟨_, t.advance C y l hr hl, Z, ?_⟩
    intro b hb q hq
    have hex (y) : D.Form (ext y).tgt y.tgt :=
      ⟨(ext y).bundle, lens.exterior.base y⟩
    have hobj (c) := (lens.form (hb.glow c)).mul (hex y)
    have hz := (b.beam_host t.second.step (y*l) Z)
    rw [Map.Link.tgt_mul, ← mul_assoc] at hz
    refine TicketBound.pay (hobj (allH x)) (hobj (allV x))
      (hex l) (hneut l) (hp.map (b.yield y))
      (fun _ => b.yield_host y _) hm (l.rk_tgt.trans hk)
      hz ((b.e*y).cut_le_full q) ?_ ?_
    · rintro _ (rfl|rfl)
      · exact hZ b hb q hq
      · rw [← Map.Link.tgt_mul, ← (b.e*y).cut_full]
        exact hZ b hb _ le_rfl
    · rw [mul_assoc, ← Pack.tgt_mul, ← (lens.exterior.mul y l).eq, ← hk]
      exact hb.advance_pay y l hr hl hp x _ hm.le Z

end Lens
end OAI.NumberTheory.BSD.RADCOM.C10
