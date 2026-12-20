module

public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Drift
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Ticket

/-!
# From shelf collision to low-price translations

The collision gives a ticket with low drift under kick by the difference e.
Extend to the fresh letter z and then digit d; pull back by the slide-dial
permutation. The ticket flag was almost unaffected. But the new sector shifts
are by

  digit • dot(e,r)  +  dot(x,r)  +  rare correction.

Use the marking flag composed of two (roundings of) readings on the digits x
and on y. The correction is the difference of dirty y (still uniform) and y.
Then marking controls the last two shifts; hence we can redeem on digit,
paying for just the first shift.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Gadget

open OAI.NumberTheory.ShaFiniteness Sheet NFlag OAI.NumberTheory.HeckeWeil.Information
open scoped Real

variable {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI]
    {p : Param} {G α β γ : Type} [AddCommGroup G]
    {g : Gadget W p G} [Coh.Book.Enc.Laws g.book]
    {τ : ℝ} (hτ : 1 / p.L ≤ τ) (h : g.Good τ)

include hτ h

theorem stamp (s : g.Stable β τ)
    (b : g.book.Enc α) (c : g.book.Enc γ) {t : α → β} (ht : Uniform t) :
    ∃ m, g.Mark b m ∧ g.Mark (b.prod c) (m.rr (W.H c.box)) ∧
      ∀ t' : α × γ → β, Uniform t' →
        ((b.prod c).read t').d₂ ((b.prod c).read (fun z => t z.1)) ≤ 1 / p.L ^ 4 →
        ∀ f : β → G, g.motion (b.prod c) (m.rr (W.H c.box)) (f ∘ t') ≤ 1.5 * τ := by
  have := (b.prod c).finite
  have := (b.prod c).nonempty
  have u : Uniform (fun z : α × γ => t z.1) := ht.comp (uniform_fst _ _)
  obtain ⟨l, hl⟩ := exists_rnd (read_rk ..) ((b.prod c).mean_read u)
    (ε := 1 / p.L ^ 4) (by money)
  refine ⟨_, (h.mark b ht l).smul (p.L/2), ?_⟩
  have r : 0 < (W.H c.box).rk := by rw [W.rk_H]; exact c.register.pos
  have k := push_rr_one (W.H b.box) r
  rwₒ [k.smul, k.rnd, ← b.read_fst c ht]
  refine ⟨(h.mark _ u l).smul _, fun t' ht' hd f => ?_⟩
  refine h.motion_le hτ s _ ht' f (by wt)
    ((d₂_triangle (y := (b.prod c).read (fun z => t z.1)) (by wt) (by wt)).trans
      ((add_le_add hd hl.le).trans (by money)))

variable [Fintype G]

theorem marker {e : Dir p} (he : IsEdge e)
    (c : g.book.Enc γ) (d : γ → ℤ) (hd : ∀ a, |(d a : ℝ)| ≤ √p.P) :
    ∃ m, g.Mark g.word m ∧
      g.Mark (g.word.prod c) (m.rr (W.H c.box)) ∧
      ∀ r, g.motion (g.word.prod c) (m.rr (W.H c.box))
        (fun w => p.dotX w.1.1.1 r + (dirty e r d w + -w.1.1.2)) ≤ 4.5 * τ := by
  have := c.finite
  have := c.nonempty
  let x : Word p G → p.Digits := fun w => w.1.1
  let y : Word p G → G := fun w => w.1.2
  have ux : Uniform x := (uniform_fst _ _).comp (uniform_fst _ _)
  have uy : Uniform y := (uniform_snd _ _).comp (uniform_fst _ _)
  obtain ⟨m,hx,mx,bx⟩ := stamp hτ h h.digits g.word c ux
  obtain ⟨n,hy,my,by'⟩ := stamp hτ h h.stable g.word c uy
  refine ⟨_,hx.add hy,?_⟩
  rwₒ [(push_rr (W.H g.word.box) _).add]
  refine ⟨mx.add my, fun r => ?_⟩
  have v := uniform_fst (Word p G) γ
  have vx := ux.comp v
  have vy := uy.comp v
  have bd : ((g.word.prod c).read (dirty e r d)).d₂
      ((g.word.prod c).read (fun z => y z.1)) ≤ 1 / p.L ^ 4 := by
    refine ((g.word.prod c).d₂_le (uniform_dirty e r d) vy).trans ?_
    rw [h.logCard]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Real.sqrt_le_sqrt (dirty_rare e r d he hd))) (by money)).trans (by money)
  have a := bx _ vx (by rw [d₂_self]; money) (fun x => p.dotX x r)
  have b := by' _ (uniform_dirty e r d) bd id
  have k := by' _ vy (by rw [d₂_self]; money) (fun y => -y)
  refine (mx.split my _ _).trans ?_
  exact (add_le_add a ((motion_add _ _ my.test.host _ _).trans
    (add_le_add b k))).trans_eq (by ring)

theorem payout [Coh.BackLocal] {Z : Sector W (p.Labels G)} {v : W.Place}
    {A : W.C.Ob} {err : ℝ} {f : W.G.Back.NFlag} (ok : (g.lodge Z).OK v p.T err A f)
    {i j : Index p} (hne : i ≠ j)
    (close : (g.torch.spark A i f).d₁ (g.torch.spark A j f) ≤ 1 / p.P ^ 2)
    (c : g.book.Enc γ) (d : γ → ℤ) (hd : ∀ a, |(d a : ℝ)| ≤ √p.P) :
    Z.price v p.T (c.box * g.sep)
      (fun r => g.out c (fun a => d a • p.dotE (bits i - bits j) r)) ≤
    10 * W.fee p.T g.sep g.X + 100 * τ + err := by
  obtain ⟨m,t,mark,motion⟩ := marker hτ h (bits_edge hne) c d hd
  have k : g.Ticket Z v err A g.pkt (fun r w => p.dotPkt w r) f :=
    ⟨ok.register, ok.cheap⟩
  have z := k.extend g.z
  have df := (drift_slideDial g A k.cheap.test.host i j c d).trans
    (mul_le_mul_of_nonneg_left close (by norm_num))
  have ticket := (z.extend c).pull (slideDial G (bits i - bits j) d)
  refine (Ticket.redeem g.word c (fun r a => d a • p.dotE (bits i - bits j) r) _ ?_
    ticket h.regular.le z.cheap.test df t.test mark motion).trans ?_
  · intro r w
    dsimp only [Function.comp_apply]
    rw [Param.dotPkt, slideDial_fst, dirty, residue]
    abel
  · money only [hτ, h.regular.fee_nonneg h.sep p.T_pos]

end OAI.NumberTheory.BSD.RADCOM.C14.Gadget

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet

theorem collision [Shelf] [BackAPI] [Coh.BackLocal] [Coh.Book.EncAPI] : Collision where
  edge n _ _ _ _ _ _ _ hτ h _ lodge win := by
    obtain ⟨i,j,A,f,ne,ok,close⟩ := Shelf.collision n lodge win (h.torch_good hτ _)
    exact ⟨_, Gadget.bits_edge ne, Gadget.payout hτ h ok ne close⟩

end OAI.NumberTheory.BSD.RADCOM.C14
