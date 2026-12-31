module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft.Base
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft.Bleed

/-! Duets of column tickets. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft

open Spindle Var Entangle
open scoped Ac Matrix.Norms.Elementwise

noncomputable section

section Tips

variable {L : Type*} [Lattice L] [Ranked L] {a b : L} {d e f : L → ℝ}

/-- Wins can all be attained on the zero locus of e. -/
def OnNull (a b : L) (d e : L → ℝ) : Prop :=
  ∀ t, ∃ x, e x = 0 ∧ Tip d a b t x

theorem onNull (hd : Tariff d) (ha : e a = 0)
    (sum : ∀ x, f x = d x + e x)
    (neg : ∀ x, e x ≤ 0)
    (le : ∀ t, win d a b t ≤ win f a b t)
    (has : ∀ t, ∃ x, Tip f a b t x) :
    OnNull a b d e := by
  have read {x t} (h : Tip f a b t x) :
      e x = 0 ∧ gain d t a x = win d a b t ∧ win d a b t = win f a b t := by
    have h₁ := hd.le_win h.lo h.hi t
    have h₂ := h.eq
    unfold gain net at h₁ h₂ ⊢
    rw [sum x, sum a] at h₂
    constructor
    · linarith [le t, neg x]
    constructor <;> linarith [le t, neg x]
  have eq : win d a b = win f a b := by
    ext t
    obtain ⟨x,h⟩ := has t
    exact (read h).2.2
  intro t
  obtain ⟨x,h⟩ := has t
  exact ⟨x,(read h).1,h.lo,h.hi,(read h).2.1,eq.symm ▸ h.cap⟩

theorem agree (hd : Tariff d) (hf : Tariff f)
    (nd : OnNull a b d e) (nf : OnNull a b f e) (ha : e a = 0)
    (eq : ∀ x, e x = 0 → f x = d x) (t) :
    ∃ x, e x = 0 ∧ Tip d a b t x ∧ Tip f a b t x := by
  have g t x (hx : e x = 0) : gain f t a x = gain d t a x := by
    unfold gain net; rw [eq x hx, eq a ha]
  have w : win d a b = win f a b := by
    ext t
    obtain ⟨x,hx,h⟩ := nd t
    obtain ⟨y,hy,k⟩ := nf t
    apply le_antisymm
    · rw [← h.eq, ← g t x hx]; exact hf.le_win h.lo h.hi t
    · rw [← k.eq, g t y hy]; exact hd.le_win k.lo k.hi t
  obtain ⟨x,hx,h⟩ := nd t
  exact ⟨x,hx,h,h.lo,h.hi,by rw [g t x hx,h.eq,w], w ▸ h.cap⟩

end Tips

variable {C : Ac.{0}} {M : ModeAlg} {w : Tree} {X : C}
variable [Abel C] [Tensor C] [Measured C] [LengthComplete C]
  {s : Studio M X} (hs : s.Valid)
variable {G : Ac.{0}} [Abel G] [Measured G] {Z : G} {g : AF G C}
  {i : Lens g Z (w.eval X)}
  {S : Atelier G (Ticket M w)} {x : S.M Z}
variable (hi : S.Illustration x s i)
include hs hi

local notation "fee" c:max p:max xs:max => S.d ⟨p,xs⟩ (S.col c x)

theorem column_onNull (c : Col) (p xs ys) (rich : Rich (xs ++ ys))
    {a b} (hab : a ≤ b) (ha : (fee c p ys) a = 0) (hb : (fee c p ys) b = 0) :
    OnNull a b (fee c p xs) (fee c p ys) := by
  have := tame hi
  obtain ⟨D,hD⟩ := model hs hi ⟨p,xs ++ ys⟩ rich c
  have sum U : (fee c p (xs ++ ys)) U = (fee c p xs) U + (fee c p ys) U :=
    Currency.Legal.append (hi.currency _ U) p xs ys
  refine onNull (S.tariff ..) ha sum (hi.nonpos _ _) ?_ (hD.tip (S.tariff ..) hab)
  obtain ⟨A,hA⟩ := test_probes (Ticket.mk p xs)
  obtain ⟨B,hB⟩ := test_probes (Ticket.mk p ys)
  let P := s.d w c p
  let π := (i.col c).cut
  have d U : P.d A.test (π U) = (fee c p xs) U := by rw [hi.charge,hA]; rfl
  have e U : P.d B.test (π U) = (fee c p ys) U := by rw [hi.charge,hB]; rfl
  have on V (hV : P.reg V) : D V = P.d (A.test + B.test) V := by
    obtain ⟨U,rfl⟩ := (range hs hi ..).mp hV
    rw [hD.on,sum,← d,← e]
    simp [Chart.d,π]
  have neg : ∀ Z ∈ tests w.channel, ∀ V, P.reg V → P.d Z V ≤ 0 := by
    intro Z hZ V hV
    unfold P at hV
    rw [hs.common] at hV
    exact hs.nonpos _ _ _ hV _ hZ
  intro t
  refine win_le hab fun U h₁ h₂ => ?_
  have h := no_bleed (c := P) (hs.ax ..) A B (regular hs hi p c a)
    (regular hs hi p c b) ((e a).trans ha) ((e b).trans hb) neg (hs.top ..)
    on (regular hs hi p c U) ((i.col c).cut_mono h₁) ((i.col c).cut_mono h₂) (-t)
  rw [hD.opt (S.tariff ..) hab, hD.rank, EReal.coe_le_coe_iff, d, net, sum, ha] at h
  unfold gain net
  linarith

theorem duet (p xs ys zs) (rich : Rich (xs ++ ys)) (slide : Slide xs ys zs) (n) :
    S.PowerDuet ⟨p,xs⟩ ⟨p,ys⟩ ⟨p,zs⟩ n x := by
  have := tame hi
  suffices ∀ c, S.PowerDuet ⟨p,xs⟩ ⟨p,ys⟩ ⟨p,zs⟩ n (S.col c x) from this .one
  induction n with
  | succ n ih => intro c; rw [Atelier.PowerDuet]; exact ih (c.plus c)
  | zero =>
    intro c
    rw [Atelier.PowerDuet]
    intro a b hab ha hb
    refine agree (S.tariff ..) (S.tariff ..)
      (column_onNull hs hi _ _ _ _ rich hab ha hb)
      (column_onNull hs hi _ _ _ _ (slide_rich slide rich) hab ha hb) ha ?_
    intro U hu
    have h : Currency.Legal (fun t => -S.d t (S.col c x) U) :=
      (Currency M w).neg_mem (hi.currency _ U)
    exact neg_injective (h.slide (fun _ => neg_nonneg.mpr (hi.nonpos ..)) slide
      (neg_eq_zero.mpr hu))
