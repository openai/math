module
public import OAI.NumberTheory.EllipticRank.Rebase.Gain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {κ : Sig G} {C : HX G κ}
variable {I : NSA.Obj.{0}} [G.Small I]
variable {X Y Z : C.Obj}

def unplug (X : C.Obj) (i : I) :=
  Hom.id (Πₕ _ : I, X) + -((Hom.single _ i).comp (Hom.eval _ i))

/-- Switch off a selected column. -/
def plugOff (X Y : C.Obj) (i : I) :
    ((Πₕ _ : I, X) ×ₕ Y) ⟶ₕ ((Πₕ _ : I, X) ×ₕ Y) :=
  ((unplug X i).comp (Hom.fst ..)).pair (Hom.snd ..)

def plugSpell (X Y : C.Obj) (i : I) : Spell (plugOff X Y i) :=
  let s : Spell (unplug X i) := .add (.id _) (.neg (.comp (.single _ i) (.eval _ i)))
  .pair (.comp s (.fst ..)) (.snd ..)

theorem off_eq {i : I} {f g : I → (X ⟶ₕ Z)}
    (lf : Legal f) (lg : Legal g) (h : f i = 0) (e : ∀ j, i ≠ j → g j = f j)
    (v : Y ⟶ₕ Z) :
    ((-(Hom.copi g)).copair v).comp (plugOff _ _ i) =
      (-(Hom.copi f)).copair v := by
  have d : (Hom.copi g).comp (unplug X i) = Hom.copi f := by
    refine Hom.pi_left_ext ?_
    intro j
    ext
    by_cases hj : i = j
    · subst j
      simp (disch := licit) [unplug,h]
    · simp (disch := licit) [unplug,e _ hj]
      rw [Hom.eval_single_of_ne hj,Hom.apply_zero]
  ext
  rw [← d]
  simp [plugOff]

end

theorem Params.replace_self (z : Params) (f : z.Cart) (i A) : z.replace f i A i = A := by
  standardize; simp

namespace Plates
variable (z : Plates true)

variable [z.G.Small Quota]

theorem emitCart_one (c : Quote) (f : z.Cart) (i : Quota) :
    (z.emitCart c f).comp
      (((Hom.single _ i).comp (Hom.fst ..)).pair (Hom.snd ..)) =
      z.row c.s c.x c.y (f i) := by
  ext
  simp (disch := licit) [row,toll,emitCart,emitCols]

theorem emitCart_replace [Rooted z] {c : Quote} (hs : z.Live c.s)
    {f : z.Cart} {i : Quota} (h : f i = 0) (A) :
    (z.emitCart c (z.replace f i A)).comp (plugOff _ _ i) = z.emitCart c f := by
  apply off_eq (by legal) (by legal)
  · rw [h,z.br_zero hs]
    ext; simp
  · intro j hj
    rw [show z.replace f i A j = f j by unfold Params.replace; revert hj; standardize; simp +contextual [Ne.symm]]

end Plates

namespace Span
variable {z : Plates true} (b : Span z)

/-- Pre-quotient mask: on a column, within upper reading,
targeting lower cut. -/
def helm (c : Quote) (A : z.branch) :=
  (z.row c.s c.x c.y A).preimage (z.restrict b.L c.s.mu) ⊓
    (z.restrict b.U c.x).prod (z.restrict b.U c.y)

variable [Rooted z] [z.G.Small Quota]

theorem helm_cart {c : Quote} (hs : z.Live c.s) (hx : z.Width c.x) (hy : z.Wide c.y)
    {f : z.Cart} {i : Quota} (h : f i = 0) {A} (a : z.CheapB A) :
    z.height (b.helm c A).zone ≤
      z.costCart c f b.L - z.costCart c f b.U +
      (z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥) := by
  refine le_trans ?_ (z.columns_rule (plugSpell _ _ _) (z.emitCart_replace hs h A)
    (z.emitCart_surj _ _ hs hy) (L := z.restrict b.L _) (U := z.restrict b.U _)
      _ (z.restrict_mono bot_le _))
  have k := z.emitCart_one c (z.replace f i A) i
  rw [z.replace_self] at k
  have r := z.segment_rule (.pair (.comp (.single _ i) (.fst ..)) (.snd ..)) k
    (z.restrict_mono b.le _) (b.syncU.row hs hx hy a)
  have d : z.height ((z.restrict b.U c.x).prod (z.restrict b.U c.y)).zone = 0 :=
    (z.Q.ht_prod _ _).trans ((congrArg₂ _ (b.syncU.flat_restrict _) (b.syncU.flat_restrict _)).trans
      (add_zero _))
  rw [d,sub_zero] at r
  exact r

/-- One saturated cart controls all bought columns for the quote:
pre-quotient price after normalizing by mass meets budget through Low. -/
theorem helm_paid {c : Quote} (hc : z.Client c) (pos : 0 < b.amount)
    (big : 1 ≼ₐ[Ej 12] b.amount.val) (paid : b.Paid c) {A} (a : z.Buys c A)
    {v : z.G.R} (h : v ≤ z.height (b.helm c A).zone) :
    (v / b.amount).val ≤ₐ[Slack 600000000] z.limit c := by
  obtain ⟨f,⟨_,i,e,k⟩,p⟩ := paid
  have m := (Rooted.mesh (z := z)).law
  obtain ⟨x,y⟩ := m.width Rooted.roomy hc
  have g := h.trans (b.helm_cart hc.1 x.width y e (m.cheap Rooted.roomy hc a))
  have u : v / b.amount ≤ b.gain c f / b.amount + z.G.res c.floor +
      (z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥) / b.amount := by
    rw [gain,sub_div,mul_div_cancel_right₀ _ pos.ne',sub_add_cancel, ← add_div]
    exact div_le_div_of_nonneg_right g pos.le
  have v : c.floor + 50 * z.target c ≤ z.limit c := by
    unfold Quote.floor Params.target Params.limit
    rw [sub_mul]
    linarith only [show 0 ≤ z.K0*c.s.self by trop [Rooted.mesh (z:=z) |>.large], show 0 ≤ c.s.mu*c.s.nu by trop]
  rtrop only [big,pos,p,k A a,u,v,m.floor hc,congrArg Scale.v (Rooted.mid (z := z))]

end Span

end OAI.NumberTheory.RankCircuits.Square
