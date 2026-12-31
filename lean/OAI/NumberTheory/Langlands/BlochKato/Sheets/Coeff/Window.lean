module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff.Cloak

/-!
# Glass under normalized window change
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff

open Section Fam Topology
open scoped ENNReal

variable {D : DivSys} {F : Fam D}
open Filter (Tendsto atTop)

variable {E : Type} [CompleteLattice E] [Ranked E]
variable [F.Sound] [BasicAPI] [AxisAPI]
variable (g : Glass F E) {a b : E} (ne : a < b)

/-- Window on a positive coefficient interval. -/
def window : Window F where
  lo := g.inc a
  hi := g.inc b
  le := g.mono ne.le
  bot := rk a
  top := rk b
  lt := rk_strictMono ne
  l := full g a
  h := full g b

local notation "W" => window g ne

/-- Installing normalized coefficients preserves their map into families. -/
def install : CompleteLatticeHom (Pane ne.le) (W).fam :=
  Pane.map ne.le (W).le g.inc rfl rfl

private lemma focus_inf {x y} (hx : Quiet x) (hy : Quiet y) :
    (W).focus (x ⊓ y) = (W).focus x ⊓ (W).focus y := by
  apply Pane.ext
  rw [Pane.val_inf]
  simp only [Window.val_focus,sup_comm (W).lo]
  rw [show (W).lo = g.inc a from rfl,layer g hx hy,
    inf_inf_inf_comm (W).hi _ (W).hi, inf_idem]

private lemma focus_sup {x y} (hx : Quiet x) (hy : Quiet y) :
    (W).focus (x ⊔ y) = (W).focus x ⊔ (W).focus y := by
  apply Pane.ext
  simp only [Window.focus,Pane.val_clip,Pane.val_sup]
  rw [show (W).hi = g.inc b from rfl,g.sup hx hy,sup_sup_sup_comm (_ ⊓ _) (W).lo, sup_idem]

private lemma focus_iSup {ι : Type} {f : ι → F} (h : ∀ i, Quiet (f i)) :
    (W).focus (⨆ i, f i) = ⨆ i, (W).focus (f i) := by
  refine le_antisymm ?_ (iSup_le fun i => Pane.clip_mono _ (le_iSup _ i))
  change _ ⊔ (W).lo ≤ Pane.val _
  refine sup_le ?_ (Pane.lo _)
  conv_lhs => rw [show (W).hi = g.inc b from rfl,g.iSup h]
  exact iSup_le fun i => le_sup_left.trans
    ((Pane.le_val ((W).focus (f i)) _).mpr (le_iSup (fun i => (W).focus (f i)) i))

/-- Lifting small quiet expressions (sup denominators clipped on lifting). -/
private lemma coarse {x : (W).fam} (hx : Quiet x) :
    ∃ y : F, Quiet y ∧ (W).focus y = x := by
  induction hx with
  | bot => exact ⟨⊥,.bot,Pane.ext (by simp; rfl)⟩
  | scalar d => exact ⟨_,.scalar d,rfl⟩
  | cut _ p ih =>
    obtain ⟨y,h,rfl⟩ := ih
    exact ⟨_,h.cut p,(W).cut_focus _ _ |>.symm⟩
  | sup _ _ ih jh =>
    obtain ⟨y,h,rfl⟩ := ih
    obtain ⟨z,k,rfl⟩ := jh
    exact ⟨_,h.sup k,focus_sup g ne h k⟩
  | inf _ _ ih jh =>
    obtain ⟨y,h,rfl⟩ := ih
    obtain ⟨z,k,rfl⟩ := jh
    exact ⟨_,h.inf k,focus_inf g ne h k⟩
  | @iSup ι f _ sm ih =>
    obtain ⟨p,bnd⟩ := sm
    choose y h e using ih
    have h' (i) : Quiet (y i ⊓ F.scalar p) := (h i).inf (.scalar _)
    refine ⟨_,.iSup h' ⟨p,iSup_le (fun _ => inf_le_right)⟩, (focus_iSup g ne h').trans ?_⟩
    refine iSup_congr fun i => (focus_inf g ne (h i) (.scalar _)).trans ?_
    rw [e]
    exact inf_eq_left.mpr ((le_iSup f i).trans bnd)

private def amount (w) (x : F) := (F.ell w x ⊥).toReal

private lemma unit_price (w) {x : F} (hx : Quiet x) (z : Pane ne.le) :
    ((W).fam.ell w ((W).focus x ⊓ install g ne z) ⊥).toReal = amount w x * rk z := by
  have l : (W).lo ≤ g.inc z.val := g.mono z.lo
  have h : g.inc z.val ≤ (W).hi := g.mono z.hi
  have v : ((W).focus x ⊓ install g ne z).val = x ⊓ g.inc z.val ⊔ (W).lo := by
    change (_ ⊔ (W).lo) ⊓ g.inc z.val = _
    rw [sup_comm, sup_inf_assoc_of_le _ l, inf_assoc,inf_eq_right.mpr h,sup_comm]
  change (ENNReal.ofReal _ * F.ell _ _ (W).lo).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (W).pos.le,
    v,Gap.sup,(W).del w x hx.small l]
  unfold amount
  rw [show (W).lo = g.inc a from rfl, g.cost w hx,g.cost w hx,Pane.rk_eq]
  change (rk b - rk a)⁻¹ * _ = _
  ring

lemma dot (z) : Dot (install g ne z) (rk z) := by
  constructor
  · intro w
    exact (unit_price g ne w (.scalar 0) z).trans
      (congrArg (· * _) (by rw [amount,F.free_rank,ENNReal.toReal_ofReal (vol_nonneg _)]))
  · intro p
    exact Pane.ext (g.cut p _)

def glass : Glass (W).fam (Pane ne.le) :=
  letI : (W).fam.Sound := ⟨(W).valid⟩
  { inc := install g ne
    rep := fun z => (dot g ne z).rep
    regular := fun z => (dot g ne z).regular
    rank := fun z => (dot g ne z).rank
    cut := fun p z => (dot g ne z).cut p
    cost := by
      intro w x hx z
      obtain ⟨y,q,rfl⟩ := coarse g ne hx
      have u := unit_price g ne w q ⊤
      have s : rk (⊤ : Pane ne.le) = 1 := by
        rw [Pane.rk_eq,Pane.val_top,div_self (sub_pos.mpr (rk_strictMono ne)).ne']
      rw [map_top, inf_top_eq, s, mul_one] at u
      rw [unit_price g ne w q, u] }

end OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff
