module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff.Pane
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI

/-!
# Realization under regular coefficient change
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff

open Section Fam Topology
open scoped ENNReal

variable {D : DivSys} {F : Fam D}

/-- A degree-zero unit line predicate at external rank r. -/
structure Full (a : F) (r : ℝ) : Prop where
  exact (w d) : (F.ell w (F.scalar d ⊓ a) ⊥).toReal =
    (F.ell w (F.scalar d) ⊥).toReal * r
  cut (p) : F.cut p a = a
  sealed (d) : F.bd (F.scalar d ⊔ a) = F.scalar d ⊔ a
  meet (d e) : (F.scalar (d ⊔ e) ⊔ a) = (F.scalar d ⊔ a) ⊓ (F.scalar e ⊔ a)

/-- Two units hi/lo representing the candidate coefficient. -/
structure Window (F : Fam D) where
  lo : F
  hi : F
  le : lo ≤ hi
  bot : ℝ
  top : ℝ
  lt : bot < top
  l : Full lo bot
  h : Full hi top

namespace Window
variable (W : Window F)
def factor := (W.top - W.bot)⁻¹
lemma pos : 0 < W.factor := inv_pos.mpr (sub_pos.mpr W.lt)

abbrev focus := Pane.clip W.le
abbrev gap (w) := Pane.scaled W.le (ENNReal.ofReal W.factor) (F.ell w)
abbrev scalar (d) := W.focus (F.scalar d)

lemma val_focus (x) : (W.focus x).val = W.hi ⊓ (W.lo ⊔ x) := by
  rw [Pane.val_clip, sup_comm, ← sup_inf_assoc_of_le _ W.le, inf_comm]

lemma del (w) (x : F) (sx : F.Small x) {a : F} (l : W.lo ≤ a) :
    (F.ell w (x ⊓ a) W.lo).toReal =
      (F.ell w (x ⊓ a) ⊥).toReal - (F.ell w (x ⊓ W.lo) ⊥).toReal := by
  rw [(F.ell w).split (x ⊓ a) (bot_le (a:=W.lo)), inf_assoc, inf_eq_right.mpr l,
    ENNReal.toReal_add ((sx.mono inf_le_left).finite _ _).ne
      ((sx.mono inf_le_left).finite _ _).ne, add_sub_cancel_right]

lemma scalar_len (w d) : W.gap w (W.scalar d) ⊥ = F.ell w (F.scalar d) ⊥ := by
  change ENNReal.ofReal _ * F.ell w (F.scalar d ⊓ W.hi ⊔ W.lo) W.lo = _
  rw [Gap.sup]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (((F.small_scalar d).mono inf_le_left).finite _ _)).ne
    ((F.small_scalar d).finite _ _).ne).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal W.pos.le, W.del w _ (F.small_scalar d) W.le,
    W.l.exact,W.h.exact, ← mul_sub, mul_comm _ (W.top - W.bot), ← mul_assoc,
    factor,inv_mul_cancel₀ (sub_pos.mpr W.lt).ne', one_mul]

def cutFn (p : D.pr) (x : Pane W.le) : Pane W.le :=
  ⟨F.cut p x.val, (W.l.cut p).ge.trans ((F.cut p).monotone x.lo),
    ((F.cut p).monotone x.hi).trans_eq (W.h.cut p)⟩

def cut (p : D.pr) : Pane W.le ≃o Pane W.le where
  toFun := W.cutFn p
  invFun := W.cutFn (-p)
  left_inv _ := Pane.ext (F.cut_neg_cut ..)
  right_inv _ := Pane.ext (F.cut_cut_neg ..)
  map_rel_iff' := (F.cut p).le_iff_le

lemma cut_focus (p x) : W.cut p (W.focus x) = W.focus (F.cut p x) := by
  apply Pane.ext
  change F.cut p (W.focus x).val = _
  rw [val_focus,val_focus,map_inf,map_sup,W.l.cut,W.h.cut]

/-- Normalized coefficient window change. -/
@[instance_reducible]
def fam : Fam D where
  carrier := Pane W.le
  ell := W.gap
  lower _ := Pane.lower _ (F.lower _) _
  upper _ := Pane.upper _ (F.upper _) _
  reflect h := F.reflect (fun w => (mul_eq_zero.mp (h w)).resolve_left
    (ENNReal.ofReal_pos.mpr W.pos).ne')
  cut := W.cut
  cut_zero _ := Pane.ext (F.cut_zero _)
  cut_add _ _ _ := Pane.ext (F.cut_add ..)
  cut_le hp _ := F.cut_le hp _
  ell_cut _ _ _ _ := congrArg (_ * ·) (F.ell_cut ..)
  scalar := W.scalar
  cut_scalar p d := by unfold scalar; rw [cut_focus, F.cut_scalar]
  scalar_sup d e := by
    apply Pane.ext
    rw [Pane.val_inf]
    unfold scalar; simp only [val_focus, sup_comm W.lo]
    rw [W.l.meet]
    rw [inf_inf_inf_comm, inf_idem]
  exhaust := by
    apply top_unique
    rw [← Pane.le_val, Pane.val_top, Pane.val_sup']
    conv_lhs => rw [← F.exhaust_inf W.hi]
    exact iSup_mono fun p => (inf_comm ..).le.trans le_sup_left
  free_rank w := (W.scalar_len ..).trans (F.free_rank _)

variable [BasicAPI] [F.Sound]

open Filter (atTop)
private lemma witness (x y : F) (hx : F.Small x) (hy : F.Large y) (h : ¬ x ≤ F.bd y) :
    ∃ i a, 0 < (F.band i a x y).toReal := by
  have ge : F.gen x ≤ F.gen y := by
    obtain ⟨d,e⟩ := hy
    have w := F.gen_mono e
    rw [F.basic.gen_scalar] at w
    exact le_top.trans w
  rw [F.basic.le_bd_iff] at h
  obtain ⟨i,k⟩ := not_forall.mp (fun l => h ⟨ge,l⟩)
  have p := ENNReal.toReal_pos k (F.basic.beta_finite i hx hy).ne
  exact ⟨i, ((F.basic.tendsto_beta i hx hy).eventually (lt_mem_nhds p)).exists⟩

lemma valid : W.fam.Valid := by
  constructor
  · intro d hd
    obtain ⟨C,h⟩ := F.valid.cost hd
    refine ⟨C,fun w => ?_⟩
    change _ ≤ W.gap w (W.scalar d) ⊥ ∧ W.gap w (W.scalar d) ⊥ ≤ _
    rw [W.scalar_len]
    exact h w
  · intro x d l _ h
    let z := x.val ⊓ F.scalar 0
    let y := F.scalar d ⊔ W.lo
    have sx : F.Small z := (F.small_scalar _).mono inf_le_right
    have ly : F.Large y := (F.large_scalar d).mono le_sup_left
    have e : z ⊔ W.lo = x.val := Pane.unclip W.le (z := F.scalar 0) l
    have k : ¬ z ≤ F.bd y := by
      rw [W.l.sealed]
      intro u
      apply h
      change x.val ≤ (W.focus _).val
      rw [W.val_focus,sup_comm]
      exact le_inf x.hi (e.ge.trans (sup_le u le_sup_right))
    obtain ⟨i,a,u⟩ := witness z y sx ly k
    obtain ⟨c,p,g⟩ := exists_between u
    refine ⟨i,a,W.factor*c,mul_pos W.pos p,fun B => ?_⟩
    have t := (F.basic.tendsto_band i a sx y).eventually (lt_mem_nhds g)
    obtain ⟨b,j,bB,bp⟩ := (t.and ((Filter.eventually_ge_atTop B).and
      (Filter.eventually_gt_atTop (0:ℝ)))).exists
    refine ⟨b,bB,?_⟩
    have r : ENNReal.ofReal (c*b) ≤ F.ell (wp i a b) z y :=
      ENNReal.ofReal_le_of_le_toReal ((lt_div_iff₀ bp).mp j).le
    rw [mul_assoc,ENNReal.ofReal_mul W.pos.le]
    exact mul_le_mul_right ((F.ell _).mono inf_le_left
      (sup_le (inf_le_of_left_le le_sup_left) le_sup_right) |>.trans' r) _
  · intro x l u
    obtain ⟨n,r,e,sp⟩ := F.valid.generate (x := x.val ⊓ F.scalar 0) inf_le_right u
    have nh := r.trans (inf_le_left.trans x.hi)
    let m : Pane W.le := ⟨n ⊔ W.lo, le_sup_right, sup_le nh W.le⟩
    refine ⟨m,sup_le (r.trans inf_le_left) x.lo,?_,?_⟩
    · change _ * F.ell u x.val (n ⊔ W.lo) = 0
      apply mul_eq_zero_of_right
      rw [← Pane.unclip W.le (z := F.scalar 0) l]
      exact nonpos_iff_eq_zero.mp ((F.ell u).sup_diag_le _ _ _ |>.trans_eq e)
    · intro i w a p h
      obtain ⟨b,c,p1,p2,d1,d2,g⟩ := sp i w p h
      refine ⟨b,c,p1,p2,d1,d2,?_⟩
      change _ * F.ell w (n ⊔ W.lo)
        (F.cut b (n ⊔ W.lo) ⊔ F.cut c (n ⊔ W.lo)) = 0
      apply mul_eq_zero_of_right
      rw [map_sup,map_sup,W.l.cut,W.l.cut,sup_sup_sup_comm,sup_idem]
      exact nonpos_iff_eq_zero.mp ((F.ell w).sup_diag_le _ _ _ |>.trans_eq g)

end Window

end OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff
