module

public import OAI.NumberTheory.BSD.C09.Mask.Smooth
public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.Hardening

open HeckeWeil.AR

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

def CellBound (T : Rect L M N) (D : Degree L) (E : Degree M) (F : Degree N) : Prop :=
  ∀ {x a b}, D.reg x → E.reg a → E.reg b → a ≤ b → ∀ s t,
    F.callBetween (T.right a) (T.right a ⊔ T.box x b) (s+t) ≤
      D.callOn x s * (len b - len a) + len x * E.callBetween a b t

structure Step (T : Rect L M N) (D : Degree L) (E : Degree M) (F : Degree N)
    (X C : L) (J : M) (h B : ℝ) : Prop where
  grid : T.Grid D E F
  bound : CellBound T D E F
  reg : D.reg X
  target : D.reg C
  thin : E.Thin J h
  nonneg : 0 ≤ h
  rank : total L ≤ B
  cap : D.call 0 ≤ B
  drop {y} : D.reg y → D.d y - D.d (y ⊓ C) ≤ B+B
  one : total M = 1
  d : E.d ⊤ = 0
  zero : E.call 0 = 0

/-- Trim at an ambient optimizer, then separate at a regular cut. -/
private lemma trim_split {D : Degree L} {K X V R A B : L} {t : ℝ} (hK : K ≤ X)
    (hV : D.OptOn X t V) (hR : D.reg R)
    (hA : K ⊓ V ⊓ R ≤ A)
    (hB : (K ⊓ V) ⊔ R ≤ B) :
    D.callOn K t ≤ D.callOn A t + D.callBetween R B t := by
  apply D.callOn_le
  intro u hu huK
  have trim : D.d u - t * len u ≤ D.d (u ⊓ V) - t * len (u ⊓ V) := by
    cash only [hV.eqOn, D.supermod hu hV.reg, congrArg (t * ·) (len_val u V),
      D.le_callOn (D.reg_sup hu hV.reg) (sup_le (huK.trans hK) hV.hi) t]
  refine trim.trans ?_
  set v := u ⊓ V
  have hv : D.reg v := D.reg_inf hu hV.reg
  have hv' : v ≤ K ⊓ V := inf_le_inf huK le_rfl
  cash only [D.supermod hv hR, congrArg (t * ·) (len_val v R),
    D.le_callOn (D.reg_inf hv hR) ((inf_le_inf hv' le_rfl).trans hA) t,
    D.le_callBetween (D.reg_sup hv hR) le_sup_right ((sup_le_sup hv' le_rfl).trans hB) t]

namespace Step

variable {T : Rect L M N} {D : Degree L} {E : Degree M} {F : Degree N}
  {X C : L} {J : M} {h B : ℝ}
  (S : Step T D E F X C J h B)
  {t : ℝ}

include S

private lemma lenB (x : L) : len x ≤ B :=
  (len_le_total x).trans S.rank

private lemma B0 : 0 ≤ B :=
  (len_nonneg X).trans (S.lenB X)

private lemma J1 : len J ≤ 1 :=
  (len_le_total J).trans S.one.le

private lemma cylLen (x : L) : len (T.left x) = len x := by
  rw [T.len_left]
  change len x * total M = _
  rw [S.one, mul_one]

private lemma cylDegree {x : L} (hx : D.reg x) : F.d (T.left x) = D.d x := by
  rw [S.grid.d_left hx, S.one, S.d, mul_one, mul_zero, add_zero]

local notation:max "soft" t:max => D.pressureBetween ⊥ X t (Penalty.one h C)
local notation "domain" => T.left X ⊓ T.cross C J
local notation:max "hard" t:max => F.callOn (domain) (-t)

/-- The soft → hard trial cut is the low end
of the cell [y∩C,y] × [J,⊤]. -/
private lemma trial (t : ℝ) {y : L} (hy : D.reg y) (hyX : y ≤ X) :
    D.d y + t * len y ≤ hard t +
      ((D.d y - D.d (y ⊓ C) + t * gap y C) * (1 - len J) + gap y C * (-E.d J)) := by
  have hlo : y ⊓ C ≤ y := inf_le_left
  have hhi : J ≤ ⊤ := le_top
  have hreg := D.reg_inf hy S.target
  have hle : T.corner (y ⊓ C) y J ⊤ ≤ domain :=
    le_inf ((T.corner_le_box hlo hhi).trans (by
      rw [T.box_top_right]
      exact T.left_mono hyX))
      ((T.corner_le_cross ..).trans (T.cross_mono inf_le_right le_rfl))
  have hd := S.grid.d_box_sub_corner hlo hhi hreg hy S.thin.reg E.reg_top
  have hl := T.len_box_sub_corner hlo hhi
  have he : len (⊤ : M) = 1 := S.one
  rw [he, T.box_top_right, ← gap_eq] at hd hl
  rw [S.cylDegree hy, S.d] at hd
  rw [S.cylLen y] at hl
  cash only [hd, congrArg (t * ·) hl,
    F.le_callOn (S.grid.reg_corner hreg hy S.thin.reg E.reg_top) hle (-t)]

private lemma lower (ht : t ≤ B) : soft t ≤ hard t + (3*B+B^2) * h^2 := by
  apply D.pressureBetween_le D.reg_bot bot_le
  intro y hy _ hyX
  rw [D.d_bot, len_bot, Penalty.cost_bot, Penalty.one_cost, max_eq_left S.nonneg]
  have g0 := gap_nonneg y C
  have gb : gap y C ≤ B := by
    rw [gap_eq]
    exact (sub_le_self _ (len_nonneg _)).trans (S.lenB y)
  have he : (D.d y - D.d (y ⊓ C) + t * gap y C) * (1 - len J) ≤
      (B+B+B^2) * h^2 :=
    mul_le_mul
      (by rw [sq]; exact add_le_add (S.drop hy) (mul_le_mul ht gb g0 S.B0))
      (by cash only [S.thin.len]) (sub_nonneg.mpr S.J1) (by cash only [S.B0])
  cash only [S.trial t hy hyX, he,
    mul_le_mul_of_nonneg_left S.thin.cost g0,
    mul_le_mul_of_nonneg_right gb (sq_nonneg h)]

private lemma thinBox {y : M} (hy : E.reg y) {t u : ℝ} (hu : E.callOn y u = 0) :
    F.callOn (T.box X y) (t+u) ≤ D.callOn X t := by
  have h := S.bound S.reg E.reg_bot hy bot_le t u
  rw [map_bot, bot_sup_eq, len_bot, sub_zero, E.callBetween_bot, hu, mul_zero, add_zero] at h
  exact h.trans (mul_le_of_le_one_right (D.callOn_nonneg ..)
    ((len_le_total y).trans S.one.le))

/-- A left optimizer's cylinder optimizes. -/
private lemma cylOpt {v : L} {s : ℝ} (hv : D.OptOn X s v) :
    F.OptOn (T.left X) s (T.left v) := by
  have hr := S.grid.reg_left hv.reg
  have hl := T.left_mono hv.hi
  refine F.optOn_iff.mpr ⟨hr, hl, le_antisymm (F.le_callOn hr hl s) ?_⟩
  rw [S.cylDegree hv.reg, S.cylLen v, hv.eqOn]
  simpa only [T.box_top_right, add_zero] using S.thinBox (t:=s) E.reg_top S.zero

private lemma capBound (ht : t ≤ B) (x : L) :
    D.callOn x (-t) ≤ B+B^2 := by
  apply D.callOn_le
  intro y hy _
  cash only [D.le_call hy 0, S.cap, mul_le_mul ht (S.lenB y) (len_nonneg y) S.B0]

private lemma cellQuot : E.callBetween J ⊤ 0 ≤ h+h^2 := by
  apply E.callBetween_le S.thin.reg le_top
  intro y hy _ _
  cash only [E.le_call hy 0, S.zero, S.thin.cost]

/-- Contribution modulo J, including both degree and rank term,
for the quotient contained in the product of x with ⊤/J. -/
private lemma viaQuot (ht : t ≤ B) {x : L} (hx : D.reg x) :
    F.callBetween (T.right J) (T.cross x J) (-t) ≤
      h * len x + (2*B+B^2)*h^2 := by
  have c := S.bound hx S.thin.reg E.reg_top le_top (-t) 0
  have he : len (⊤ : M) = 1 := S.one
  rw [T.box_top_right, sup_comm, ← T.cross_eq_sup, he, add_zero] at c
  have hp : D.callOn x (-t) * (1 - len J) ≤ (B + B^2) * h^2 :=
    mul_le_mul (S.capBound ht x) (by cash only [S.thin.len]) (sub_nonneg.mpr S.J1)
      (by cash only [S.B0])
  cash only [c, hp, mul_le_mul_of_nonneg_left S.cellQuot (len_nonneg x),
    mul_le_mul_of_nonneg_right (S.lenB x) (sq_nonneg h)]

private lemma upper (ht : t ≤ B) {v : L} (hv : D.OptOn X (-t) v) :
    hard t ≤ D.callOn X (-(t-h)) + (h * len (v ⊓ C) + (2*B+B^2) * h^2) := by
  have hbox := S.thinBox (t:=-(t-h)) S.thin.reg S.thin.zero
  rw [show -(t-h) + -h = -t by ring] at hbox
  refine le_trans ?_ (add_le_add hbox (S.viaQuot ht (D.reg_inf hv.reg S.target)))
  apply trim_split inf_le_left (S.cylOpt hv) (S.grid.reg_right S.thin.reg)
  · rw [T.box_eq_inf]
    exact inf_le_inf (inf_le_left.trans inf_le_left) le_rfl
  · refine sup_le ?_ (T.right_le_cross ..)
    rw [T.cross_inf_left]
    exact le_inf (inf_le_right.trans (T.left_le_cross ..)) (inf_le_left.trans inf_le_right)

private lemma old {v : L} (hv : D.OptOn X (-t) v) :
    D.callOn X (-t) ≤ soft t + h * (len v - len (v ⊓ C)) := by
  have hp := D.le_pressureBetween D.reg_bot hv.reg bot_le hv.hi t (Penalty.one h C)
  rw [D.d_bot, len_bot, Penalty.cost_bot, Penalty.one_cost, max_eq_left S.nonneg, gap_eq] at hp
  cash only [hp, hv.eqOn]

private lemma pointwise (ht : t ≤ B) {v w : L}
    (hv : D.OptOn X (-t) v) (hw : D.OptOn X (-(t-h)) w)
    (hwv : len w ≤ len v) :
    |soft t - hard t| ≤ h * (len v - len w) + (3*B+B^2) * h^2 := by
  rw [abs_sub_le_iff]
  constructor
  · cash only [S.lower ht, hwv, S.nonneg]
  · cash only [S.upper ht hv, S.old hv, S.B0,
      hw.eqOn, D.le_callOn hw.reg hw.hi (-t)]

private lemma smoothed {n : ℕ} (hn : 0 < n) (hs : h ≤ 1 / (n : ℝ)^2) (ht : t+1 ≤ B)
    (v : ℝ → L) (hv : ∀ t, D.OptOn X (-t) (v t)) (hm : Monotone v) :
    |smooth n t (fun x => soft x) - smooth n t (fun x => hard x)| ≤
      h * (K B / (n : ℝ)) := by
  have hr : Monotone (fun x => len (v x)) := fun _ _ h => len_mono (hm h)
  exact smooth_telescope hn S.nonneg hs (by cash only [S.B0]) _ hr
    (fun x => ⟨len_nonneg _, S.lenB _⟩)
    (fun x hx => S.pointwise (hx.trans ht) (hv _) (hv _) (hr (sub_le_self _ S.nonneg)))

end Step

/-- One-cell hardening, assuming grids and cell-call bounds for the
penalty-tilted degree, and existence of extremal optimizers there. -/
theorem lattice_step {T : Rect L M N} {D : Degree L} {E : Degree M} {F : Degree N}
    {X C : L} {J : M} {h B t : ℝ} {n : ℕ} {p : Penalty L}
    (hg : T.Grid (D.penalize p) E (F.penalize (p.push T.left)))
    (hb : CellBound T (D.penalize p) E (F.penalize (p.push T.left)))
    (v : ℝ → L) (hv : ∀ x, (D.penalize p).OptOn X (-x) (v x)) (hm : Monotone v)
    (hd : E.d ⊤ = 0) (hz : E.call 0 = 0) (ho : total M = 1)
    (hX : D.reg X) (hC : D.reg C) (hJ : E.Thin J h)
    (hn : 0 < n) (hh : 0 ≤ h) (hs : h ≤ 1 / (n : ℝ)^2)
    (hr : total L ≤ B) (hp : D.call 0 ≤ B) (hc : -D.d C ≤ B) (ht : t+1 ≤ B) :
    |D.smoothPressure X n t (Penalty.one h C + p) -
        F.smoothPressure (T.left X ⊓ T.cross C J) n t (p.push T.left)| ≤
      h * (K B / (n : ℝ)) := by
  have S : Step T (D.penalize p) E (F.penalize (p.push T.left)) X C J h B := by
    refine ⟨hg, hb, hX, hC, hJ, hh, hr, ?_, ?_, ho, hd, hz⟩
    · apply (D.penalize p).call_le
      intro x hx
      rw [D.d_penalize hx]
      cash only [hp, D.le_call hx 0, p.cost_nonneg x]
    · intro y hy
      rw [D.d_penalize hy, D.d_penalize (D.reg_inf hy hC)]
      cash only [D.supermod hy hC, D.le_call (D.reg_sup hy hC) 0,
        hp, hc, p.cost_mono (show y ⊓ C ≤ y from inf_le_left)]
  have he : D.smoothPressure X n t (Penalty.one h C + p) =
      (D.penalize p).smoothPressure X n t (Penalty.one h C) := by
    unfold Degree.smoothPressure Degree.pressureBetween
    rw [D.penalize_comm, D.penalize_add]
  rw [he]
  exact S.smoothed hn hs ht v hv hm

end OAI.NumberTheory.BSD.Hardening
