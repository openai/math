module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Print
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil AR G Sheet

variable {U : Studio} {P : Carpet U} {We : Type} {ν : We → ℝ}

/-! ## An independence criterion -/

section
variable {W : Coh} [W.Strict] {A B X : W.C.Ob}

/-- For forms A, B inside X, the degree at the diagonal is
the intersection degree. -/
lemma diag_degree (ha : W.Below A X) (hb : W.Below B X) :
    W.charge ((W.incl A X).im ⊔ (W.incl B X).im) +
      W.deg (A ⊞ B) (W.η.ob X).id.graph = W.d A + W.d B := by
  let f := (W.incl A X).copair (-(W.incl B X))
  have hf : f :ₒ A ⊞ B ⟶ X := by unfold f; wt
  have ker : (W.η.arr f).ker = (W.η.ob X).id.graph := by
    unfold f
    rw [W.η.arr_copairT (by wt), W.η.arr_negT, ha.eta_incl, hb.eta_incl,
      ha.eta, hb.eta, Arr.graph_eq_ker]
    rfl
  have im : f.im = (W.incl A X).im ⊔ (W.incl B X).im := by
    unfold f
    rw [Arr.im_copair (by wt), Arr.im_neg]
  rw [← ker, ← im, Coh.deg, ha.right.sat_ker hf, ← W.d_plus, ← hf.src]
  exact W.charge.arr_add_ker f

lemma join_eq_of_degree (ha : W.Below A X) (hb : W.Below B X)
    (h : let x := (W.η.ob X).id.graph
         W.deg (A ⊞ B) x - W.deg (X ⊞ X) x =
          (W.deg (A ⊞ X) x - W.deg (X ⊞ X) x) + (W.deg (X ⊞ B) x - W.deg (X ⊞ X) x)) :
    (W.incl A X).im ⊔ (W.incl B X).im = X.full := by
  have la : (W.incl A X).im ≤ X.full := by wt
  have lb : (W.incl B X).im ≤ X.full := by wt
  apply W.eq_of_charge_le (sup_le la lb) le_rfl
  · rw [W.η.cut_sup, W.η.cut_imT, W.η.cut_imT, W.η.cut_fullT, ha.eta_incl, hb.eta_incl,
      ha.eta, hb.eta, sup_idem, Ob.im_id]
  · have hx := ha.right.below
    have l := diag_degree ha hx
    have r := diag_degree hx hb
    have c := diag_degree hx hx
    rw [W.incl_self ha.right, Ob.im_id] at l r c
    rw [sup_eq_right.mpr la] at l
    rw [sup_eq_left.mpr lb] at r
    rw [sup_idem] at c
    dsimp only at h
    linarith only [l, r, c, diag_degree ha hb, h]

end

/-! ## Places -/

namespace Print

variable {D : Drawing P ν} {W : Coh} (p : Print D W) {A B : U.Obj}

def place (v : We) : W.Place :=
  .basic (ν v) (fun t => p.form p.R.one (D.line v t)) (p.pos v)
    (by rw [D.zero, form_same, p.R.bun_one])
    (fun s t => by rw [D.add, p.form_twist])
    (fun _ => ⟨p.R.bundle _, (p.eta_form ..).trans p.R.ob_one⟩)
    (fun h => p.below_form p.R.one (D.mono _ h))
    (fun _ => (p.d_form ..).trans (D.total ..))

lemma weight (v) : (p.place v).weight = ν v := rfl

/-- Independence of line costs, now on the realized diagonal. -/
lemma diag_line (v w : We) (t s : ℝ) (h : v ≠ w) :
    let x := (W.η.ob 1).id.graph
    let L := (p.place v).line t
    let M := (p.place w).line s
    W.deg (L ⊞ M) x - W.deg (1 ⊞ 1) x =
      (W.deg (L ⊞ 1) x - W.deg (1 ⊞ 1) x) + (W.deg (1 ⊞ M) x - W.deg (1 ⊞ 1) x) := by
  intro x L M
  have reg := (D.standard.id 1).reg
  have key (a b) :
      Twin.diff P (D.line v a) (D.line w b) (P.graph (U.id 1)) =
        W.deg ((p.place v).line a ⊞ (p.place w).line b) x - W.deg (1 ⊞ 1) x := by
    obtain ⟨_, g⟩ := D.glide v w a b
    rw [← p.diff_form_plus p.R.one p.R.one g reg, p.showCut_graph, p.R.arr_id,
      ← p.R.eta, p.R.bun_one]
    rfl
  have := D.indep v w t s h reg
  rw [key, key, key, (p.place v).zero, (p.place w).zero] at this
  exact this

lemma coprime [W.Strict] : Pairwise (fun i j => (p.place i).Coprime (p.place j)) := by
  intro i j hij h k hh hk
  have bel (v) (s : ℝ) (hs : 0 ≤ s) : W.Below ((p.place v).line (-s)) 1 := by
    simpa only [(p.place v).zero] using (p.place v).mono (neg_nonpos.mpr hs)
  simp only [Coh.Place.power, Coh.Place.incoming, Tensor.id_one, mul_one]
  exact join_eq_of_degree (bel i h hh) (bel j k hk) (p.diag_line i j (-h) (-k) hij)

/-! ## Stamps -/

def shift := fun v => (p.place v).shift

variable {S : Stage ν}

/-- Item on a chosen realization of the symbol, allowing a target object
equal to the linked bundle. -/
def item {Z : S.F} (s : Stamp S D Z A) (l : p.R.Link A) {X} (e : p.R.bun l = X) :
    Item S p.shift Z X where
  cut x := p.showCut l (s.cut x)
  bundle := e ▸ p.R.bundle l
  total := e ▸ (p.neutral l s.neutral).eq
  nonpos := by
    subst X
    exact fun hx => (p.neutral l s.neutral).le hx
  host _ := e ▸ p.host l _
  len_cut hx := by rw [p.len_showCut, s.len_cut hx, ← e, p.r]
  cut_zero := by rw [s.cut_zero, p.showCut_bot]
  cut_one := by rw [s.cut_one, p.showCut_top, ← e, p.R.eta]
  cut_inf hx hy := by rw [s.cut_inf hx hy, p.showCut_inf]
  cut_sup hx hy := by rw [s.cut_sup hx hy, p.showCut_sup]
  reg hx fx := e ▸ p.reg l (s.reg hx fx)
  le_deg hx fx := by rw [← e, p.r, ← s.deg hx fx]; exact p.le_deg l (s.reg hx fx)
  form v t ht z hz := by
    subst X
    obtain ⟨T, _, lo, hi, g, price⟩ := s.form v t ht z hz
    refine ⟨p.form l T, ?_, ?_, fun x hx fx => ?_⟩
    · simpa only [form_same] using p.below_form l lo
    · have := p.below_form l hi
      rw [p.form_twist, p.form_same] at this
      exact this
    · rw [p.r, add_comm, ← sub_eq_iff_eq_add, p.diff_form l g (s.reg hx fx), price x hx fx]

end Print
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
