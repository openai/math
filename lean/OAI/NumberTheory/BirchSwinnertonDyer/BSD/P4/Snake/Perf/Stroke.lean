module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Play
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Dual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpAxes

/-!
# Availability of the physical stroke operators

Build the sensor-matrix profile integrally. Positive transport by spoke;
negative by mate. Insert coevaluation/evaluation at one vertex and
then transport one end. Whisker by spectators and rebracket.

-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

set_option maxHeartbeats 30000

open _root_.Matrix Matrix
open scoped Kronecker

namespace Perf

variable (X : Perf C T v u) (o : Voice)
variable {σ τ : State T (o.axes T)}

/-- A word with its gauge. -/
structure Sheet (n : Shape) where
  tree : J → WTree (↥(o.axes T) × ℝ) n
  valid : (X.W o).Valid (fun k => ⟨n,tree k⟩)
  roll : ∀ p : Nat.Primes, (↥(o.axes T) → GQ) → Matrix n n ℤ_[p]

abbrev plus (x : ↥(o.axes T)) : X.Sheet o X.coeff.ι :=
  ⟨fun k => (X.mark x k).tree, X.valid_mark o x,
    fun p g => X.coeff.coeff.act p (g x)⟩

abbrev minus (x : ↥(o.axes T)) : X.Sheet o X.coeff.ι :=
  ⟨fun k => (X.mark x k).dual.tree, X.valid o (X.mark_ctrl x).dual,
    fun p g => X.coeff.coeff.dual.act p (g x)⟩

abbrev rest : X.Sheet o .one :=
  ⟨fun _ => .base _, X.valid_word o .vac, fun _ _ => 1⟩

abbrev sheet (σ : State T (o.axes T)) : X.Sheet o (σ.arity.shape X.coeff.ι) :=
  ⟨fun k => (X.word σ k).tree, X.valid_word o σ, fun p g => X.coeff.gauge p g σ⟩

variable {X o} {m n j : Shape}

abbrev Sheet.w (a : X.Sheet o m) (k : J) : Wrd ↥(o.axes T) := ⟨m,a.tree k⟩

abbrev Sheet.mix (a : X.Sheet o m) (b : X.Sheet o n) : X.Sheet o (.prod m n) :=
  ⟨fun k => .prod (a.tree k) (b.tree k),
    (X.W o).station.valid_mul a.valid b.valid,
    fun p g => a.roll p g ⊗ₖ b.roll p g⟩

/-- Realizability with given gauge matrix on a single gate. -/
def Phrase (l : Live (o.axes T) e) (d : (X.W o).T) (a : X.Sheet o m) (b : X.Sheet o n)
    (f : ∀ p : Nat.Primes, Matrix n m ℤ_[p]) : Prop :=
  ∃ op : ∀ k, WOp (a.w k) (b.w k),
    (X.W o).station.Works (X.gate l) d op ∧
    ∀ k p g, (op k).mat p g * a.roll p g = b.roll p g * f p

namespace Phrase

variable {l : Live (o.axes T) e} {d d' : (X.W o).T}
variable {a : X.Sheet o m} {b : X.Sheet o n}
variable {f : ∀ p : Nat.Primes, Matrix n m ℤ_[p]}

lemma comp {c : X.Sheet o j} {g} (h : Phrase l d a b f) (h' : Phrase l d' b c g) :
    Phrase l (d+d') a c (fun p => g p * f p) := by
  obtain ⟨_,w,q⟩ := h
  obtain ⟨_,w',q'⟩ := h'
  exact ⟨_,w.comp w',by intros; rw [WOp.mat_comp,Matrix.mul_assoc,q,
    ← Matrix.mul_assoc,q',Matrix.mul_assoc]⟩

lemma right (h : Phrase l d a b f) (c : X.Sheet o j) :
    Phrase l d (a.mix c) (b.mix c) (fun p => f p ⊗ₖ 1) := by
  obtain ⟨_,w,q⟩ := h
  refine ⟨_,w.right c.valid,?_⟩
  intro k p g
  simp only [Sheet.mix]
  rw [WOp.mat_right,← mul_kronecker_mul,← mul_kronecker_mul,q,Matrix.one_mul,Matrix.mul_one]

lemma right_one {b : X.Sheet o m} (h : Phrase l d a b (fun _ => 1)) (c : X.Sheet o j) :
    Phrase l d (a.mix c) (b.mix c) (fun _ => 1) := by
  simpa only [one_kronecker_one] using h.right c

lemma left (h : Phrase l d a b f) (c : X.Sheet o j) :
    Phrase l d (c.mix a) (c.mix b) (fun p => (1 : Matrix j j ℤ_[p]) ⊗ₖ f p) := by
  obtain ⟨_,w,q⟩ := h
  refine ⟨_,w.left c.valid,?_⟩
  intro k p g
  simp only [Sheet.mix]
  rw [WOp.mat_left,← mul_kronecker_mul,← mul_kronecker_mul,q,Matrix.one_mul,Matrix.mul_one]

lemma left_one {b : X.Sheet o m} (h : Phrase l d a b (fun _ => 1)) (c : X.Sheet o j) :
    Phrase l d (c.mix a) (c.mix b) (fun _ => 1) := by
  simpa only [one_kronecker_one] using h.left c


lemma reweave {m' n' : Shape} (h : Phrase l d a b f)
    (a' : X.Sheet o m') (b' : X.Sheet o n')
    (w : ∀ k, WW.Weave (a'.w k) (a.w k))
    (z : ∀ k, WW.Weave (b'.w k) (b.w k))
    {f'} (entry : ∀ k p, (f p).submatrix (z k).e (w k).e = f' p)
    (left : ∀ k p g, (a.roll p g).submatrix (w k).e (w k).e = a'.roll p g)
    (right : ∀ k p g, (b.roll p g).submatrix (z k).e (z k).e = b'.roll p g) :
    Phrase l d a' b' f' := by
  obtain ⟨_,work,q⟩ := h
  have l := (X.W o).station.weave_at work.wf a'.valid a.valid w
  have r := (X.W o).station.weave_at work.wf b.valid b'.valid (fun k => (z k).symm)
  have w' := (l.comp work).comp r
  rw [zero_add,add_zero] at w'
  refine ⟨_,w',?_⟩
  intro k p g
  rw [WOp.mat_comp,WOp.mat_comp,WOp.mat_weave,WOp.mat_weave,
    WW.Weave.cast_mat_mul,WW.Weave.mul_cast_mat,submatrix_submatrix,
    ← left k,← right k,← entry k,
    Function.comp_id,submatrix_mul_equiv,q,
    submatrix_mul_equiv]
  rfl

end Phrase

variable (X o)

public lemma works_sail_impl (l : Live (o.axes T) e) :
    (X.W o).station.Works (X.gate l) (X.price o l) (X.sail o l) :=
  (X.spoke_ctrl e).works (X.tone_ctrl e.1) (X.tone_ctrl e.2) (.inl (X.light o))
    (fun h => l.lt.ne (congrArg Subtype.val h)) (X.switch l.active)

lemma works_ev (x : ↥(o.axes T)) :
    (X.W o).station.Works .glob 0 (fun k => .ev (X.mark x k)) := by
  refine Station.Works.of_box_eq
    ((Wrd.UnaryCtrl.ev (X.tone_ctrl x)).works (X.light o) x) (fun k => ?_)
  exact WOp.atom_box_eq (congrArg (· * X.mark x k) (WW.reaxis_dual ..).symm) rfl rfl rfl (by rfl)

lemma works_coev (x : ↥(o.axes T)) :
    (X.W o).station.Works .glob 0 (fun k => .coev (X.mark x k)) := by
  refine Station.Works.of_box_eq
    ((Wrd.UnaryCtrl.coev (X.tone_ctrl x)).works (X.light o) x) (fun k => ?_)
  exact WOp.atom_box_eq rfl (congrArg (X.mark x k * ·) (WW.reaxis_dual ..).symm) rfl rfl (by rfl)

variable (l : Live (o.axes T) e)

lemma cruise :
    Phrase l (X.price o l) (X.plus o l.src) (X.plus o l.dst) (fun _ => 1) := by
  refine ⟨_,X.works_sail_impl o l,?_⟩
  intro k p g
  simp only [plus,sail_mat]
  erw [← map_mul (X.coeff.coeff.act p),div_mul_cancel,Matrix.mul_one]

lemma mate :
    Phrase l (X.price o l) (X.minus o l.dst) (X.minus o l.src) (fun _ => 1) := by
  refine ⟨_, (X.works_sail_impl o l).mate (X.minus o l.src).valid
    (X.minus o l.dst).valid (X.works_coev ..) (X.works_ev ..),?_⟩
  intro k p g
  simp only [minus,WOp.mat_mate,sail_mat]
  erw [Coeff.dual_act,Coeff.dual_act,← transpose_mul,← map_mul (X.coeff.coeff.act p),
    div_eq_mul_inv,inv_mul_cancel_left,Matrix.mul_one]

lemma enter (x) :
    Phrase l 0 (X.rest o) ((X.plus o x).mix (X.minus o x)) (fun _ => coevalMat _ _) := by
  refine ⟨_,(X.works_coev o x).of_glob (X.works_sail_impl o l).wf,?_⟩
  intro k p g
  simp only [Sheet.mix,plus,minus,rest,WOp.mat_coev]
  rw [Coeff.dual_act,Matrix.mul_one]
  ext
  erw [kron_coevalMat,transpose_transpose,← map_mul (X.coeff.coeff.act p),
    mul_inv_cancel,map_one,one_apply,coevalMat_apply]

lemma leave (x) :
    Phrase l 0 ((X.minus o x).mix (X.plus o x)) (X.rest o) (fun _ => evalMat _ _) := by
  refine ⟨_,(X.works_ev o x).of_glob (X.works_sail_impl o l).wf,?_⟩
  intro k p g
  simp only [Sheet.mix,plus,minus,rest,WOp.mat_ev]
  rw [Coeff.dual_act,Matrix.one_mul]
  ext
  erw [evalMat_kron,transpose_transpose,← map_mul (X.coeff.coeff.act p),
    inv_mul_cancel,map_one,one_apply,evalMat_apply]

lemma lift_left :
    Phrase l (X.price o l) (X.rest o) ((X.plus o l.dst).mix (X.minus o l.src))
      (fun _ => coevalMat _ _) := by
  simpa only [zero_add, Matrix.one_mul] using
    (X.enter o l l.src).comp ((X.cruise o l).right_one _)

lemma drop_right :
    Phrase l (X.price o l) ((X.minus o l.dst).mix (X.plus o l.src)) (X.rest o)
      (fun _ => evalMat _ _) := by
  simpa only [add_zero, Matrix.mul_one] using
    ((X.cruise o l).left_one _).comp (X.leave o l l.dst)

lemma lift_swell (x) :
    Phrase l (X.price o l) (X.plus o x)
      ((X.plus o l.dst).mix ((X.minus o l.src).mix (X.plus o x)))
      (fun _ => swell _ _) := by
  refine ((X.lift_left o l).right (X.plus o x)).reweave _ _
    (fun k => .symm (.lUnit (X.mark x k)))
    (fun k => .symm (.assoc (X.mark l.dst k) (X.mark l.src k).dual (X.mark x k)))
    ?_ ?_ ?_
  · intros; rfl
  · intros; ext; exact one_mul _
  · intros; ext; exact mul_assoc ..

lemma drop_wane (i) :
    Phrase l (X.price o l)
      ((X.plus o i).mix ((X.minus o l.dst).mix (X.plus o l.src))) (X.plus o i)
      (fun _ => wane _ _) := by
  refine ((X.drop_right o l).left (X.plus o i)).reweave _ _
    (fun _ => .refl _) (fun k => .symm (.rUnit (X.mark i k)))
    ?_ (fun _ _ _ => rfl) ?_
  · intros; rfl
  intros; ext; exact mul_one _

lemma phrase_run (r : Run e σ τ) :
    Phrase l (X.price o l) (X.sheet o σ) (X.sheet o τ)
      (fun _ => chord X.coeff.ι _ σ.arity τ.arity) := by
  cases r with
  | pos => exact X.cruise o l
  | neg => exact X.mate o l
  | eta => exact X.lift_left o l
  | ev => exact X.drop_right o l
  | @baB _ _ _ _ ha => exact (X.cruise o l).right_one (X.minus o ha.axis)
  | @baA _ _ _ hi => exact (X.mate o l).left_one (X.plus o hi.axis)
  | @alA _ _ _ _ hx => exact (X.mate o l).right_one (X.plus o hx.axis)
  | @alL _ _ _ ha => exact (X.cruise o l).left_one (X.minus o ha.axis)
  | @triB _ _ _ _ _ ha hx =>
    exact (X.cruise o l).right_one ((X.minus o ha.axis).mix (X.plus o hx.axis))
  | @triA _ _ _ _ hi _ hx =>
    exact ((X.mate o l).right_one (X.plus o hx.axis)).left_one (X.plus o hi.axis)
  | @triL _ _ _ _ hi ha =>
    exact ((X.cruise o l).left_one (X.minus o ha.axis)).left_one (X.plus o hi.axis)
  | @etaL _ _ _ hx => exact X.lift_swell o l hx.axis
  | @evB _ _ _ hi => exact X.drop_wane o l hi.axis

public lemma stroke_rod_impl (r : Run e σ τ) : X.Stroke o r.live (X.rod o r) := by
  obtain ⟨j,h,q⟩ := X.phrase_run o r.live r
  refine X.stroke_rod_of o r ⟨j,h,?_⟩
  simp only [sheet] at q
  intro k p g
  rw [Instruments.profile, ← q, Matrix.mul_assoc, ← Instruments.gauge_mul,
    mul_inv_cancel, Instruments.gauge_one, Matrix.mul_one]

public lemma strike_eq_impl (r : Run e σ τ) {j : X.Rod o σ τ} (h : X.Stroke o r.live j) :
    X.strike o r = (X.W o).station.eval (X.cuts (o.axes T) [e]) (X.price o r.live) j := by
  have t := X.stroke_rod_impl o r
  have u := t.works.eval_eq h.works (fun _ _ _ _ => (t.mat ..).trans (h.mat ..).symm)
  erw [X.gate_cuts] at u
  exact u

end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
