module
public import OAI.NumberTheory.BSD.RADCOM.C02.Builder
public import OAI.NumberTheory.BSD.RADCOM.C02.Width.Separation
public import OAI.NumberTheory.BSD.RADCOM.C02.Width.Realization
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Raw
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.BetaLower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.NumberTheory.HeckeWeil.G.Beam

/-!
# Recognition of a packet at usable places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent G C02 OAI.NumberTheory.RankCircuits
open Witt hiding shift

namespace Width

variable {F : NF} {M : WeightPlan} {C : ℝ}

open MeasureTheory Set in
private lemma size_path {X : Type*} [BT X] [LawTheory X] (x : ℝ → X) (m : ℝ)
    (low : ∀ t, 0 ≤ x t) (high : ∀ t, 0 ≤ t → x t ≤ anchor t)
    (tail : ∀ s, 0 ≤ s → ∀ u, 0 ≤ u → x (s+u) ⊔ anchor s = shift (x u) s)
    (length : ∀ t, 0 ≤ t → AR.len (x t) = t * m)
    (t) (ht : 0 ≤ t) :
    size (x t) ^ 2 = t ^ 2 * m := by
  have down (s) (hs : 0 ≤ s) : call (x t) 0 s = 0 :=
    gap_of_le ((low t).trans (le_shift _ hs))
  let cost (s : ℝ) := call (x t) 0 s + call 0 (x t) s
  have over : (∫ s in Ioi t, cost s) = 0 := by
    refine (setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi ?_).trans (integral_zero ..)
    intro s hs
    have e : x t ≤ anchor s := (high t ht).trans (monotone_shift 0 (mem_Ioi.mp hs).le)
    unfold cost
    rw [ down s (ht.trans (mem_Ioi.mp hs).le), zero_add]
    exact gap_of_le e
  have short : EqOn cost (fun s => (t - s) * m) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    intro s hs
    have k := sub_nonneg.mpr hs.2
    have e := tail s hs.1 _ k
    rw [add_sub_cancel] at e
    unfold cost
    rw [ down s hs.1, zero_add]
    change gap (x t) (anchor s) = _
    rw [gap_eq_sup, e, len_shift, length _ k, len_anchor]
    ring
  have int (s) : IntegrableOn cost (Ioi s) := (integrableOn_call ..).add (integrableOn_call ..)
  rw [size, ← area_bt]
  change 2 * (∫ s in Ioi 0, cost s) = _
  rw [← intervalIntegral.integral_interval_add_Ioi (int 0) (int t), over,
    intervalIntegral.integral_congr short, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable ..),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- Bundle of inputs for internal use. -/
class Inputs : Prop where
  int : IntegralAPI
  recg : RecognitionAPI.{1}
  displ : DisplAPI.{1}
  digit : DigitAPI
  box : BoxAPI

attribute [scoped instance] Inputs.int Inputs.recg Inputs.displ Inputs.digit Inputs.box

def Usable (R : Request F M) (N : Modulus) (p : Nat.Primes) : Prop :=
  R.B.h * lg p ≤ N.width

abbrev System (F : NF) (M : WeightPlan) := Sys M.scale (weight F)

variable [Inputs]

abbrev Ticket (S : System F M) (R : Request F M) (N : Modulus) :=
  (S.arith (R.reg N)).L

section

variable {S : System F M} {R : Request F M} {N : Modulus} {v : FinPlace F}

abbrev β (R : Request F M) (N : Modulus) (m : Model v.1 (S.L v)) (t : ℝ) :
    Em (S.L v) (R.reg N) :=
  m.beta (v.2.comp R.σ) R.d N R.B t

/-- Exact specialization at v. -/
def ExactAt (x : Ticket S R N) (m : Model v.1 (S.L v)) : Prop :=
  ∀ t, 0 ≤ t → (S.arith _).spec v x t = β R N m t

/-- Full mass and within budget. -/
def Paid (C : ℝ) (x : Ticket S R N) : Prop :=
  AR.len x = R.mass ∧ (S.arith _).ht x ≤ R.budget C N.width

lemma Paid.finite {x : Ticket S R N} (h : Paid C x) : (S.arith _).ht x ≠ ⊤ :=
  (h.2.trans_lt (WithTop.coe_lt_top _)).ne

variable [S.FullEA]

section
variable (m : Model v.1 (S.L v))

lemma length (hu : Usable R N v.1) {t : ℝ} (ht : 0 ≤ t) :
    AR.len (β R N m t) = t * R.mass := by
  let := R.ok.gal
  exact m.len_beta _ _ hu ht

lemma size_beta (hu : Usable R N v.1) {t : ℝ} (ht : 0 ≤ t) :
    size (β R N m t) ^ 2 = t ^ 2 * R.mass := by
  let := R.ok.gal
  exact size_path _ _ (m.beta_nonneg _ _ _ _) (fun _ => m.beta_le _ _ _ _)
    (fun _ hs _ => m.beta_suffix _ _ _ _ hs) (fun _ => length m hu) t ht

end

variable {T : Stage (weight F)} {a : Anchored M.scale T}
  (c : Continuation a S)
  {x : T.X (a.r (R.reg N))}
  {m : ModelMaps v.1 a.r (a.loc v)}

def Quoted (C : ℝ) (x : T.X (a.r (R.reg N))) : Prop :=
  Center x ∧ size x ^ 2 ≤ R.mass ∧ T.h x ≤ R.budget C N.width

def Requested (x : T.X (a.r (R.reg N))) (m : ModelMaps v.1 a.r (a.loc v)) : Prop :=
  Usable R N v.1 ∧ Meets R N v m (fun t => T.R v (dil t x))

private lemma emits_beta (hx : Center x) (h : Requested x m) {t} (ht : 0 < t) :
    Emit (c.loc v (T.R v (dil t x))) (Value.id _)
      (β R N (m.continueWith c).model t).val := by
  let := R.ok.gal
  have center := (T.center_R v _).mpr (hx.dil t)
  have low : Lower (c.loc v (T.R v (dil t x))) 0 := by
    rw [Lower, ← c.loc_anchor _ _ le_rfl]
    apply c.loc_emits center ((a.loc_laws v).center _ le_rfl)
    rw [(a.loc_laws v).zero]
    exact h.2.emits_zero ht
  obtain ⟨b,hb⟩ : ∃ b, Precise v.1 b R.B t := exists_gt _
  rw [β, Model.beta_eq _ _ _ _ ht.le hb]
  apply ((quasi_digit ..).emit_pull low _ _).mpr
  exact c.loc_emits center (m.center _) (h.2.emits_box ht hb)

private lemma pin (hx : Quoted C x) (h : Requested x m) {t} (ht : 0 < t) :
    let z := c.loc v (T.R v (dil t x))
    size z = t * size x ∧
    size z ^ 2 = t ^ 2 * R.mass ∧
    z = (β R N (m.continueWith c).model t).val := by
  intro z
  let y := β R N (m.continueWith c).model t
  let := R.ok.gal
  have lo := (emits_beta c hx.1 h ht).fresh (Model.beta_nonneg ..)
  rw [size_beta _ h.1 ht.le] at lo
  change _ + dist z y.val ^ 2 ≤ size z ^ 2 at lo
  have hi : size z ≤ t * size x := by
    have center := (T.center_R v _).mpr (hx.1.dil t)
    exact (c.loc_size _ center).trans_eq ((T.size_R ..).trans (size_dil ht.le _))
  have lo' := pow_le_pow_left₀ (size_nonneg _) hi 2
  have hi' := mul_le_mul_of_nonneg_left hx.2.1 (sq_nonneg t)
  have d := sq_nonneg (dist z y.val)
  refine ⟨?_, by linarith, ?_⟩
  · rw [← sq_eq_sq₀ (size_nonneg _) ((size_nonneg _).trans hi)]
    linarith
  · change z = y.val
    rw [← dist_eq_zero, ← sq_eq_zero_iff]
    linarith

omit [Inputs] in
private lemma fin (hx : Quoted C x) : T.h x ≠ ⊤ :=
  (hx.2.2.trans_lt (WithTop.coe_lt_top _)).ne

private lemma pinned_ray (hx : Quoted C x) (h : Requested x m) {t} (ht : 0 < t) :
    S.R v (dil t (c.gen x)) = (β R N (m.continueWith c).model t).val :=
  (c.solar v hx.1 (fin hx) (fun _ hu => (pin c hx h hu).1) ht).trans (pin c hx h ht).2.2

lemma recognize (hx : Quoted C x) (h : Requested x m) :
    ∃ X : Ticket S R N, Paid C X ∧ token S X = c.gen x := by
  let := R.ok.gal
  have hi := (c.height hx.1).trans hx.2.2
  have hs : size (c.gen x) ^ 2 = R.mass := by
    obtain ⟨e,e',_⟩ := pin c hx h zero_lt_one
    rw [c.gen_size hx.1 (fin hx)]
    simpa only [e, one_mul, one_pow] using e'
  obtain ⟨X,hX,l⟩ := detect_token S (weight_pos F v)
    (hi.trans_lt (WithTop.coe_lt_top _)).ne hs
    (fun _ ht => ⟨_, pinned_ray c hx h ht, Model.beta_nonneg ..,
      Model.beta_le _ _ _ _ _ ht.le, length _ h.1 ht.le⟩)
  refine ⟨X, ⟨l, ?_⟩, hX⟩
  change S.h (token S X) ≤ _
  rwa [hX]

lemma recognize_exact (hx : Quoted C x) (h : Requested x m)
    {X : Ticket S R N} (hX : token S X = c.gen x) :
    ExactAt X (m.continueWith c).model := by
  intro t ht
  rcases eq_or_lt_of_le ht with he|ht
  · subst t
    let := R.ok.gal
    rw [spec_zero, β, Model.beta_zero]
  apply Em.ext
  rw [val_spec, hX]
  exact pinned_ray c hx h ht

end

/-! ## Replay -/

open Filter

variable {S : ℕ → System F M} {T : Stage (weight F)} {a : Anchored M.scale T}
  (r : Replay atTop S a)
  {R : Request F M} {N : Modulus} {v : FinPlace F}

/-- Local model along a tail. -/
structure Roll (S : ℕ → System F M) (v : FinPlace F) where
  active : ℕ → Prop
  ready : ∀ᶠ i in atTop, active i
  plan (i : ℕ) : active i → Blueprint v.1 ((S i).L v)

namespace Roll

variable (d : Roll S v) {D : Digit v.1 M}

open scoped Classical in
def send (x : D.Pos) (i : ℕ) : (S i).L v D.reg :=
  if h : d.active i then (d.plan i h).send x else 0

lemma bounded (x : D.Pos) : ∀ᶠ i in atTop, size (d.send x i) ^ 2 = PosLat.d2 x ⊥ := by
  filter_upwards [d.ready] with i hi
  rw [send, dite_eq_left hi, ← (d.plan i hi).dist_send x ⊥, Blueprint.bot_send]
  rfl

def modelMaps : ModelMaps v.1 a.r (a.loc v) where
  send x := r.loc v (d.send x)
  dist_send x y := r.loc_dist (d.bounded x) (d.bounded y) (by
    filter_upwards [d.ready] with i hi
    rw [send, send, dite_eq_left hi, dite_eq_left hi, Blueprint.dist_send])
  center x := r.loc_center (d.bounded x)
  prod x y := r.loc_tensor (d.bounded x) (d.bounded y) (by
    filter_upwards [d.ready] with i hi
    rw [send, send, send, dite_eq_left hi, dite_eq_left hi, dite_eq_left hi, Blueprint.prod])
  pull D _ g y := by
    symm
    exact r.loc_act _ (d.bounded _) (by
      filter_upwards [d.ready] with i hi
      rw [send, send, dite_eq_left hi, dite_eq_left hi, Blueprint.pull])
  scalar D _ ht := r.loc_anchor ht (by
    filter_upwards [d.ready] with i hi
    rw [send, dite_eq_left hi, Blueprint.scalar _ _ ht])

end Roll

variable {x : ∀ i, Ticket (S i) R N}

lemma replay_size (hx : ∀ᶠ i in atTop, Paid C (x i)) :
    ∀ᶠ i in atTop, size (token (S i) (x i)) ^ 2 = R.mass :=
  hx.mono fun _ hi => (token_size ..).trans hi.1

lemma replay_quoted (hx : ∀ᶠ i in atTop, Paid C (x i)) :
    Quoted C (r.gen (fun i => token (S i) (x i))) :=
  ⟨(r.gen_spec (replay_size hx)).1, (r.gen_spec (replay_size hx)).2.le,
    r.height (replay_size hx) (hx.mono fun _ hi => hi.2)⟩

variable [∀ i, (S i).FullEA]

lemma replay_requested (d : Roll S v)
    (hx : ∀ᶠ i in atTop, Paid C (x i))
    (hu : Usable R N v.1)
    (he : ∀ᶠ i in atTop, ∀ hi, ExactAt (x i) (d.plan i hi).model) :
    Requested (r.gen (fun i => token (S i) (x i))) (d.modelMaps r) := by
  let := R.ok.gal
  have bnd (t : ℝ) (ht : 0 < t) : ∀ᶠ i in atTop,
      size ((S i).R v (dil t (token (S i) (x i)))) ^ 2 = t ^ 2 * R.mass := by
    filter_upwards [he,d.ready] with i e hi
    rw [← val_spec, e hi t ht.le, Em.size_val, size_beta _ hu ht.le]
  refine ⟨hu, ⟨?_, ?_⟩⟩
  · intro t ht
    rw [r.solar _ (replay_size hx), ← (a.loc_laws v).zero,
      ← r.loc_anchor (x := fun _ => 0) le_rfl (.of_forall fun _ => anchor_zero.symm)]
    refine r.loc_emits (bnd _ ht) (dy := 0) (by simp) ?_
    filter_upwards [he,d.ready] with i e hi
    rw [← val_spec, e hi t ht.le, ← Em.val_zero, Em.emit_iff]
    exact Model.beta_nonneg ..
  · intro t b ht hb
    rw [r.solar _ (replay_size hx)]
    refine r.loc_emits (bnd _ ht) (d.bounded (box (v.2.comp R.σ) R.d b R.B t)) ?_
    filter_upwards [he,d.ready] with i e hi
    rw [← val_spec, e hi t ht.le, β, Model.beta_eq _ _ _ _ ht.le hb, Roll.send, dite_eq_left hi]
    exact (quasi_digit ..).pull_emit ..

end Width
end OAI.NumberTheory.BSD.RADCOM.Tape
