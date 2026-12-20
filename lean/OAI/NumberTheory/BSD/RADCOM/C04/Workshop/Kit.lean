module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Factory
public import OAI.NumberTheory.BSD.RADCOM.C04.Workshop.Arr
public import OAI.NumberTheory.BSD.RADCOM.C04.Workshop.Matrix
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Beta
import OAI.NumberTheory.BSD.RADCOM.C04.First.Small

/-!
# Kit; action and radial algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.First.Workshop

open OAI.NumberTheory.BSD.RADCOM Tape First OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits NumberField Filter
open scoped Classical

variable [IntegralAPI] [RecognitionAPI.{1}] [Enhanced]
variable {F K L : NF} {M : WeightPlan} {d e f : Dim M}
variable (S : Sys M.scale (weight F)) [S.FullEA]
variable {N N' N'' : Modulus}

omit [IntegralAPI] [RecognitionAPI.{1}] [Enhanced] in
section

lemma wr (p : Nat.Primes) (w : ℝ) : (radix p w).width = max w 0 :=
  tendsto_nhds_unique (radix p w).tendsto_width (tendsto_radix p w)

lemma ws (w : ℝ) : (standard w).width = max w 0 := wr _ _

lemma ws_pos {w : ℝ} (hw : 0 ≤ w) : (standard w).width = w := width_radix _ hw

lemma wsEq (p : Nat.Primes) (w : ℝ) : (standard w).width = (radix p w).width := by
  rw [ws, wr]

private lemma ws_diff (w : ℝ) {u} (hu : 0 ≤ u) :
    (standard u).width + (w-u) ≤ (standard w).width := by
  rw [ws_pos hu, ws, add_sub_cancel]
  exact le_max_left ..

end

/-- Digit action at the same width. -/
def swing (K : NF) (A : Op K e K d) (w : ℝ) (v : FinPlace F) (t : ℝ) :
    Pull (Win ((obj S K d w).Y v) t) (Win ((obj S K e w).Y v) t) :=
  let N := standard w
  let R := radix v.1 w
  (hop S K e R N v t).comp (((arr S A R R).loc v t).comp (hop S K d N R v t))

def radial (K : NF) (A : IMat d e) (w : ℝ) (v : FinPlace F) (t : ℝ) :=
  swing S K (pop K v.1 w A) w v t

lemma radial_congr {A B : IMat d e} (h : ∀ᶠ i in limFilter, A i = B i) (w v t) :
    radial S K A w v t = radial S K B w v t := by
  simp only [radial, swing, arr_congr S (pop_congr h w)]

lemma radial_integral {A : IMat d e} (h : A.Integral K) (w v t) :
    radial S K A w v t = swing S K (op K A) w v t := by
  simp only [radial, swing, arr_congr S (pop_integral h _ _)]

lemma radial_one (K : NF) (d : Dim M) (w v t x) :
    (radial S K (IMat.one d) w v t).map x = x := by
  rw [radial_integral S IMat.integral_one, op_one]
  simp only [swing, Pull.comp_map, arr_id_loc]
  exact hop_hop S (wsEq ..) ..

lemma radial_zero (K : NF) (d e : Dim M) (w v t x) :
    (radial S K (0 : IMat d e) w v t).map x = ⊥ := by
  rw [radial_integral S IMat.integral_zero, op_zero]
  simp only [swing, Pull.comp_map, arr_zero_loc, Pull.map_bot]

lemma radial_add (v : FinPlace F) {A B : IMat d e}
    (hA : A.IntegralAt K v.1) (hB : B.IntegralAt K v.1) (w t x) :
    (radial S K (A+B) w v t).map x ≤
      (radial S K A w v t).map x ⊔ (radial S K B w v t).map x := by
  simp only [radial, swing, Pull.comp_map]
  rw [arr_congr_eval S (pop_add hA hB w), ← Pull.map_sup]
  exact Pull.map_mono _ (arr_add_loc ..)

lemma radial_mul (v : FinPlace F) {A : IMat d e} {B : IMat e f}
    (hA : A.IntegralAt K v.1) (hB : B.IntegralAt K v.1) (w t x) :
    (radial S K (A.mul B) w v t).map x =
      (radial S K B w v t).map ((radial S K A w v t).map x) := by
  simp only [radial, swing, Pull.comp_map]
  rw [arr_congr_eval S (pop_mul hA hB w), hop_hop S (wsEq ..).symm, arr_reduce_loc S (pop _ _ _ B)]

lemma radial_loss {A : IMat d d} {a : ℝ}
    (hA : A.Small K a) (hf : A.Full) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : Nat.Primes in cofinite, Unram K p →
      ∀ v : FinPlace F, v.1 = p →
      ∀ w : ℝ, 0 ≤ w → len (radial S K A w v 1).ker ≤ ε := by
  filter_upwards [(op_bound hA).eventually_loss (op_injective hA.toIntegral hf) he]
    with p hp _ v rfl w _
  have h := (radial S K A w v 1).len_map_top
  rw [← len_top, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq'] at h
  rw [h, radial_integral S hA.toIntegral]
  simp only [swing, Pull.comp_map]
  rw [len_hop S (wsEq ..).symm, ← len_hop S (wsEq v.1 w) v 1 ⊤, ← mul_one ε]
  rw [← Win.len_val, ← Win.len_val ((Pull.map _ _)), arr_loc S (op K A)]
  refine hp w zero_le_one _ ?_
  simpa only [max_eq_left zero_le_one] using
    ((hop S K d (standard w) (radix v.1 w) v 1).map ⊤).cap.2

/-- Factory environment. -/
structure Env (S : Sys M.scale (weight F)) (C : ℝ) (K : NF) where
  t : Transmitter F M C S
  ok : FieldOK K
  le : K ≤ F

namespace Env
variable {S} {C : ℝ} (E : Env S C K) [Witt.BoxAPI]

abbrev req (d : Dim M) (B : Box) (g : Gal(K/ℚ)) : Request F M :=
  ⟨K, E.ok, (NF.incl E.le).toRingHom.comp g.toAlgHom.toRingHom, d, B⟩

def place (v : FinPlace F) : FinEmb K v.1 := v.2.comp (NF.incl E.le).toRingHom

def color (v : FinPlace F) (g : Gal(K/ℚ)) : FinEmb K v.1 :=
  (E.place v).comp g.toAlgHom.toRingHom

abbrev kit : Kit S K where
  le := E.le
  gal := E.ok.gal
  mat A w u := arr S (op K A) (standard w) (standard u)
  radial := Workshop.radial S K
  slot d w B g := E.t.cut (E.req d B g) (standard w)
  beta d w B g v t :=
    ⟨(E.t.model v).beta (E.color v g) d (standard w) B (max t 0), by
      let := E.ok.gal
      exact ⟨by rw [anchor_zero]; exact Model.beta_nonneg ..,
        Model.beta_le _ _ _ _ _ (le_max_right ..)⟩⟩

abbrev T : First := E.kit.born

lemma mat (A : IMat d e) (w u) :
    E.T.mat A w u = arr S (op K A) (standard w) (standard u) := rfl

lemma drop (d w u) :
    E.T.drop d w u = arr S (Op.id K d) (standard w) (standard u) := by
  rw [First.drop, E.mat, op_one]

lemma rad (d p s w u) :
    E.T.rad d p s w u =
      arr S (Op.scalar K d (radix p s).val) (standard w) (standard u) := by
  rw [First.rad, E.mat, IMat.radixMat, op_scalar]

lemma slot (d w B g) : E.T.slot d w B g = E.t.cut (E.req d B g) (standard w) := rfl

lemma beta (d w B g v) {t} (ht : 0 ≤ t) :
    (E.T.beta d w B g v t).val = (E.t.model v).beta (E.color v g) d (standard w) B t :=
  congrArg ((E.t.model v).beta (E.color v g) d (standard w) B) (max_eq_left ht)

lemma radial (A : IMat d e) (w v t) :
    E.T.radial A w v t = Workshop.radial S K A w v t := rfl

lemma act [CutAPI.{1}] : E.T.Act where
  total_L d w := (total_ar S K d _).trans (congrArg _ (ws w))
  mat_congr h _ _ := arr_congr S (op_congr h) _ _
  map_drop_same x := by rw [E.drop, arr_id]
  map_drop_same_loc v t x := by rw [E.drop, arr_id_loc]
  map_zero_mat _ _ x _ := by rw [E.mat, op_zero, arr_zero]
  map_zero_mat_loc _ _ _ _ _ _ := by rw [E.mat, op_zero, arr_zero_loc]
  map_add_mat h k _ _ _ := by
    rw [E.mat, arr_congr S (op_add h k)]
    exact arr_add ..
  map_add_mat_loc h k _ _ _ _ _ := by
    rw [E.mat, arr_congr S (op_add h k)]
    exact arr_add_loc ..
  mat_neg h _ _ := by rw [E.mat, arr_congr S (op_neg h), arr_neg, E.mat]
  mat_comp h k hr x := by
    rw [E.mat, E.mat, E.mat, arr_congr S (op_mul h k.toIntegral)]
    exact arr_comp S (op_bound k) (ws_diff _ hr) _ _ _
  mat_comp_loc h k hr v t x := by
    rw [E.mat, E.mat, E.mat, arr_congr S (op_mul h k.toIntegral)]
    exact arr_comp_loc S (op_bound k) (ws_diff _ hr) _ _ _ _ _

open OAI.NumberTheory.BSD.RADCOM.Witt hiding len

/-- Pull a model lattice to a tape. -/
def project (v : FinPlace F) (K' : NF) (d : Dim M) (w b : ℝ)
    (z : (tapeDigit v.1 K' d b).Pos) : (obj S K' d w).Y v :=
  Ent.pull 0 (Tape.digit K' d (standard w) v.1 b) ((E.t.model v).send z)

omit [Enhanced] [BoxAPI] in
lemma monotone_project (v K' d w b) : Monotone (E.project v K' d w b) :=
  fun _ _ hz => (quasi_digit ..).pull_mono _ ((E.t.model _).mono hz)

omit [Enhanced] [BoxAPI] in
lemma project_bot (v K' d w b) : E.project v K' d w b ⊥ = 0 := by
  rw [project, Model.bot, ← anchor_zero, (quasi_digit ..).pull_anchor, anchor_zero]

def node (v) (g) (d : Dim M) (b) (B) (t) := box (E.color v g) d b B t

lemma beta_precise (d w g v) {B t b} (ht : 0 ≤ t) (hb : Precise v.1 b B t) :
    (E.T.beta d w B g v t).val =
      E.project v K d w b (E.node v g d b B t) := by
  let := E.ok.gal
  rw [E.beta _ _ _ _ _ ht]
  exact Model.beta_eq _ _ _ _ ht hb

def nodePull (v : FinPlace F) (g) (A : Op L e K d) (b B t) :=
  Digit.Pos.pull (tapeDigit v.1 L e b) (A.endHom (radix v.1 b)) (E.node v g d b B t)

lemma arr_beta {A : Op L e K d} {a w u} (h : A.Bound a)
    (hw : (standard u).width + a ≤ (standard w).width) (g v)
    {B t b} (ht : 0 ≤ t) (hb : Precise v.1 b B t) :
    (((arr S A (standard w) (standard u)).loc v t).map (E.T.beta d w B g v t)).val =
      E.project v L e u b (E.nodePull v g A b B t) := by
  let := E.ok.gal
  rw [arr_loc, E.beta _ _ _ _ _ ht]
  exact Model.pull_beta _ _ _ h hw ht hb

lemma swing_beta (A : Op K e K d) (g v) {B t w}
    (ht : 0 ≤ t) (hw : Precise v.1 w B t) :
    ((swing S K A w v t).map (E.T.beta d w B g v t)).val =
      E.project v K e w w (E.nodePull v g A w B t) := by
  let := E.ok.gal
  simp only [swing, Pull.comp_map, hop, arr_loc]
  rw [max_eq_left ht, Model.pull_id_beta _ _ _ (wsEq _ _).ge,
    Model.beta_eq _ _ _ _ ht hw]
  unfold Tape.digit project nodePull node
  rw [Op.eval_id, pull_id, anchor_zero, sup_eq_left.mpr (Model.nonneg ..),
    Model.pull, Op.endHom_val]
  rfl

lemma radial_mat (v : FinPlace F) {u w t B}
    (hu : Precise v.1 u B t) {A : IMat d e}
    (h : A.Small K (w-u)) (g) :
    (E.T.radial A u v t).map (E.T.beta d u B g v t) =
      ((E.T.mat A w u).loc v t).map (E.T.beta d w B g v t) := by
  rcases le_total t 0 with ht | ht
  · exact (Win.subsingleton _ ht).allEq ..
  have hu0 : 0 ≤ u := (add_nonneg (mul_nonneg B.h_nonneg (lg_pos _).le)
    (div_nonneg ht B.nuLo_pos.le)).trans (le_of_lt hu)
  rw [E.radial, radial_integral S h.toIntegral, E.mat]
  apply Win.ext
  rw [E.swing_beta _ _ _ ht hu,
    E.arr_beta (op_bound h) (ws_diff _ hu0) _ _ ht hu]

lemma radial_beta (v : FinPlace F) {w t B}
    (hw : Precise v.1 w B t) (A : IMat d e) (g) :
    (E.T.radial A w v t).map (E.T.beta d w B g v t) ≤ E.T.beta e w B g v t := by
  let := E.ok.gal
  rcases le_total t 0 with ht | ht
  · exact le_of_eq ((Win.subsingleton _ ht).allEq ..)
  rw [E.radial, Workshop.radial]
  rw [← Win.val_le_val]
  rw [E.swing_beta _ _ _ ht hw, E.beta_precise _ _ _ _ ht hw]
  exact E.monotone_project _ _ _ _ _ (BoxAPI.pull_box_matrix _ _ _ _ _)

lemma radial_beta_deep (v : FinPlace F) {w t} {B B' : Box}
    (hw : Precise v.1 w B t) (hb : B'.band = B.band) (hh : B'.h ≤ B.h)
    {A : IMat d e} (hA : A.IntegralAt K v.1) {g τ} (hτ : E.T.Extends v g τ)
    {s : ℝ}
    (hdeep : ∀ᶠ i in limFilter, ∀ j k, ‖τ (A i j k)‖ ≤ Real.exp (-s * n i))
    (ht' : t < B.nuLo * (s - lg v.1 * (B.h - B'.h))) :
    (E.T.radial A w v t).map (E.T.beta d w B g v t) ≤ E.T.beta e w B' g v t := by
  let := E.ok.gal
  rcases le_total t 0 with ht | ht
  · exact le_of_eq ((Win.subsingleton _ ht).allEq ..)
  have hw' : Precise v.1 w B' t := by
    unfold Precise
    rw [hb]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hh (lg_pos _).le) le_rfl) hw
  rw [E.radial, Workshop.radial, ← Win.val_le_val,
    E.swing_beta _ _ _ ht hw, E.beta_precise _ _ _ _ ht hw']
  refine E.monotone_project _ _ _ _ _
    (BoxAPI.pull_box_deep (E.color v g) (pm K v.1 w A) ?_ w hb hh ht ht')
  filter_upwards [pm_spec hA w, hdeep] with i hi hd j k
  rw [← show ∀ x : K, τ x = E.color v g x from hτ]
  exact (hi j k τ).2.trans_le (hd j k)

end Env
end OAI.NumberTheory.BSD.RADCOM.First.Workshop
