module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Reflect.Grid

/-!
# Folding waves on square torus

Initial fold sends s to -‖s‖ on the circle, i.e. swaps s and -s
where the quarter-shifted wave is negative.
Each further fold turns a centered wave into its absolute value,
which is a shifted and rescaled wave of doubled frequency.
The wave and its modulus are unit speed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W
namespace Reflect
open RS.Torus

local notation "U" => UnitAddCircle

lemma repr (s : U) : ∃ x : ℝ, -(1/2) ≤ x ∧ x < 1/2 ∧ (x : U) = s :=
  let y := AddCircle.equivIco 1 (-(1/2)) s
  ⟨y,y.2.1, y.2.2.trans_eq (by norm_num),
    (AddCircle.equivIco _ _).symm_apply_apply s⟩

lemma norm_bound (s : U) : ‖s‖ ≤ 1/2 := by
  simpa using AddCircle.norm_le_half_period 1 (x := s) one_ne_zero

lemma norm_coe {x : ℝ} (xl : -(1/2) ≤ x) (xu : x ≤ 1/2) : ‖(x : U)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using abs_le.mpr ⟨xl,xu⟩)

def quarter : U := (1/4:ℝ)
def halfTurn : U := (1/2:ℝ)
def tent (s : U) : ℝ := 1/4 - ‖s‖

lemma norm_tent (s) : |tent s| ≤ 1/4 := by
  rw [tent,abs_le]
  constructor <;> linarith [norm_bound s,norm_nonneg s]

lemma quarter_add : quarter + quarter = halfTurn := by
  rw [quarter,halfTurn,← AddCircle.coe_add]; norm_num

lemma norm_half (s : U) : ‖halfTurn + s‖ = 1/2 - ‖s‖ := by
  obtain ⟨x,h₁,h₂,rfl⟩ := repr s
  rw [halfTurn, ← AddCircle.coe_add, norm_coe h₁ h₂.le]
  rcases le_total x 0 with hx|hx
  · rw [norm_coe (by linarith) (by linarith), abs_of_nonpos hx,
      abs_of_nonneg (by linarith)]; ring
  · have e : ((1/2 + x - 1 : ℝ) : U) = ((1/2 + x : ℝ) : U) := by
      rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
    rw [← e, norm_coe (by linarith) (by linarith), abs_of_nonneg hx,
      abs_of_nonpos (by linarith)]; ring

lemma norm_double (s : U) : ‖s+s‖ = 1/2 - 2 * |tent s| := by
  have h (x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 1/2) :
      ‖(x : U) + (x : U)‖ = 1/2 - 2 * |tent x| := by
    rw [tent, norm_coe (by linarith) hu, abs_of_nonneg hl, ← AddCircle.coe_add,
      show x+x = 1/2 + -(2*(1/4-x)) by ring, AddCircle.coe_add, ← halfTurn,
      norm_half, norm_coe (by linarith) (by linarith), abs_neg, abs_mul]
    norm_num
  obtain ⟨x,h₁,h₂,rfl⟩ := repr s
  rcases le_total 0 x with hx|hx
  · exact h _ hx h₂.le
  · have hh := h (-x) (by linarith) (by linarith)
    rw [AddCircle.coe_neg, ← neg_add, norm_neg, tent, norm_neg] at hh
    exact hh

lemma abs_tent (s : U) : |tent s| = (1/2)*tent (s+s) + 1/8 := by
  rw [show tent (s+s) = 1/4 - ‖s+s‖ by rfl, norm_double]
  ring

lemma gate_dist (s : U) : dist s (-s) = 2 * |tent (quarter + s)| := by
  rw [dist_eq_norm_sub,sub_neg_eq_add]
  have h := norm_double (quarter + s)
  rw [add_add_add_comm,quarter_add,norm_half] at h
  linarith

lemma gate_flip (s : U) :
    (if tent (quarter + s) < 0 then -s else s) = ((tent s - 1/4 : ℝ) : U) := by
  obtain ⟨x,xl,xu,rfl⟩ := repr s
  rw [tent, tent, sub_sub_cancel_left, norm_coe xl xu.le, quarter,
    ← AddCircle.coe_add]
  rcases le_or_gt x 0 with hx|hx
  · rw [abs_of_nonpos hx, neg_neg, norm_coe (by linarith) (by linarith), _root_.ite_eq_right]
    exact not_lt.mpr (sub_nonneg.mpr <| abs_le.mpr ⟨by linarith,by linarith⟩)
  · rw [abs_of_pos hx, show 1/4+x = 1/2 + (x - 1/4) by ring,
      AddCircle.coe_add, ← halfTurn, norm_half,
      norm_coe (by linarith) (by linarith), AddCircle.coe_neg, _root_.ite_eq_left]
    linarith [show |x - 1/4| < 1/4 from abs_lt.mpr ⟨by linarith,by linarith⟩]

lemma tent_step (s : U) :
    ∀ᶠ t : ℝ in tiny, dist (tent (s+t)) (tent s) = t := by
  obtain ⟨x,xl,xu,rfl⟩ := repr s
  simp only [tent, ← AddCircle.coe_add, norm_coe xl xu.le, Real.dist_eq]
  have h : ∀ᶠ t in tiny, 0 < t ∧ t < 1/2-x := tiny_Ioo (sub_pos.mpr xu)
  rcases lt_or_ge x 0 with hx|hx
  · filter_upwards [h,tiny_Ioo (neg_pos.mpr hx)] with t ht ht'
    rw [norm_coe (by linarith) (by linarith), abs_of_neg hx,
      abs_of_neg (show x+t < 0 by linarith), abs_of_pos (by linarith)]
    ring
  · filter_upwards [h] with t ht
    rw [norm_coe (by linarith) (by linarith), abs_of_nonneg hx,
      abs_of_pos (show 0 < x+t by linarith), abs_of_neg (by linarith)]
    ring

/-! ## Torus waves -/

def coord : Bool → Torus → U
| false => Prod.fst
| true => Prod.snd

def embed (b : Bool) : U →+ Torus where
  toFun s := if b then (0,s) else (s,0)
  map_zero' := by cases b <;> rfl
  map_add' := by cases b <;> simp

lemma dist_embed (b) (s t) : dist (embed b s) (embed b t) = dist s t := by
  cases b <;> simp [embed,Prod.dist_eq]

def wave (q : U) (b : Bool) (z : Torus) : ℝ := tent (q + coord b z)

def tentAxis := wave 0
def gate := wave quarter

/-- Square-speeds sum is one. -/
structure UnitRate (f : Torus → ℝ) : Prop where
  lip : LipschitzWith 1 f
  speed (z : ℂ) :
    speed (f ∘ proj) z 1 ^ 2 + speed (f ∘ proj) z Complex.I ^ 2 = 1

lemma wave_rate (q b) : UnitRate (wave q b) := by
  constructor
  · refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [wave,wave,tent,tent,dist_sub_left,NNReal.coe_one,one_mul]
    refine (dist_norm_norm_le ..).trans ?_
    rw [← dist_eq_norm_sub,dist_add_left,Prod.dist_eq]
    cases b
    · exact le_max_left ..
    · exact le_max_right ..
  · intro z
    let v : Bool → ℂ := fun i => if i then Complex.I else 1
    have h (i) : speed (wave q b ∘ proj) z (v i) = if i = b then 1 else 0 := by
      unfold speed
      refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [tent_step (q + coord b (proj z)), tiny_Ioo zero_lt_one] with t e ht
      cases i <;> cases b <;>
        simp [wave,v,coord, ← add_assoc] at e ⊢ <;>
        rw [e,div_self ht.1.ne']
    change speed _ _ (v false) ^ 2 + speed _ _ (v true) ^ 2 = _
    rw [h,h]
    cases b <;> simp

lemma speed_abs {f : ℂ → ℝ} {z} (hf : ContinuousAt f z) (v) :
    speed (fun w => |f w|) z v = speed f z v := by
  unfold speed limUnder
  refine congrArg _ (Filter.map_congr ?_)
  have h : Tendsto (fun t : ℝ => f (z + t • v)) tiny (𝓝 (f z)) :=
    hf.tendsto.comp (by simpa using (tiny_tendsto.smul_const v).const_add z)
  rcases lt_trichotomy (f z) 0 with hz|hz|hz
  · filter_upwards [h.eventually (gt_mem_nhds hz)] with t ht
    rw [abs_of_neg hz, abs_of_neg ht, dist_neg_neg]
  · exact Eventually.of_forall fun _ => by simp [hz]
  · filter_upwards [h.eventually (lt_mem_nhds hz)] with t ht
    rw [abs_of_pos hz, abs_of_pos ht]

lemma UnitRate.abs {f} (h : UnitRate f) : UnitRate (fun z => |f z|) := by
  constructor
  · refine LipschitzWith.of_dist_le_mul fun z w => le_trans ?_ (h.lip.dist_le_mul z w)
    simpa only [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (f z) (f w)
  · intro z
    have h' : ContinuousAt (f ∘ proj) z := (h.lip.continuous.comp continuous_proj).continuousAt
    convert h.speed z using 1
    rw [← speed_abs h' 1, ← speed_abs h' Complex.I]
    rfl

lemma abs_tentAxis (b z) :
    |tentAxis b z| = (1/2)*tentAxis b (dbl z) + 1/8 := by
  cases b <;> simp [tentAxis,wave,coord,dbl,abs_tent]

/-! ## Fold rules -/

abbrev Run := Torus → Torus

def straight (b : Bool) : Run := fun z => embed b (coord b z)

def folded (r : ℝ) (b : Bool) : Run :=
  fun z => embed b ((r * tentAxis b z : ℝ) : U)

/-- Opposite runs u and -u fold by swapping where g is negative.
After constant shifts they become v and -v. -/
structure Fold (g : Torus → ℝ) (r : ℝ) (u v : Run) : Prop where
  near (z) : dist (u z) (-u z) ≤ 2 * r * |g z|
  eq : ∃ c, ∀ z, v z = c + (if g z < 0 then -u z else u z)

lemma first_fold (b) : Fold (gate b) 1 (straight b) (folded 1 b) := by
  constructor
  · intro z
    unfold straight gate wave
    rw [← map_neg,dist_embed,gate_dist,mul_one]
  · refine ⟨embed b quarter, fun z => ?_⟩
    unfold folded tentAxis straight gate wave
    rw [← map_neg, ← apply_ite (embed b), gate_flip, ← map_add, quarter, AddCircle.coe_sub,
      add_sub_cancel, zero_add, one_mul]

lemma norm_coe_le (x : ℝ) : ‖(x : U)‖ ≤ |x| := by
  by_cases h : |x| ≤ 1/2
  · exact (norm_coe (abs_le.mp h).1 (abs_le.mp h).2).le
  · exact (norm_bound _).trans (not_le.mp h).le

lemma next_fold (b) {r : ℝ} (hr : 0 < r) :
    Fold (tentAxis b) r (folded r b) (folded (r/2) b ∘ dbl) := by
  constructor
  · intro z
    unfold folded
    rw [← map_neg,dist_embed,dist_eq_norm_sub,sub_neg_eq_add,← AddCircle.coe_add,
      ← two_mul, ← mul_assoc]
    simpa [abs_of_pos hr] using norm_coe_le (2 * r * tentAxis b z)
  · refine ⟨embed b ((-r/8:ℝ):U), fun z => ?_⟩
    have h : (if tentAxis b z < 0 then -(folded r b z) else folded r b z) =
        embed b ((r * |tentAxis b z| : ℝ) : U) := by
      split_ifs with hz
      · rw [abs_of_neg hz,mul_neg,AddCircle.coe_neg,map_neg]; rfl
      · rw [abs_of_nonneg (not_lt.mp hz)]; rfl
    rw [h, ← map_add, ← AddCircle.coe_add, abs_tentAxis, Function.comp_apply, folded]
    congr 2
    ring

end Reflect
end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
