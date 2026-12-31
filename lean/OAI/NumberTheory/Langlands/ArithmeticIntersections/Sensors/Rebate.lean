module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Link
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Bowl.Variance
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.EShift
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Variance rebates: pricing losses, local comparison under stabilization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

variable {F : GField} {W : WorldF F} {V : Display}
  {A B C D : Letter} {I J : Band} {ε : ℝ}
variable {Q : Query W} {s u : Sample F V}

lemma flow_norm [Standard W] (w : FinPlace F) {t} (ht : 0 ≤ t) (x : State W.gen A) :
    dist (flow w t x) 0 = t * dist x 0 := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [flow_speed _ ht,mul_pow]

abbrev Screen (G : Geo finiteKit) (V : Display) (A : Letter) := State G (Panel V A)
abbrev Row (G : Geo finiteKit) (V : Display) (A : Letter) := Bowl (Screen G V A)

namespace Bowl

open Langlands

variable {G : Geo finiteKit}

/-- false: free, true: minimize constrained to splitting -/
def Legal (b : Bool) (x : Screen G V A) : Prop := b = true → IsSplit x

lemma Legal.interp {b : Bool} {x y : Screen G V A} (hx : Legal b x) (hy : Legal b y)
    (r : ℝ) : Legal b (interp x y r) := by
  intro hb
  obtain ⟨_,_,rfl⟩ := hx hb
  obtain ⟨_,_,rfl⟩ := hy hb
  exact ⟨_,_,interp_tens ..⟩

def best (L : Row G V A) : Bool → Screen G V A
  | false => interp L.x L.y (1/2)
  | true => splitProj L.x

lemma legal_best (L : Row G V A) (b : Bool) : Legal b (best L b) := by
  rintro rfl; exact isSplit_splitProj L.x

def Solved (L : Row G V A) (b : Bool) : Prop :=
  (b = true → L.y = L.x) ∧ L.out = best L b

variable {w : FinPlace F} {b : Bool} {t : ℝ}

lemma gain_best {L : Row G V A} (same : b = true → L.y = L.x) {x} (hx : Legal b x) :
    L.gain x ≤ L.gain (L.best b) := by
  cases b with
  | false => exact gain_mid_max L x
  | true => exact gain_split_max (same rfl) (hx rfl)

lemma Solved.sound {L : Row G V A} (h : L.Solved b) : L.Sound := by
  cases b with
  | false => exact sound_mid h.2
  | true => exact sound_split (h.1 rfl) h.2

lemma best_map (L : Row G V A) (r : PanelMap G V A D) :
    r.p (L.best b) = (L.map r.p).best b := by
  cases b with
  | false => exact r.iso.interp ..
  | true => exact (r.project _).symm

def send (L : Row W.gen V A) (w : FinPlace F) (t : ℝ) :=
  L.map (flow w t)

def error (L : Row W.gen V A) (b : Bool) (w : FinPlace F) (t : ℝ) :=
  let M := L.send w t
  M.loss (M.best b) / t

lemma error_nonneg (L : Row W.gen V A) (b : Bool) (w : FinPlace F) (ht : 0 ≤ t) :
    0 ≤ L.error b w t :=
  div_nonneg (loss_nonneg ..) ht

variable [Standard W] {L : Row W.gen V A}

private lemma send_legal (h : L.Solved b) : Legal b (L.send w t).out := by
  intro hb
  change IsSplit (flow w t L.out)
  rw [h.2]
  obtain ⟨x,y,e⟩ := L.legal_best b hb
  rw [e,flow_tens]
  exact ⟨_,_,rfl⟩

private lemma send_sound (h : L.Solved b) (ht : 0 ≤ t) (p : PanelMap (W.loc w) V A D) :
    ((L.send w t).map p.p).Sound := by
  exact h.sound.map (f := fun x => p.p (flow w t x)) t
    (fun x => by rw [← p.zero,p.iso.dist_eq,flow_norm w ht])
    (fun x y => by rw [p.iso.dist_eq]; exact flow_dist x y ht)

theorem crossing {H : Row W.gen V B} {R ε : ℝ}
    (l : L.Solved b) (h : H.Solved b)
    (rl : dist L.out 0 ≤ R) (rh : dist H.out 0 ≤ R)
    (ht : 0 < t) (p : PanelMap (W.loc w) V A D) (q : PanelMap (W.loc w) V B D)
    (hx : dist (p.p (flow w t L.x)) (q.p (flow w t H.x)) / t ≤ ε)
    (hy : dist (p.p (flow w t L.y)) (q.p (flow w t H.y)) / t ≤ ε) :
    (dist (p.p (flow w t L.out)) (q.p (flow w t H.out)) / t)^2 ≤
      12 * R * L.error b w t + 4 * R * ε + 2 * (dist L.out 0 ^ 2 - dist H.out 0 ^ 2) := by
  let M := L.send w t
  let N := H.send w t
  have ml : Legal b (M.map p.p).out := fun hb => p.split (send_legal l hb)
  have nl : Legal b (N.map q.p).out := fun hb => q.split (send_legal h hb)
  have el : dist (M.map p.p).out 0 / t = dist L.out 0 := by
    change dist (p.p (flow w t L.out)) _ / t = _
    rw [← p.zero,p.iso.dist_eq,flow_norm w ht.le,mul_div_cancel_left₀ _ ht.ne']
  have eh : dist (N.map q.p).out 0 / t = dist H.out 0 := by
    change dist (q.p (flow w t H.out)) _ / t = _
    rw [← q.zero,q.iso.dist_eq,flow_norm w ht.le,mul_div_cancel_left₀ _ ht.ne']
  rw [← el, ← eh, error, ← M.loss_map p.iso p.zero (M.best b), best_map]
  exact compare_scaled ht (send_sound l ht.le p) (send_sound h ht.le q)
    (el.le.trans rl) (eh.le.trans rh) hx hy _
    (gain_best (L := M.map p.p)
      (fun hb => congrArg (fun x => p.p (flow w t x)) (l.1 hb))
      (ml.interp nl _))

private lemma flow_credit (w : FinPlace F) (x : State W.gen A)
    (z : State (W.loc w) A) (ht : 0 ≤ t) :
    dist (flow w t x) 0 ^ 2 - dist (flow w t x) z ^ 2 ≤
      2 * t * (W.sun w).J x z := by
  rw [flow_norm w ht]
  have h := (abs_le.mp ((W.sun w).abs_J_sub_right (dilate t x) (flow w t x) z)).2
  rw [flow,Solar.J_map_self,dist_dilate_zero x ht,Solar.J_dilate _ _ _ ht, ← flow] at h
  linarith [sq_nonneg (t * dist x 0 - dist (flow w t x) z)]

private lemma credit (L : Row W.gen V A) (b : Bool) (w : FinPlace F) (ht : 0 < t) :
    ∃ z, Legal b z ∧ t * L.error b w t ^ 2 ≤
      (W.sun w).J L.x z + (W.sun w).J L.y z - 2 * (W.sun w).J L.out z := by
  let M := L.send w t
  obtain ⟨r,_,hr⟩ := M.reference (M.best b)
  let z := interp 0 (M.best b) r
  refine ⟨z, Legal.interp (fun _ => isSplit_zero ..) (legal_best M b) r, ?_⟩
  have uz := mul_le_mul_of_nonneg_left (abs_le.mp ((W.sun w).abs_J L.out z)).2 ht.le
  change M.loss (M.best b)^2 + 2 * dist (flow w t L.out) 0 * dist z 0 ≤
    (dist (flow w t L.x) 0 ^ 2 - dist (flow w t L.x) z ^ 2 +
      (dist (flow w t L.y) 0 ^ 2 - dist (flow w t L.y) z ^ 2)) / 2 at hr
  rw [flow_norm w ht.le] at hr
  apply le_of_mul_le_mul_left _ ht
  rw [error, ← mul_assoc, ← sq, ← mul_pow, mul_div_cancel₀ _ ht.ne']
  linarith [flow_credit w L.x z ht.le, flow_credit w L.y z ht.le]

private lemma solved_bound (l : L.Solved b)
    (s : Finset (FinPlace F)) (z : ∀ w, Screen (W.loc w) V A)
    (leg : ∀ w, Legal b (z w)) {a c : ℝ}
    (hx : W.localCost s z L.x ≤ ↑a) (hy : W.localCost s z L.y ≤ ↑c) :
    W.localCost s z L.out ≤ ↑((1 - 1/2)*a + (1/2)*c) := by
  rw [l.2]
  have h : W.localCost s z (interp L.x L.y (1/2)) ≤ ↑((1 - 1/2)*a + (1/2)*c) :=
    WorldLaw.convex _ s z hx hy (by norm_num) (by norm_num)
  cases b with
  | false => exact h
  | true =>
    rw [l.1 rfl, interp_self] at h
    exact (SplitCost.le _ _ (fun w => leg w rfl) _).trans h

theorem Solved.price (l : L.Solved b) (s : Finset (FinPlace F))
    {T : FinPlace F → ℝ} (ht : ∀ w, 0 < T w) {a c : ℝ}
    (hx : W.height L.x ≤ ↑a) (hy : W.height L.y ≤ ↑c) :
    ∑ w ∈ s, W.wt w * T w * L.error b w (T w) ^ 2 ≤ a+c := by
  choose z leg fee using fun w => credit L b w (ht w)
  let J (x : Screen W.gen V A) := ∑ w ∈ s, W.wt w * (W.sun w).J x (z w)
  have bill := solved_bound l s z leg
    (show W.height L.x - ↑(J L.x) ≤ ↑(a - J L.x) from
      sub_coe_le_coe.mpr (by simpa))
    (show W.height L.y - ↑(J L.y) ≤ ↑(c - J L.y) from
      sub_coe_le_coe.mpr (by simpa))
  change W.height L.out - ↑(J L.out) ≤ _ at bill
  rw [sub_coe_le_coe] at bill
  have e := EReal.coe_nonneg.mp ((WorldLaw.height_nonneg _).trans bill)
  refine le_trans ?_ (show J L.x + J L.y - 2 * J L.out ≤ a + c by linarith)
  simp only [J, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  rw [mul_left_comm 2, ← mul_add, ← mul_sub, mul_assoc (W.wt w)]
  exact mul_le_mul_of_nonneg_left (fee w) (WorldLaw.wt_nonneg _)

end Bowl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
