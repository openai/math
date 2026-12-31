module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pad
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Size
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.Recession
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Acoustic echo estimate

**Common pad** and **cooling the debit axis** avoid the net and growing
pad-cost issues in echo estimates, even with a very large alphabet.
For each paid post below the given prime ceiling, an observed activation
releases exact data after this one pad. Its debit is pairing excess
against a test of norm controlled by the **original observation**.
Thus the total duration where debit is large is bounded by the height
budget of even a single approximation at fixed accuracy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse



open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

namespace Arena

variable {D : Arena E} [D.Good] {j : Post E} {t : ℝ}

private def excess (j : Post E) (t : ℝ) (x y : State D.gen A) : ℝ :=
  (D.W.sun j).J x (D.send j t y) / t - pairing x y

private lemma excess_warm (ht : 0 < t) (x y : State D.gen A) (c : ℝ) :
    excess j t (warm x c) y = excess j t x y := by
  rw [excess,excess,Solar.J_warm_left,pairing_warm,send,Solar.lon_map,lon_dilate _ ht.le]
  field_simp
  ring

private lemma excess_le (ht : 0 < t) (x y y' : State D.gen A) :
    excess j t x y ≤ excess j t x y' + 2 * dist x 0 * dist y y' := by
  have h := (Solar.id D.gen).abs_J_sub_right x y y'
  rw [Solar.J_id,Solar.J_id] at h
  have le : dist (D.send j t y) (D.send j t y') ≤ t * dist y y' :=
    ((D.W.sun j).dist_le ..).trans_eq (dist_dilate _ _ ht.le)
  have h' : ((D.W.sun j).J x (D.send j t y) - (D.W.sun j).J x (D.send j t y')) / t
      ≤ dist x 0 * dist y y' := by
    rw [div_le_iff₀ ht,mul_assoc,mul_comm (dist y y')]
    exact (le_abs_self _).trans ((Solar.abs_J_sub_right ..).trans (by gcongr))
  unfold excess
  rw [sub_div] at h'
  linarith [(abs_le.mp h).1]

private def needle (D : Arena E) (A B : Lab finiteKit) : State D.gen (A.prod B) :=
  anchor D.gen A (-1) ⊗ₑ 0

private lemma needle_free (B : Lab finiteKit) :
    D.W.height (needle D A B) = 0 := by
  rw [needle,WorldLaw.height_tens,anchor,WorldLaw.height_warm,
    WorldLaw.height_zero,WorldLaw.height_zero,add_zero]

omit [D.Good] in
private lemma needle_dist (B : Lab finiteKit) :
    dist (needle D A B) 0 = dist (anchor D.gen A (-1)) 0 := by
  rw [needle,← zero_tens_zero (A := A) (B := B),dist_tens_tens_right]

private lemma excess_debit {B : Lab finiteKit} {y : State D.gen (A.prod B)}
    (hy : Struck y) (ht : 0 < t) :
    excess j t (needle D A B) y = debit (D.send j t y) / t := by
  have e : needle D A B = warm (tag D.gen (.snd A B)) (-1) := by
    rw [needle,tag_snd,warm_tens,warm_anchor]
    simp [anchor]
  rw [e,excess_warm ht,excess,Solar.J_tag,pairing_comm,
    ← neg_neg (pairing y _), ← entropy_eq_neg_pairing, hy, neg_zero, sub_zero]



private lemma recoil (x y : State D.gen A) (hx : D.W.height x = 0) {b : ℝ}
    (hy : D.W.height y ≤ b)
    (s : Finset (Post E)) (T : Post E → ℝ) (ht : ∀ j ∈ s, 0 < T j) :
    ∑ j ∈ s, D.W.wt j * T j * excess j (T j) x y ^ 2
      ≤ 32 * (dist x 0 ^ 2 + dist y 0 ^ 2) * b := by
  have hz : D.W.height x ≤ (0 : ℝ) := by simp [hx]
  have q := (WorldLaw.convex _).recession_bound hz hy (c := 0)
    (by rw [EReal.coe_zero]; exact WorldLaw.height_nonneg _) s
    (fun j _ => (D.wt_pos j).le) T ht
  rw [zero_add,mul_zero,sub_zero] at q
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) q
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (D.wt_pos _).le (ht j hj).le)
  let r := (D.W.sun j).atLab A
  exact pow_le_pow_left₀ (r.J_div_sub_pairing_nonneg (ht j hj) x y)
    ((r.J_div_sub_pairing_le_defect (ht j hj) x y).trans
      (half_le_self (r.defect_nonneg (ht j hj) x y))) _

private lemma bills (D : Arena E) [D.Good] (A : Lab finiteKit)
    (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > 0, ∃ M ≥ 1, ∀ {B : Lab finiteKit} {y y' : State D.gen (A.prod B)},
      Struck y → dist y y' ≤ ε → dist y' 0 ^ 2 = R →
      ∀ {b : ℝ}, D.W.height y' ≤ b →
      Almost (M*b) fun j t => debit (D.send j t y) ≤ δ * t := by
  obtain ⟨c,hc,C⟩ := Good.lower (D := D)
  let r := dist (anchor D.gen A (-1)) 0
  have hr : 0 ≤ r := dist_nonneg
  obtain ⟨ε,pos,he⟩ : ∃ ε > (0 : ℝ), 2 * r * ε ≤ δ/2 := by
    refine ⟨δ/2/(2*r+1),by positivity,?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  let M := 32 * (r^2+R) / (c*(δ/2)^2)
  refine ⟨ε,pos,max M 1,le_max_right ..,?_⟩
  intro B y y' st near norm b h s T bad
  have hb : 0 ≤ b := EReal.coe_le_coe_iff.mp
    (by simpa using (WorldLaw.height_nonneg y').trans h)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) hb)
  unfold M
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), Finset.sum_mul]
  have q := recoil _ _ (needle_free B) h s T fun j hj => (bad j hj).1
  rw [needle_dist,norm] at q
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) q
  obtain ⟨ht,no⟩ := bad j hj
  have v := excess_le (j := j) ht (needle D A B) y y'
  rw [excess_debit st ht, needle_dist] at v
  have v' := ((lt_div_iff₀ ht).mpr (not_le.mp no)).trans_le v
  have mag : δ / 2 ≤ excess j (T j) (needle D A B) y' :=
    by linarith [show 2 * r * dist y y' ≤ δ / 2 from
      (mul_le_mul_of_nonneg_left near (by positivity)).trans he]
  rw [← mul_assoc, mul_comm (T j) c]
  have := C j
  gcongr
  exact mul_nonneg (D.wt_pos _).le ht.le

theorem acoustic [Panel] (D : Arena E) [D.Good] : D.Acoustic := by
  intro ι κ _ _ _ A s z fed δ hd r
  obtain ⟨ε,he,M,m,bills⟩ := D.bills A (D.w * s.S.total) hd
  obtain ⟨N,n,rehearse⟩ := rehearsal κ D he r
  obtain ⟨K,k,ceil⟩ := s.ceiling z
  refine ⟨M * N * K, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le m n) k,fun H hp x J C b c bf crew => ?_⟩
  obtain ⟨B,w,sz,mon⟩ := ceil H hp
  have f := fed.translate x
  have fw := f.mono (z.grows_join w)
  obtain ⟨r',near,h⟩ := rehearse c crew fw bf (sz.translate x)
  have u := D.seated (crew.seats r) (fw.cube J r)
  have st := ((D.seated (crew.seats r) (f.cube J r)).returns (f.cube J r) u).1
  have norm := (D.seated (crew.seats r') (fw.cube J r')).norm (fw.cube J r')
  have tot : ((s.translate x).cube J r').S.total = s.S.total :=
    by simp [Scene.cube,Scene.translate,Scene.change]
  rw [tot] at norm
  have budget := bills st (by rw [dist_comm]; exact near) norm h
  rw [show M * (N * C * (K * (H+1)) * exp b) = M*N*K*C*(H+1)*exp b by ring] at budget
  refine budget.mp fun j t ht cheap g le => ⟨_,w,_,u j g ?_ t ht,cheap⟩
  exact (((mon j ⟨g.1,g.2⟩ le).translate x).translate _).even le_rfl

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
