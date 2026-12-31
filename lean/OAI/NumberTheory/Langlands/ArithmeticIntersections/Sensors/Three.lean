module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Rebate
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.Solar

/-!
# The three comparison steps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

variable {F : GField} {W : WorldF F} {V : Display}
  {A B C D : Letter} {I J : Band} {ε : ℝ}
variable {Q : Query W} {s u : Sample F V}

/-- Twice squared norm of a row output. -/
def mass (x : Screen W.gen V A) := 2 * dist x 0 ^ 2

namespace Tower

def raised (x : Screen W.gen V A) : Row W.gen V A :=
  ⟨dilate 2 x, dilate 2 (heatTag V W.gen A), after V x⟩

def splitRow (x : Screen W.gen V A) : Row W.gen V A :=
  let y := after V x
  ⟨y,y,splitProj y⟩

def weights (x : Screen W.gen V A) : Fin 3 → ℝ
  | 0 => mass x
  | 1 => mass (raised x).out
  | _ => mass (splitRow x).out

structure Fits (x : Screen W.gen V A) (R : ℝ) : Prop where
  r₀ : dist x 0 ≤ R
  r₁ : dist (raised x).out 0 ≤ R
  r₂ : dist (splitRow x).out 0 ≤ R

/-- Bundle of estimates from one comparison at local scale (row error from `price`). -/
structure Jump (R input out loss delta : ℝ) : Prop where
  nonneg : 0 ≤ out
  bound : out ≤ 2 * R
  estimate : out^2 ≤ 12 * R * loss + 4 * R * input + delta

variable [Standard W] {w : FinPlace F} {t R : ℝ}

lemma raised_solved (x : Screen W.gen V A) : (raised x).Solved false :=
  ⟨by simp, dilate_interp ..⟩

omit [Standard W] in
lemma split_solved (x : Screen W.gen V A) : (splitRow x).Solved true :=
  ⟨fun _ => rfl, rfl⟩

variable (p : PanelMap (W.loc w) V A D) (q : PanelMap (W.loc w) V C D)

def mismatch (t : ℝ) (x : Screen W.gen V A) (y : Screen W.gen V C) :=
  dist (p.p (flow w t x)) (q.p (flow w t y)) / t

private lemma jump {L : Row W.gen V A} {H : Row W.gen V C} {b : Bool}
    (l : L.Solved b) (h : H.Solved b)
    (rl : dist L.out 0 ≤ R) (rh : dist H.out 0 ≤ R)
    (ht : 0 < t)
    (hx : mismatch p q t L.x H.x ≤ ε)
    (hy : mismatch p q t L.y H.y ≤ ε)
    {d : ℝ} (hd : 0 ≤ d) (le : d ≤ mismatch p q t L.out H.out) :
    Jump R ε d (L.error b w t) (mass L.out - mass H.out) := by
  refine ⟨hd,le.trans ?_,(pow_le_pow_left₀ hd le 2).trans ?_⟩
  · apply (div_le_iff₀' ht).mpr
    apply (dist_triangle4 _ (p.p 0) (q.p 0) _).trans
    rw [p.iso.dist_eq,q.iso.dist_eq,p.zero,q.zero,dist_self,dist_comm 0,
        flow_norm _ ht.le,flow_norm _ ht.le]
    nlinarith
  rw [mass,mass, ← mul_sub]
  exact Bowl.crossing l h rl rh ht p q hx hy

private lemma double {x : Screen W.gen V A} {y : Screen W.gen V C} (ht : 0 < t)
    (h : mismatch p q (t*2) x y ≤ ε) :
    mismatch p q t (dilate 2 x) (dilate 2 y) ≤ 2*ε := by
  rw [mismatch,flow,flow,dilate_dilate _ ht.le,dilate_dilate _ ht.le]
  · rw [div_le_iff₀' ht, ← mul_assoc]
    exact (div_le_iff₀' (show 0 < t*2 by positivity)).mp h
  all_goals norm_num

private lemma peek (x : Screen W.gen V A) (ht : 0 < t) :
    flow w t (watch V x) =
      warm (split (p.p (flow w t (splitRow x).out))).1 (t * (-2)) := by
  rw [watch_after,flow_warm _ _ ht.le,p.shown]
  change _ = warm (split (flow w t (splitProj _))).1 _
  rw [splitProj,flow_tens,split_tens]

lemma jumps {x : Screen W.gen V A} {y : Screen W.gen V C} (ht : 0 < t)
    (rx : Fits x R) (ry : Fits y R)
    (hn : 0 ≤ ε) (h : mismatch p q (t*2) x y ≤ ε) :
    ∃ d, Jump R (2*ε) d ((raised x).error false w t)
        (weights x 1 - weights y 1) ∧
      Jump R d (dist (flow w t (watch V x)) (flow w t (watch V y)) / t)
        ((splitRow x).error true w t) (weights x 2 - weights y 2) := by
  let d := mismatch p q t (after V x) (after V y)
  refine ⟨d, jump p q (raised_solved x) (raised_solved y) rx.r₁ ry.r₁ ht
    (double p q ht h) (double p q ht ?_) (div_nonneg dist_nonneg ht.le) le_rfl, ?_⟩
  · rw [mismatch,heatTag,heatTag,flow_tens,flow_tens,flow_zero,flow_zero,p.showOnly,q.showOnly,
      dist_self,zero_div]
    exact hn
  refine jump p q (split_solved x) (split_solved y) rx.r₂ ry.r₂ ht
    le_rfl le_rfl (div_nonneg dist_nonneg ht.le) ?_
  rw [peek p x ht,peek q y ht,dist_warm]
  exact div_le_div_of_nonneg_right (dist_split_fst_le ..) ht.le

end Tower

namespace Query
open Tower PanelMap

def first (Q : Query W) (s : Sample F V) (I : Band) (z : B → 𝓞 F) :
    Row W.gen V (s.A.prod B) :=
  ⟨dilate 2 (Q.plus s I z), dilate 2 (marker _ _ _ _ 1), extend V (Q.report s I) B⟩

lemma size_first (Q : Query W) (s : Sample F V) (I : Band) (z : B → 𝓞 F) :
    dist (Q.first s I z).out 0 = dist (Q.report s I) 0 := by
  change dist (push _ (Q.report s I ⊗ₑ (0 : State W.gen B))) _ = _
  rw [dist_push_zero, ← zero_tens_zero W.gen (Panel V s.A) B, dist_tens_tens_right]

variable [Standard W] {w : FinPlace F} {t R : ℝ} {z : B → 𝓞 F}

lemma first_solved (k : Q.Laws) (l : Lit s.y I) (z : B → 𝓞 F) :
    (Q.first s I z).Solved false :=
  ⟨by simp, (transmit k l z).symm.trans (dilate_interp ..)⟩

private lemma flow_extend (x : Screen W.gen V A) (B : Letter) :
    flow w t (extend V x B) = extend V (flow w t x) B := by
  unfold extend append
  rw [flow_push,flow_tens,flow_zero]

lemma chain (k : Q.Laws) (ls : Lit s.y I) (lu : Lit u.y J)
    (rs : Fits (Q.report s I) R) (ru : Fits (Q.report u J) R)
    (ht : 0 < t) (link : Q.Link s u I J z w (t*2*2) ε) :
    let x := Q.report s I
    let y := Q.report u J
    ∃ d e, Jump R (2 * (6*√ε)) d ((Q.first s I z).error false w (t*2))
        (weights x 0 - weights y 0) ∧
      Jump R (2*d) e ((raised x).error false w t) (weights x 1 - weights y 1) ∧
      Jump R e (dist (flow w t (Q.output s I)) (flow w t (Q.output u J)) / t)
        ((splitRow x).error true w t) (weights x 2 - weights y 2) := by
  obtain ⟨z',D,p,q,hx,hy⟩ := link
  let L := Q.first s I z
  let H := Q.first u J z'
  have ht₂ : 0 < t*2 := by positivity
  let d := mismatch p q (t*2) L.out H.out
  have dn : 0 ≤ d := div_nonneg dist_nonneg ht₂.le
  have f : mismatch ((grow B).trans p) ((grow B).trans q) (t*2)
      (Q.report s I) (Q.report u J) ≤ d := by
    unfold d L H mismatch first
    dsimp only
    rw [flow_extend,flow_extend]; exact le_rfl
  obtain ⟨e,h⟩ := jumps _ _ ht rs ru dn f
  refine ⟨d,e,?_,h⟩
  rw [weights, weights, mass, mass, ← size_first Q s I z, ← size_first Q u J z']
  refine jump p q (first_solved k ls z) (first_solved k lu z')
    (by rw [size_first]; exact rs.r₀) (by rw [size_first]; exact ru.r₀) ht₂
    (double p q ht₂ ((div_le_iff₀' (by positivity)).mpr hx))
    (double p q ht₂ ?_) dn le_rfl
  have flowMarker (A : Letter) :
      flow w (t*2*2) (marker W.gen V A B 1) = marker (W.loc w) V A B (t*2*2) := by
    unfold marker
    rw [flow_tens, flow_tens, flow_zero, flow_zero, flow_anchor _ _ _ (by positivity)]
  rw [mismatch,flowMarker,flowMarker,hy,dist_self,zero_div]
  positivity

end Query

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
