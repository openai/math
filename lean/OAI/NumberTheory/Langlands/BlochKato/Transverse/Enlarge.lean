module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Telescope
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Polygon
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Film.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.Defect

/-!
# Enlargement theorem

Given outputs Y rolling along each ray, read off minus the trail
coefficient for losses at prefixes to make a curve e. An enlargement
problem asks to find one subobject k reaching all outputs at
specified depths P (one concave polygon), at expense

  ‖P‖²/2 − ⟪P,e_top⟫ + cost/2.

If we can do this arbitrarily deep, strain is bounded by cost plus
twice the chain defect.

Paper 9 SW X5-X6; method change (see blueprint).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam Model _root_.MeasureTheory Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


open scoped RealInnerProductSpace

variable {m : Mesh} {Q P : Curve m}

/-- Deep concave polygons. -/
def deep (m : Mesh) : Filter (Curve m) :=
  map Curve.mk atTop

instance : (deep m).NeBot := by unfold deep; infer_instance

lemma deep_sub (Q : Curve m) : ∀ᶠ P in deep m, 0 ≤ (P-Q).curv :=
  eventually_map.mpr ((eventually_ge_atTop Q.curv).mono fun _ h => sub_nonneg.mpr h)

lemma deep_concave (m : Mesh) : ∀ᶠ P in deep m, 0 ≤ P.curv := by
  simpa using deep_sub (0 : Curve m)

variable {p : Nat.Primes} {g : Gap F} {r : ℝ}
  {Y : m.Index → ℝ → F} {k : F}

def Reaches (g : Gap F) (k : F) (Y : m.Index → ℝ → F) (P : Curve m) :=
  ∀ s, g k (Y s (P.eval s.val)) = 0

lemma Film.support {x : F} (f : Film g p x r) (rolls : ∀ s, F.Rolls p s.val (Y s))
    (reach : Reaches g k Y P) (fin : g x k ≠ ⊤)
    {e : Curve m} (trail : ∀ s, Trail s.val (fun t => g x (Y s t)) r (-e.eval s.val))
    (concave : 0 ≤ Q.curv) :
    ⟪Q,r • P-e⟫ - r*‖Q‖^2/2 ≤ (g x k).toReal := by
  have lo : (∑ s, stripe g p x k (start Q s) (stop Q s)) ≤ g x k := by
    rw [← stripe_bands concave]
    exact stripe_le le_rfl
  rw [← bands_sum]
  refine le_trans ?_ (ENNReal.toReal_mono fin lo)
  rw [ENNReal.toReal_sum (fun s _ =>
    ne_top_of_le_ne_top fin (stripe_le (start_nonneg concave s)))]
  refine Finset.sum_le_sum fun s _ => ?_
  let A := roll (Y s) (-P.eval s.val)
  have hk : g k (A 0) = 0 := by simpa [A,roll] using reach s
  have shift : Trail s.val (fun t => g x (A t)) r ((r • P-e).eval s.val) := by
    simpa [A,roll,sub_eq_add_neg,add_comm] using (trail s).shift (P.eval s.val)
  rw [← band_length]
  exact f.stripe_minimum s.pos ((rolls s).roll _) hk fin shift
    (start_nonneg concave s) (start_le_stop concave s)

private lemma optimum (hr : r ≠ 0) (P e : Curve m) {cost} (h :
    ⟪P - r⁻¹ • e,r • P-e⟫ - r*‖P - r⁻¹ • e‖^2/2 ≤ cost) :
    ‖e‖^2 / r ≤ 2*cost + 2*⟪P,e⟫ - r*‖P‖^2 := by
  rw [show r • P-e = r • (P - r⁻¹ • e) by rw [smul_sub,smul_inv_smul₀ hr],
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_smul_right,
    norm_smul,mul_pow, Real.norm_eq_abs, sq_abs] at h
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) 2*h

variable {M : F.Model} {e : F.Generic → Curve m}

/-- Budget on total loss for an enlargement. -/
def Budgeted (g : Gap F) (M : F.Model) (k : F) (P e : Curve m) (cost : ℝ) :=
  g M.val k ≠ ⊤ ∧ (g M.val k).toReal ≤ ‖P‖^2/2 - ⟪P,e⟫ + cost/2

/-- Read e at x. -/
def ReadsAt (g : Gap F) (M : F.Model) (Y : m.Index → ℝ → F) (e : F.Generic → Curve m) (x) :=
  ∀ s, Trail s.val (fun t => g (M.tip x) (Y s t)) (rk x) (-(e x).eval s.val)

private def capital (g : Gap F) (M : F.Model) (k : F) (P : Curve m)
    (e : F.Generic → Curve m) (x) :=
  2 * (g (M.tip x) k).toReal + 2 * ⟪P,e x⟫ - rk x * ‖P‖^2

variable [F.Sound] [AxisAPI]

private lemma enlarge_cell {x y} (h : x ≤ y) (f : Film g p (M.sect x y) (rk y-rk x))
    (finD : ding g M x y ≠ ⊤)
    (rolls : ∀ s, F.Rolls p s.val (Y s))
    (hx : ReadsAt g M Y e x) (hy : ReadsAt g M Y e y)
    (reach : Reaches g k Y P) (fin : g M.val k ≠ ⊤)
    (concave : 0 ≤ (P - (rk y-rk x)⁻¹ • (e y - e x)).curv) :
    ‖e y - e x‖^2 / (rk y-rk x) ≤ 2 * (ding g M x y).toReal +
      (capital g M k P e y - capital g M k P e x) := by
  rcases h.eq_or_lt with rfl|hl
  · simp
  let src := fragment M x y k
  let Z (s : m.Index) (t : ℝ) := fragment M x y (Y s t)
  have ft t : g (M.tip t) k ≠ ⊤ := ne_top_of_le_ne_top fin (g.mono_left (M.tip_le _))
  have fk : g (M.sect x y) src ≠ ⊤ :=
    (ENNReal.add_ne_top.mp ((fragment_split M g h k) ▸ ENNReal.add_ne_top.mpr ⟨finD,ft y⟩)).1
  have hz : Reaches g src Z P := fun s =>
    le_zero_iff.mp ((fragment_loss M x y g _ _).trans_eq (reach s))
  have tr (s : m.Index) : Trail s.val (fun t => g (M.sect x y) (Z s t)) (rk y-rk x)
      (-(e y - e x).eval s.val) :=
    (((Trail.const finD).add (hy s)).drop (hx s)
      (Eventually.of_forall fun _ => fragment_split M g h _)).cast
      (by simp) (by simp; ring)
  have eq := congrArg ENNReal.toReal (fragment_split M g h k)
  rw [ENNReal.toReal_add finD (ft y), ENNReal.toReal_add fk (ft x)] at eq
  refine (optimum (sub_pos.mpr (rk_strictMono hl)).ne' _ _
    (f.support (fun s => fragment_rolls M x y (rolls s)) hz fk tr concave)).trans_eq ?_
  unfold capital
  rw [inner_sub_right]
  linear_combination -2*eq

variable [BasicAPI]

omit [AxisAPI] in
lemma ReadsAt.bot (h : ReadsAt g M Y e ⊥) : e ⊥ = 0 := by
  refine Curve.eval_ext (fun s => ?_)
  have k := h s
  simp only [tip_bot,g.bot_left,rk_bot] at k
  simpa using k.unique Trail.zero

/-- **Enlargement theorem.** The strain bound follows from
deep enlargement, by optimizing the test polygon on each cell. -/
lemma enlarge {R : Radar F} (jet : R.JetLaws) (hp : p ∈ B.good)
    (hm : M.Admissible) {n} {C : FlagChain F.Generic n}
    (hc : ∀ i, F.Regular (C.cut i)) {z : PhasePair G p}
    (hi : Intact (R.j p z) M C)
    (rolls : ∀ s, F.Rolls p s.val (Y s))
    (read : ∀ i, ReadsAt (R.j p z) M Y e (C.cut i))
    {cost}
    (witness : ∀ᶠ P in deep m, ∃ k, Reaches (R.j p z) k Y P ∧
      Budgeted (R.j p z) M k P (e ⊤) cost) :
    Radar.strain C e ≤ 2 * R.defect M C p z + cost := by
  have bot : e ⊥ = 0 := ReadsAt.bot (C.cut_zero ▸ read 0)
  obtain ⟨P,⟨k,reach,fin,hcost⟩,concave⟩ := (witness.and (eventually_all.mpr fun i =>
    deep_sub ((C.mass i)⁻¹ • (e (C.hi i) - e (C.lo i))))).exists
  let val := capital (R.j p z) M k P e
  have budget : val ⊤ - val ⊥ ≤ cost := by
    simp [val,capital,bot,F.basic.rk_top]
    linear_combination 2*hcost
  refine le_trans ?_ (add_le_add le_rfl budget)
  rw [← C.sum_sub val, Radar.defect_ding, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    enlarge_cell (C.le i) (jet.film hp z hm (link hc i)) (hi i)
      rolls (read _) (read _) reach fin (concave i)

/-- Intrinsic triangle case: cost zero. -/
lemma enlarge_intrinsic [RRAPI] {R : Radar F} (jet : R.JetLaws) (hp : p ∈ B.good)
    (hm : M.Admissible) {n} {C : FlagChain F.Generic n}
    (hc : ∀ i, F.Regular (C.cut i)) {z : PhasePair G p}
    (hi : Intact (R.j p z) M C)
    (read : ∀ i, ReadsAt (R.j p z) M (fun s t => F.triangle p s.val t M.val) e (C.cut i)) :
    Radar.strain C e ≤ 2 * R.defect M C p z := by
  have f := jet.film_model hp z hm
  have top : e ⊤ = 0 := by
    refine Curve.eval_ext fun s => ?_
    have k := read (Fin.last n) s
    rw [C.cut_last,tip_top,F.basic.rk_top] at k
    simpa using k.unique ((Trail.area s.pos zero_le_one).transfer
      ((eventually_ge_atTop 0).mono fun _ => f.triangle s.pos))
  rw [← add_zero (2 * _)]
  apply enlarge jet hp hm hc hi _ read
  · filter_upwards [deep_concave m] with P h
    refine ⟨polygon p P M.val, fun s => (R.j p z).zero (polygon_le_triangle _ _ _ s), ?_⟩
    rw [Budgeted, top, f.polygon_area h, one_mul, ENNReal.toReal_ofReal (by positivity)]
    exact ⟨ENNReal.ofReal_ne_top, by simp⟩
  · exact fun s => F.rolls_triangle ..

end OAI.NumberTheory.Langlands.BlochKato.Transverse
