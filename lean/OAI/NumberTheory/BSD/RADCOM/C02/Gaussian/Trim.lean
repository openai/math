module
public import OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Tower

/-!
# Trimming the Gaussian upgrade via proximal maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Trim

open OAI.NumberTheory.HeckeWeil AR Ent G

open Filter Topology Web

variable {P : Type} {ν : P → ℝ} {S T : Stage ν}

section
variable (T) {A B : T.F}

def ball (x : T.X A) :=
  hn (aug ν T.R T.h ∅ (fun _ => 0) x)

lemma ball_fin (x : T.X A) : T.h (ball T x) ≠ ⊤ := by
  rw [ball, T.arith.hn_value]
  exact WithTop.coe_ne_top

lemma ball_size (x : T.X A) : size (ball T x) ≤ size x := by
  simpa [ball] using T.arith.hn_size ∅ (fun _ => 0) x

lemma ball_dist (x y : T.X A) : dist (ball T x) (ball T y) ≤ dist x y := by
  simpa [ball] using T.arith.hn_dist ∅ (fun _ => 0) (fun _ => 0) x y

lemma ball_center {x : T.X A} (hx : Center x) : Center (ball T x) := by
  rw [center_iff_len, ball, T.arith.hn_len]
  simp [hx.len_zero]

lemma ball_act (g : A ⟶ᵍ B) (x : T.X A) :
    ball T (g ▷ᵍ x) = g ▷ᵍ ball T x := by
  have e (y : T.X A) : aug ν T.R T.h ∅ (fun _ => 0) (g ▷ᵍ x) (g ▷ᵍ y) =
      aug ν T.R T.h ∅ (fun _ => 0) x y := by
    simp [aug, reward, T.h_act]
  apply (T.arith.aug_cost ..).hn_eq
  · rw [e, size_act]
    exact (T.arith.aug_cost ..).value.le
  intro y
  rw [← act_inv g y, pair_act, e]
  exact (T.arith.aug_cost ..).support _

def J (t : ℝ) (x : T.X A) : T.X A :=
  dil t (ball T (dil t⁻¹ x))

variable {t : ℝ}

lemma J_act (g : A ⟶ᵍ B) (x : T.X A) :
    J T t (g ▷ᵍ x) = g ▷ᵍ J T t x := by
  simp only [J, ball_act, ← act_dil]

lemma J_fin (ht : 0 < t) (x : T.X A) : T.h (J T t x) ≠ ⊤ := by
  rw [J, T.h_dil ht.le]
  exact WithTop.mul_ne_top WithTop.coe_ne_top (ball_fin T _)

lemma J_dist (ht : 0 < t) (x y : T.X A) : dist (J T t x) (J T t y) ≤ dist x y := by
  rw [J, J, dist_dil ht.le]
  refine (mul_le_mul_of_nonneg_left (ball_dist ..) ht.le).trans ?_
  rw [dist_dil (by positivity), mul_inv_cancel_left₀ ht.ne']

lemma J_small (ht : 0 < t) {x : T.X A} {c : ℝ} (hx : T.h x ≤ c) :
    dist x (J T t x) ^ 2 ≤ 2 * t * c := by
  have ht' : 0 ≤ t⁻¹ := by positivity
  have hs : size (J T t x) ≤ size x := by
    rw [J, size_dil ht.le]
    refine (mul_le_mul_of_nonneg_left (ball_size ..) ht.le).trans ?_
    rw [size_dil ht', mul_inv_cancel_left₀ ht.ne']
  have hp : size x ^ 2 - pair x (J T t x) ≤ t * c := by
    have h := WithTop.coe_le_coe.mp
      ((T.arith.aug_support ∅ (fun _ => 0) (dil t⁻¹ x) x).trans hx)
    simp only [reward, Finset.sum_empty, add_zero, pair_dil_right ht', pair_self] at h
    have k := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_sub, mul_inv_cancel_left₀ ht.ne'] at k
    rw [J, pair_dil_right ht.le]; exact k
  rw [dist_sq_eq]
  linarith [pow_le_pow_left₀ (size_nonneg _) hs 2]

lemma J_close {x : T.X A} (hx : x ∈ T.trimSet A) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ dist x (J T t x) < ε := by
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp hx (ε / 3) (by positivity)
  lift T.h y to ℝ using hy with c hc
  have h : Tendsto (fun t => 2 * t * c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have k : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (k.const_mul 2).mul_const c
  obtain ⟨t, ht, ht'⟩ := ((eventually_mem_nhdsWithin).and
    (h.eventually_lt_const (show 0 < (ε / 3)^2 by positivity))).exists
  change 0 < t at ht
  have dy := (sq_lt_sq₀ dist_nonneg (show 0 ≤ ε / 3 by positivity)).mp
    ((J_small _ ht hc.ge).trans_lt ht')
  refine ⟨t, ht, lt_of_le_of_lt (dist_triangle4 x y (J T t y) _) ?_⟩
  linarith [J_dist T ht y x, dist_comm x y]

end

section

variable (a : Step S T) (hs : S.Trimmed) {A : S.F}

include hs in
lemma mem {x : S.X A} (hx : Center x) :
    a.gen.pt x ∈ T.trimSet (a.r A) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨t, ht, d⟩ := J_close S (hs A x) he
  have h : Center (J S t x) := (ball_center S (hx.dil _)).dil _
  exact ⟨_, ne_top_of_le_ne_top (J_fin _ ht _) (a.height h),
    (a.gen.dist hx h).trans_lt d⟩

open Classical in
def point (x : S.X A) : T.trim.X (a.r A) :=
  if h : Center x then ⟨a.gen.pt x, mem a hs h⟩ else 0

lemma val {x : S.X A} (hx : Center x) : (point a hs x).val = a.gen.pt x := by
  rw [point, dite_eq_left hx]

@[instance_reducible] def step : Step S T.trim where
  r := a.r
  gen := {
    pt := point a hs
    zero _ := Region.ext ((val a hs center_zero).trans (a.gen.zero _))
    center hx := by
      change Center (point a hs _).val
      rw [val _ _ hx]
      exact a.gen.center hx
    dist hx hy := by
      change dist (point a hs _).val (point a hs _).val = _
      rw [val _ _ hx, val _ _ hy, a.gen.dist hx hy]
    act g _ hx := by
      apply Region.ext
      change _ = a.r.map g ▷ᵍ (point a hs _).val
      rw [val _ _ (hx.act _), val _ _ hx, a.gen.act _ hx]
    ten hx hy := by
      apply Region.ext
      change _ = _ ▷ᵍ ((point a hs _).val ⊗ᵍ (point a hs _).val)
      rw [val _ _ (hx.ten hy), val _ _ hx, val _ _ hy, a.gen.ten hx hy]
  }
  loc := a.loc
  solar v _ hx := (a.solar v hx).trans (congrArg _ (val a hs hx).symm)
  height hx := (congrArg T.h (val a hs hx)).trans_le (a.height hx)

lemma stepRelays (h : StepRelays a) : StepRelays (step a hs) where
  gen r c hc := AnchorLaws.in_subweb ((h.gen r c hc).mono_at trivial
    (fun _ _ _ => val a hs (hc.center _ trivial)))
  loc := h.loc

end

variable (u : Upgrade S) {A : S.F}

lemma coreJ {x : u.T.X (u.step.r A)} (hx : x ∈ u.X.set A) (t : ℝ) :
    J u.T t x ∈ u.X.set A := by
  have hz (v) : 0 ∈ (u.Y v).set A := by
    rw [← (u.step.loc v).zero A]
    exact (u.Y v).incl center_zero
  exact u.cone (u.optim _ ν (fun v => (S.pos v).le) le_rfl
    ∅ (fun _ => 0) hz _ (u.cone hx _)) _

/-- Density of eventually fixed points survives trim. -/
lemma coreFixed (x : u.T.trim.X (u.step.r A)) (hx : x.val ∈ u.X.set A) :
    x ∈ closure {y | y.val ∈ u.X.set A ∧
      ∀ᶠ n in atTop, u.flips.gate n A ▷ᵍ y = y} := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨t, ht, d⟩ := J_close u.T x.mem (half_pos he)
  obtain ⟨y, ⟨hy, hf⟩, dy⟩ := Metric.mem_closure_iff.mp
    (u.X.tail_fixed A hx) _ (half_pos he)
  refine ⟨⟨J u.T t y, u.T.mem_trimSet (J_fin u.T ht y)⟩, ⟨coreJ u hy t, ?_⟩, ?_⟩
  · exact hf.mono fun n h => Region.ext
      ((J_act _ _ _).symm.trans (congrArg _ h))
  · change dist x.val (J u.T t y) < _
    linarith [dist_triangle x.val (J u.T t x.val) (J u.T t y), J_dist u.T ht x.val y]

lemma factor (A B : S.F) {x : u.T.trim.X (u.step.r (A ▣ B))}
    (hx : x.val ∈ u.X.set (A ▣ B))
    (hf : ∀ᶠ n in atTop, u.flips.part n A B ▷ᵍ x = x) :
    ∃ y : u.T.trim.X (u.step.r A), y.val ∈ u.X.set A ∧
      ∃ z : u.T.trim.X (u.step.r B), z.val ∈ u.X.set B ∧
        u.step.r.zip A B ▷ᵍ (y ⊗ᵍ z) = x := by
  have h : ∀ᶠ n in atTop, u.flips.part n A B ▷ᵍ x.val = x.val :=
    hf.mono fun _ => congrArg Region.val
  obtain ⟨y, hy, z, hz, he⟩ := u.X.factor A B hx h
  have close (ε : ℝ) (hε : 0 < ε) :
      (∃ a, u.T.h a ≠ ⊤ ∧ dist y a < ε) ∧ (∃ b, u.T.h b ≠ ⊤ ∧ dist z b < ε) := by
    obtain ⟨t, ht, d⟩ := J_close u.T x.mem hε
    obtain ⟨a, ha, b, _, hab⟩ := u.X.factor A B (coreJ u hx t)
      (h.mono fun n hn => (J_act _ _ _).symm.trans (congrArg _ hn))
    have hf := J_fin u.T ht x.val
    rw [← hab, u.T.h_act, u.T.h_ten, WithTop.add_ne_top] at hf
    have ds := (sq_lt_sq₀ dist_nonneg hε.le).mpr d
    rw [← hab, ← he, dist_act,
      (u.X.center hy).dist_sq_ten (u.X.center ha)] at ds
    exact ⟨⟨a, hf.1, (sq_lt_sq₀ dist_nonneg hε.le).mp
        ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt ds)⟩,
      ⟨b, hf.2, (sq_lt_sq₀ dist_nonneg hε.le).mp
        ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt ds)⟩⟩
  exact ⟨⟨y, Metric.mem_closure_iff.mpr fun ε hε => (close ε hε).1⟩, hy,
    ⟨z, Metric.mem_closure_iff.mpr fun ε hε => (close ε hε).2⟩, hz, Region.ext he⟩

def core (hs : S.Trimmed) : Core (step u.step hs).gen u.flips where
  set A := {x | x.val ∈ u.X.set A}
  center hx := u.X.center hx
  closed A := (u.X.closed A).preimage Region.isometry_val.continuous
  convex {A x y} hx hy t := by
    change (chord x y t).val ∈ u.X.set A
    rw [Subweb.val_chord]
    exact u.X.convex hx hy t
  act g _ hx := u.X.act g hx
  ten hx hy := u.X.ten hx hy
  incl {A x} hx := by
    change (point u.step hs x).val ∈ u.X.set A
    rw [val _ _ hx]
    exact u.X.incl hx
  flip_set n _ _ hx := u.X.flip_set n hx
  flip_input n A x hx := by
    apply Region.ext
    change _ ▷ᵍ (point u.step hs x).val = (point u.step hs x).val
    rw [val _ _ hx]
    exact u.X.flip_input n hx
  tail_fixed _ _ hx := coreFixed u _ hx
  flip_part n _ _ _ hx := u.X.flip_part n _ _ hx
  factor := factor u

lemma robust (h : Robust S) : Robust S.trim := by
  intro A x a ha
  obtain ⟨c, hc⟩ := h x.val a ha
  refine ⟨c, fun n y => ?_⟩
  change ↑(_ - _ * dist y.val (powPt x n).val : ℝ) ≤ S.h y.val
  rw [Subweb.val_powPt]
  exact hc n y.val

lemma val_hn (T : Stage ν) {A : T.F} (μ : P → ℝ) (hμ : 0 ≤ μ) (hle : μ ≤ ν)
    (s : Finset P) (z : ∀ v, T.Y v A) (x : T.trim.X A) :
    (hn (aug μ T.trim.R T.trim.h s z x)).val =
      hn (aug μ T.R T.h s z x.val) := by
  have h := (T.arith (A := A)).restrict hμ hle
  let y : T.trim.X A := ⟨hn (aug μ T.R T.h s z x.val),
    T.mem_trimSet (by rw [h.hn_value]; exact WithTop.coe_ne_top)⟩
  change _ = y.val
  apply congrArg Region.val
  exact ((T.trim.arith.restrict hμ hle).aug_cost s z x).hn_eq
    (h.aug_cost s z x.val).value.le (fun p => (h.aug_cost s z x.val).support p.val)

lemma refine_all (A : S.F) (n : ℕ) (hn : 0 < n) :
    ∃ (B : u.T.F) (g : powReg B n ⟶ᵍ u.step.r A),
      ∀ x : u.T.trim.X (u.step.r A), x.val ∈ u.X.set A →
        ∃ y : u.T.trim.X B, Center y ∧ Normal y ∧ g ▷ᵍ powPt y n = x := by
  obtain ⟨B, g, h⟩ := u.refine_all A n hn
  refine ⟨B, g, fun x hx => ?_⟩
  obtain ⟨y, hy, ny, ey⟩ := h x.val hx
  have m : y ∈ u.T.trimSet B := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨t, ht, d⟩ := J_close u.T x.mem he
    obtain ⟨z, hz, _, ez⟩ := h _ (coreJ u hx t)
    refine ⟨z, ?_, ?_⟩
    · intro hz
      have f := J_fin u.T ht x.val
      rw [← ez, u.T.h_act, u.T.h_powPt, hz] at f
      rcases n with _|n
      · contradiction
      · simp [succ_nsmul] at f
    · have ds := (sq_lt_sq₀ dist_nonneg he.le).mpr d
      rw [← ez, ← ey, dist_act, hy.dist_sq_pow hz] at ds
      exact (sq_lt_sq₀ dist_nonneg he.le).mp
        ((le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hn)).trans_lt ds)
  refine ⟨⟨y, m⟩, hy, ny, Region.ext ?_⟩
  change g ▷ᵍ (powPt (W := u.T.trimX) (A := B) ⟨y, m⟩ n).val = x.val
  rw [Subweb.val_powPt]
  exact ey

@[instance_reducible] def trim (hs : S.Trimmed) : Upgrade S where
  T := u.T.trim
  robust := robust u.robust
  step := step u.step hs
  flips := u.flips
  X := core u hs
  Y := u.Y
  cone hx t := u.cone hx t
  solar v _ hx := u.solar v hx
  optim A μ hμ hle s z hz x hx := by
    change (hn (aug μ u.T.trim.R u.T.trim.h s z x)).val ∈ u.X.set A
    rw [val_hn _ _ hμ hle]
    exact u.optim A μ hμ hle s z hz x.val hx
  normal hx := u.normal hx
  refine_all := refine_all u

variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma finalUpgrade {ok final : Stage ν → Prop} (hk : Stable ok)
    (hf : Finishable ok final) (h : ok S) (ht : S.Trimmed) :
    ∃ u : Upgrade S, StepRelays u.step ∧ final u.T := by
  obtain ⟨u, r, f⟩ := upgrade hk hf S h
  exact ⟨trim u ht, stepRelays _ ht r, f⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Trim
