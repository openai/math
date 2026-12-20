module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Fields
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Deck
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.ModelWidth
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Extend
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Model
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Arithmetic of literal multipliers

Uniform sup costs from fixed sections and their isometric pulls.
Fields of definition. Walls (torsion translates). Normalization
of theta and both coordinate pencils preserving the good model
tests.
-/

namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open Filter CategoryTheory AG Space

/-! ## Stationary -/

section Stationary

variable (T : Tower) [T.Levels] [T.Bridge] {A : HMat ℕ} {s : T.A}

lemma stationary (ha : A.Allowed) (hs : s ∈ T.H A) :
    ∃ W : HMat ℕ, W.Standard True color ∧
    ∃ f ∈ (T.E.wLine W).sects, ∀ n : ℕ, 0 < n →
      ∀ᶠ D in divFilter, ∃ m : ℕ, 0 < m ∧ n ∣ m ∧
        D^2 • A = m^2 • W ∧ T.baseMult A s D = T.E.widthPullN kbI color W m f := by
  obtain ⟨d, hd, hw, h⟩ :=
    (divFilter.eventually_pos.and (ha.eventually_doubled_sq.and (T.eventually_level hs))).exists
  refine ⟨_, hw.standard, _, T.levelSection_mem d A s, fun n hn => ?_⟩
  refine eventually_divFilter.mpr ⟨d*n, mul_pos hd hn, ?_⟩
  rintro D hD ⟨k, rfl⟩
  rw [mul_assoc] at hD ⊢
  have hm := Nat.pos_of_mul_pos_left hD
  refine ⟨_, hm, dvd_mul_right .., ?_, T.levelSection_transition hm h⟩
  rw [mul_pow, mul_comm, mul_smul]

variable [CubeLaw]

lemma deck_stationary (ha : A.Allowed) (hs : s ∈ T.H A)
    {t : pt KB ⟶ T.E.world} (ht : IsOfFinAddOrder t) :
    deck A t (T.baseMult A s) =ᶠ[divFilter] T.baseMult A s := by
  obtain ⟨W, hW, f, -, h⟩ := stationary T ha hs
  filter_upwards [h _ ht.addOrderOf_pos] with D h
  obtain ⟨m, hm, hdiv, hw, e⟩ := h
  rw [deck, e, hw]
  exact T.E.deck_widthPullN kbI hm hW ((addOrderOf_dvd_iff_nsmul_eq_zero).mp hdiv) f

variable [Curve.WidthRank]

lemma good_stationary (ha : A.Allowed) (hs : s ∈ T.H A) : Good A (T.baseMult A s) 0 := by
  obtain ⟨W, hW, f, hf, h⟩ := stationary T ha hs
  refine ⟨ha, .of_forall fun D => T.levelSection_mem D A s, ?_, ?_⟩
  · obtain ⟨F, hF⟩ := T.E.exists_over_width color kbI hf
    refine ⟨iField ⊔ F, ?_⟩
    filter_upwards [h 1 one_pos] with D h
    obtain ⟨m, -, -, -, e⟩ := h
    rw [e]
    exact T.E.over_widthPullN kbI color (fun _ => le_sup_left) _ _ (hF.mono le_sup_right)
  · obtain ⟨n, hn, hbound⟩ := (T.E.width_canonical kbI color W).bound hf
    refine ⟨n, hn, ?_⟩
    filter_upwards [h 1 one_pos] with D h
    obtain ⟨m, -, -, hw, e⟩ := h
    intro r v x
    rw [zero_mul, Real.exp_zero, archLoss_one, mul_one, Curve.dLine, Curve.wLine,
      hw, e, T.E.size_widthPullN kbI hW]
    exact hbound v _

end Stationary

public theorem baseMultAPI [CubeLaw] [Curve.WidthRank] :
    Tower.BaseMultAPI where
  good_baseMult T := good_stationary T

/-! ## Substitutions and high powers -/

variable {E : Curve}

section
variable {A : HMat ℕ} {m : LitMult E} {c : ℝ}

lemma bake_ok [Curve.WidthRank] {f : E.world.Fn} {r : ℚ}
    (h : A.Standard True color) (hf : (E.wLine A).Nice f c) (hr : 0 ≤ r) :
    Good (r • A) (bake f r) (r*c) := by
  refine .of_nice (h.integral.coeff.rat_smul _) ?_ (eventually_nice_bake h hf hr)
  obtain ⟨F, hF⟩ := E.exists_over_width color kbI hf.mem
  exact ⟨F, .of_forall fun _ => hF.pow _⟩

variable [CubeLaw]

lemma pull_ok {P : QMat ℕ ℕ} (hm : Good A m c) (hp : P.Integral True color color) :
    Good (A.pull P) (pull A P m) c := by
  have hd := hm.allowed.eventually_doubled_sq
  have e (D : ℕ) : E.dLine D (A.pull P) = E.width kbI color ((D^2 • A).pull P) := by
    rw [Curve.dLine, Curve.wLine, width_nsmul_pull]
  refine ⟨hm.allowed.pull hp.coeff, ?_, ?_, ?_⟩
  · filter_upwards [hm.mem, hd] with D h hd
    rw [e]
    exact E.widthPull_mem kbI hd hp h
  · obtain ⟨F, hF⟩ := hm.over
    refine ⟨iField ⊔ F, hF.mono fun _ h => ?_⟩
    exact E.over_widthPull kbI color color (fun _ => le_sup_left) _ _ (h.mono le_sup_right)
  · obtain ⟨n, hn, hb⟩ := hm.bound
    refine ⟨n, hn, ?_⟩
    filter_upwards [hb, hd] with D h hd
    intro r v x
    rw [e, pull, E.size_widthPull kbI hd hp]
    exact h v _

lemma deck_ok {t : pt KB ⟶ E.world} (hm : Good A m c) (ht : IsOfFinAddOrder t) :
    Good A (deck A t m) c := by
  have hn := ht.addOrderOf_pos
  have he := addOrderOf_nsmul_eq_zero t
  have hd := hm.allowed.eventually_lower hn
  refine ⟨hm.allowed, ?_, ?_, ?_⟩
  · filter_upwards [hm.mem, hd] with D h hd
    exact E.deck_mem kbI hn hd.standard he h
  · obtain ⟨F, hF⟩ := hm.over
    obtain ⟨G, hG⟩ := E.exists_over_tuple_tors color ht
    refine ⟨iField ⊔ (G ⊔ F), hF.mono fun _ h => ?_⟩
    exact E.over_deck kbI color (fun _ => le_sup_left) _
      (hG.mono (le_sup_left.trans le_sup_right)) (h.mono (le_sup_right.trans le_sup_right))
  · obtain ⟨n, hpos, hb⟩ := hm.bound
    refine ⟨n, hpos, ?_⟩
    filter_upwards [hb, hd] with D h hd
    intro r v x
    rw [Curve.dLine, Curve.wLine, deck, E.size_deck kbI hn hd.standard he]
    exact h v _

end

/-! ## Scale normalization -/

section
variable {X : Space KB} [X.Group] [X.ProperConnected] [X.ValProper] {L : Line X} {f : X.Fn}

lemma real_exp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

lemma nice_of_finite (hl : L.Canonical) (hf : f ∈ L.sects)
    (h : ∀ p (v : Abs (some p)), L.LE v f 1) :
    ∃ c, L.Nice f c := by
  obtain ⟨n, -, hn⟩ := hl.bound hf
  refine ⟨n, hf, ?_⟩
  rintro (_|p) v
  · rw [archLoss_none]
    exact fun x => (hn v x).trans (real_exp (n : ℝ))
  · rw [archLoss_some]
    exact h p v

lemma nice_of_clears (hl : L.Canonical) (hf : f ∈ L.sects)
    {n : ℕ} (hn : 0 < n) (h : ∀ p (v : Abs (some p)), L.LE v f (kCost (some p) n)) :
    ∃ c, L.Nice ((n : KB) • f) c := by
  apply nice_of_finite hl (Submodule.smul_of_tower_mem _ _ hf)
  intro p v
  refine ((h p v).smul (c := (n : KB)) le_rfl).mono ?_
  rw [v.kCost_eq, mul_inv_cancel₀ (v.abs.pos (Nat.cast_ne_zero.mpr hn.ne')).ne']

lemma eventually_scale (E : Curve)
    {B : ℕ} (hb : 0 < B) (hb' : ∀ p : Nat.Primes, ¬ E.Good p → p.val ∣ B)
    (hl : L.Canonical) (hf : f ∈ L.sects)
    (hg : ∀ p, E.Good p → ∀ v : Abs (some p), L.LE v f 1)
    {d : ℕ} (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, ∃ c, L.Nice (((B^m : ℕ) : KB)^d • f) c := by
  obtain ⟨n, -, hn⟩ := hl.bound hf
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Nat.cast_pow]
  refine nice_of_clears hl hf (by positivity) fun p v => ?_
  by_cases hp : E.Good p
  · exact (hg p hp v).mono (one_le_kCost _ (by positivity))
  have e : p.val ^ m ∣ (B ^ m) ^ d :=
    dvd_pow (pow_dvd_pow_of_dvd (hb' p hp) _) hd.ne'
  have he := kCost_mono (some p) (by positivity) e
  rw [kCost_pow, kCost_p] at he
  intro x
  refine (hn v x).trans ((kCost_le ..).trans (le_trans ?_ he))
  exact_mod_cast hm.trans ((Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left p.prop.two_le _))

end

lemma exists_nice' {A : HMat ℕ} {f : E.world.Fn} (hf : f ∈ (E.wLine A).sects) :
    ∃ n : ℕ, 0 < n ∧ ∃ c, (E.wLine A).Nice ((n : KB) • f) c := by
  have hl := E.width_canonical kbI color A
  obtain ⟨n, hn, h⟩ := hl.bound hf
  exact ⟨n, hn, nice_of_clears hl hf hn (fun _ v => h v)⟩

variable (E)

lemma exists_bad_product :
    ∃ B : ℕ, 0 < B ∧ ∀ p : Nat.Primes, p.val ∣ B ↔ ¬ E.Good p := by
  have h : {p | ¬ E.Good p}.Finite := eventually_cofinite.mp E.eventually_good
  refine ⟨∏ p ∈ h.toFinset, p.val, Finset.prod_pos (fun p _ => p.prop.pos), fun p => ?_⟩
  rw [p.prop.prime.dvd_finsetProd_iff]
  simp only [h.mem_toFinset, Set.mem_ofPred_eq]
  have e (q : Nat.Primes) : p.val ∣ q.val ↔ p = q :=
    (Nat.prime_dvd_prime_iff_eq p.prop q.prop).trans Subtype.ext_iff.symm
  simp [e]

lemma sz_good (p) (hp : E.Good p) (v : Abs (some p)) :
    (E.theta KB).LE v (E.sz KB) 1 := by
  have := hp.smooth_V v
  exact (E.theta_modeled v).extend_le (E.sz_mem _)

lemma num_good (d : Coord) (p) (hp : E.Good p) (v : Abs (some p)) :
    (d.deg • E.theta KB).LE v (d.num E KB) 1 := by
  have := hp.smooth_V v
  have h := ((E.theta_modeled v).nsmul _).extend_le (d.num_mem E _)
  rw [Line.base_nsmul, d.extend_num] at h
  exact h

lemma proper_choice : Proper E (normChoice E) := by
  apply Classical.epsilon_spec
  obtain ⟨B, hb, hb'⟩ := exists_bad_product E
  have h p := (hb' p).mpr
  have hl := E.theta_canonical
  have hz := eventually_scale E hb h hl (E.sz_mem KB) (sz_good E) one_pos
  simp only [pow_one] at hz
  have hnum (d : Coord) :=
    eventually_scale E hb h (hl.nsmul _) (d.num_mem E KB) (num_good E d) d.pos
  obtain ⟨m, ⟨c, hz⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ := (hz.and ((hnum .X).and (hnum .Y))).exists
  refine ⟨⟨B^m, max 0 (max c (max x y)), pow_pos hb _, le_max_left ..,
    fun p hp hdiv => (hb' p).mp (p.prop.dvd_of_dvd_pow hdiv) hp⟩, hz.mono ?_, ?_⟩
  · exact le_max_of_le_right (le_max_left ..)
  · rintro (_|_)
    · exact hx.mono (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
    · exact hy.mono (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))

lemma theta_ok : (E.theta KB).Nice (theta E KB) (wallCost E) :=
  (proper_choice E).theta.mono (wallCost_ge _)

/-! ## Coordinate pencils -/

lemma un_ok (d : Coord) (a) :
    (d.deg • E.theta KB).Nice (d.un E a) (labelCost E a) := by
  have hw := wallCost_nonneg E
  have h₀ : (d.deg • E.theta KB).Nice (d.un E none) (3 * wallCost E) := by
    rw [d.un_none]
    exact ((theta_ok E).pow _).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast d.le_three) hw)
  have h₁ : (d.deg • E.theta KB).Nice (d.un E (some 0)) (3 * wallCost E) := by
    rw [d.un_zero]
    exact ((proper_choice E).num d).mono ((wallCost_ge E).trans (by linarith))
  cases a with
  | none => exact h₀.mono (by exact le_add_of_nonneg_right (by positivity))
  | some x =>
    rw [d.un_some, smul_sub, ← mul_smul, labelCost, add_comm 1, ← add_assoc]
    refine (h₁.smul fun v => (v.nat_le _).trans (archLoss_mono _ ?_)).sub (h₀.smul ?_)
    · exact (real_exp _).trans (Real.exp_le_exp.mpr (by linarith [(denom_pos (some x))]))
    · rintro (_|p) v
      · rw [map_mul, v.nat_none, archLoss_none, two_mul, Real.exp_add]
        exact mul_le_mul (real_exp _) ((abs_le_denom x v).trans (real_exp (denom (some x) : ℝ)))
          (v.abs.nonneg _) (Real.exp_pos _).le
      · rw [archLoss_some]
        exact abs_denom_mul x v

variable {i : ℕ}

lemma proj_add : (E.projE i).Additive :=
  E.axisAt_additive ..

lemma line_eq_proj (d : Coord) (hi : color i = .E) :
    E.wLine (d.baseWidth i) = (d.deg • E.theta KB).pull (E.projE i) := by
  rw [Coord.baseWidth, QMat.sq_unitRow, Curve.wLine_nsmul _ (.diagId _), Curve.wLine,
    Curve.width_diagId_singleton, Line.pull_nsmul]
  have e : (((color i).curve E).theta KB).pull (E.axisAt KB (color i) color i) =
      E.axisLine KB color i := by rw [Curve.axisAt_self]; rfl
  rw [hi] at e
  rw [← e]; rfl

lemma form_ok (d : Coord) (a) (hi : color i = .E) :
    (E.wLine (d.baseWidth i)).Nice (d.form E i a) (labelCost E a) := by
  rw [line_eq_proj E d hi, Coord.form]
  have h := un_ok E d a
  refine ⟨Line.comap_mem _ _ h.mem, fun v x => ?_⟩
  rw [(E.theta_canonical.nsmul d.deg).size_pull (proj_add E)]
  exact h.le v _

lemma den_or_num_unit (d : Coord) {p} (hp : E.Good p)
    (v : Abs (some p)) (x : E.X KB (.self KB)) :
    (d.deg • E.theta KB).size v (d.den E KB) x = 1 ∨
    (d.deg • E.theta KB).size v (d.num E KB) x = 1 := by
  have := hp.smooth_V v
  obtain ⟨y, rfl⟩ := ((E.X v.V).mapValue_bijective v.V).2 x
  have hm := (E.theta_modeled v).nsmul d.deg
  rcases d.bpf E y with h|h
  · left
    have e := hm.size_extend (d.den_mem E _) y
    rw [Line.base_nsmul, d.extend_den] at e
    exact e.trans ((v.V_unit _).mp h)
  · right
    have e := hm.size_extend (d.num_mem E _) y
    rw [Line.base_nsmul, d.extend_num] at e
    exact e.trans ((v.V_unit _).mp h)

lemma pencil_unit (d : Coord) (hi : color i = .E)
    {p} (hp : E.Good p) (v : Abs (some p)) (x : E.world (LR.self KB)) :
    ∃ b, (E.wLine (d.baseWidth i)).size v (d.pencil E i b) x = 1 := by
  have h : ∃ b, (d.deg • E.theta KB).size v (d.lin E (basic b)) (E.projE i x) = 1 := by
    rcases den_or_num_unit E d hp v (E.projE i x) with h|h
    · exact ⟨false, h⟩
    · exact ⟨true, by rwa [basic_true, Coord.lin_zero]⟩
  obtain ⟨b, h⟩ := h
  refine ⟨b, ?_⟩
  rw [line_eq_proj E d hi, Coord.pencil, Coord.form,
    (E.theta_canonical.nsmul d.deg).size_pull (proj_add E), Coord.un, Line.size_smul, h,
    Coord.factor, denom_basic, Nat.cast_one, mul_one, mul_one, map_pow,
    (v.nat_unit _).mpr (normScale_good E hp), one_pow]

/-! ## Walls -/

lemma theta_assoc : Associated (theta E KB) (E.sz KB) := by
  rw [theta, Algebra.smul_def]
  apply associated_unit_mul_left
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (normScale_pos E).ne')).map _

lemma theta_field {F : NF} : (theta E KB).Over F :=
  E.over_sz.smul (natCast_mem _ _)

lemma kill_neg (P : E.Point KB) : addOrderOf P • -(E.points KB P) = 0 := by
  rw [smul_neg, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero, neg_zero]

section

variable {a : Color} {v : QRow ℕ} {P : (a.curve E).Point KB} {r s : ℚ}

lemma wall_assoc (D) :
    Associated (wall E a v P r D) (param E a v P ^ k r D) := by
  rw [wall, rowPull, Line.cpull_def, param, ← map_pow, comp_comap]
  refine Associated.trans (associated_unit_mul_left _ _ (Line.canon_isUnit ..)) (Associated.map _ ?_)
  rw [wallSection, Curve.thetaDeck, Line.shift_def]
  exact Associated.trans (associated_unit_mul_left _ _ (Line.shiftFactor_isUnit ..))
    (Associated.map _ (Associated.map (powMonoidHom _) (theta_assoc _)))

lemma wall_zero' : wall E a v P 0 = 1 := by
  funext D
  simp [wall, rowPull, wallSection, Line.cpull_def]

lemma wall_field :
    ∃ F : NF, ∀ᶠ D in divFilter, (wall E a v P r D).Over F := by
  obtain ⟨F, hF⟩ := (a.curve E).exists_over_point (-((a.curve E).points KB P))
  refine ⟨iField ⊔ F, .of_forall fun D => ?_⟩
  have hi : kbI.isSome → iField ≤ iField ⊔ F := fun _ => le_sup_left
  unfold wall rowPull wallSection
  exact ((a.curve E).over_thetaDeck _ (hF.mono le_sup_right) ((theta_field _).pow _)).cpull
    ((a.curve E).over_theta.nsmul _) (E.over_row kbI _ _ hi _) (E.over_width kbI _ hi _) .zero

variable (hv : v.Integral True (fun _ => a) color)
include hv

lemma wall_doubled {n : ℕ} (hn : Even n) : (n • v.sq).Doubled True color := by
  obtain ⟨m, rfl⟩ := hn
  rw [← mul_two, mul_smul]
  exact hv.sq.doubled.nsmul _

variable [CubeLaw]

lemma pull_wall' {B : QMat ℕ ℕ} (hr : 0 ≤ r) (hb : B.Integral True color color) :
    pull (r • v.sq) B (wall E a v P r) =ᶠ[divFilter] wall E a (v*B) P r := by
  filter_upwards [eventually_k_smul hr v.sq] with D he
  have hn := even_k r D
  unfold pull wall rowPull Curve.wLine Curve.widthPull
  rw [← he, (E.ready_row kbI hv hn).cpull_cpull
    (E.ready_lin kbI (wall_doubled hv hn) hb) (E.lin_additive ..).zero_comp,
    E.row_mul kbI hv hb, QMat.sq_mul, width_nsmul_pull]

variable (hp : IsOfFinAddOrder P) (hr : 0 ≤ r)
include hp hr

lemma wall_add' (hs : 0 ≤ s) :
    wall E a v P (r+s) =ᶠ[divFilter] wall E a v P r * wall E a v P s := by
  have hn := hp.addOrderOf_pos
  have hn' := pow_pos hn 2
  filter_upwards [eventually_k_add hr hs, eventually_dvd_k hr hn', eventually_dvd_k hs hn']
    with D he hk hl
  rw [Pi.mul_apply]
  unfold wall rowPull wallSection
  rw [he, pow_add, (a.curve E).thetaDeck_mul hn (kill_neg _ P) hk hl, add_smul, add_smul,
    Curve.wLine_add _ (wall_doubled hv (even_k _ _)).standard]
  exact (E.ready_row kbI hv (even_k _ _)).cpull_mul (E.ready_row kbI hv (even_k _ _)) _ _

lemma deck_wall' {Δ : (a.curve E).Point KB} {t : pt KB ⟶ E.world}
    (ht : IsOfFinAddOrder t)
    (he : t ≫ E.row kbI a color v = (a.curve E).points KB Δ) :
    deck (r • v.sq) t (wall E a v P r) =ᶠ[divFilter] wall E a v (P-Δ) r := by
  let n := addOrderOf t * addOrderOf P
  have hn : 0 < n := mul_pos ht.addOrderOf_pos hp.addOrderOf_pos
  have ht' : n • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right ..)
  have ht'' : n • (t ≫ E.row kbI a color v) = 0 := by
    rw [← (E.row_additive ..).nsmul_comp, ht', (E.row_additive ..).zero_comp]
  have hp' : n • -((a.curve E).points KB P) = 0 := by
    unfold n
    rw [mul_smul, kill_neg, smul_zero]
  filter_upwards [eventually_k_smul hr v.sq, eventually_dvd_k hr
    (show 0 < 2 * n^2 from by positivity)] with D heq hk
  unfold deck wall rowPull wallSection Curve.wLine
  rw [← heq, ← E.row_thetaDeck kbI hn ht' hv hk,
    ← (a.curve E).thetaDeck_add hn ht'' hp' (dvd_of_mul_left_dvd hk), he, map_sub,
    neg_sub, ← sub_eq_add_neg]

lemma wall_nice :
    ∀ᶠ D in divFilter,
      (E.dLine D (r • v.sq)).Nice (wall E a v P r D) (r*wallCost E*D^2) := by
  have hn := hp.addOrderOf_pos
  filter_upwards [eventually_k_smul hr v.sq, eventually_dvd_k hr (pow_pos hn 2),
    eventually_k_real hr] with D he hk hr
  rw [Curve.dLine, ← he, mul_right_comm, ← hr, Curve.wLine]
  have h := E.ready_row kbI hv (even_k r D)
  have hnice := ((theta_ok _).mono (wallCost_le E a)).pow (k r D)
  unfold wall rowPull wallSection Curve.wLine
  refine ⟨h.cpull_mem ((a.curve E).thetaDeck_mem hn (kill_neg _ P) hk hnice.mem), fun w x => ?_⟩
  rw [h.size_cpull ((a.curve E).theta_canonical.nsmul _) (E.row_additive ..),
    (a.curve E).size_thetaDeck hn (kill_neg _ P) hk]
  exact hnice.le w _

lemma wall_ok : Good (r • v.sq) (wall E a v P r) (r*wallCost E) :=
  .of_nice (hv.sq.coeff.rat_smul _) (wall_field E) (wall_nice E hv hp hr)

end

public theorem arithmetic [CubeLaw] [Curve.WidthRank] : Arithmetic where
  good_bake := bake_ok
  exists_nice _ := exists_nice'
  good_pull := pull_ok
  good_deck := deck_ok
  deck_baseMult T := fun ha hs ht => deck_stationary T ha hs ht
  good_wall E := fun h => wall_ok E h
  eventually_wall_small E := fun hv hp hr =>
    (wall_nice E hv hp hr).mono fun _ h _ w => h.small w
  wall_associated E := fun _ _ _ => .of_forall (wall_assoc E)
  wall_zero E := fun _ _ => EventuallyEq.of_eq (wall_zero' E)
  wall_add E := fun h => wall_add' E h
  pull_wall E := fun hv _ => pull_wall' E hv
  deck_wall E := fun hv hp hr ht he => deck_wall' E hv hp hr ht he
  nice_theta := theta_ok
  nice_un d E := un_ok E d
  nice_form d E := form_ok E d
  pencil_good_unit d E := pencil_unit E d

end OAI.NumberTheory.BSD.RADCOM.LitMult
