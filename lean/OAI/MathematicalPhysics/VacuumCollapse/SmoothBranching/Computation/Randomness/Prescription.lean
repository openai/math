module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness.Oracle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness.PrescriptionAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffReal

/-!
# Simultaneous prescription; random scripts

Proofs for `Prescription` ("Prescribing the limiting readings" and "Joint randomness
and the rate of approach"). These arguments live entirely on the numerical side of
the construction: we have to do it all using only two sufficiently fast sequences.
In the random setting the lower and upper endpoint calculation, including slowdown,
is done before applying Solovay comparison (`RandomTheory`). That way the same argument
handles any approximation chosen for each Ω.

For the liminf/limsup problem we use the candidate-and-print procedure of the paper.
Slight simplification to handle coincident endpoints as well: print short cells,
testing both sides jointly. The cells also supply the finite batches within which to
consider the tests. In detail:

* `CE.certificates`: jump-c.e. iff (here only need implies) “some unrefuted candidate”.
* `Leo.finite_tests`: a c.e. test admitting q if no early unrefuted candidate
  proves the target bigger.
* `CE.schedule`: fairly schedule all outputs, in batches tending to infinity.
* `endpoint_sequence`: print those cells allowed at their batch by both tests.
  Cells containing either endpoint always pass; no need a separating rational or
  the limit lemma for the coincident case.

To allow plain computable rather than fast sequences during the prescription,
`FastSeq.slowdown` handles pacing. All firmware choices here work before the
spacetime theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness

set_option autoImplicit false

public section

section
open scoped Ana.EffTactic Orac

open Filter Set Encodable
open scoped Topology Asymptotics

variable {α : Type} [Primcodable α] {o : Oracle}

private theorem stages (o : Oracle) :
    ∃ j : ℕ → Oracle, Comp o (Function.uncurry j) ∧
      ∀ k, ∀ᶠ n in atTop, answers (j n) k = answers (jump o) k := by
  classical
  have c : CE o (fun i : ℕ => W o i.unpair.1 i.unpair.2) := by orac
  obtain ⟨p, cp, h, m⟩ := c.normal
  let j : ℕ → Oracle := fun n i => if p (i, answers o n) then 1 else 0
  have lim (i) : ∀ᶠ n in atTop, j n i = jump o i := by
    unfold j jump
    by_cases w : W o i.unpair.1 i.unpair.2
    · obtain ⟨n, hn⟩ := (h i).mp w
      filter_upwards [eventually_ge_atTop n] with l hl
      rw [ite_eq_left (m i hl hn), ite_eq_left w]
    · exact Eventually.of_forall fun n => by
        rw [ite_eq_right (fun z => w ((h i).mpr ⟨_, z⟩)), ite_eq_right w]
  refine ⟨j, by unfold j; orac [cp], fun k => ?_⟩
  unfold answers
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih, lim k] with n hn hnk
    simp [List.range_succ, hn, hnk]

theorem CE.certificates {p : α → Prop} (hp : CE (Randomness.jump o) p) :
    ∃ reject : α → ℕ → Prop, CE o (Function.uncurry reject) ∧
      ∀ a, p a ↔ ∃ w, ¬reject a w := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨j, cj, hj⟩ := stages o
  refine ⟨fun a w => ∃ n ≥ w.unpair.2, ¬r (a, answers (j n) w.unpair.1),
    by unfold answers; orac [cj, hr], fun a => ?_⟩
  simp only [h, not_exists, not_and, not_not]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨s, hs⟩ := eventually_atTop.mp (hj k)
    refine ⟨Nat.pair k s, ?_⟩
    simp only [Nat.unpair_pair]
    exact fun n hn => (hs n hn).symm ▸ hk
  · rintro ⟨w, hw⟩
    obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop w.unpair.2).and (hj w.unpair.1)).exists
    exact ⟨_, he ▸ hw n hn⟩

/-- Finite batches of tests on rational proposals q. Every q ≥ x passes, and every
zone q ≤ r < x is eventually excluded. -/
theorem Leo.finite_tests {x : ℝ} (hx : Leo (Randomness.jump o) (fun _ : Unit => x)) :
    ∃ T : ℕ → ℚ → Prop, CE o (Function.uncurry T) ∧
      (∀ n (q : ℚ), x ≤ q → T n q) ∧
      (∀ r : ℝ, r < x → ∀ᶠ n in atTop, ∀ q, T n q → r < q) := by
  have cut : CE (Randomness.jump o) (fun q : ℚ => (q : ℝ) < x) := by orac [hx]
  obtain ⟨rej, crej, h⟩ := cut.certificates
  let c := fun i : ℕ => (decode i).getD ((0 : ℚ), (0 : ℕ))
  refine ⟨fun n q => ∀ i < n, rej (c i).1 (c i).2 ∨ (c i).1 < q,
    by unfold c; orac [crej], ?_, ?_⟩
  · intro n q hq i _
    exact or_iff_not_imp_left.mpr fun hr =>
      Rat.cast_lt.mp (lt_of_lt_of_le ((h _).mpr ⟨_, hr⟩) hq)
  · intro r hr
    obtain ⟨s, hrs, hs⟩ := exists_rat_btwn hr
    obtain ⟨w, hw⟩ := (h s).mp hs
    filter_upwards [eventually_gt_atTop (encode (s, w))] with n hn
    intro q ht
    have k := ht _ hn
    simp only [c, encodek, Option.getD_some] at k
    exact hrs.trans (Rat.cast_lt.mpr (k.resolve_left hw))

/-- Schedule all outputs from finite, nonempty c.e. batches. -/
theorem CE.schedule {A : ℕ → α → Prop} (hA : CE o (Function.uncurry A))
    (h : ∀ n, ∃ a, A n a) (hf : ∀ n, Set.Finite {a | A n a}) :
    ∃ s : ℕ → ℕ × α, Comp o s ∧
      (∀ t : ℕ × α, A t.1 t.2 ↔ ∃ n, s n = t) ∧
      Tendsto (fun n => (s n).1) atTop atTop := by
  classical
  obtain ⟨e, ce, he⟩ := CE.enum_iff.mp hA
  obtain ⟨b, cb, hb⟩ := hA.choose h
  -- Print fresh outputs from e; by default print from batch n itself.
  let s (n) := if ∀ i < n, e i ≠ e n then (e n).getD (n, b n) else (n, b n)
  have alt n : s n = (n, b n) ∨
      (e n = some (s n) ∧ ∀ i < n, e i ≠ some (s n)) := by
    unfold s
    split
    · rename_i k
      rcases h : e n with _|t
      · left; rfl
      · right; exact ⟨rfl, h ▸ k⟩
    · left; rfl
  have valid n : A (s n).1 (s n).2 := by
    rcases alt n with k | ⟨k, -⟩
    · rw [k]; exact hb n
    · exact (he _).mpr ⟨_, k⟩
  refine ⟨s, by unfold s; orac [ce, cb], fun t => ⟨?_, ?_⟩, tendsto_atTop.mpr ?_⟩
  · intro ht
    have ex := (he t).mp ht
    refine ⟨Nat.find ex, ?_⟩
    unfold s
    rw [Nat.find_spec ex, ite_eq_left (fun _ hlt => Nat.find_min ex hlt)]
    rfl
  · rintro ⟨n, rfl⟩; exact valid n
  · intro m
    have avoids : ∀ᶠ n in atTop, ∀ k ∈ Iio m, ∀ a ∈ {a | A k a}, s n ≠ (k, a) := by
      refine (eventually_all_finite (finite_Iio _)).mpr fun k _ =>
        (eventually_all_finite (hf k)).mpr fun a ha => ?_
      obtain ⟨i, hi⟩ := (he (k, a)).mp ha
      filter_upwards [eventually_gt_atTop i, eventually_gt_atTop k] with n hi' hk
      intro eq
      rcases eq ▸ alt n with z | ⟨-, z⟩
      · exact hk.ne (congrArg Prod.fst z)
      · exact z i hi' hi
    filter_upwards [avoids] with n hn
    exact not_lt.mp (fun k => hn _ k _ (valid n) rfl)

private def edge (m k : ℕ) : ℚ := k / ((m : ℚ)+1)

private theorem edge_add (m k : ℕ) :
    (edge m (k+1) : ℝ) = edge m k + 1 / ((m : ℝ)+1) := by
  simp [edge, add_div]

private theorem edge_bounds {m k : ℕ} (h : m+1 ≤ k) (h' : k ≤ 3*(m+1)) :
    edge m k ∈ Icc 1 3 := by
  have hp : (0 : ℚ) < m+1 := by positivity
  constructor
  · rw [edge, le_div_iff₀ hp, one_mul]
    exact_mod_cast h
  · rw [edge, div_le_iff₀ hp]
    exact_mod_cast h'

private theorem in_cell {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 3) (m : ℕ) :
    ∃ k, m+1 ≤ k ∧ k ≤ 3*(m+1) ∧ (edge m k : ℝ) ≤ x ∧ x ≤ edge m (k+1) := by
  have hp : (0 : ℝ) < m+1 := by positivity
  have hx0 := le_trans zero_le_one hx
  have h := Nat.floor_le (mul_nonneg hx0 hp.le)
  refine ⟨⌊x * (m+1)⌋₊, Nat.le_floor ?_, ?_, ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_right hx hp.le
  · exact_mod_cast h.trans (mul_le_mul_of_nonneg_right hx' hp.le)
  · simpa [edge, div_le_iff₀ hp]
  · simpa [edge, le_div_iff₀ hp] using (Nat.lt_floor_add_one (x * (m+1))).le

/-- Liminf/limsup prescription by a single computable sequence. -/
theorem endpoint_sequence {u v : ℝ} (hu : Leo (jump o) (fun _ : Unit => u))
    (hv : Upper (jump o) (fun _ : Unit => v)) (h1 : 1 ≤ u) (huv : u ≤ v) (h2 : v ≤ 3) :
    ∃ b : ℕ → ℚ, Comp o b ∧ (∀ n, b n ∈ Icc 1 3) ∧
      liminf (fun n => (b n : ℝ)) atTop = u ∧ limsup (fun n => (b n : ℝ)) atTop = v := by
  obtain ⟨L, cL, l, l'⟩ := hu.finite_tests
  obtain ⟨R, cR, r, r'⟩ := hv.neg.finite_tests
  -- Cell k at batch m passes both tests.
  let A (m k : ℕ) := m+1 ≤ k ∧ k ≤ 3*(m+1) ∧
    L m (edge m (k+1)) ∧ R m (-edge m k)
  have cA : CE o (Function.uncurry A) := by unfold A edge; orac [cL, cR]
  have cover (x : ℝ) (h : u ≤ x) (h' : x ≤ v) (m : ℕ) :
      ∃ k, A m k ∧ (edge m k : ℝ) ≤ x ∧ x ≤ edge m (k+1) := by
    obtain ⟨k, hk, hk', hl, hr⟩ := in_cell (h1.trans h) (h'.trans h2) m
    exact ⟨k, ⟨hk, hk', l _ _ (h.trans hr), r _ _ (by simpa using hl.trans h')⟩, hl, hr⟩
  obtain ⟨s, cs, hs, grows⟩ := cA.schedule
    (fun m => (cover u le_rfl huv m).imp fun _ h => h.1)
    (fun m => (finite_Iic _).subset (fun _ h => (show A m _ from h).2.1))
  have passes n : A (s n).1 (s n).2 := (hs (s n)).mpr ⟨n, rfl⟩
  let b n := edge (s n).1 (s n).2
  let z n : ℝ := b n
  have bd n : b n ∈ Icc 1 3 := edge_bounds (passes n).1 (passes n).2.1
  have below : atTop.IsBoundedUnder (· ≥ ·) z :=
    ⟨(1 : ℚ), eventually_map.mpr (Eventually.of_forall fun n => Rat.cast_le.mpr (bd n).1)⟩
  have above : atTop.IsBoundedUnder (· ≤ ·) z :=
    ⟨(3 : ℚ), eventually_map.mpr (Eventually.of_forall fun n => Rat.cast_le.mpr (bd n).2)⟩
  have δ : Tendsto (fun m : ℕ => 1 / ((m : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- Every x is attained along a subsequence (only endpoints needed).
  have attain x (h : u ≤ x) (h' : x ≤ v) :
      ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧ Tendsto (z ∘ t) atTop (𝓝 x) := by
    choose k hk hl hr using cover x h h'
    choose t ht using fun m => (hs (m, k m)).mp (hk m)
    have left : Function.LeftInverse (fun n => (s n).1) t := fun n => congrArg Prod.fst (ht n)
    refine ⟨t, by simpa [Nat.cofinite_eq_atTop] using left.injective.tendsto_cofinite, ?_⟩
    have low : Tendsto (fun m : ℕ => x - 1 / ((m : ℝ)+1)) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub δ
    simp only [Function.comp_def, z, b, ht]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun m => sub_le_iff_le_add.mpr (by rw [← edge_add]; exact hr m)) hl
  refine ⟨b, by unfold b edge; orac [cs], bd, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨_, t, lim⟩ := attain u le_rfl huv
    exact liminf_le_of_le below fun _ hx => ge_of_tendsto lim (t.eventually hx)
  · refine (le_liminf_iff above.isCoboundedUnder_ge below).mpr fun x hx => ?_
    obtain ⟨y, hxy, hy⟩ := exists_between hx
    filter_upwards [grows.eventually (l' y hy),
      grows.eventually (δ.eventually (gt_mem_nhds (sub_pos.mpr hxy)))] with n hn δn
    have this := hn _ (passes n).2.2.1
    rw [edge_add] at this
    exact (lt_sub_iff_add_lt'.mpr (lt_sub_iff_add_lt.mp δn)).trans (sub_lt_iff_lt_add.mpr this)
  · refine (limsup_le_iff below.isCoboundedUnder_le above).mpr fun x hx => ?_
    filter_upwards [grows.eventually (r' (-x) (neg_lt_neg hx))] with n hn
    simpa [z, b] using hn _ (passes n).2.2.2
  · obtain ⟨_, t, lim⟩ := attain v huv le_rfl
    exact le_limsup_of_le above fun _ hx => le_of_tendsto lim (t.eventually hx)

/-! ## Scripts -/

lemma LeftCE.leo {x : ℝ} (hx : LeftCE o x) : Leo o (fun _ : Unit => x) := by
  obtain ⟨p, cp, hp, lim⟩ := hx
  have m : Monotone (fun n => (p n : ℝ)) := fun _ _ h => Rat.cast_le.mpr (hp h)
  exact Leo.of_limit (u := fun _ n => (p n : ℝ)) (by orac [cp])
    (fun _ => m.ge_of_tendsto lim) fun _ => lim

lemma RightCE.upper {x : ℝ} (hx : RightCE o x) : Upper o (fun _ : Unit => x) := by
  obtain ⟨p, cp, hp, lim⟩ := hx
  have m : Antitone (fun n => (p n : ℝ)) := fun _ _ h => Rat.cast_le.mpr (hp h)
  exact Upper.of_limit (u := fun _ n => (p n : ℝ)) (by orac [cp])
    (fun _ => m.le_of_tendsto lim) fun _ => lim

lemma log_two_comp : RealComp o (fun _ : Unit => Real.log 2) := by
  obtain ⟨lo, hi⟩ := (Ana.eff_real_iff_cuts (Real.log 2)).mp
    (by effective; exact fun _ => two_ne_zero)
  exact ⟨(CE.of_repred lo).comp_primrec .snd, (CE.of_repred hi).comp_primrec .snd⟩

open Firmware

lemma C_comp (f : Firmware) : RealComp o (fun _ : Unit => f.C) := by
  unfold C gamma period d
  orac [log_two_comp (o := o)]

lemma Comp.presented {a : ℕ → ℚ} (ha : Comp 0 a) : FastSeq.Presented a := by
  refine ⟨fun n => (a n).num.toNat, fun n => (-(a n).num).toNat, fun n => (a n).den,
    computable_iff.mpr (by orac [ha]), computable_iff.mpr (by orac [ha]),
    computable_iff.mpr (by orac [ha]), fun n => ?_⟩
  have e (z : ℤ) : (z.toNat : ℚ) - (-z).toNat = z := by
    exact_mod_cast Int.toNat_sub_toNat_neg z
  rw [e, Rat.num_div_den]

variable {f : Firmware} {Jval u v : ℝ}

private theorem tangent (h : f.Valid)
    (hj : Jval ∈ IJ f) {p : ℕ → ℚ} (cp : Comp 0 p)
    (hp : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 Jval)) :
    ∃ (a : ℕ → ℚ) (x : ℝ), Comp 0 a ∧ (∀ n, a n ∈ Icc f.lo f.hi) ∧
      Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x) ∧ f.j x = Jval ∧
      (Monotone p → Monotone a) := by
  let g (y : ℝ) := 1 - (1 - y * f.d) / f.κ
  let gq (y : ℚ) := 1 - (1 - y * (2 - f.κ)) / f.κ
  have lift (y : ℚ) : (gq y : ℝ) = g y := by simp [gq, g, d]
  have inv (y : ℝ) : f.j (g y) = y := by
    have hk : (f.κ : ℝ) ≠ 0 := by exact_mod_cast h.κ_pos.ne'
    simp [g, j, hk, h.d_pos.ne']
  let a n := min f.hi (max f.lo (gq (p n)))
  refine ⟨a, g Jval, by unfold a gq; orac [cp], fun _ =>
    ⟨le_min h.width.le (le_max_left ..), min_le_left ..⟩, ?_, inv _, ?_⟩
  · have ct : Continuous g := by unfold g; fun_prop
    have lo : f.lo ≤ g Jval := (j_strictMono h).le_iff_le.mp (by rw [inv]; exact hj.1.le)
    have hi : g Jval ≤ f.hi := (j_strictMono h).le_iff_le.mp (by rw [inv]; exact hj.2.le)
    have clip : Continuous (fun y => min (f.hi : ℝ) (max f.lo (g y))) :=
      continuous_const.min (continuous_const.max ct)
    simpa [Function.comp_def, max_eq_right lo, min_eq_right hi, a, lift]
      using (clip.tendsto _).comp hp
  · intro m i k hik
    refine min_le_min le_rfl (max_le_max le_rfl ?_)
    rw [← Rat.cast_le (K := ℝ), lift, lift, ← (j_strictMono h).le_iff_le, inv, inv,
      Rat.cast_le]
    exact m hik

private theorem pace {g : ℕ → ℕ} (hm : Monotone g) (hs : Function.Surjective g) :
    map g atTop = atTop := by
  refine le_antisymm (hm.tendsto_atTop_atTop fun n => (hs n).imp fun _ h => h.ge) ?_
  intro p hp
  obtain ⟨n, hn⟩ := eventually_atTop.mp (eventually_map.mp hp)
  filter_upwards [eventually_gt_atTop (g n)] with i hi
  obtain ⟨j, rfl⟩ := hs i
  exact hn j (not_lt.mp fun h => hi.not_ge (hm h.le))

/-- Slightly strengthened form of prescription, using monotone approximations
when supplied. -/
theorem script (h : f.Valid)
    (hj : Jval ∈ IJ f) {p : ℕ → ℚ} (cp : Comp 0 p)
    (hp : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 Jval))
    (h₁ : f.C ≤ u) (huv : u ≤ v) (h₂ : v ≤ 3 * f.C)
    (hu : Leo (jump 0) (fun _ : Unit => u)) (hv : Upper (jump 0) (fun _ : Unit => v)) :
    ∃ s, f.Allows s ∧ Comp 0 s.a ∧ Comp 0 s.b ∧ FastSeq s.a ∧ FastSeq s.b ∧
      f.J s = Jval ∧ f.vLo s = u ∧ f.vHi s = v ∧ (Monotone p → Monotone s.a) := by
  obtain ⟨a, x, ca, ba, la, jx, ma⟩ := tangent h hj cp hp
  have hc := h.C_pos
  have ci := (C_comp (o := jump 0) f).inv (fun _ => hc.ne')
  have pos (_ : Unit) := inv_nonneg.mpr hc.le
  obtain ⟨b, cb, bb, lo, hi⟩ := endpoint_sequence (u := u * f.C⁻¹) (v := v * f.C⁻¹)
    (hu.mul ci pos) (hv.mul ci pos)
    (by rwa [← div_eq_mul_inv, one_le_div hc]) (mul_le_mul_of_nonneg_right huv (pos ()))
    (by rwa [← div_eq_mul_inv, div_le_iff₀ hc])
  obtain ⟨g, cg, mg, sg, fa, fb⟩ := FastSeq.slowdown ca.presented cb.presented
  have pace_eq := pace mg sg
  have tg : Tendsto g atTop atTop := pace_eq.le
  have cg' := computable_iff.mp cg
  refine ⟨⟨a ∘ g, b ∘ g, x⟩, ⟨fun _ => ba _, fun _ => bb _, la.comp tg⟩,
    ca.comp cg', cb.comp cg', fa, fb, jx, ?_, ?_, fun m => (ma m).comp mg⟩
  · change f.C * liminf ((fun n => (b n : ℝ)) ∘ g) atTop = _
    rw [liminf_comp, pace_eq, lo, mul_comm u, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · change f.C * limsup ((fun n => (b n : ℝ)) ∘ g) atTop = _
    rw [limsup_comp, pace_eq, hi, mul_comm v, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

theorem simultaneous_prescription (h : f.Valid) (t : Targets f Jval u v) :
    ∃ s, f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b ∧
      f.J s = Jval ∧ f.vLo s = u ∧ f.vHi s = v := by
  obtain ⟨p, cp, hp⟩ := t.lim
  obtain ⟨s, hs, _, _, fa, fb, hj, lo, hi, _⟩ := script h t.J_mem (computable_iff.mp cp) hp
    t.u_mem.1.le t.order t.v_mem.2.le t.left.leo t.right.upper
  exact ⟨s, hs, fa, fb, hj, lo, hi⟩

/-! ## Converse on cluster endpoints -/

section
variable {a z : ℚ} {r : ℕ → ℚ} {k : ℝ}

private lemma bounds (h : ∀ i, r i ∈ Icc a z) :
    atTop.IsBoundedUnder (· ≥ ·) (fun i => (r i : ℝ)) ∧
    atTop.IsBoundedUnder (· ≤ ·) (fun i => (r i : ℝ)) :=
  ⟨⟨_, eventually_map.mpr (Eventually.of_forall fun i => Rat.cast_le.mpr (h i).1)⟩,
   ⟨_, eventually_map.mpr (Eventually.of_forall fun i => Rat.cast_le.mpr (h i).2)⟩⟩

private theorem tail_ok (h : ∀ i, r i ∈ Icc a z) (cb : Comp 0 r) (pos : 0 ≤ k)
    (ck : RealComp (jump 0) (fun _ : Unit => k)) :
    let b n := (r n : ℝ)
    let v := fun n : ℕ => k * ⨅ i : Ici n, b i
    RealComp (jump 0) v ∧ Monotone v ∧ Tendsto v atTop (𝓝 (k * liminf b atTop)) := by
  intro b v
  let t (n : ℕ) := ⨅ i : Ici n, b i
  have bd i := Rat.cast_le (K := ℝ) |>.mpr (h i).1
  have lo (n : ℕ) : BddBelow (range (fun i : Ici n => b i)) :=
    ⟨_, by rintro _ ⟨i, rfl⟩; exact bd i⟩
  obtain ⟨below, above⟩ := bounds h
  have lower {n i} (hi : n ≤ i) : t n ≤ b i := ciInf_le (lo n) ⟨i, hi⟩
  have upper : Upper 0 t := by
    -- A strict upper bound is witnessed by some term.
    simp only [Upper, t, ciInf_lt_iff (lo _), b, Rat.cast_lt, Subtype.exists, mem_Ici,
      exists_prop]
    orac [cb]
  have lim : Tendsto t atTop (𝓝 (liminf b atTop)) := by
    refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun n => ?_⟩
    · obtain ⟨y, hxy, hy⟩ := exists_between hx
      obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hy below)
      filter_upwards [eventually_ge_atTop m] with n hn
      exact hxy.trans_le (le_ciInf fun i => (hm i (hn.trans i.2)).le)
    · exact lt_of_le_of_lt (le_liminf_of_le above.isCoboundedUnder_ge
        (eventually_atTop.mpr ⟨n, fun _ hi => lower hi⟩)) hx
  have const : RealComp (jump 0) (fun _ : ℕ => k) := by orac [ck]
  exact ⟨const.mul upper.jump, fun _ _ k => mul_le_mul_of_nonneg_left
    (le_ciInf fun i => lower (k.trans i.2)) pos, lim.const_mul _⟩

theorem endpoints_ce [RandomTheory] (h : ∀ i, r i ∈ Icc a z) (c : Computable r)
    (pos : 0 ≤ k) (ck : RealComp (jump 0) (fun _ : Unit => k)) :
    LeftCE (jump 0) (k * liminf (fun n => (r n : ℝ)) atTop) ∧
    RightCE (jump 0) (k * limsup (fun n => (r n : ℝ)) atTop) := by
  have cb := computable_iff.mp c
  constructor
  · obtain ⟨comp, mono, lim⟩ := tail_ok h cb pos ck
    exact RandomTheory.left_limit comp mono lim
  · obtain ⟨below, above⟩ := bounds h
    have anti : Antitone (fun x : ℝ => -x) := fun _ _ => neg_le_neg
    have eq := anti.map_limsup_of_continuousAt _ continuous_neg.continuousAt
      above below.isCoboundedUnder_le
    obtain ⟨comp, mono, lim⟩ := tail_ok (r := fun n => -r n)
      (fun i => ⟨neg_le_neg (h i).2, neg_le_neg (h i).1⟩) (by orac [cb]) pos ck
    obtain ⟨p, cp, mp, t⟩ := RandomTheory.left_limit comp mono lim
    simp only [Function.comp_def] at eq
    exact ⟨fun n => -p n, by orac [cp], fun _ _ h => neg_le_neg (mp h),
      by simpa only [Rat.cast_neg, ← eq, mul_neg, neg_neg] using t.neg⟩

end

/-! ## Rates for random scripts -/

variable {s : Script}

private lemma vTail_ok (h : f.Valid) (hs : f.Allows s) (cb : Comp 0 s.b) :
    RealComp (jump 0) (f.vTail s) ∧ Monotone (f.vTail s) ∧
      Tendsto (f.vTail s) atTop (𝓝 (f.vLo s)) :=
  tail_ok hs.b_bound cb h.C_pos.le (C_comp f)

variable [RandomTheory]

private theorem slow (X : ΩSetting o) {a : ℝ} (ha : 0 < a) :
    Obs.SlowOffset (fun n => a * X.err n) := by
  have c : Comp o Obs.overhead := by
    rw [show Obs.overhead = _ from funext Obs.overhead_eq]
    orac
  have grows (n) : n ≤ Obs.overhead n := by
    rw [Obs.overhead_eq]
    have h : n ≤ n^2 := Nat.le_self_pow (by decide) _
    exact ((h.trans Nat.lt_two_pow_self.le).trans Nat.lt_two_pow_self.le).trans
      Nat.lt_two_pow_self.le
  have shift := RandomTheory.err_shift X Obs.overhead c grows
  have const : (fun _ : ℕ => a) ~[atTop] (fun _ => a) := .refl
  exact ⟨Eventually.of_forall fun n => mul_pos ha (RandomTheory.err_pos X n),
    fun _ _ k => mul_le_mul_of_nonneg_left (X.err_antitone k) ha.le,
    (RandomTheory.err_slow X).const_mul_right ha.ne',
    const.mul shift⟩

theorem v_offsets (h : f.Valid) (hs : f.Allows s) (cb : Comp 0 s.b)
    {X : ΩSetting (jump 0)} {c a : ℝ} (ha : Rescale (jump 0) c a)
    (hx : f.vLo s = c + a * X.omega) :
    f.VOffsets s (fun n => a * X.err n) := by
  obtain ⟨ct, mt, ht⟩ := vTail_ok h hs cb
  refine ⟨slow X ha.pos, ?_⟩
  rw [hx] at ht ⊢
  exact RandomTheory.err_compare X ha _ ct mt ht

theorem j_offsets (h : f.Valid) (hs : f.Allows s) (ca : Comp 0 s.a) (ma : Monotone s.a)
    {X : ΩSetting 0} {c a : ℝ} (ha : Rescale 0 c a)
    (hx : f.J s = c + a * X.omega) :
    f.JOffsets s (fun n => a * X.err n) := by
  refine ⟨slow X ha.pos, ?_⟩
  rw [hx]
  refine RandomTheory.err_compare X ha (fun n => f.j (s.a n)) ?_ ?_ ?_
  · unfold j d; orac [ca]
  · exact fun _ _ k => (j_strictMono h).monotone (Rat.cast_le.mpr (ma k))
  · rw [← hx]
    have cont : Continuous f.j := by unfold j; fun_prop
    exact (cont.tendsto _).comp hs.lim_a

theorem affine_script (h : f.Valid)
    {c₁ C₁ c₂ C₂ v : ℝ} (X : ΩSetting 0) (Y : ΩSetting (jump 0))
    (ha : Rescale 0 c₁ C₁) (hb : Rescale (jump 0) c₂ C₂)
    (hj : c₁ + C₁ * X.omega ∈ IJ f) (hu : c₂ + C₂ * Y.omega ∈ IV f)
    (hv : v ∈ IV f) (hle : c₂ + C₂ * Y.omega ≤ v) (right : RightCE (jump 0) v) :
    ∃ s, f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b ∧ f.vHi s = v ∧
      AffineScript f c₁ C₁ c₂ C₂ X Y s := by
  obtain ⟨p, cp, mp, hp⟩ := RandomTheory.affine_left X ha
  have left := RandomTheory.affine_left Y hb
  obtain ⟨s, hs, ca, cb, fa, fb, jx, lo, hi, ma⟩ :=
    script h hj cp hp hu.1.le hle hv.2.le left.leo right.upper
  refine ⟨s, hs, fa, fb, hi, jx, lo, ?_, ?_, ?_, ?_⟩
  · rw [jx, lo]
    exact RandomTheory.two_random X Y ha hb
  · rw [jx, lo, hi]
    exact ⟨hj, hu, hv, hle, ⟨p, computable_iff.mpr cp, hp⟩, left, right⟩
  · intro X' e
    exact j_offsets h hs ca (ma mp) ha (by rw [e, jx])
  · intro Y' e
    exact v_offsets h hs cb hb (by rw [e, lo])

private theorem fit (o : Oracle) {x y : ℝ} (h : x < y) :
    ∃ c a : ℚ, 0 < a ∧ ∀ X : ΩSetting o, (c : ℝ) + a * X.omega ∈ Ioo x y := by
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn h
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_pos.mpr hc')
  refine ⟨c, a, by exact_mod_cast ha, fun X => ?_⟩
  obtain ⟨lo, hi⟩ := RandomTheory.omega_mem X
  exact ⟨hc.trans_le (le_add_of_nonneg_right (mul_nonneg ha.le lo)),
    lt_sub_iff_add_lt'.mp ((mul_le_of_le_one_right ha.le hi).trans_lt ha')⟩

omit [RandomTheory] in
lemma Rescale.rational (c : ℚ) {a : ℚ} (ha : 0 < a) : Rescale o c a :=
  ⟨by orac, by orac, Rat.cast_pos.mpr ha⟩

theorem random_scripts (h : f.Valid) :
    ∃ c₁ C₁ c₂ C₂ : ℚ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (X : ΩSetting 0) (Y : ΩSetting (jump 0)),
        ∃ s, f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b ∧
          RandomScript f c₁ C₁ c₂ C₂ X Y s := by
  obtain ⟨v, vlo, vhi⟩ := exists_rat_btwn
    (show 1.5 * f.C < 1.75 * f.C by linarith only [h.C_pos])
  have v₁ : f.C < v := by linarith only [h.C_pos, vlo]
  have v₂ : (v : ℝ) < 3 * f.C := by linarith only [h.C_pos, vhi]
  obtain ⟨c, a, ha, fit₁⟩ := fit 0 (IJ_width h)
  obtain ⟨d, b, hb, fit₂⟩ := fit (jump 0) vlo
  refine ⟨c, a, d, b, ha, hb, fun X Y => ?_⟩
  obtain ⟨lo, hi⟩ := fit₂ Y
  have lt : f.C < 1.5 * f.C := by linarith only [h.C_pos]
  obtain ⟨s, hs, fa, fb, hv, script⟩ := affine_script h X Y (.rational c ha)
    (.rational d hb) (fit₁ X) ⟨lt.trans lo, hi.trans v₂⟩ ⟨v₁, v₂⟩ hi.le (.rational _ _)
  refine ⟨s, hs, fa, fb, script, ?_⟩
  rw [script.vLo_eq, hv]
  exact ⟨lo, vhi⟩

theorem makePrescription : Prescription where
  computable_C f _ := C_comp f
  endpoints h hs cb := endpoints_ce hs.b_bound cb h.C_pos.le (C_comp _)
  prescribe h _ _ _ t := simultaneous_prescription h t
  affine := affine_script
  random := random_scripts

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Computation.Randomness.makePrescription

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness
