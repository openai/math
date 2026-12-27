module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Crest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Billow

/-!
# The invariant multiplier and compensatory descent
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

variable {Φ : Sea p ≃+* ℂ} {J : Subgroup (Zephyr p)} {D : ℕ} {m : Sea p}
variable {A : Loom J D m} {n j c c' : ℕ}

open Weave

namespace Loom

/-- A cocycle agreeing with the divided log on each stabilizer. -/
structure Ladder (A : Loom J D m) (b : Cord J (A.I j) n) : Prop where
  lace : Lace false b
  stab (g : J) (i) (hg : g • i = i) :
    b g i = salt n (splice (D * p.val ^ j) g)

variable (A : Loom J D m)

lemma stab_le (g : J) (i : A.I j) (hg : g • i = i) :
    ‖splice (D * p.val ^ j) g.val‖ ≤ 1 := by
  have : NeZero D := ⟨A.ne⟩
  exact splice_le _ (dvd_mul_of_dvd_left A.dvd _) (A.cyclo hg)

include A in
lemma base_le (g : J) : ‖splice D g.val‖ ≤ 1 := by
  let := A.bottom.some
  simpa using A.stab_le g (default : A.I 0) (Subsingleton.elim _ _)

lemma exists_ladder (j n : ℕ) : ∃ b : Cord J (A.I j) n, A.Ladder b := by
  obtain ⟨o,s,ho,hs⟩ := exists_thread J (A.I j)
  let r (g : J) i := (s i)⁻¹ * g * s (g⁻¹ • i)
  let L := D * p.val ^ j
  have bound (g : J) (i) : ‖splice L (r g i).val‖ ≤ 1 := by
    apply A.stab_le _ (o i)
    simp only [r, mul_smul]
    rw [← ho g⁻¹ i, hs, smul_inv_smul, ho, inv_smul_eq_iff, hs]

  let b : Cord J (A.I j) n := fun g i => salt n (splice L (r g i).val)
  have stab (g : J) i (hg : g • i = i) : b g i = salt n (splice L g) := by
    simp only [b, r, inv_smul_eq_iff.mpr hg.symm, Subgroup.coe_mul, Subgroup.coe_inv,
      splice_conj]
  refine ⟨b, ⟨?_, ?_⟩, stab⟩
  · intro g h
    funext i
    have eq : r (g*h) i = r g i * r h (g⁻¹ • i) := by simp [r, mul_assoc, mul_smul]
    simp only [Pi.add_apply, wind, turn_false, b, eq, Subgroup.coe_mul, splice_mul]
    rw [salt_add (bound ..) (bound ..)]
    congr 1
    exact (smul_salt g.val _).symm
  · filter_upwards [eventually_all.mpr A.near, mist_res J] with g hg e
    funext i
    rw [stab g i (hg i), splice, e, ell_one, zero_div, salt_zero]

    rfl

variable {A}

lemma Ladder.lower {b : Cord J (A.I j) n} {b' : Cord J (A.I (j+1)) n}
    (hb : A.Ladder b) (hb' : A.Ladder b') :
    Dye false (p.val • b') (reach A.lower b) := by
  refine dye_of_stab (hb'.lace.nsmul _) (hb.lace.reach A.lower_smul) fun i => ?_
  refine ⟨0, fun g hg => ?_⟩
  have h : g • A.lower i = A.lower i := by rw [← A.lower_smul, hg]
  rw [reach, hb.stab _ _ h, Pi.smul_apply, Pi.smul_apply, hb'.stab _ _ hg, nsmul_eq_mul,
    ← salt_mul_natCast _ (A.stab_le _ _ hg)]
  have ep : p.val * splice (D * p.val ^ (j+1)) g.val = splice (D * p.val ^ j) g.val := by
    rw [splice, splice, pow_succ, ← mul_assoc, Nat.cast_mul _ p.val,
      ← div_div, mul_div_cancel₀ _ (NeZero.ne _)]
  rw [ep, sub_self, turn_false, smul_zero, sub_self]

variable {t : A.I j → Sea p}

lemma Key.raise (ht : A.Key t) :
    ∃ t' : A.I (j+1) → Sea p, A.Key t' ∧ ∀ i, t' i ^ p.val = t (A.lower i) := by
  obtain ⟨o,s,ho,hs⟩ := exists_thread J (A.I (j+1))
  choose x hx using fun i : A.I (j+1) => IsAlgClosed.exists_pow_nat_eq (t (A.lower i)) p.2.pos
  have pow (i) : x i ^ (p.val ^ (j+1)) = Sea.S p := by
    rw [pow_succ', pow_mul, hx, ht.pow]
  let t' i := s i • x (o i)
  have e (i) : t' i ^ p.val = t (A.lower i) := by
    rw [show t' i = _ from rfl, ← smul_pow', hx, ht.smul, ← A.lower_smul, hs]
  refine ⟨t', ⟨fun i => by rw [pow_succ', pow_mul, e, ht.pow], ?_⟩, e⟩
  intro g i
  unfold t'
  rw [ho, ← inv_smul_eq_iff, ← mul_smul, ← mul_smul]
  refine A.toric (i := o i) ?_ _ (pow _)
  rw [mul_smul, mul_smul, hs, inv_smul_eq_iff]
  simpa only [ho] using (hs (g • i)).symm

/-- Paired trace before the invariant multiplier. This includes
`2` from the period square. -/
def weft (A : Loom J D m) (Φ : Sea p ≃+* ℂ)
    (t : A.I j → Sea p) (b : Cord J (A.I j) n) : Foam J n :=
  (2 : ℕ) • pair (paint (A.braid Φ n) (tune J Φ n t)) b

lemma braid_trace (i : A.I j) :
    ∑ᶠ i' : {i' // A.lower i' = i}, A.braid Φ n i'.val =
      (p.val ^ 2) • A.braid Φ n i := by
  cases nonempty_fintype {i' // A.lower i' = i}
  simp only [braid, finsum_eq_sum_of_fintype]
  rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype,
    ← snip_finsum (fun _ => A.bound _), A.trace,
    snip_mul _ (A.bound _),
    snip_pow (IsUltrametricDist.norm_natCast_le_one _ _), snip_natCast,
    nsmul_eq_mul, Nat.cast_pow, mul_left_comm]
  rw [← Nat.cast_pow]
  exact IsUltrametricDist.norm_natCast_le_one _ _

lemma weft_down {b : Cord J (A.I j) n} {t' : A.I (j+1) → Sea p}
    {b' : Cord J (A.I (j+1)) n}
    (ht : A.Key t) (ht' : A.Key t') (hb : A.Ladder b) (hb' : A.Ladder b')
    (hp : ∀ i, t' i ^ p.val = t (A.lower i)) :
    (2 * p.val^2) • A.weft Φ t' b' = (2 * p.val^2) • A.weft Φ t b := by
  rw [weft, weft, smul_comm (2 * p.val^2), smul_comm (2 * p.val^2), mul_smul, mul_smul]
  apply congrArg ((2 : ℕ) • ·)
  apply congrArg ((2 : ℕ) • ·)
  have ha := tune_power (Φ := Φ) (n := n) A.near A.lower_smul p.val ht'.strings ht.strings hp

  have ea : p.val • paint (A.braid Φ n) (tune J Φ n t') =
      paint (A.braid Φ n) (p.val • tune J Φ n t') :=
    funext fun g => (mul_smul_comm p.val (A.braid Φ n) (tune J Φ n t' g)).symm
  have ef : paint (fun i => p.val^2 • A.braid Φ n i) (tune J Φ n t) =
      p.val^2 • paint (A.braid Φ n) (tune J Φ n t) :=
    funext fun g => funext fun i => smul_mul_assoc ..
  conv_lhs => rw [sq, mul_smul, ← pair_nsmul_left, ← pair_nsmul_right, ea]
  rw [pair_congr (ha.paint A.braid_flat.tint) (hb.lower hb'),
    pair_lower _ _ A.lower_smul A.braid_trace, ef, pair_nsmul_left]

lemma snip_wheel (Φ : Sea p ≃+* ℂ) :
    snip n (wheel Φ) = (2 * p.val^2) • ((2 : ℕ) • (snip n (thorn Φ)^2)) := by
  have e (k : ℕ) {x : Sea p} (hx : ‖x‖ ≤ 1) :
      snip n ((k : Sea p)*x) = k • snip n x := by
    rw [snip_mul (IsUltrametricDist.norm_natCast_le_one ..) hx, snip_natCast, nsmul_eq_mul]
  have hx : ‖thorn Φ ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (thorn_le _)
  rw [wheel, ← Nat.cast_ofNat (R := Sea p), ← Nat.cast_pow, ← Nat.cast_mul,
    e, e 2 hx, snip_pow (thorn_le _)]
  rw [norm_mul]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)) hx

lemma descend (A : Loom J D m) (Φ : Sea p ≃+* ℂ) (n j : ℕ) :
    ∃ t : A.I j → Sea p, A.Key t ∧ ∃ b : Cord J (A.I j) n, A.Ladder b ∧
      (2 * p.val^2) • A.weft Φ t b =
        castOff (fun g h => snip n (wheel Φ) * snip n m *
          kappa Φ n (Sea.S p) g * salt n (splice D h)) := by
  induction j with
  | zero =>
    let := A.bottom.some
    obtain ⟨b,hb⟩ := A.exists_ladder 0 n
    refine ⟨fun _ => Sea.S p, ⟨fun _ => by simp, fun g _ => Zephyr.smul_S g.val⟩,
      b, hb, ?_⟩
    rw [weft, pair, ← map_nsmul, ← map_nsmul]
    congr 1
    funext g h
    simp only [Pi.smul_apply, cup]
    have un (x : A.I 0 → Zinc p n) : spill x = x default := by
      change ∑ᶠ i, x i = x default
      rw [finsum_eq_sum_of_fintype]
      simp
    rw [un, Pi.mul_apply, paint_apply, braid, A.base, tune_apply, wind, turn_false,
      hb.stab _ _ (Subsingleton.elim ..), pow_zero, mul_one]

    have fix : g • salt n (splice D h.val) = salt n (splice D h.val) :=
      smul_salt g.val _
    rw [fix, snip_wheel]; simp only [smul_mul_assoc]
  | succ j ih =>
    obtain ⟨t, ht, b, hb, eq⟩ := ih
    obtain ⟨t', ht', hp⟩ := ht.raise
    obtain ⟨b', hb'⟩ := A.exists_ladder (j+1) n
    exact ⟨t', ht', b', hb', (weft_down ht ht' hb hb' hp).trans eq⟩

end Loom

namespace Shuttle

variable (W : Shuttle Φ A j c c')

/-- Twice the z Kummer replacement. -/
lemma splice_dye {b : Cord J (A.I j) (plies p D j)} (hb : A.Ladder b) :
    Dye false ((2 : ℕ) • paint W.mask (tune J Φ _ W.z)) ((2 : ℕ) • b) := by
  refine dye_of_stab (((W.strings.lace A.near).paint W.tint).nsmul _)
    (hb.lace.nsmul _) fun i => ⟨0, fun g hg => ?_⟩
  rw [turn_false, smul_zero, sub_self, sub_eq_zero]
  simp only [Pi.smul_apply, hb.stab _ _ hg, paint_apply, mask, tune_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  have : NeZero D := ⟨A.ne⟩
  exact salt_splice Φ g (dvd_mul_of_dvd_left A.dvd _) (plies_dvd ..) (A.cyclo hg)
    (W.primitive i).pow_eq_one (W.ink_spec i)

lemma raw_weft {t : A.I j → Sea p} {b : Cord J (A.I j) (plies p D j)}
    (ht : A.Key t) (hb : A.Ladder b) :
    (2 : ℕ) • (c*c') • W.raw = A.weft Φ t b := by
  rw [W.raw_double ht, Loom.weft, ← pair_nsmul_right,
    (W.splice_dye hb).pair_right ((ht.strings.lace A.near).paint A.braid_flat.tint),
    pair_nsmul_right]

/-- Finite-precision identity after trace, still at top precision. -/
lemma full
    {a b : J → A.I j → ZMod (p.val ^ plies p D j)}
    (ha : Tunes Φ W.P.u a) (hb : Tunes Φ W.Q.u b) :
    Rinsed (fun g h => snip (plies p D j) (wheel Φ) * (c*c' : Zinc p _) *
      Zinc.cast (spun W.ink a b g h))
      (fun g h => snip (plies p D j) (wheel Φ) * snip _ m *
        kappa Φ _ (Sea.S p) g * salt _ (splice D h)) := by
  obtain ⟨t, ht, logCord, hl, eq⟩ := A.descend Φ (plies p D j) j
  rw [← castOff_eq, ← eq, ← W.raw_weft ht hl, W.raw_repr ha hb,
    ← map_nsmul, ← map_nsmul, ← map_nsmul]
  congr 1
  funext g h
  rw [Loom.snip_wheel]
  simp only [Pi.smul_apply]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

lemma low_result
    {a b : J → A.I j → ZMod (p.val ^ j)}
    (ha : Tunes Φ W.P.u a) (hb : Tunes Φ W.Q.u b) :
    Rinsed (fun g h => snip j (wheel Φ) * (c*c' : Zinc p _) *
      Zinc.cast (spun W.low a b g h))
      (fun g h => snip j (wheel Φ) * snip _ m *
        kappa Φ _ (Sea.S p) g * salt _ (splice D h)) := by
  have le := le_plies p D j
  obtain ⟨a',ha',hpa⟩ := ha.lift W.P.units le
  obtain ⟨b',hb',hpb⟩ := hb.lift W.Q.units le
  obtain ⟨e,he,h⟩ := W.full ha' hb'
  refine ⟨fun g => Zinc.reduce le (e g), he.mono (fun _ h => by simp [h]), ?_⟩
  intro g k
  have hr := congrArg (Zinc.reduce le) (h g k)
  have eq : ZMod.castHom (pow_dvd_pow _ le) (ZMod (p.val ^ j)) (spun W.ink a' b' g k) =
      spun W.low a b g k := by
    cases nonempty_fintype (A.I j)
    simp only [spun, low, finsum_eq_sum_of_fintype, map_sum, map_mul, hpa, hpb, chi_reduce le]

  have hr' : Zinc.reduce le (g • e k) = g • Zinc.reduce le (e k) :=
    Zinc.reduce_smul le g.val _
  simpa only [map_add, map_sub, map_mul, map_natCast, Zinc.reduce_snip, Zinc.reduce_cast,
    eq, reduce_kappa Φ le Sea.S_ne_zero, reduce_salt, Zinc.chi_reduce le, hr'] using hr

end Shuttle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
