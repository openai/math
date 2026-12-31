module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickBasic

/-!
# A few word macros

Translations, quarter turns (weighted), squeezes, and mixed quadratic shears.
We state formulas for the phase space action `Word.act` as well as the action
integral `Word.K`.

Single-pair computations use `pcPair i z : ℝ × ℝ` and `Word.OnPair`. This packages:
`here` (transformation of the given pair), `there` (invariance of other pairs),
`lift` (action integral). Words acting on disjoint pairs can be concatenated with
`Word.separate`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

variable {d : ℕ}

def pcPair (i : Fin d) (z : PC d) : ℝ × ℝ := (z.1 i, z.2 i)

theorem pcPair_ext {z z' : PC d} (h : ∀ i, pcPair i z = pcPair i z') : z = z' :=
  Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))

theorem pcPair_add (i : Fin d) (y z : PC d) :
    pcPair i (y + z) = pcPair i y + pcPair i z := rfl

theorem pcPair_smul (i : Fin d) (t : ℝ) (z : PC d) :
    pcPair i (t • z) = t • pcPair i z := rfl

namespace Word

variable (i : Fin d)

structure OnPair (w : Word d) (f : ℝ × ℝ → ℝ × ℝ) (k : ℝ × ℝ → ℝ) : Prop where
  here (z) : pcPair i (w.act z) = f (pcPair i z)
  there {j} (hne : j ≠ i) (z) : pcPair j (w.act z) = pcPair j z
  lift (z) : w.K z = k (pcPair i z)

section
variable {i} {w v : Word d} {f g : ℝ × ℝ → ℝ × ℝ} {k l : ℝ × ℝ → ℝ}

theorem OnPair.append (hw : OnPair i w f k) (hv : OnPair i v g l) :
    OnPair i (w ++ v) (fun z => g (f z)) (fun z => k z + l (f z)) where
  here z := by rw [act_append, hv.here, hw.here]
  there h z := by rw [act_append, hv.there h, hw.there h]
  lift z := by rw [K_append, hw.lift, hv.lift, hw.here]

theorem OnPair.congr (hw : OnPair i w f k) (h : ∀ z, f z = g z) (hk : ∀ z, k z = l z) :
    OnPair i w g l := by
  rw [← funext h, ← funext hk]
  exact hw

end

theorem onPair_of_local (g : Gen d) (t : ℝ) (x : ℝ × ℝ → ℝ × ℝ) (h : ℝ × ℝ → ℝ)
    (hX : ∀ z, g.X z =
      (Pi.single i (x (pcPair i z)).1, Pi.single i (x (pcPair i z)).2))
    (hH : ∀ z, g.H z = h (pcPair i z)) :
    OnPair i [(g, t)] (fun z => (z.1 + t * (x z).1, z.2 + t * (x z).2))
      (fun z => t * (z.2 * (x z).1 - h z)) where
  here z := by
    simp only [act_cons, act_nil, Gen.step, hX, pcPair, Prod.fst_add, Prod.snd_add,
      Prod.smul_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
  there hne z := by
    simp only [act_cons, act_nil, Gen.step, hX, pcPair, Prod.fst_add, Prod.snd_add,
      Prod.smul_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hne, mul_zero, add_zero]
  lift z := by
    rw [K_cons, K_nil, add_zero, Gen.K, hX, dotProduct_single, hH]
    rfl

private theorem onPair_qSide (g : Gen d) (t : ℝ) (a h : ℝ → ℝ)
    (hX : ∀ z, g.X z = -(a (z.1 i) • eP i))
    (hH : ∀ z, g.H z = h (z.1 i)) :
    OnPair i [(g, t)] (fun z => (z.1, z.2 - t * a z.1))
      (fun z => -(t * h z.1)) := by
  refine (onPair_of_local i g t (fun z => (0, -a z.1)) (fun z => h z.1) ?_ hH).congr
    (fun _ => ?_) (fun _ => ?_)
  · intro z
    simp only [hX, eP, Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one,
      Prod.neg_mk, neg_zero, Pi.single_zero, Pi.single_neg, pcPair]
  · rw [mul_zero, add_zero, mul_neg, sub_eq_add_neg]
  · rw [mul_zero, zero_sub, mul_neg]

private theorem onPair_pSide (g : Gen d) (t : ℝ) (a h : ℝ → ℝ)
    (hX : ∀ z, g.X z = a (z.2 i) • eQ i)
    (hH : ∀ z, g.H z = h (z.2 i)) :
    OnPair i [(g, t)] (fun z => (z.1 + t * a z.2, z.2))
      (fun z => t * (z.2 * a z.2 - h z.2)) := by
  refine (onPair_of_local i g t (fun z => (a z.2, 0)) (fun z => h z.2) ?_ hH).congr
    (fun _ => ?_) (fun _ => rfl)
  · intro z
    simp only [hX, eQ, Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one,
      Pi.single_zero, pcPair]
  · rw [mul_zero, add_zero]

theorem onPair_q (t : ℝ) :
    OnPair i [(.q i, t)] (fun z => (z.1, z.2 - t)) (fun z => -(t * z.1)) := by
  simpa only [mul_one] using
    onPair_qSide i (.q i) t (fun _ => 1) (fun x => x)
      (fun _ => by rw [one_smul]; rfl) (fun _ => rfl)

theorem onPair_p (t : ℝ) :
    OnPair i [(.p i, t)] (fun z => (z.1 + t, z.2)) (fun _ => 0) := by
  simpa only [mul_one, sub_self, mul_zero] using
    onPair_pSide i (.p i) t (fun _ => 1) (fun x => x)
      (fun _ => by rw [one_smul]; rfl) (fun _ => rfl)

theorem onPair_qs (t : ℝ) :
    OnPair i [(.qs i, t)] (fun z => (z.1, z.2 - t * z.1))
      (fun z => -(t * (z.1 ^ 2 / 2))) :=
  onPair_qSide i _ t (fun x => x) (fun x => x ^ 2 / 2) (fun _ => rfl) (fun _ => rfl)

theorem onPair_ps (t : ℝ) :
    OnPair i [(.ps i, t)] (fun z => (z.1 + t * z.2, z.2))
      (fun z => t * (z.2 ^ 2 / 2)) :=
  (onPair_pSide i (.ps i) t (fun x => x) (fun x => x ^ 2 / 2)
    (fun _ => rfl) (fun _ => rfl)).congr (fun _ => rfl) (fun _ => by ring)

theorem onPair_qc (t : ℝ) :
    OnPair i [(.qc i, t)] (fun z => (z.1, z.2 - t * z.1 ^ 2))
      (fun z => -(t * (z.1 ^ 3 / 3))) :=
  onPair_qSide i _ t (· ^ 2) (fun x => x ^ 3 / 3) (fun _ => rfl) (fun _ => rfl)

theorem onPair_pc (t : ℝ) :
    OnPair i [(.pc i, t)] (fun z => (z.1 + t * z.2 ^ 2, z.2))
      (fun z => t * (2 * z.2 ^ 3 / 3)) :=
  (onPair_pSide i (.pc i) t (· ^ 2) (fun x => x ^ 3 / 3)
    (fun _ => rfl) (fun _ => rfl)).congr (fun _ => rfl) (fun _ => by ring)

/-- Weighted quarter turn. -/
def turn (a : ℝ) : Word d :=
  [(.ps i, a), (.qs i, a⁻¹), (.ps i, a)]

theorem dyadic_turn {a : ℝ} (ha : IsDyad a) (hb : IsDyad a⁻¹) : (turn i a).Dyadic := by
  simp only [turn, dyadic_cons, dyadic_nil, ha, hb, and_self]

theorem onPair_turn {a : ℝ} (ha : a ≠ 0) :
    OnPair i (turn i a) (fun z => (a * z.2, -(a⁻¹ * z.1))) (fun z => -(z.1 * z.2)) := by
  have e (x y : ℝ) : y - a⁻¹ * (x + a * y) = -(a⁻¹ * x) := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    ring
  refine (((onPair_ps i a).append (onPair_qs i a⁻¹)).append (onPair_ps i a)).congr
    (fun z => ?_) (fun z => ?_)
  · rw [e, mul_neg, mul_inv_cancel_left₀ ha, add_comm z.1, add_assoc, add_neg_cancel, add_zero]
  · rw [e]
    field_simp
    ring

/-- Canonical squeeze on one pair. -/
def squeeze (a : ℝ) : Word d := turn i (-1) ++ turn i a

theorem dyadic_squeeze {a : ℝ} (ha : IsDyad a) (hb : IsDyad a⁻¹) :
    (squeeze i a).Dyadic :=
  (dyadic_turn i IsDyad.one.neg (by rw [inv_neg, inv_one]; exact IsDyad.one.neg)).append
    (dyadic_turn i ha hb)

theorem onPair_squeeze {a : ℝ} (ha : a ≠ 0) :
    OnPair i (squeeze i a) (fun z => (a * z.1, a⁻¹ * z.2)) (fun _ => 0) := by
  refine ((onPair_turn i (neg_ne_zero.mpr one_ne_zero)).append (onPair_turn i ha)).congr
    (fun z => ?_) (fun z => ?_) <;> rw [inv_neg, inv_one, neg_one_mul, neg_one_mul]
  · simp only [mul_neg, neg_neg]
  · ring

/-! ## Parallel operations on all pairs -/

/-- Concatenate one word per pair. -/
def separate (w : Fin d → Word d) : Word d := (List.finRange d).flatMap w

theorem dyadic_separate {w : Fin d → Word d} (hw : ∀ j, (w j).Dyadic) :
    (separate w).Dyadic := by
  intro x hx
  obtain ⟨j, -, hx⟩ := List.mem_flatMap.mp hx
  exact hw j x hx

section
variable {w : Fin d → Word d} {f : Fin d → ℝ × ℝ → ℝ × ℝ} {k : Fin d → ℝ × ℝ → ℝ}
  (hw : ∀ i, OnPair i (w i) (f i) (k i))

include hw

private theorem pcPair_act_flatMap {l : List (Fin d)} (h : l.Nodup) (z : PC d) :
    pcPair i (act (l.flatMap w) z) =
      if i ∈ l then f i (pcPair i z) else pcPair i z := by
  induction l generalizing z with
  | nil => rw [ite_eq_right List.not_mem_nil]; rfl
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, act_append, ih hl]
    by_cases he : i = j
    · subst j
      rw [ite_eq_right hj, (hw i).here, ite_eq_left (List.mem_cons_self ..)]
    · simp only [(hw j).there he, List.mem_cons, he, false_or]

theorem pcPair_act_separate (z : PC d) :
    pcPair i ((separate w).act z) = f i (pcPair i z) := by
  rw [separate, pcPair_act_flatMap i hw (List.nodup_finRange _), ite_eq_left (List.mem_finRange i)]

private theorem K_flatMap {l : List (Fin d)} (h : l.Nodup) (z : PC d) :
    K (l.flatMap w) z = ∑ j ∈ l.toFinset, k j (pcPair j z) := by
  induction l generalizing z with
  | nil => rw [List.toFinset_nil, Finset.sum_empty]; rfl
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, K_append, (hw j).lift, ih hl, List.toFinset_cons,
      Finset.sum_insert (mt List.mem_toFinset.mp hj)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_)
    rw [(hw j).there (fun e => hj (e ▸ List.mem_toFinset.mp hi))]

theorem K_separate (z : PC d) : (separate w).K z = ∑ j, k j (pcPair j z) := by
  rw [separate, K_flatMap hw (List.nodup_finRange _), List.toFinset_finRange]

end

/-- Translation by `v`, with the action of translating momenta first. -/
def translate (v : PC d) : Word d :=
  separate (fun j => [(.q j, -v.2 j), (.p j, v.1 j)])

theorem dyadic_translate {v : PC d} (h : DyadPoint v) : (translate v).Dyadic :=
  dyadic_separate fun j => dyadic_cons.mpr ⟨(h.2 j).neg, dyadic_cons.mpr ⟨h.1 j, dyadic_nil⟩⟩

private theorem onPair_trans (v : PC d) :
    OnPair i [(.q i, -v.2 i), (.p i, v.1 i)] (fun z => z + pcPair i v)
      (fun z => v.2 i * z.1) :=
  ((onPair_q i (-v.2 i)).append (onPair_p i (v.1 i))).congr
    (fun _ => by rw [sub_neg_eq_add]; rfl)
    (fun _ => by rw [add_zero, neg_mul, neg_neg])

@[simp] theorem act_translate (v z : PC d) : (translate v).act z = z + v :=
  pcPair_ext fun i => pcPair_act_separate i (fun j => onPair_trans j v) z

@[simp] theorem K_translate (v z : PC d) : (translate v).K z = v.2 ⬝ᵥ z.1 :=
  K_separate (fun j => onPair_trans j v) z

def turnAll (a : Rn d) : Word d := separate (fun i => turn i (a i))

def squeezeAll (a : Rn d) : Word d := separate (fun i => squeeze i (a i))

section
variable {a : Rn d}

theorem dyadic_turnAll (ha : ∀ i, IsDyad (a i)) (hb : ∀ i, IsDyad (a i)⁻¹) :
    (turnAll a).Dyadic :=
  dyadic_separate fun i => dyadic_turn i (ha i) (hb i)

theorem dyadic_squeezeAll (ha : ∀ i, IsDyad (a i)) (hb : ∀ i, IsDyad (a i)⁻¹) :
    (squeezeAll a).Dyadic :=
  dyadic_separate fun i => dyadic_squeeze i (ha i) (hb i)

variable (ha : ∀ i, a i ≠ 0)
include ha

theorem act_turnAll (z : PC d) :
    (turnAll a).act z = (fun i => a i * z.2 i, fun i => -((a i)⁻¹ * z.1 i)) :=
  pcPair_ext fun i => pcPair_act_separate i (fun j => onPair_turn j (ha j)) z

theorem K_turnAll (z : PC d) : (turnAll a).K z = -(z.1 ⬝ᵥ z.2) := by
  rw [turnAll, K_separate (fun j => onPair_turn j (ha j)), Finset.sum_neg_distrib]
  rfl

theorem act_squeezeAll (z : PC d) :
    (squeezeAll a).act z = (fun i => a i * z.1 i, fun i => (a i)⁻¹ * z.2 i) :=
  pcPair_ext fun i => pcPair_act_separate i (fun j => onPair_squeeze j (ha j)) z

theorem K_squeezeAll (z : PC d) : (squeezeAll a).K z = 0 := by
  rw [squeezeAll, K_separate (fun j => onPair_squeeze j (ha j)), Finset.sum_const_zero]

end

/-! ## Mixed quadratic shears -/

end Word

theorem Gen.step_mix (i j : Fin d) (t : ℝ) (z : PC d) :
    (Gen.mix i j).step t z =
      (z.1, z.2 - (Pi.single i (t * z.1 j) + Pi.single j (t * z.1 i))) := by
  rcases z with ⟨q, p⟩
  simp only [step, X, eP, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, Prod.neg_mk,
    neg_zero, smul_neg, smul_add, ← Pi.single_smul, smul_eq_mul, mul_one, sub_eq_add_neg]
  rw [add_comm (Pi.single j _ : Rn d)]

theorem Gen.K_mix (i j : Fin d) (t : ℝ) (z : PC d) :
    (Gen.mix i j).K t z = -(t * (z.1 i * z.1 j)) := by
  simp only [K, H, X, eP, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, Prod.neg_mk,
    neg_zero, dotProduct_zero, zero_sub, mul_neg]

namespace Word

def conjugate (c w : Word d) : Word d := c ++ w ++ c.rev

theorem Dyadic.conjugate {c w : Word d} (hc : c.Dyadic) (hw : w.Dyadic) :
    (c.conjugate w).Dyadic :=
  (hc.append hw).append hc.rev

theorem apply_conjugate {c w : Word d} {z y : PC d} {k : ℝ}
    (hy : w.act (c.act z) = c.act y)
    (hk : c.K z + w.K (c.act z) = k + c.K y) :
    (c.conjugate w).act z = y ∧ (c.conjugate w).K z = k := by
  constructor
  · rw [conjugate, act_append, act_append, hy, rev_act_act]
  · rw [conjugate, K_append, K_append, act_append, hk, hy, rev_K_act, add_neg_cancel_right]

variable (i j : Fin d)

/-- Mixed quadratic shear with Hamiltonian `q_i p_j`, if `i ≠ j`. -/
def mixQP (t : ℝ) : Word d := (turn j 1).conjugate [(.mix i j, t)]

theorem dyadic_mixQP {t : ℝ} (ht : IsDyad t) : (mixQP i j t).Dyadic :=
  (dyadic_turn j IsDyad.one (by rw [inv_one]; exact IsDyad.one)).conjugate
    (dyadic_cons.mpr ⟨ht, dyadic_nil⟩)

private theorem mixQP_aux (h : i ≠ j) (t : ℝ) (z : PC d) :
    (mixQP i j t).act z =
      (z.1 + Pi.single j (t * z.1 i), z.2 - Pi.single i (t * z.2 j)) ∧
    (mixQP i j t).K z = 0 := by
  have r : OnPair j (turn j 1) (fun z => (z.2, -z.1)) (fun z => -(z.1 * z.2)) := by
    simpa only [inv_one, one_mul] using onPair_turn j one_ne_zero
  have u : ((turn j 1).act z).1 i = z.1 i := congrArg Prod.fst (r.there h z)
  have v : ((turn j 1).act z).1 j = z.2 j := congrArg Prod.fst (r.here z)
  apply apply_conjugate
  · rw [act_cons, act_nil, Gen.step_mix, u, v]
    refine pcPair_ext fun k => ?_
    by_cases he : k = j
    · subst k
      rw [r.here]
      have w : ((turn j 1).act z).2 j = - z.1 j := congrArg Prod.snd (r.here z)
      simp only [pcPair, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.symm,
        zero_add, neg_zero, add_zero, v, w, neg_add, sub_eq_add_neg]
    · rw [r.there he]
      have p := congrArg Prod.fst (r.there he z)
      have q := congrArg Prod.snd (r.there he z)
      simp only [pcPair] at p q
      simp only [pcPair, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne he, add_zero, p, q]
  · rw [K_cons, K_nil, Gen.K_mix, u, v, r.lift, r.lift]
    simp only [pcPair, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.symm]
    ring

theorem act_mixQP {i j : Fin d} (h : i ≠ j) (t : ℝ) (z : PC d) :
    (mixQP i j t).act z =
      (z.1 + Pi.single j (t * z.1 i), z.2 - Pi.single i (t * z.2 j)) :=
  (mixQP_aux i j h t z).1

theorem K_mixQP {i j : Fin d} (h : i ≠ j) (t : ℝ) (z : PC d) :
    (mixQP i j t).K z = 0 :=
  (mixQP_aux i j h t z).2

/-- Mixed quadratic shear with Hamiltonian `p_i p_j`. -/
def mixPP (t : ℝ) : Word d := (turnAll (fun _ => 1)).conjugate [(.mix i j, t)]

theorem dyadic_mixPP {t : ℝ} (ht : IsDyad t) : (mixPP i j t).Dyadic :=
  (dyadic_turnAll (fun _ => IsDyad.one) (fun _ => by rw [inv_one]; exact IsDyad.one)).conjugate
    (dyadic_cons.mpr ⟨ht, dyadic_nil⟩)

private theorem mixPP_aux (t : ℝ) (z : PC d) :
    (mixPP i j t).act z =
      (z.1 + (Pi.single i (t * z.2 j) + Pi.single j (t * z.2 i)), z.2) ∧
    (mixPP i j t).K z = t * (z.2 i * z.2 j) := by
  have h (k : Fin d) : (fun _ => (1 : ℝ)) k ≠ 0 := one_ne_zero
  have r (x : PC d) : (turnAll (fun _ => 1)).act x = (x.2, -x.1) := by
    simpa only [inv_one, one_mul] using! act_turnAll h x
  apply apply_conjugate
  · rw [act_cons, act_nil, Gen.step_mix, r, r]
    simp only [neg_add, sub_eq_add_neg]
  · rw [K_cons, K_nil, Gen.K_mix, K_turnAll h, K_turnAll h, r]
    simp only [add_dotProduct, single_dotProduct]
    ring

theorem act_mixPP (t : ℝ) (z : PC d) :
    (mixPP i j t).act z =
      (z.1 + (Pi.single i (t * z.2 j) + Pi.single j (t * z.2 i)), z.2) :=
  (mixPP_aux i j t z).1

theorem K_mixPP (t : ℝ) (z : PC d) :
    (mixPP i j t).K z = t * (z.2 i * z.2 j) :=
  (mixPP_aux i j t z).2

end OAI.MathematicalPhysics.NewtonianGravity.Two.Word
