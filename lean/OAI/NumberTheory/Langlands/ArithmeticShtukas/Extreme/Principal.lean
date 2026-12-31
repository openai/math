module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Station
import Mathlib.Algebra.Order.Round

/-!
# Choosing principal stations

Make one pair of lag coordinates with strong returns
by differencing exponents whose rounding errors
and compact-group observables converge.
Push to the first lag since the second is eventually determined.
Repeat for successive legs, using a hierarchy of choices.
-/

public section

open Filter Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

variable {X Y I : Type*} [Fintype I] [LinearOrder I] {p q : ℕ}

private lemma Echo.of_map {L : Filter X} {f : X → ℤ} {g : Y → ℤ} (h : Echo L f)
    (r : X → Y) (e : ∀ᶠ x in L, f x = g (r x)) : Echo (map r L) g where
  dvd d hd := eventually_map.mpr <| ((h.dvd d hd).and e).mono fun _ hx => hx.2 ▸ hx.1
  power_div d hd _ _ _ _ _ a :=
    tendsto_map'_iff.mpr <| (h.power_div d hd a).congr' (e.mono fun _ hx => by simp [hx])

private lemma Rising.of_map {L : Filter X} {f : X → I → ℤ} {g : Y → I → ℤ} (h : Rising L f)
    (r : X → Y) (e : ∀ᶠ x in L, f x = g (r x)) : Rising (map r L) g where
  echo i := (h.echo i).of_map _ (e.mono fun _ hx => congrFun hx i)
  tall hw := tendsto_map'_iff.mpr <| (h.tall hw).congr' (e.mono fun _ hx => by simp [hx])

lemma Returns.of_map {L : Filter X} {s : X → Station I} {t : Y → Station I}
    (h : Returns p q L s) (r : X → Y) (e : ∀ᶠ x in L, s x = t (r x)) :
    Returns p q (map r L) t where
  lt_p := h.lt_p
  lt_q := h.lt_q
  k := h.k.of_map r (e.mono fun _ hx => congrArg _ hx)
  l := h.l.of_map r (e.mono fun _ hx => congrArg _ hx)
  gap i := tendsto_map'_iff.mpr <| (h.gap i).congr' (e.mono fun _ hx => by simp [hx])

/-- Differences of independent copies have universal phase returns. -/
lemma Echo.diff (V : UFrame X) (f : X → ℤ) : Echo (V.prod V).f (fun x => f x.2 - f x.1) := by
  have dvd (d : ℕ) (hd : 0 < d) : ∀ᶠ x in (V.prod V).f, (d : ℤ) ∣ f x.2 - f x.1 := by
    let g x := f x % d
    have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
    have hg x : g x ∈ Set.Icc 0 (d : ℤ) :=
      ⟨Int.emod_nonneg _ hd'.ne', (Int.emod_lt_of_pos _ hd').le⟩
    obtain ⟨y, _, hy⟩ := isCompact_Icc.ultrafilter_le_nhds' (V.ultra.map g)
      (show ∀ᶠ x in V.f, g x ∈ Set.Icc 0 (d : ℤ) from Eventually.of_forall hg)
    have he : ∀ᶠ x in V.f, g x = y := hy (show {y} ∈ 𝓝 y by simp)
    filter_upwards [(V.prodFst V).tendsto.eventually he, (V.prodSnd V).tendsto.eventually he]
      with x h1 h2
    have h : f x.1 % d = f x.2 % d := h1.trans h2.symm
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, sub_self, Int.zero_emod]
  refine ⟨dvd, ?_⟩
  intro d hd G _ _ _ _ a
  let g x := a ^ (f x / d)
  obtain ⟨z, hz⟩ : ∃ z, Tendsto g V.f (𝓝 z) := ⟨_, (V.ultra.map g).le_nhds_lim⟩
  have H := (hz.comp (V.prodSnd V).tendsto).mul (hz.comp (V.prodFst V).tendsto).inv
  rw [mul_inv_cancel] at H
  refine H.congr' ((dvd d hd).mono fun x hx => ?_)
  change g x.2 * (g x.1)⁻¹ = a ^ ((f x.2 - f x.1) / d)
  rw [Int.sub_ediv_of_dvd_sub hx, zpow_sub]

private lemma rising_other {L : Filter X} {s : X → Station I} (hp : 1 < p) (hq : 1 < q)
    (hk : Rising L (fun x => (s x).k))
    (he : ∀ i, Echo L (fun x => (s x).l i))
    (hg : ∀ i, Tendsto (fun x => (s x).δ p q i) L (𝓝 0)) :
    Rising L (fun x => (s x).l) where
  echo := he
  tall {w} hw := by
    have P : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have Q : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
    have h := ((hk.tall hw).atTop_mul_const P).atTop_add
      (tendsto_finsetSum Finset.univ fun i _ => (hg i).neg.const_mul (w.get i))
    refine (h.atTop_div_const Q).congr fun x => ?_
    rw [div_eq_iff Q.ne', Weight.wt, Weight.wt, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Station.δ Station.time
    ring

/-! One returning lag (and its partner). -/

private lemma pull {U : Filter X} {V : Filter Y} {m : X → Y} {g : Y → ℤ}
    (h : Tendsto m U V) (e : Echo V g) : Echo U (fun x => g (m x)) :=
  ⟨fun d hd => h.eventually (e.dvd d hd), fun _ hd _ _ _ _ _ a =>
    (e.power_div _ hd a).comp h⟩

private lemma one (p : ℕ) (hq : 1 < q) :
    ∃ (U : UFrame ℤ) (l : ℤ → ℤ), Tendsto id U.f atTop ∧
      Echo U.f id ∧ Echo U.f l ∧
      Tendsto (fun k => k * Real.log p - l k * Real.log q) U.f (𝓝 0) := by
  let P := Real.log p
  let Q := Real.log q
  have pos : 0 < Q := Real.log_pos (by exact_mod_cast hq)
  let V := UFrame.omega
  let a (n : ℕ) := ⌊n * P / Q⌋
  let g n := n * P - a n * Q
  have hg n : g n ∈ Set.Icc 0 Q := by
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ pos).mp (Int.floor_le _)), ?_⟩
    have := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one (n * P / Q))
    unfold g a; linarith
  obtain ⟨z, hz⟩ : ∃ z, Tendsto g V.f (𝓝 z) := by
    obtain ⟨z, _, hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (V.ultra.map g)
      (show ∀ᶠ n in V.f, g n ∈ Set.Icc _ _ from Eventually.of_forall hg)
    exact ⟨z, hz⟩
  let W := V.prod V
  let k : ℕ × ℕ → ℤ := fun x => x.2 - x.1
  let m : ℕ × ℕ → ℤ := fun x => a x.2 - a x.1
  have gap : Tendsto (fun x => k x * P - m x * Q) W.f (𝓝 0) := by
    have := (hz.comp (V.prodSnd V).tendsto).sub (hz.comp (V.prodFst V).tendsto)
    rw [sub_self] at this
    apply this.congr
    intro x
    change g x.2 - g x.1 = _
    simp [g, k, m]; ring
  let l (b : ℤ) := round (b * P / Q)
  have eq : ∀ᶠ x in W.f, m x = l (k x) := by
    filter_upwards [gap.abs.eventually
      (gt_mem_nhds (by simpa using half_pos pos : |(0 : ℝ)| < Q / 2))]
        with x hx
    symm
    apply round_eq_iff.mpr
    obtain ⟨_, _⟩ := abs_lt.mp hx
    exact ⟨(le_div_iff₀ pos).mpr (by linarith), (div_lt_iff₀ pos).mpr (by linarith)⟩
  refine ⟨⟨W.ultra.map k⟩, l, ?_,
    (Echo.diff V Nat.cast).of_map k (Eventually.of_forall fun _ => rfl),
    (Echo.diff V a).of_map k eq, ?_⟩
  · refine tendsto_atTop.mpr fun b => ?_
    change ∀ᶠ x in W.f, b ≤ k x
    refine (V.eventually_prod).mpr (Eventually.of_forall fun n => ?_)
    filter_upwards [UFrame.omega_le_atTop
      (eventually_ge_atTop (n + b.toNat))] with x hx
    dsimp [k]; omega
  · exact tendsto_map'_iff.mpr (gap.congr' (eq.mono fun _ hx => by simp [hx, P, Q]))

/-! Repeating that choice hierarchically. -/

variable {J : Type} [LinearOrder J]

/-- Iterate the same scalar lag choice, later choices innermost. -/
@[expose]
def cascade (U : UFrame ℤ) : List J → (J → ℤ) → UFrame (J → ℤ)
  | [], k => ⟨pure k⟩
  | i::is, k => ⟨U.ultra.bind fun b => (cascade U is (Function.update k i b)).ultra⟩

section
variable (U : UFrame ℤ)

private lemma keep (l : List J) (k : J → ℤ) :
    ∀ᶠ v in (cascade U l k).f, ∀ i, i ∉ l → v i = k i := by
  induction l generalizing k with
  | nil => rw [cascade]; exact fun _ _ => rfl
  | cons j l ih =>
    rw [cascade]
    change ∀ᶠ b in U.f, ∀ᶠ v in (cascade U l (Function.update k j b)).f, _
    exact Eventually.of_forall fun _ => (ih _).mono fun _ h i hi =>
      (h _ fun hl => hi (List.mem_cons_of_mem _ hl)).trans (Function.update_of_ne
        (fun e => hi (List.mem_cons.mpr (.inl e))) _ _)

private lemma force {i : J} {P : (J → ℤ) → Prop}
    (h : ∀ k : J → ℤ, ∀ᶠ b in U.f, ∀ v, (∀ j, j < i → v j = k j) → v i = b → P v)
    (k : J → ℤ) {l : List J} (o : l.Pairwise (· < ·)) (m : i ∈ l) :
    ∀ᶠ v in (cascade U l k).f, P v := by
  induction l generalizing k with
  | nil => simp at m
  | cons j l ih =>
    obtain ⟨before, o⟩ := List.pairwise_cons.mp o
    rw [cascade]
    change ∀ᶠ b in U.f, ∀ᶠ v in (cascade U l (Function.update k j b)).f, _
    rcases List.mem_cons.mp m with rfl | m
    · filter_upwards [h k] with b hb
      filter_upwards [keep U l (Function.update k i b)] with v hv
      refine hb v (fun a ha => ?_) ?_
      · rw [hv _ (fun he => (before a he).not_gt ha), Function.update_of_ne ha.ne]
      · rw [hv _ (fun he => (before i he).ne rfl), Function.update_self]
    · exact Eventually.of_forall fun _ => ih _ o m

end

variable (J) [Fintype J]

/-- Principal stations obtained by successive choices. -/
theorem principal_cascade (hp : 1 < p) (hq : 1 < q)
    {l : List J} (o : l.Pairwise (· < ·)) (all : ∀ i, i ∈ l) :
    ∃ (R : Principal J p q) (U : UFrame ℤ) (m : ℤ → ℤ),
      R.u = cascade U l 0 ∧ R.l = (fun k i => m (k i)) ∧ Tendsto id U.f atTop := by
  obtain ⟨U, m, t, key, pair, gap⟩ := one p hq
  let s (k : J → ℤ) : Station J := ⟨k, fun i => m (k i)⟩
  let L := (cascade U l 0).f
  have coord (i : J) : Tendsto (· i) L U.f := by
    intro s hs
    exact force U (P := fun v => v i ∈ s)
      (fun _ => Eventually.mono hs fun b hb v _ e => e.symm ▸ hb) 0 o (all i)
  have g (i) : Tendsto (fun k => (s k).δ p q i) L (𝓝 0) := gap.comp (coord i)
  have r : Rising L (fun k => (s k).k) := by
    refine ⟨fun i => pull (coord i) key, fun {w} hw => tendsto_atTop.mpr fun z => ?_⟩
    obtain ⟨i, h, p⟩ := (Weight.pos_iff _).mp hw
    refine force U ?_ _ o (all i)
    intro k
    let c := ∑ j ∈ Finset.univ.erase i, w.get j * k j
    have tend : Tendsto (fun b : ℤ => w.get i * b) U.f atTop :=
      ((tendsto_intCast_atTop_iff (R := ℝ)).mpr t).const_mul_atTop p
    filter_upwards [tendsto_atTop.mp tend (z - c)] with b hb v before e
    change z ≤ w.wt v
    rw [Weight.wt, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), e]
    refine (sub_le_iff_le_add.mp hb).trans
      (le_of_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)))
    rcases (Finset.mem_erase.mp hj).1.lt_or_gt with hl | hl
    · rw [before j hl]
    · rw [← h _ hl, zero_mul, zero_mul]
  refine ⟨⟨cascade U l 0, _, show Returns p q L s from
    ⟨hp, hq, r, rising_other hp hq r (fun i => pull (coord i) pair) g, g⟩⟩, U, m, rfl, rfl, t⟩

theorem principal_exists (J : Type) [Fintype J] [LinearOrder J]
    (hp : 1 < p) (hq : 1 < q) : Nonempty (Principal J p q) := by
  obtain ⟨P, _⟩ := principal_cascade J hp hq
    (Finset.univ.sortedLT_sort.pairwise) (fun _ => by simp)
  exact ⟨P⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
