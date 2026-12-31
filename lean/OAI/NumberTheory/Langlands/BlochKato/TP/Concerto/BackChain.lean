module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Backlash
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Slide

/-! Apply the speed chain to all vertices. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

/-! ## Auxiliary estimates -/

section

theorem pay_table {E : Point} {ι : Type} [Fintype ι] (P : ι → E.M → Prop)
    (c : ι → ℝ≥0∞) (h : ∀ i, E.cost {m | P i m} ≤ c i) :
    E.cost {m | ∀ i, P i m} ≤ ∑ i, c i := by
  classical
  suffices ∀ s : Finset ι, E.cost {m | ∀ i ∈ s, P i m} ≤ ∑ i ∈ s, c i by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp [E.valid.univ]
  | @insert i s ne ih =>
    rw [Finset.sum_insert ne]
    refine E.payBoth (h i) ih fun _ h₁ h₂ j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h₁
    · exact h₂ j hj

theorem speed_mono : Monotone speedLimit :=
  fun _ _ h => pow_le_pow_left₀ (by simp) (pow_le_pow_right₀ (by decide) h) _

theorem debit_anti : Antitone debit := by
  refine fun _ _ h => ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ ?_ h)
  exact_mod_cast one_le_two (α := ℝ≥0)

theorem debit_drop (k : ℕ) :
    debit (100*(k+1))*2 + debit (100*k) ≤ debit (100*k)*2 := by
  conv => rhs; rw [mul_two]
  refine add_le_add (le_trans ?_ (debit_succ (100*k)).le) le_rfl
  exact mul_le_mul_left (debit_anti (by omega)) _

theorem debit_pop (k n : ℕ) : debit (k+n) * 2^n = debit k := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',←mul_assoc,←add_assoc,debit_succ,ih]

theorem debit_speed {k : ℕ} (hp : 1 ≤ k) :
    (speedLimit (k+1):ℝ≥0∞) * (debit (100*k)*2) ≤ debit k := by
  rw [mul_comm, mul_assoc, speedLimit, ←pow_mul]
  push_cast
  rw [←pow_succ']
  refine le_trans ?_ (debit_pop k ((k+1)*16+1)).le
  exact mul_le_mul_left (debit_anti (by omega)) _

theorem speed_space {n i k : ℕ} (hi : i ≤ k) (hn : n ≤ k) (hp : 1 ≤ k) :
    (2^i)^12 + n ≤ speedLimit k := by
  rw [speedLimit, ←pow_mul, ←pow_mul]
  calc
    _ ≤ 2^(k*12) + 2^(k*12) :=
      add_le_add (pow_le_pow_right₀ (by decide) (by omega))
        (le_trans (by omega) Nat.lt_two_pow_self.le)
    _ = 2^(k*12+1) := by rw [pow_succ, mul_two]
    _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)

theorem Gentle.cap {w v : ℕ → ℝ≥0} (g : Gentle w v)
    (pw : ∀ i, 0 < w i) (r : ℝ≥0) :
    ∀ᶠ k in atTop, ∀ i ≤ k, v i * r ≤ w i * 2 ^ speedLimit k := by
  obtain ⟨N,h⟩ := eventually_atTop.1 g
  obtain ⟨n,rn⟩ := pow_unbounded_of_one_lt r one_lt_two
  have low : ∀ᶠ k in atTop, ∀ i ∈ Finset.range N, v i * r ≤ w i * 2 ^ speedLimit k := by
    refine (Finset.eventually_all _).mpr fun i _ => ?_
    obtain ⟨m,a⟩ := pow_unbounded_of_one_lt (v i * r / w i) one_lt_two
    filter_upwards [eventually_ge_atTop m] with k mk
    rw [mul_comm (w i), ←div_le_iff₀ (pw i)]
    exact a.le.trans (pow_le_pow_right₀ one_le_two (by
      rw [speedLimit, ←pow_mul]
      refine le_trans ?_ Nat.lt_two_pow_self.le
      omega))
  filter_upwards [low, eventually_ge_atTop n, eventually_ge_atTop 1] with k lk nk pk i ik
  rcases lt_or_ge i N with il|il
  · exact lk i (Finset.mem_range.mpr il)
  refine (mul_le_mul' (h i il) rn.le).trans ?_
  rw [mul_assoc, ←pow_add]
  exact mul_le_mul_right (pow_le_pow_right₀ one_le_two (speed_space ik nk pk)) _


theorem h_back_chain {E : Point} {X : Type} [MulAction E.M X]
    (A : ℕ → Set X) (st : ∀ u, E.Stable (A u)) (b : ℝ≥0∞)
    {m J : ℕ} (pj : 1 ≤ J) (jm : J ≤ m)
    (step : ∀ k, J ≤ k → k < m →
      ∀ u, speedLimit k ≤ u → u+1 ≤ speedLimit (k+1) →
        E.h (A (u+1)) (A u) ≤ b * (debit (100*k)*2)) :
    E.h (A (speedLimit m)) (A (speedLimit J)) ≤ b * (debit J * 2) := by
  suffices ∀ k, k ≤ m → J ≤ k →
      E.h (A (speedLimit m)) (A (speedLimit k)) ≤ b * (debit k * 2) from this _ jm le_rfl
  intro k km
  induction km using Nat.decreasingInduction with
  | self =>
    intro _
    rw [(st _).h_self]
    exact zero_le
  | of_succ k km ih =>
    intro jk
    rw [mul_two, mul_add]
    specialize ih (by omega)
    rw [debit_succ] at ih
    refine ((st _).h_triangle (A (speedLimit (k+1))) _).trans (add_le_add ih ?_)
    have l : speedLimit k ≤ speedLimit (k+1) := speed_mono (by omega)
    refine le_trans ?_ (mul_le_mul_right (debit_speed (pj.trans jk)) b)
    suffices ∀ u, speedLimit k ≤ u → u ≤ speedLimit (k+1) →
        E.h (A u) (A (speedLimit k)) ≤ b * (u * (debit (100*k)*2)) from
      this _ l le_rfl
    intro u hu
    induction hu with
    | refl =>
      intro _
      rw [(st _).h_self]
      exact zero_le
    | @step u hu i =>
      intro lu
      rw [Nat.cast_succ, add_comm _ 1, add_mul, one_mul, mul_add]
      exact ((st _).h_triangle (A u) _).trans
        (add_le_add (step k jk km u hu lu) (i (by omega)))

end

/-! ## Speed decrement -/

section

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {x y : ℕ} {v : ℕ → ℝ≥0} {hp : ∀ k, 0 < v k}

def Header (e : C.Edge x y) (k : ℕ) (z : C.Score) : Prop :=
  (z x k, z y (C.lag e k)) ∈ C.gear e k

/-- All prefixes up to the horizon are bounded at current speed. -/
def Hush (m : ℕ) (r : ℝ≥0) (z : C.Score) : Prop :=
  ∀ x i, i ≤ m → z x i ∈ (C.voice x i).ball (w i * r)

theorem hush_compact (m : ℕ) (r : ℝ≥0) : E.Compact {z | C.Hush m r z} := by
  unfold Hush
  simp only [ofPred_forall]
  have a := C.stage.stone
  exact a.iInter fun x => a.iInter fun i => a.iInter fun _ =>
    a.preimage (C.voice x i).stone (f := fun z : C.Score => z x i)
      (fun _ _ => rfl) ((C.voice x i).compact _)

/-- Descend from the scaled gear at the horizon. -/
theorem run
    (e : C.Edge x y) (m d : ℕ) (z : C.Score)
    (comp : ∀ x, C.Compatible (z x)) (h : C.Hush m 1 z)
    (hdr : C.Header e m ((2^d:ℕ) • z))
    (k) (km : k ≤ m) (dk : d ≤ speedLimit (k+1)) (back : ∀ i ≥ k, C.BackAt e i) :
    E.cost {a |
      (∃ b ≤ d, C.Header e k ((2^b:ℕ) • a • z)) ∧
      ∀ i, k < i → i ≤ m → a • z x i ∈ (C.voice x i).ball (w i / 2)}
      ≤ debit (100*k)*2 := by
  induction km using Nat.decreasingInduction with
  | self =>
    refine E.payFree fun a => ⟨⟨d,le_rfl,?_⟩,fun i lt le => False.elim (by omega)⟩
    rw [smul_comm]
    exact (back m le_rfl).stable a hdr
  | of_succ k km ih =>
    specialize ih (dk.trans (speed_mono (by omega))) (fun i hi => back i (by omega))
    refine le_trans (E.payBind ih ?_) (debit_drop k)
    rintro a ⟨⟨b,bd,g⟩,paid⟩
    have c x : C.Compatible (a • z x) := (C.compatible_compact _).stable a (comp x)
    have p := back k le_rfl
    have ha x i (im : i ≤ m) : (a • z x) i ∈ (C.voice x i).ball (w i) :=
      (C.voice x i).stable _ a (by simpa using h x i im)
    have r := p.step _ _ _ (bd.trans dk) (c x) (c y)
      (ha _ _ km) (ha _ _ ((back (k+1) (by omega)).lag.trans km))
      (ha _ _ (by omega)) (ha _ _ (p.lag.trans (by omega))) g
    refine E.payMono r fun a' ht => ⟨⟨0,by simp,?_⟩,?_⟩
    · rw [pow_zero, one_smul, mul_smul]
      exact ht.1
    · intro i ki im
      rw [mul_smul]
      rcases eq_or_lt_of_le (show k+1 ≤ i from ki) with rfl|ki
      · exact ht.2
      · exact (C.voice x i).stable _ a' (paid i ki im)

/-- Charge for one vertex, one speed decrement. -/
theorem half_hush
    (e : C.Edge x y) (m k u : ℕ) (km : k ≤ m)
    (su : speedLimit k ≤ u) (us : u+1 ≤ speedLimit (k+1))
    (back : ∀ i ≥ k, C.BackAt e i)
    {r} (cap : ∀ i ≤ k, v i * r ≤ w i * 2 ^ speedLimit k)
    {z : C.Score} (fast : z ∈ (C.retune v hp).stage.ball r)
    (hdr : C.Header e m z) (h : C.Hush m (2^(u+1)) z) :
    E.cost {a | ∀ i ≤ m, a • z x i ∈ (C.voice x i).ball (w i * 2^u)}
      ≤ debit (100*k)*2 := by
  have pos : 0 < (2:ℕ)^(u+1) := pow_pos (by decide) _
  have big : r ≤ ((2^(u+1):ℕ) : ℝ≥0) * r :=
    le_mul_of_one_le_left' (by exact_mod_cast (show 1 ≤ _ from pos))
  obtain ⟨z,b,rfl⟩ := (C.retune v hp).stage.root pos ((C.retune v hp).stage.mono big fast)
  have unit : C.Hush m 1 z := by
    intro x i im
    apply (C.voice x i).desmul pos
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_one, mul_comm]
    exact h x i im

  refine E.payMono (C.run e m _ z (fun x => (b x).2) unit hdr k km us back)
    fun a hz i im => ?_
  rcases lt_or_ge k i with ki|ki
  · have high := (C.voice x i).nsmul (2^(u+1)) (hz.2 i ki im)
    rw [smul_comm, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_assoc, mul_comm 2,
      div_mul_cancel₀ _ (by norm_num), mul_comm] at high
    exact high
  · exact (C.voice x i).stable _ a ((C.voice x i).mono
      ((cap i ki).trans (mul_le_mul_right (pow_le_pow_right₀ one_le_two su) _)) ((fast x).1 i))

end

/-! ## Cascade -/

section

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {v : ℕ → ℝ≥0} {hp : ∀ k, 0 < v k} {S : Finset ℕ} {t : C.Test} {r : ℝ≥0}

theorem stable_ball : E.Stable (C.Ball S t r) :=
  fun a _ h => ⟨C.stage.stable _ a h.1, C.plays_move h.2 a⟩

/-- Chain, decorated with back headers at a common horizon. -/
theorem cascade
    {y : S → ℕ} (e : ∀ x : S, C.Edge x (y x))
    (m J : ℕ) (pj : 1 ≤ J) (jm : J ≤ m)
    (back : ∀ i ≥ J, ∀ x, C.BackAt (e x) i)
    (cap : ∀ k ≥ J, ∀ i ≤ k, v i * r ≤ w i * 2 ^ speedLimit k)
    {z : C.Score} (fast : z ∈ (C.retune v hp).Ball S t r)
    (hdr : ∀ x, C.Header (e x) m z) :
    E.cost {a | C.Hush m (2^speedLimit J) (a • z)} ≤ Fintype.card S * (debit J * 2) := by
  let B := (C.retune v hp).Ball S t r ∩ {z | ∀ x, C.Header (e x) m z}
  let A (u : ℕ) := B ∩ {z | C.Hush m (2^u) z}
  have bst : E.Stable B := fun a _ h =>
    ⟨(C.retune v hp).stable_ball a h.1, fun x => (back _ jm x).stable a (h.2 x)⟩
  have st u : E.Stable (A u) := bst.inter (C.hush_compact _ _).stable
  have start : z ∈ A (speedLimit m) :=
    ⟨⟨fast,hdr⟩,fun x i im => (C.voice x i).mono (cap _ jm i im) ((fast.1 x).1 i)⟩
  suffices E.h (A (speedLimit m)) (A (speedLimit J)) ≤ Fintype.card S * (debit J * 2) from
    E.payMono (E.h_le.mp this _ start) fun _ h => h.2
  refine h_back_chain A st _ pj jm fun k jk km u su us => E.h_le.mpr fun z hz => ?_
  have w := pay_table _ _ (fun x => C.half_hush (e x) m k u km.le su us
    (fun i ki => back _ (jk.trans ki) x) (cap _ jk) hz.1.1.1 (hz.1.2 x) hz.2)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w
  refine E.payMono w fun a wa => ⟨bst a hz.1, fun x i im => ?_⟩
  by_cases mem : x ∈ S
  · exact wa ⟨x,mem⟩ i im
  · have h := (bst a hz.1).1.2.1 x mem
    rw [h]
    exact (C.voice x i).zero _

public theorem slide (bp : C.Backlash S t) (g : Gentle w v) (ready : C.Ready S t) :
    (C.retune v hp).stage.Slide C.stage (C.Plays S t) where
  cuts := ready
  stable a _ h := C.plays_move h a
  reach r c hc := by
    choose y hy e he back using (fun x : S => bp x x.property)
    have d : Tendsto (fun k => Fintype.card S * (debit k * 2)) atTop (𝓝 0) := by
      simpa [nsmul_eq_mul] using
        tendsto_finsetSum Finset.univ (fun (_ : S) _ => debit_double)
    have hh := ENNReal.half_pos hc.ne'
    obtain ⟨J,H⟩ := eventually_atTop.mp
      ((eventually_all.mpr back).and ((g.cap C.w_pos r).and
        ((d.eventually (gt_mem_nhds hh)).and (eventually_ge_atTop 1))))
    let R : ℝ≥0 := 2^speedLimit J
    let T i := {z | C.Hush i R z}
    refine ⟨R, ?_⟩
    suffices E.h ((C.retune v hp).Ball S t r) (⋂ i, T i) ≤ c by
      refine E.h_le.mpr fun z hz => E.payMono (E.h_le.mp this _ hz) fun a ha => ?_
      have h := (C.retune v hp).stable_ball (S := S) (t := t) a hz
      exact ⟨fun x => ⟨fun i => (mem_iInter.mp ha i) x i le_rfl, (h.1 x).2⟩,h.2⟩
    have anti : Antitone T := fun _ _ le _ h x i ij => h x i (ij.trans le)
    rw [C.stage.stone.h_iInter anti.directed_ge (fun i => C.hush_compact i R)]
    refine iSup_le fun i => E.h_le.mpr fun z hz => ?_
    have decay : Tendsto (fun m => ∑ x : S, C.costGear (e x) (z x) (z (y x)) m)
        atTop (𝓝 0) := by
      have p x : C.Horizontal (e x) (z x) (z (y x)) :=
        hz.2.2 x x.property (y x) (hy x) (e x) (he x)
      unfold Horizontal at p
      simpa using tendsto_finsetSum Finset.univ (fun x _ => p x)
    obtain ⟨m,low,jm,im⟩ := ((decay.eventually (gt_mem_nhds hh)).and
      ((eventually_ge_atTop J).and (eventually_ge_atTop i))).exists
    have w := pay_table (fun x a => C.Header (e x) m (a • z))
      (fun x => C.costGear (e x) (z x) (z (y x)) m) (fun _ => le_rfl)
    refine le_trans ?_ (ENNReal.add_halves c).le
    refine E.payBind (w.trans low.le) fun a ha => ?_
    have run := C.cascade e m J (H J le_rfl).2.2.2 jm
      (fun k jk => (H k jk).1) (fun k jk => (H k jk).2.1)
      ((C.retune v hp).stable_ball a hz) ha
    simp_rw [mul_smul]
    exact E.payMono (run.trans (H J le_rfl).2.2.1.le) fun _ h => anti im h

end

end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
