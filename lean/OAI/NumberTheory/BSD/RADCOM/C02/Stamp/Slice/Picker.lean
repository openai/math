module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Relay
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.PilePi
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Banner
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-! # Picker rule for raw hands; word count / soft-max combinatorics -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Slice

open Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology Classical

variable {K : Type} [Field K] {I : Type 1}
  {τ : Type} {D : Decor τ} {L : Layout τ}

/-- A sufficiently high power absorbs a logarithmic loss. -/
lemma power (B : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ B * Real.log (n*N + 1) ≤ n * ε := by
  cases N with
  | zero => exact ⟨1, Nat.one_pos, by simpa using he.le⟩
  | succ N =>
    have ht : Tendsto (fun n : ℕ => (n:ℝ) * N.succ + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ <|
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have lim : Tendsto (fun n : ℕ => B * Real.log ((n:ℝ)*N.succ+1) / n) atTop (𝓝 0) := by
      have hratio := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul B
      have hscale := (tendsto_const_nhds (x := (N.succ:ℝ))).add
        (tendsto_const_nhds.div_atTop (a := (1:ℝ)) tendsto_natCast_atTop_atTop)
      have h := hratio.mul hscale
      rw [mul_zero, zero_mul] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      dsimp
      field_simp
    obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
        (lim.eventually_le_const he)).exists
    exact ⟨n,hn,by simpa [mul_comm] using (div_le_iff₀ (by positivity)).mp h⟩

private lemma norm_cloud (x : Plane) : ‖cloud 1 x‖ = ‖x‖ := by simp [cloud]

section Raw

variable [ScoreAPI] [WidthAPI]

private lemma pick_one {C : Tariff K} (na : ¬ C.arch)
    (P : Price Site C) (g : Card K D L)
    {B : ℝ} (hB : 0 ≤ B) (lay : ∀ j, ‖D.site (L.tag j)‖ ≤ B)
    (bound : ∀ p ∈ g.supp, ‖p‖ ≤ B)
    (w : g.X → ℕ) (N : ℕ) (hw : ∀ x, w x ≤ N) :
    ∃ k ≤ N, D.quote P g ≤ D.quote P (g.slice w k)
        + ↑(10*B * Real.log (N+1)) := by
  have : C.Full := ⟨fun h => (na h).elim⟩
  let v := (D.view L).prod g.view
  let V := v.map (cloud 1)
  let u := insert 0 V.finite_supp.toFinset
  have hu : V.supp ⊆ ↑u := by intro p hp; simp [u,hp]
  have hub : width u ≤ 10*B := by
    apply width_ball hB
    intro p hp
    simp only [u, Finset.mem_insert, Set.Finite.mem_toFinset, V, View.supp_map] at hp
    rcases hp with rfl|⟨q,hq,rfl⟩
    · simpa
    rw [norm_cloud]
    rcases View.supp_prod _ _ hq with h|h
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (View.supp_pi _ h)
      rw [Set.mem_singleton_iff.mp (View.supp_atom _ _ hj)]
      exact lay _
    · exact bound _ h
  let A : Fin (N+1) → D.Let L × g.X → K :=
    fun k x => if w x.2 = k then g.T x.1 x.2 else 0
  have eqn : ∑ k, A k = g.tensor := by
    funext x
    let k : Fin (N+1) := ⟨w x.2,Nat.lt_succ_of_le (hw _)⟩
    simp [A, Gen.tensor, show w x.2 = (k:ℕ) from rfl,
      ← Fin.ext_iff]
  have hs : V.Score (g.s ∘ Prod.snd) := ((D.asGen g).hs.map _)
  have hv : V.Separates := ((D.view_sep L).prod g.sep).map _
  have h := P.score_sum_le hv hs (Finset.insert_nonempty ..) hu A
  rw [eqn, show C.c = 0 from ite_eq_right na, add_zero, mul_zero, zero_mul, WithBot.coe_zero,
    add_zero] at h
  obtain ⟨k,hk⟩ := Finite.exists_max fun k : Fin (N+1) => P.score V (g.s ∘ Prod.snd) (A k)
  refine ⟨k,Nat.le_of_lt_succ k.isLt,
    h.trans ((OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card (width_nonneg _) hk).trans (add_le_add le_rfl ?_))⟩
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  exact WithBot.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_right hub (Real.log_nonneg (by simp)))

theorem picker [CharZero K] {S : Setup K I} {s : Spec S} {F : Hand s D}
    (raw : ∀ {L : Layout τ} (g : I → Card K D L), F.val g = s.ordinary D g) :
    F.Picker := by
  intro L g cg _ w hw ε he
  obtain ⟨N,hN⟩ := hw
  obtain ⟨R,hR⟩ := cg
  obtain ⟨T,hT⟩ := (Set.finite_range (fun j => ‖D.site (L.tag j)‖)).bddAbove
  let B := max 0 (max R T)
  obtain ⟨n,hn,loss⟩ := power (10*B) N he
  let G := fun i => D.pi (fun _ : Fin n => g i)
  let f : ∀ i, (G i).X → ℕ := fun i x => ∑ j, w i (x j)
  let cost (A : I → Card K D (Layout.join (fun _ : Fin n => L))) (t : S.Pair) :=
    D.quote t.2 (A t.1)
  have ev : ∀ᶠ t in s.u, ∃ k ∈ Set.Iic (n*N),
      cost G t ≤ cost (fun i => (G i).slice (f i) k) t + ↑(n*ε) := by
    filter_upwards [s.eventually_fst.mpr hR] with t ht
    refine (pick_one (S.na t.1) t.2 (G t.1)
      (show 0 ≤ B from le_max_left ..) ?_ ?_ (f t.1) (n*N) ?_).imp ?_
    rotate_left 3
    · rintro k ⟨hk,h⟩
      refine ⟨hk,h.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))⟩
      simpa using loss
    · rintro ⟨_,j⟩
      exact (hT (Set.mem_range_self j)).trans ((le_max_right ..).trans (le_max_right ..))
    · intro p hp
      obtain ⟨_,h⟩ := Set.mem_iUnion.mp
        (View.supp_pi (fun _ : Fin n => (g t.1).view) hp)
      exact (ht p h).trans ((le_max_left ..).trans (le_max_right ..))
    · intro x
      exact (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hN t.1 (x j))).trans (by simp)
  obtain ⟨k,-,pick⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).mp ev
  refine ⟨n,hn,k,?_⟩
  have eqn : F.val G = n • F.val g := by
    simpa using F.val_pi (g := fun _ : Fin n => g) fun _ => ⟨R,hR⟩
  rw [← eqn, raw, raw]
  have h := Money.bill_mono pick
  rw [Money.bill_add, Money.bill_coe] at h
  exact h

end Raw

/-! ## Types of binary words -/

abbrev Word (n : ℕ) := Fin n → Bool

def count {n : ℕ} (b : Word n) : Fin (n+1) :=
  ⟨∑ j, (b j).toNat, by
    have h (j : Fin n) : (b j).toNat ≤ 1 := by cases b j <;> decide
    exact Nat.lt_succ_of_le
      ((Finset.sum_le_card_nsmul _ _ _ (fun j _ => h j)).trans (by simp))⟩

abbrev Words {n : ℕ} (k : Fin (n+1)) := {b : Word n // count b = k}

-- also construct a word of given count, to avoid empty
theorem exists_word {n : ℕ} (k : Fin (n+1)) : Nonempty (Words k) := by
  obtain ⟨s,-,hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (show k.val ≤ _ by simpa using Nat.le_of_lt_succ k.isLt)
  refine ⟨fun j => decide (j ∈ s), Fin.ext ?_⟩
  dsimp [count]
  simp [Bool.toNat, Bool.cond_eq_ite, hs]


variable {n : ℕ}

def model (k : Fin (n+1)) : Words k := (exists_word k).some

lemma fiber_card {k : Fin (n+1)} (b : Words k) (c : Bool) :
    Fintype.card {j // b.val j = c} = if c then k.val else n - k.val := by
  have e : Fintype.card {j // b.val j = true} = k.val := by
    rw [Fintype.card_subtype]
    have h := congrArg Fin.val b.property
    simpa [count, Bool.toNat, Bool.cond_eq_ite, ← Finset.sum_filter] using h
  cases c
  · simpa [e] using Fintype.card_subtype_compl (fun j => b.val j = true)
  · simp [e]

/-- Sorting permutation: move position j to corresponding slot of the model word. -/
def sort {k : Fin (n+1)} (b : Words k) : Equiv.Perm (Fin n) :=
  Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq
    ((fiber_card b c).trans (fiber_card (model k) c).symm)

lemma key {k : Fin (n+1)} (b : Words k) (j : Fin n) :
    (model k).val (sort b j) = b.val j :=
  Equiv.ofFiberEquiv_map _ j

variable {U : Ultrafilter I} {w : ℝ}

/-- Predicted price of a type: product cost + number-of-words rent. -/
def rate (w : ℝ) (p : Bool → WithBot (Money U)) (k : Fin (n+1)) :=
  (∑ j, p ((model k).val j)) +
    ↑(Money.cast U (w * Real.log (Nat.card (Words k))))

private def billHom (U : Ultrafilter I) :
    (I → WithBot ℝ) →+ WithBot (Money U) where
  toFun := Money.bill U
  map_zero' := by
    change Money.bill U (fun _ => 0) = 0
    simpa using Money.bill_coe U 0
  map_add' := Money.bill_add _

private lemma power_words (hw : 0 ≤ w) (p : Bool → WithBot (Money U)) (n : ℕ) :
    n • Money.lse w p =
      Money.lse w (fun k : Fin (n+1) =>
        Money.lse w (fun b : Words k => ∑ j, p (b.val j))) := by
  obtain ⟨q,rfl⟩ := Money.joint_bill p
  have s (b : Word n) :
      ∑ j, Money.bill U (q (b j)) = Money.bill U (fun i => ∑ j, q (b j) i) := by
    refine (map_sum (billHom U) (fun j => q (b j)) Finset.univ).symm.trans (congrArg (Money.bill U) ?_)
    funext i; simp
  simp only [s, Money.lse_bill hw]
  refine (map_nsmul (billHom U) n (fun i => soft w fun a => q a i)).symm.trans (congrArg (Money.bill U) ?_)
  funext i
  rw [Pi.smul_apply, OAI.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_fiberwise w count]

lemma power_rate (hw : 0 ≤ w) (p : Bool → WithBot (Money U)) (n : ℕ) :
    n • Money.lse w p = Money.lse w (fun k : Fin (n+1) => rate w p k) := by
  rw [power_words hw]
  congr 1
  funext k
  have := exists_word k
  have s (b : Words k) : ∑ j, p (b.val j) = ∑ j, p ((model k).val j) :=
    Fintype.sum_equiv (sort b) _ _ (by simp [key])
  simp only [s, Money.lse_const hw, rate, Nat.card_eq_fintype_card]

private lemma money_le {x y : WithBot (Money U)}
    (h : x ≠ ⊥ → ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, 0 < n ∧ n • x ≤ n • y + ↑(Money.cast U (n * ε))) :
    x ≤ y := by
  induction x with
  | bot => exact bot_le
  | coe x =>
    specialize h WithBot.coe_ne_bot
    induction y with
    | bot =>
      obtain ⟨n,hn,h⟩ := h _ one_pos
      rw [← WithBot.coe_nsmul, show n • (⊥ : WithBot (Money U)) = ⊥ by
        cases n with
        | zero => omega
        | succ n => rw [succ_nsmul, WithBot.add_bot], WithBot.bot_add] at h
      exact (WithBot.not_coe_le_bot _ h).elim
    | coe y =>
      apply WithBot.coe_le_coe.mpr
      refine Money.le_of_eps fun ε he => ?_
      obtain ⟨n,hn,h⟩ := h ε he
      rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul,
        ← nsmul_eq_mul, map_nsmul, ← WithBot.coe_add,
        ← smul_add, WithBot.coe_le_coe] at h
      exact (nsmul_le_nsmul_iff_right hn.ne').mp h

/-- If all type prices bounded by the product price, and picker holds,
the price is the predicted soft max. -/
lemma rate_eq (hw : 0 ≤ w) {p : Bool → WithBot (Money U)} {x : WithBot (Money U)}
    (lo : ∀ n (k : Fin (n+1)), rate w p k ≤ n • x)
    (hi : x ≠ ⊥ → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∃ k : Fin (n+1), n • x ≤ rate w p k + ↑(Money.cast U (n * ε))) :
    x = Money.lse w p := by
  apply le_antisymm
  · refine money_le fun hx ε he => ?_
    obtain ⟨n,hn,k,hk⟩ := hi hx ε he
    refine ⟨n,hn,hk.trans (add_le_add ?_ le_rfl)⟩
    rw [power_rate hw]
    exact Money.le_lse hw _ k
  · refine money_le fun _ ε he => ?_
    obtain ⟨n,hn,h⟩ := power w 1 he
    refine ⟨n,hn,?_⟩
    rw [power_rate hw]
    refine (Money.lse_le hw (lo n)).trans (add_le_add le_rfl ?_)
    rw [WithBot.coe_le_coe, Money.cast_le, Fintype.card_fin]
    simpa using h

end OAI.NumberTheory.BSD.RADCOM.Stamp.Slice
