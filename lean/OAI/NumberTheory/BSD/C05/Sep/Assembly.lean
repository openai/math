module

public import OAI.NumberTheory.BSD.C05.Sep.Rich
public import OAI.NumberTheory.BSD.C05.Sep.Inputs

import OAI.NumberTheory.BSD.C05.Sep.Retention
import OAI.NumberTheory.BSD.C05.Sep.Sweep
import OAI.NumberTheory.BSD.C05.Sep.Controls
import OAI.NumberTheory.BSD.C05.Sep.Payload
import OAI.NumberTheory.BSD.C05.Flags.Width
import OAI.NumberTheory.BSD.C05.Flags.Soft
import OAI.NumberTheory.BSD.C05.Flags.Rademacher
import OAI.NumberTheory.BSD.Cat.DiagSectors
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open ShaFiniteness HeckeWeil.AR ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open Filter
open Fintype (card)
open scoped Classical BigOperators

namespace Assembly

variable {C : Stage} [C.Full]

/-! ### Tuning and endgame -/

structure Tune (K τ : ℝ) where
  kmin : 1 ≤ K
  tau_pos : 0 < τ
  h : ℕ
  hmin : 10 ≤ h
  fine : 104 * K ^ 2 / h ≤ τ ^ 2
  B : ℝ
  bpos : 0 < B
  clip : 4 * K / B ≤ τ / h
  U : ℝ
  upos : 0 < U
  leave : 8 * B * K ^ 2 / U ≤ τ / h
  M : ℝ
  mk_le : K ≤ M
  mu_le : 2 * U ≤ M
  cost : 160000 * K ^ 2 ≤ M
  width : 2 / M ≤ τ / h

variable {K τ : ℝ}

private lemma tune (hK : 1 ≤ K) (hτ : 0 < τ) : Nonempty (Tune K τ) := by
  obtain ⟨h, hh⟩ := exists_nat_gt (max 10 (104 * K ^ 2 / τ ^ 2))
  have hh' : 10 ≤ h := by cash
  have hpos : (0 : ℝ) < h := by cash
  have kpos : 0 < K := by cash
  let B := 4 * K / (τ / h)
  have bpos : 0 < B := by unfold B; positivity
  let U := 8 * B * K ^ 2 / (τ / h)
  have upos : 0 < U := by unfold U; positivity
  let M := max (max K (2 * U)) (max (160000 * K ^ 2) (2 / (τ / h)))
  have hmax : max (max K (2 * U)) (max (160000 * K ^ 2) (2 / (τ / h))) ≤ M := le_rfl
  simp only [max_le_iff] at hmax
  have mpos : 0 < M := kpos.trans_le hmax.1.1
  refine ⟨⟨hK, hτ, h, hh', ?_, B, bpos, ?_, U, upos, ?_, M, hmax.1.1, hmax.1.2, hmax.2.1, ?_⟩⟩
  · cash only [hh, hτ, hpos]
  · rw [div_le_iff₀ bpos, mul_comm (τ / h), ← div_le_iff₀ (by positivity)]
  · rw [div_le_iff₀ upos, mul_comm (τ / h), ← div_le_iff₀ (by positivity)]
  · rw [div_le_iff₀ mpos, mul_comm, ← div_le_iff₀ (by positivity)]
    exact hmax.2.2

lemma cap_size {L : Type*} [RankLat L] (hK : 0 ≤ K) {x : F L} (hx : InCap (-K) K x) :
    size x ^ 2 ≤ K ^ 2 * total L := by
  have hp : size x ^ 2 ≤ K * (Real.sqrt (total L) * size x) := by
    calc
      _ ≤ K * d1 x 0 := by
        simpa using (le_abs_self _).trans (hx.abs_pair_sub_le x 0)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [rate_F, size] using d1_le x 0) hK
  cash [size_nonneg x, total_nonneg L, (size x - K * Real.sqrt (total L)) ^ 2]

lemma scale_cost {S P : Type} [Finite S] [Fintype P]
    {X : S → C.Obj} (π : S → Equiv.Perm P) (x : (C.pi X).Flt) {a : ℝ} (ha : 0 ≤ a) :
    permCost π (dil a x) = a ^ 2 * permCost π x := by
  have cpy : Flt.copies (Bits P) (dil a x) = dil a (Flt.copies (Bits P) x) := by
    rw [copies_eq_push, copies_eq_push]
    exact (embed_copies ..).toPush.pushF_dil ..
  have move (y) : (bitPerm X π).mapF (dil a y) = dil a ((bitPerm X π).mapF y) :=
    (bitPerm X π).embed_map.toPush.pushF_dil ..
  unfold permCost
  rw [cpy, move, dist_dil ha, mul_pow, mul_div_assoc]

lemma Tune.shift (T : Tune K τ) (n : ℕ) (P : Type) [Fintype P] :
    T.U / Real.sqrt (card P) * Real.sqrt n ≤
      T.M * Real.sqrt ((n : ℝ) / card (P ⊕ P)) := by
  rw [Fintype.card_sum, Nat.cast_add, ← two_mul, Real.sqrt_div (Nat.cast_nonneg _),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = (Real.sqrt 2 * T.U) * (Real.sqrt n / (Real.sqrt 2 * Real.sqrt (card P))) := by
      rw [← div_div, ← mul_div_assoc, mul_comm (Real.sqrt 2), mul_assoc T.U,
        mul_div_cancel₀ _ (by positivity)]
      ring
    _ ≤ _ := by
      gcongr
      cash only [T.upos, T.mu_le]

variable (T : Tune K τ)

lemma Tune.finish {n : ℕ} (hn : 0 < n)
    {S P : Type} [Fintype S] [Nonempty S] [Fintype P] [Nonempty P] [DecidableEq P]
    (σ : S → Equiv.Perm P) (X : S → C.Obj) (hv : ∀ s, (X s).vol = 1)
    (t : Finset P) (z : (C.pi X).Flt) (sim : Simple z) (cap : InCap (-K) K z)
    (cheap : permCost (Bank.right σ) z ≤ 40000 * K^2 / n * (C.pi X).vol)
    (proj : ∀ i ∈ t, ∀ j b, (maskHom X {s | σ s i = j}).map (cut z b) ≤
      cut z (b - T.U / Real.sqrt (card P)))
    (low : τ / T.h * (C.pi X).vol ≤ Retention.mean (sectors X) σ n z t) :
    Nonempty (Record C T.M n) := by
  have hr : 0 < card P := Fintype.card_pos
  have hu : 0 < T.U / Real.sqrt (card P) := div_pos T.upos (by positivity)
  have hn' : 0 < Real.sqrt n := by positivity
  have hv' : 0 ≤ (C.pi X).vol := len_nonneg _
  refine ⟨{
    S := S
    P := P ⊕ P
    X := X
    vol_one := hv
    π := Bank.exchange σ t
    flag := dil (Real.sqrt n) z
    simple := sim.dil _
    cap := ?_
    cost := ?_
    L := _
    L_pos := mul_pos hu hn'
    L_le := T.shift n P
    proj := ?_
    lower := ?_
  }⟩
  · refine (cap.dil hn'.le).mono ?_ ?_ <;> cash only [hn', T.mk_le]
  · rw [scale_cost _ _ hn'.le, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ n * (4 * (40000 * K^2 / n * (C.pi X).vol)) := by
        gcongr
        exact (Bank.exchange_cost σ t z).trans (by gcongr)
      _ = (C.pi X).vol * (160000 * K^2) := by
        have h : (n : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left T.cost hv'
  · intro i j a
    rw [cut_dil hn', cut_dil hn', sub_div, mul_div_cancel_right₀ _ hn'.ne']
    exact Bank.exchange_proj σ t (antitone_cut z (sub_le_self _ hu.le))
      (fun k hk l => proj k hk l _) i j
  · refine le_trans ?_ (Retention.pooled_dil_exchange _ _ hn z t)
    cash only [hn, hv', T.width, low]

/-! ### Sector signs and masks -/

section

variable {S : Type} [Fintype S] (X : S → C.Obj) (s : Set S)

abbrev τs [C.Rational] := (sectorSigns X).act s

lemma push_τ [C.Rational] (x : (C.pi X).Flt) :
    pushF (τs X s) x = (mirrorIso X s).mapF x := by
  apply cut_ext
  intro t
  rw [(τs X s).toPush.cut_pushF, Iso.cut_mapF]
  exact sectorSigns_act ..

def liftMap (I : Type) [Finite I] :
    (C.copies I (C.pi X)).End :=
  Hom.piMap (fun _ => mirror X s)

omit [C.Full] in
lemma liftMap_twice (I : Type) [Finite I] :
    Function.Involutive (liftMap X s I) := by
  intro v; funext i; exact mirror_involutive X s (v i)

def liftIso (I : Type) [Finite I] :=
  (liftMap X s I).rIso (liftMap_twice X s I).bijective

lemma lift_twice (I : Type) [Finite I] :
    liftIso X s I * liftIso X s I = 1 := by
  ext1 U
  have e : (liftMap X s I).comp (liftMap X s I) = ShaFiniteness.Stage.Obj.id _ :=
    Hom.ext (liftMap_twice X s I)
  rw [RIso.mul_apply]
  unfold liftIso
  rw [Hom.rIso_apply, Hom.rIso_apply, ← Hom.comp_map, e, Hom.id_map]
  rfl

lemma lift_copy [C.Rational] (I : Type) [Finite I] (U) :
    Cut.pi (fun _ : I => τs X s U) = liftIso X s I (Cut.pi (fun _ => U)) := by
  unfold τs liftIso
  rw [sectorSigns_act, Hom.rIso_apply]
  exact (Cut.piMap_map_pi (fun _ => mirror X s) _).symm

lemma lift_bitPerm {P : Type} [Finite P] (π : S → Equiv.Perm P) (U) :
    (bitPerm X π).hom.map (liftIso X s (Bits P) U) =
      liftIso X s (Bits P) ((bitPerm X π).hom.map U) := by
  have e : (bitPerm X π).hom.comp (liftMap X s (Bits P)) =
      (liftMap X s (Bits P)).comp (bitPerm X π).hom := by
    apply Hom.ext; intro v
    funext b i
    change mirror X s (v (b ∘ π i)) i = mirror X s (bitPerm X π v b) i
    rw [mirror_apply, mirror_apply, bitPerm_apply]
  unfold liftIso
  rw [Hom.rIso_apply, Hom.rIso_apply, ← Hom.comp_map, e, Hom.comp_map]

variable [C.Rational]

lemma τ_twice : τs X s * τs X s = 1 :=
  (sectorSigns X).act_mul_self _

omit [C.Full] in
-- as in BSD.Cat.DiagSigns
lemma of_double_mem {Y : C.Obj} {U : Y.Cut} {v : Y} (hv : v + v ∈ U) : v ∈ U := by
  let w : U.sub := ⟨_, hv⟩
  have e : U.incl (C.rat.map _ (1 / 2) w) = v := by
    rw [C.rat.comm_apply]
    change C.rat.map _ _ (v + v) = _
    rw [map_add, ← Hom.add_apply, ← map_add, add_halves, map_one, Hom.one_apply]
  rw [← e]
  exact U.incl_mem _

lemma mask_le (x : (C.pi X).Flt) {a : ℝ} (ha : 0 ≤ a)
    (hx : pushF (τs X s) x ≤ shift x a) (b : ℝ) :
    (maskHom X s).map (cut x b) ≤ cut x (b - a) := by
  have ht := le_iff_cut.mp hx b
  rw [(τs X s).toPush.cut_pushF, τs, sectorSigns_act, maskHom_compl,
    sub_sub, cut_shift] at ht
  rw [Hom.map_le] at ht ⊢
  intro v hv
  let V : (C.pi X).Cut := cut x (b - a)
  have hi : v ∈ V := antitone_cut x (sub_le_self _ ha) hv
  have := V.sub_mem hi (ht hv)
  apply of_double_mem
  simpa only [Hom.sub_apply, Hom.one_apply, Hom.add_apply, sub_sub_cancel] using this

end

/-- Cheap masks give nearby flags split by the sampled exchange events. -/
lemma nearby [C.Rational] {n h : ℕ} (ℓ : Layout n h)
    {X : ℓ.D → C.Obj} (x : (C.pi X).Flt) (ω : ℓ.Sample) :
    ∃ y : (C.pi X).Flt,
      (∀ i ∈ Strata.sample ℓ.strata ω, ∀ j,
        pushF (τs X {s | ℓ.route.σ s i = j}) y = y) ∧
      dist x y ^ 2 ≤ 𝔼 b, dist x ((mirrorIso X (ℓ.mask ω b)).mapF x) ^ 2 := by
  obtain ⟨y, hy, he⟩ := (sectorSigns X).exists_fits x (ℓ.mask ω) (ℓ.mask_symmetry ω)
    (ℓ.label ω) (ℓ.mask_separates ω)
  refine ⟨y, ?_, ?_⟩
  · intro i hi j
    obtain ⟨f, hf⟩ := ℓ.read ω hi
    have e : {s | ℓ.route.σ s i = j} = ℓ.label ω ⁻¹' {v | f v = j} := by
      ext
      simp [hf]
    rw [e]
    exact (sectorSigns X).pushF_act_of_fits_coarsen _ _ hy
  · simp_rw [← push_τ]
    exact he

/-! ### Softening sweep -/

variable [C.Rational]

/-- Properties needed of the softening update, on the sector decomposition.
We construct this below from the lattice-level softening theory. -/
structure Update {S : Type} [Fintype S] (X : S → C.Obj) (a : ℝ) where
  nn : 0 ≤ a
  soft : Set S → (C.pi X).Flt → (C.pi X).Flt
  simple (s) {x} : Simple x → Simple (soft s x)
  cap (s) {x lo hi} : InCap lo hi x → InCap lo hi (soft s x)
  cheap (s x) {R : Type} [Fintype R] (π : S → Equiv.Perm R) :
    permCost π (soft s x) ≤ permCost π x
  near (s x y) : pushF (τs X s) y = y → dist (soft s x) y ≤ dist x y
  contract (s x y) : d1 (soft s x) (soft s y) ≤ d1 x y
  drop (s x) : size (soft s x) ^ 2 + a * d1 (soft s x) x ≤ size x ^ 2
  improve (s x) : pushF (τs X s) (soft s x) ≤ shift (soft s x) a
  keep (s t x) : pushF (τs X s) x ≤ shift x a →
    pushF (τs X s) (soft t x) ≤ shift (soft t x) a

namespace Update

variable {S P : Type} [Fintype S] {X : S → C.Obj}
  {a : ℝ} (u : Update X a) (σ : S → Equiv.Perm P)

def sweep : Sweep (P × P) P (C.pi X).Flt where
  pos := Prod.fst
  step ij := u.soft {s | σ s ij.1 = ij.2}

variable [Fintype P] [DecidableEq P] (x : (C.pi X).Flt) (t : Finset P)

def wave : (C.pi X).Flt := (u.sweep σ).final t x

lemma simple_wave (hx : Simple x) : Simple (u.wave σ x t) :=
  (u.sweep σ).preserved Simple hx (fun _ _ _ => u.simple _)

lemma cap_wave (hx : InCap (-K) K x) : InCap (-K) K (u.wave σ x t) :=
  (u.sweep σ).preserved (InCap (-K) K) hx (fun _ _ _ => u.cap _)

lemma cheap_wave {R : Type} [Fintype R] (π : S → Equiv.Perm R) :
    permCost π (u.wave σ x t) ≤ permCost π x :=
  (u.sweep σ).preserved (fun y => permCost π y ≤ permCost π x) le_rfl
    (fun _ _ _ h => (u.cheap ..).trans h)

lemma proj_wave (i) (hi : i ∈ t) (j b) :
    (maskHom X {s | σ s i = j}).map (cut (u.wave σ x t) b) ≤
      cut (u.wave σ x t) (b - a) :=
  mask_le X _ _ u.nn ((u.sweep σ).established x
    (fun y => pushF (τs X {s | σ s i = j}) y ≤ shift y a)
    (fun _ _ _ => u.keep _ _ _) (i,j) hi (u.improve _)) b

lemma near_wave (y : (C.pi X).Flt)
    (hy : ∀ i ∈ t, ∀ j, pushF (τs X {s | σ s i = j}) y = y) :
    dist x (u.wave σ x t) ^ 2 ≤ 4 * dist x y ^ 2 := by
  have h : dist (u.wave σ x t) y ≤ dist x y :=
    (u.sweep σ).preserved (fun z => dist z y ≤ dist x y) le_rfl
      (fun ij hi _ h => (u.near _ _ _ (hy ij.1 hi ij.2)).trans h)
  rw [dist_comm] at h
  cash only [dist_triangle x y (u.wave σ x t), h,
    dist_nonneg (x := x) (y := u.wave σ x t)]

lemma delete_wave :
    a * ∑ i ∈ t, d1 (u.wave σ x t) (u.wave σ x (t.erase i)) ≤ size x ^ 2 := by
  rw [Finset.mul_sum]
  refine (le_add_of_nonneg_left (sq_nonneg (size (u.wave σ x t)))).trans ?_
  refine (u.sweep σ).deletion (fun y z => a * d1 y z) (fun y => size y ^ 2)
    (fun _ => by simp) ?_ ?_ (fun _ _ => u.drop ..) t x
  · intro p q r
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (d1_triangle p q r) u.nn
  · exact fun _ _ _ => mul_le_mul_of_nonneg_left (u.contract ..) u.nn

end Update

lemma Tune.retained {n : ℕ} (ℓ : Layout n T.h)
    (X : ℓ.D → C.Obj) (hv : ∀ s, (X s).vol = 1)
    (x : (C.pi X).Flt) (sim : Simple x) (cap : InCap (-K) K x)
    (u : Update X (T.U / Real.sqrt (card ℓ.P)))
    (hfull : 8 * τ * (C.pi X).vol ≤ Retention.mean (sectors X) ℓ.route.σ n x Finset.univ)
    (hr : permCost (Bank.right ℓ.route.σ) x ≤ (40000 * K ^ 2 / n) * (C.pi X).vol)
    (hm : (𝔼 ω, 𝔼 b, dist x ((mirrorIso X (ℓ.mask ω b)).mapF x) ^ 2) ≤
      (26 * K ^ 2 / T.h) * (C.pi X).vol) :
    Nonempty (Record C T.M n) := by
  let z := u.wave ℓ.route.σ x
  have kpos : 0 < K := one_pos.trans_le T.kmin
  have vpos : 0 ≤ (C.pi X).vol := len_nonneg _
  have hnear : 𝔼 ω, dist x (z (Strata.sample ℓ.strata ω)) ^ 2 ≤ τ ^ 2 * (C.pi X).vol := by
    calc
      _ ≤ 𝔼 ω, 4 * (𝔼 b, dist x ((mirrorIso X (ℓ.mask ω b)).mapF x) ^ 2) := by
        refine Finset.expect_le_expect (fun ω _ => ?_)
        obtain ⟨y, hy, h⟩ := nearby ℓ x ω
        exact (u.near_wave ℓ.route.σ x _ y hy).trans (by gcongr)
      _ ≤ _ := by
        rw [← Finset.mul_expect]
        cash only [hm, vpos, T.fine]
  have sizeX : size x ^ 2 ≤ 2 * K ^ 2 * (C.pi X).vol :=
    (cap_size kpos.le cap).trans (show K ^ 2 * (C.pi X).vol ≤ _ by cash only [vpos])
  obtain ⟨t, low⟩ := Retention.retain (sectors X) ℓ.route.σ ℓ.strata z ℓ.n_pos kpos T.tau_pos
    T.bpos (by rw [ℓ.card_H]; exact T.clip) T.upos (by rw [ℓ.card_H]; exact T.leave)
    x hfull hnear
    (fun t => cap_size kpos.le (u.cap_wave ℓ.route.σ x t cap))
    (fun t => (u.delete_wave ℓ.route.σ x t).trans sizeX)
  rw [ℓ.card_H] at low
  exact T.finish ℓ.n_pos ℓ.route.σ X hv t (z t)
    (u.simple_wave _ _ _ sim) (u.cap_wave _ _ _ cap)
    ((u.cheap_wave _ _ _ _).trans hr) (u.proj_wave _ _ _) low

/-! ### Single step -/

variable {S : Type} [Fintype S] (X : S → C.Obj) {a : ℝ}

lemma cost_soft (s : Set S) (x) {R : Type} [Fintype R] (π : S → Equiv.Perm R) :
    permCost π ((τs X s).soft a x) ≤ permCost π x := by
  let g := liftIso X s (Bits R)
  have copy : Flt.copies (Bits R) ((τs X s).soft a x) =
      g.soft a (Flt.copies (Bits R) x) := by
    rw [copies_eq_push, copies_eq_push]
    exact (τs X s).pushF_soft (embed_copies ..) g (lift_copy X s _) ..
  have perm (y) : (bitPerm X π).mapF (g.soft a y) = g.soft a ((bitPerm X π).mapF y) :=
    g.pushF_soft (bitPerm X π).embed_map g (lift_bitPerm X s π) ..
  unfold permCost
  rw [copy, perm]
  gcongr
  exact g.dist_soft (lift_twice ..) ..

def update (ha : 0 ≤ a) : Update X a where
  nn := ha
  soft s := (τs X s).soft a
  simple s _ h := h.soft _ _
  cap s := (τs X s).inCap_soft ha
  cheap := cost_soft X
  near s x y hy := by
    have h := (τs X s).dist_soft (τ_twice ..) a x y
    rwa [(τs X s).soft_of_fixed ha hy] at h
  contract s := (τs X s).d1_soft (τ_twice ..) a
  drop s x := by
    rw [← le_sub_iff_add_le', d1_comm]
    exact (τs X s).soft_energy (τ_twice ..) ha x
  improve s := (τs X s).pushF_soft_le (τ_twice ..) ha
  keep s t _ := (τs X t).pushF_soft_preserve _ ((sectorSigns X).act_comm s t) a

end Assembly

open Assembly

/-! ### Uniform assembly -/

theorem Schedule.uniform [BinaryGate] (s : Schedule) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop,
      ∀ {C : Stage} [C.Full] [C.Rational], Good C s → Nonempty (Record C M n) := by
  obtain ⟨δ, hδ, b, hb, gate⟩ := BinaryGate.exists_gate s.K s.one_le
  obtain ⟨c, hc, cmp⟩ := Blocks.width_sign_compare s.K b s.one_le hb
  obtain ⟨T⟩ := tune s.one_le (show 0 < c / 16 by positivity)
  refine ⟨T.M, s.one_le.trans T.mk_le, ?_⟩
  filter_upwards [eventually_ge_atTop (T.h * 4096),
    (tendsto_const_div_atTop_nhds_zero_nat (2 * s.K)).eventually_le_const hδ] with n hn δn
  intro C _ _ hs
  obtain ⟨ℓ, large⟩ := Layout.exists_large T.hmin
    (show T.h ≤ n / 4096 by omega) (s.minCard (1 / n))
  obtain ⟨g, hg, test⟩ := gate ℓ.D ℓ.large ℓ.power
  obtain ⟨X, x, hv, sim, cap, swap, cheap, hr, hm⟩ := ℓ.obtain_flag hs large g hg
  obtain ⟨t, ht⟩ := test X hv x sim cap swap (cheap.trans δn)
  have vol : (C.pi (fun _ : ℓ.D => X)).vol = card ℓ.D := by simp [vol_pi, hv]
  rw [← vol] at ht hr hm
  refine T.retained ℓ _ (fun _ => hv) x sim cap (update _ ?_) ?_ hr hm
  · exact div_nonneg T.upos.le (Real.sqrt_nonneg _)
  · rw [show 8 * (c / 16) = c / 2 by ring, div_mul_eq_mul_div]
    exact Retention.full_lower _ ℓ.route (card_alphabet _) ℓ.scatter_le x _
      (mul_nonneg hc.le (len_nonneg _))
      (cmp _ x (cap_size s.pos.le cap) t ht)

public theorem separation [BinaryGate] : Separation where
  rich h := by
    obtain ⟨s, hs⟩ := h
    obtain ⟨M, hM, h⟩ := s.uniform
    exact ⟨M, hM, h.mono (fun _ hn => hn hs)⟩

end OAI.NumberTheory.BSD.Sep
