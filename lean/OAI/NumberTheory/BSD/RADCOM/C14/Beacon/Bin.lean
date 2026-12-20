module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open scoped BigOperators
open AddCircle

lemma exists_short (x : UnitAddCircle) : ∃ r : ℝ, (r : UnitAddCircle) = x ∧ |r| = ‖x‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨r - round r, ?_, UnitAddCircle.norm_eq.symm⟩
  rw [coe_sub, (coe_eq_zero_iff _).mpr (show ∃ n : ℤ, n • (1:ℝ) = round r from
    ⟨round r, by rw [zsmul_one]⟩), sub_zero]

namespace Bin
variable (H : ℕ)

def data (x : UnitAddCircle) : ZMod H × ℝ :=
  let r := H * (exists_short x).choose
  (⌊r⌋, Int.fract r)

lemma data_coe (x : ℝ) :
    data H x = ((⌊H * x⌋ : ZMod H), Int.fract (H * x)) := by
  unfold data
  have := (exists_short (x : UnitAddCircle)).choose_spec.1
  generalize (exists_short (x : UnitAddCircle)).choose = y at *
  obtain ⟨n, hn⟩ := (coe_eq_zero_iff _).mp (show ((y - x : ℝ) : UnitAddCircle) = 0 by
    rw [coe_sub, this, sub_self])
  rw [zsmul_one] at hn
  have hy : H * y = H * x + ((H * n : ℤ) : ℝ) := by push_cast; rw [hn]; ring
  dsimp only
  rw [hy, Int.floor_add_intCast, Int.fract_add_intCast]
  simp

def idx (x : UnitAddCircle) : ZMod H := (data H x).1
def res (x : UnitAddCircle) : ℝ := (data H x).2

lemma idx_coe (x : ℝ) : idx H x = (⌊H * x⌋ : ZMod H) := by rw [idx, data_coe]

lemma res_coe (x : ℝ) : res H x = Int.fract (H * x) := by rw [res, data_coe]

lemma idx_add_toAddCircle [NeZero H] (x : UnitAddCircle) (y : ZMod H) :
    idx H (x + ZMod.toAddCircle y) = idx H x + y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [ZMod.toAddCircle_apply, ← coe_add, idx_coe, idx_coe, mul_add,
    mul_div_cancel₀ _ (NeZero.ne _), Int.floor_add_natCast]
  simp

lemma idx_carry (x y : UnitAddCircle) :
    idx H (x+y) - idx H y - idx H x ∈ ({0,1} : Finset (ZMod H)) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← coe_add, idx_coe, idx_coe, idx_coe, mul_add, ← Int.cast_sub, ← Int.cast_sub]
  generalize (H:ℝ) * x = a
  generalize (H:ℝ) * y = b
  have hl : ⌊a⌋ + ⌊b⌋ ≤ ⌊a+b⌋ :=
    Int.le_floor.mpr (by rw [Int.cast_add]; exact add_le_add (Int.floor_le _) (Int.floor_le _))
  have hor : ⌊a+b⌋ - ⌊b⌋ - ⌊a⌋ = 0 ∨ ⌊a+b⌋ - ⌊b⌋ - ⌊a⌋ = 1 := by
    have := Int.le_floor_add_floor a b
    omega
  rcases hor with h|h <;> simp [h]

lemma change_le (x : UnitAddCircle) {t : ℝ} (ht : 0 ≤ t) :
    (if idx H x = idx H (x+t) then (0:ℝ) else 1) ≤
      H*t + res H x - res H (x+t) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← coe_add, idx_coe, idx_coe, res_coe, res_coe,
    show H*t + Int.fract (H*x) - Int.fract (H*(x+t)) =
      ((⌊H*(x+t)⌋ - ⌊H*x⌋ : ℤ):ℝ) by unfold Int.fract; push_cast; ring]
  have h : ⌊H*x⌋ ≤ ⌊H*(x+t)⌋ := Int.floor_mono
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) (Nat.cast_nonneg _))
  split_ifs with he
  · exact Int.cast_nonneg (sub_nonneg.mpr h)
  · rw [← Int.cast_one, Int.cast_le]
    have : ⌊H*x⌋ ≠ ⌊H*(x+t)⌋ := fun h => he (congrArg _ h)
    omega

variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma discrepancy_pos {t : ℝ} (ht : 0 ≤ t)
    (p : ι → UnitAddCircle) (e : Equiv.Perm ι)
    (he : ∀ i, p (e i) = p i + t + t) :
    (𝔼 i, if idx H (p i) = idx H (p i+t) then (0:ℝ) else 1) ≤ 2*H*t := by
  refine le_trans (b := 𝔼 i, (2*H*t + res H (p i) - res H (p (e i))))
    (Finset.expect_le_expect (fun i _ => ?_)) ?_
  · rw [he]
    refine (change_le H (p i) ht).trans ?_
    have h := change_le H (p i+t) ht
    split_ifs at h <;> linarith only [h]
  · rw [Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Fintype.expect_equiv e _ (fun i => res H (p i)) (fun i => rfl)]
    simp

lemma discrepancy (a : UnitAddCircle) (p : ι → UnitAddCircle) (e : Equiv.Perm ι)
    (he : ∀ i, p (e i) = p i + a + a) :
    (𝔼 i, if idx H (p i) = idx H (p i+a) then (0:ℝ) else 1) ≤ 2*H*‖a‖ := by
  obtain ⟨t, rfl, ht⟩ := exists_short a
  rw [← ht]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    exact discrepancy_pos H h p e he
  rw [abs_of_nonpos h]
  refine le_trans (Finset.expect_le_expect (fun i _ => ?_))
    (discrepancy_pos H (neg_nonneg.mpr h) (fun i => p i+t) e.symm (fun i => ?_))
  · rw [coe_neg, add_neg_cancel_right]; simp only [eq_comm, le_refl]
  · rw [coe_neg]
    have := he (e.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    abel

end Bin

abbrev Tor := Fin 2 → UnitAddCircle
abbrev Dig (N : ℕ) := Fin 2 → ZMod N

@[simp] lemma card_dig (N : ℕ) [NeZero N] : Nat.card (Dig N) = N^2 := by
  simp [Dig, Nat.card_eq_fintype_card, ZMod.card]

def torMk {N : ℕ} [NeZero N] : Dig N →+ Tor where
  toFun y i := ZMod.toAddCircle (y i)
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun i => map_add _ (x i) (y i)

def bin (H : ℕ) (x : Tor) : Dig H := fun i => Bin.idx H (x i)

lemma bin_add_torMk {H : ℕ} [NeZero H] (x : Tor) (y : Dig H) :
    bin H (x + torMk y) = bin H x + y := funext fun i => Bin.idx_add_toAddCircle H _ (y i)

lemma bin_carry (H : ℕ) :
    ∃ s : Finset (Dig H), s.card ≤ 4 ∧
      ∀ x y : Tor, bin H (x+y) - bin H y - bin H x ∈ s := by
  let t : Finset (ZMod H) := {0,1}
  refine ⟨Fintype.piFinset fun _ => t, ?_, fun x y =>
    Fintype.mem_piFinset.mpr fun i => Bin.idx_carry H (x i) (y i)⟩
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have ht : t.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  exact (Nat.pow_le_pow_left ht _).trans (by decide)

lemma bin_change_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : ℕ) (a : Tor) (p : ι → Tor) (e : Equiv.Perm ι)
    (he : ∀ i, p (e i) = p i + a + a) :
    (𝔼 i, if bin H (p i) = bin H (p i+a) then (0:ℝ) else 1) ≤ 4*H*‖a‖ := by
  let f (i : ι) (j : Fin 2) : ℝ :=
    if bin H (p i) j = bin H (p i+a) j then 0 else 1
  have h0 (i : ι) (j : Fin 2) : 0 ≤ f i j := by unfold f; split <;> simp
  refine le_trans (b := 𝔼 i, ∑ j, f i j) (Finset.expect_le_expect ?_) ?_
  · intro i _
    split_ifs with h
    · exact Finset.sum_nonneg fun j _ => h0 i j
    · obtain ⟨j, hj⟩ := not_forall.mp (mt funext h)
      have : 1 = f i j := (ite_eq_right hj).symm
      exact this.le.trans (Finset.single_le_sum (fun k _ => h0 i k) (Finset.mem_univ j))
  · rw [Finset.expect_sum_comm]
    refine le_trans (b := ∑ _j : Fin 2, 2*H*‖a‖) (Finset.sum_le_sum fun j _ => ?_) ?_
    · exact (Bin.discrepancy H (a j) (fun i => p i j) e (fun i => congrFun (he i) j)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm a j) (by positivity))
    · simp; linarith

variable {N : ℕ}

lemma dig_kill (y : Dig N) : N • y = 0 := by
  ext
  simp [nsmul_eq_mul]

lemma torMk_injective [NeZero N] : Function.Injective (torMk (N := N)) := fun _ _ h =>
  funext fun i => ZMod.toAddCircle_injective _ (congrFun h i)

lemma torMk_kill [NeZero N] (y : Dig N) : N • torMk y = 0 := by
  rw [← map_nsmul, dig_kill, map_zero]

lemma exists_torMk [NeZero N] (x : Tor) (h : N • x = 0) :
    ∃ y : Dig N, torMk y = x := by
  have (i : Fin 2) : ∃ y : ZMod N, ZMod.toAddCircle y = x i := by
    have hi : N • x i = 0 := congrFun h i
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x i)
    rw [← hr, ← coe_nsmul] at hi
    obtain ⟨k, hk⟩ := (coe_eq_zero_iff _).mp hi
    refine ⟨k, ?_⟩
    rw [ZMod.toAddCircle_intCast, ← hr]
    rw [zsmul_one, nsmul_eq_mul] at hk
    rw [hk, mul_div_cancel_left₀ _ (NeZero.ne _)]
  choose y hy using this
  exact ⟨y, funext hy⟩

variable {G A B : Type} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B] {D : ℕ}

/-- Parametrization of all N-torsion. -/
structure Grid (G : Type) [AddCommGroup G] (N : ℕ) (A : Type) [AddCommGroup A] where
  val : A →+ G
  inj : Function.Injective val
  kill : ∀ a, N • val a = 0
  full : ∀ g, N • g = 0 → ∃ a, val a = g

abbrev Chart (G : Type) [AddCommGroup G] (D : ℕ) := Grid Tor D G

def torGrid (N : ℕ) [NeZero N] : Chart (Dig N) N :=
  ⟨torMk, torMk_injective, torMk_kill, exists_torMk⟩

namespace Grid

def top (h : ∀ g : G, N • g = 0) : Grid G N G :=
  ⟨.id _, fun _ _ => id, h, fun g _ => ⟨g, rfl⟩⟩

lemma kill_self (p : Grid G N A) (a : A) : N • a = 0 := by
  apply p.inj
  rw [map_nsmul, p.kill, map_zero]

lemma enlarge (h : N ∣ D) {g : G} (hg : N • g = 0) : D • g = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_comm, mul_smul, hg, smul_zero]

lemma lift_exists (p : Grid G D B) (f : A →+ G) (hf : ∀ a, D • f a = 0) :
    ∃ g : A →+ B, ∀ a, p.val (g a) = f a := by
  choose g hg using fun a => p.full _ (hf a)
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, hg⟩
  · apply p.inj
    rw [hg, map_zero, map_zero]
  · intro a b
    change g (a+b) = _
    apply p.inj
    rw [hg, map_add, map_add, hg, hg]

lemma sub_exists (p : Grid G D B) (q : Grid G N A) (h : N ∣ D) :
    ∃ r : Grid B N A, ∀ a, p.val (r.val a) = q.val a := by
  obtain ⟨f, hf⟩ := p.lift_exists q.val (fun a => enlarge h (q.kill a))
  refine ⟨⟨f, ?_, ?_, ?_⟩, hf⟩
  · intro a b hab
    exact q.inj (by rw [← hf, ← hf, hab])
  · intro a
    rw [← map_nsmul, q.kill_self, map_zero]
  · intro b hb
    obtain ⟨a, ha⟩ := q.full (p.val b) (by rw [← map_nsmul, hb, map_zero])
    exact ⟨a, p.inj ((hf a).trans ha)⟩

lemma equiv_exists (p : Grid G N A) (q : Grid G N B) :
    ∃ e : A ≃+ B, ∀ a, q.val (e a) = p.val a := by
  obtain ⟨f, hf⟩ := q.sub_exists p (dvd_refl N)
  exact ⟨.ofBijective f.val ⟨f.inj, fun b => f.full b (q.kill_self b)⟩, hf⟩

def comp (p : Grid G D B) (q : Grid B N A) (h : N ∣ D) : Grid G N A where
  val := p.val.comp q.val
  inj := p.inj.comp q.inj
  kill a := by rw [← map_nsmul, q.kill_self, map_zero]
  full g hg := by
    obtain ⟨b, rfl⟩ := p.full g (enlarge h hg)
    obtain ⟨a, rfl⟩ := q.full b (p.inj (by rw [map_nsmul, hg, map_zero]))
    exact ⟨a, rfl⟩

lemma card [NeZero N] (p : Grid G N A) (c : Chart G D) (h : N ∣ D) : Nat.card A = N^2 := by
  obtain ⟨e, _⟩ := (c.comp p h).equiv_exists (torGrid N)
  exact (Nat.card_congr e.toEquiv).trans (card_dig N)

end Grid

def chartOf [Finite G] [NeZero D] (f : G →+ Tor)
    (hf : Function.Injective f) (hk : ∀ g : G, D • g = 0) (hc : Nat.card G = D^2) :
    Chart G D where
  val := f
  inj := hf
  kill g := by rw [← map_nsmul, hk, map_zero]
  full x hx := by
    let := Fintype.ofFinite G
    let p := torGrid D
    obtain ⟨g, hg⟩ := p.lift_exists f (fun a => by rw [← map_nsmul, hk, map_zero])
    have hin : Function.Injective g := fun a b h => hf (by rw [← hg, ← hg, h])
    let e : G ≃ Dig D := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc, card_dig])
    obtain ⟨b, rfl⟩ := p.full x hx
    obtain ⟨a, rfl⟩ := (Finite.injective_iff_surjective_of_equiv e).mp hin b
    exact ⟨a, (hg a).symm⟩

def dot {ι : Type*} [Fintype ι] (x : ι → ℤ) (g : ι → G) : G := ∑ i, x i • g i

namespace Grid
variable {H : ℕ}

lemma bin_shift [NeZero H] (p : Grid G N A) (c : Chart G D)
    (h : N ∣ D) (hH : H ∣ N) (y : Dig H) :
    ∃ a, ∀ g, bin H (c.val (g + p.val a)) = bin H (c.val g) + y := by
  obtain ⟨a, ha⟩ := (c.comp p h).full (torMk y) (enlarge hH (torMk_kill y))
  change c.val (p.val a) = torMk y at ha
  exact ⟨a, fun g => by rw [map_add, ha, bin_add_torMk]⟩

lemma bin_dot_le [Fintype A] {ι : Type*} [Fintype ι] (p : Grid G N A) (c : Chart G D)
    (x : ι → ℤ) (g k : ι → G) (h : ∀ i, (2*N) • (k i - g i) = 0)
    {b r : ℝ} (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ b)
    (hr : ∀ i, dist (c.val (g i)) (c.val (k i)) ≤ r) :
    (𝔼 u, if bin H (c.val (p.val u + dot x g)) = bin H (c.val (p.val u + dot x k))
      then (0:ℝ) else 1) ≤ 4 * H * (Fintype.card ι * (b * r)) := by
  let d := dot x k - dot x g
  have hd : d = ∑ i, x i • (k i - g i) := by simp only [d, dot, smul_sub, Finset.sum_sub_distrib]
  have hkill : N • (d+d) = 0 := by
    rw [← two_nsmul, ← mul_smul, Nat.mul_comm, hd, Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, h, smul_zero]
  have hr' : ‖c.val d‖ ≤ Fintype.card ι * (b*r) := by
    rw [hd, map_sum]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => b*r) ?_).trans (by simp))
    intro i _
    rw [map_zsmul, map_sub]
    exact (norm_zsmul_le ..).trans (mul_le_mul (hx i)
      (by rw [← dist_eq_norm, dist_comm]; exact hr i) (norm_nonneg _) hb)
  obtain ⟨a, ha⟩ := p.full _ hkill
  have ht (u : A) : c.val (p.val u + dot x k) = c.val (p.val u + dot x g) + c.val d := by
    rw [← map_add, add_assoc]
    simp [d]
  simp_rw [ht]
  refine (bin_change_le H (c.val d) (fun u => c.val (p.val u + dot x g))
    (Equiv.addRight a) ?_).trans (mul_le_mul_of_nonneg_left hr' (by positivity))
  intro u
  rw [Equiv.coe_addRight, map_add p.val, ha, add_right_comm, map_add, map_add _ d, add_assoc]

end Grid

/-- Recode a doubled grid using the smaller grid and one of four representatives. -/
lemma dyad_equiv [Finite A] [Finite B] [NeZero N]
    (c : Chart G D) (p : Grid G N A) (q : Grid G (2*N) B) (h : 2*N ∣ D) :
    ∃ (e : Fin 4 × A ≃ B) (rep : Fin 4 → G),
      (∀ i a, q.val (e (i,a)) = p.val a + rep i) ∧ (∀ i, (2*N) • rep i = 0) := by
  have hn : N ∣ 2*N := dvd_mul_left _ _
  obtain ⟨f, hf⟩ := q.sub_exists p hn
  let S := f.val.range
  let z : A ≃+ S := AddMonoidHom.ofInjective f.inj
  let t : (B ⧸ S) × S ≃ B := AddSubgroup.addGroupEquivQuotientProdAddSubgroup.symm
  let := Fintype.ofFinite (B ⧸ S)
  have hc := Nat.card_congr t
  rw [Nat.card_prod, ← Nat.card_congr z.toEquiv, p.card c (hn.trans h), q.card c h,
    mul_pow, Nat.card_eq_fintype_card] at hc
  let w : Fin 4 ≃ B ⧸ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    exact (mul_right_cancel₀ (NeZero.ne _) hc).symm)
  let g (a : Fin 4 × A) := (w a.1).out + f.val a.2
  let proj := QuotientAddGroup.mk' S
  have hg (i) (a) : proj (g (i,a)) = w i := by
    have h1 : proj (w i).out = w i := Quotient.out_eq _
    have h2 : proj (f.val a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    exact (map_add proj _ _).trans (by rw [h1, h2, add_zero])
  have inj : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain rfl : i = j := w.injective (by rw [← hg i a, h, hg])
    obtain rfl : a = b := f.inj (add_left_cancel h)
    rfl
  refine ⟨Equiv.ofBijective g ⟨inj, (Finite.injective_iff_surjective_of_equiv
    ((w.prodCongr z.toEquiv).trans t)).mp inj⟩, fun i => q.val (w i).out, ?_, fun i => q.kill _⟩
  intro i a
  change q.val ((w i).out + f.val a) = _
  rw [map_add, hf, add_comm]

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
