module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.FiberSeed

/-!
# Exact jet ranks for full pencils
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil}

open Grid

section Aux

variable {s t : P.USec} {k : ℕ}

lemma At.freq (hs : P.At k s) (hne : s ≠ 0) :
    ∀ᶠ x in cofinite, P.uVal x s ≠ 0 := by
  filter_upwards [Finset.eventually_cofinite_notMem s.zeros.support] with x hx
  rwa [Ne, ← P.order_ne_zero_iff, ← hs.mem_zeros hne]

lemma At.sum (hs : P.At k s) :
    ∑ m : P.HMon k, s.uni m.1 • P.uMon m.1 = s :=
  (assemble_eq_sum (row P k s)).symm.trans (assemble_row hs)

lemma At.ws (hs : P.At k s) {m} (hm : s.uni m ≠ 0) : P.weight m = k :=
  ((s.pure_uni_iff k).mpr hs) m hm

lemma At.times (hs : P.At k s) {l} (ht : P.At l t) : P.At (k+l) (s*t) := hs.mul ht

lemma At.power (hs : P.At k s) (n : ℕ) : P.At (n*k) (s^n) := hs.pow _

lemma At.power_one (hs : P.At 1 s) (n : ℕ) : P.At n (s^n) := by simpa using hs.power n

variable (P)

lemma at_X_pow (n) : P.At n (P.uX ^ n) := At.power_one P.pure_uX _
lemma at_Y_pow (n) : P.At n (P.uY ^ n) := At.power_one P.pure_uY _


def uJet (x : P.Point) (i : ℕ) : P.USec →ₗ[Qbar] Qbar :=
  PowerSeries.coeff i ∘ₗ (P.uExpansion x).toLinearMap

lemma uJet_zero (x : P.Point) (s : P.USec) : P.uJet x 0 s = P.uVal x s := by
  simp [uJet,uVal_eq]

lemma le_order_iff (x : P.Point) (s : P.USec) (r : ℕ) :
    ↑r ≤ s.order () x ↔ ∀ j < r, P.uJet x j s = 0 := by
  rw [P.order_unit]
  exact ⟨fun h j hj ↦ PowerSeries.coeff_of_lt_order _ ((Nat.cast_lt.mpr hj).trans_le h),
    PowerSeries.nat_le_order _ _⟩

lemma order_one_iff (x : P.Point) (s : P.USec) :
    s.order () x = 1 ↔ P.uVal x s = 0 ∧ P.uJet x 1 s ≠ 0 := by
  rw [← P.uJet_zero]
  have e1 := P.le_order_iff x s 1
  have e2 := P.le_order_iff x s 2
  norm_num only [Nat.forall_lt_succ_right, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and, and_true, Nat.cast_ofNat, Nat.cast_one] at e1 e2
  have : s.order () x < 2 ↔ s.order () x ≤ 1 := _root_.ENat.lt_natCast_add_one_iff (n := 1)
  rw [le_antisymm_iff, ← this, ← not_le, e2, e1]
  tauto

lemma uJet_one_mul (x : P.Point) (s t : P.USec) :
    P.uJet x 1 (s*t) = P.uJet x 1 s * P.uVal x t + P.uJet x 1 t * P.uVal x s := by
  simp [uJet,uVal_eq, PowerSeries.coeff_one_mul]

def jetCost := P.supplyCost + (Finset.univ.sup P.start) * P.deg

lemma le_very : 2 + P.jetCost ≤ P.very * P.deg := by
  let b := Finset.univ.sup P.start
  have h : P.supplyCost ≤ b * P.deg := calc
    _ ≤ ∑ _ : P.Gen, b := Finset.sum_le_sum fun _ hg ↦ Finset.le_sup hg
    _ = _ := by simp [PencilData.deg, mul_comm]
  have hp := P.deg_pos
  unfold jetCost very
  rw [mul_assoc,add_mul,one_mul]
  unfold b at h
  omega

lemma card_hMon_add (k n : ℕ) (hk : Finset.univ.sup P.start ≤ k) :
    Fintype.card (P.HMon (k+n)) = Fintype.card (P.HMon k) + n*P.deg := by
  rw [card_hMon,card_hMon, show n*P.deg = ∑ _ : P.Gen, n by simp [PencilData.deg, mul_comm],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have : P.start g ≤ k := (Finset.le_sup hg).trans hk
  omega

end Aux

lemma IsFull.interpolate (h : P.IsFull) (d : ℕ) (D : P.Point →₀ ℕ)
    (hd : D.sum (fun _ n ↦ n) + P.jetCost ≤ d * P.deg) (f : P.Point → ℕ → Qbar) :
    ∃ s : P.USec, P.At d s ∧ ∀ x j, j < D x → P.uJet x j s = f x j := by
  obtain ⟨n,t,hn,ht,ne,hD⟩ := P.supply D
  have hdn : Finset.univ.sup P.start + n ≤ d := by
    apply (Nat.mul_le_mul_right_iff P.deg_pos).mp
    unfold jetCost at hd
    rw [add_mul]; omega
  obtain ⟨k, rfl⟩ : ∃ k, d = k+n := ⟨d-n, by omega⟩
  let I := (x : t.zeros.support) × Fin (t.zeros x)
  have e : Fintype.card I = n * P.deg := by
    simp [I,Fintype.card_sigma,Finset.sum_attach]
    exact ht.zeros_sum ne
  let F : (P.HMon (k+n) → Qbar) →ₗ[Qbar] I → Qbar :=
    LinearMap.pi fun i ↦ P.uJet i.1 i.2 ∘ₗ assemble P _
  let G := row P (k+n) ∘ₗ LinearMap.mulRight Qbar t ∘ₗ assemble P k
  have ker : F.ker ≤ G.range := by
    intro v hv
    have hvan (x) : t.order () x ≤ (assemble P (k+n) v).order () x := by
      rw [← ht.zeros_eq ne, P.le_order_iff]
      intro j hj
      exact congrFun (LinearMap.mem_ker.mp hv) ⟨⟨x,Finsupp.mem_support_iff.mpr (by omega)⟩,j,hj⟩
    simp_rw [P.order_unit] at hvan
    obtain ⟨s,hs,eq⟩ := h k n t _ ht (pure_assemble v) ne hvan
    refine ⟨row P k s, ?_⟩
    change row P _ (assemble P k (row P k s) * t) = v
    rw [assemble_row hs, ← eq, row_assemble]
  have surj : Function.Surjective F := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    refine Nat.le_antisymm (Submodule.finrank_le _) ?_
    have h₁ := (Submodule.finrank_mono ker).trans G.finrank_range_le
    have h₂ := F.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at h₁ h₂ ⊢
    have := P.card_hMon_add k n (by omega)
    omega
  obtain ⟨v,hv⟩ := surj fun i ↦ f i.1 i.2
  refine ⟨_, pure_assemble v, fun x j hj ↦ ?_⟩
  have hj' := hj.trans_le (hD x)
  exact congrFun hv ⟨⟨x,Finsupp.mem_support_iff.mpr (by omega)⟩,j,hj'⟩

lemma IsFull.jet_at (h : P.IsFull) {k : ℕ} (le : P.very ≤ k) (x : P.Point) (a b : Qbar) :
    ∃ s : P.USec, P.At k s ∧ P.uVal x s = a ∧ P.uJet x 1 s = b := by
  obtain ⟨s,hs,e⟩ := h.interpolate k (Finsupp.single x 2)
    (by simpa using P.le_very.trans (Nat.mul_le_mul_right _ le)) (fun _ j ↦ if j = 0 then a else b)
  exact ⟨s,hs, by rw [← P.uJet_zero,e x 0 (by simp)]; simp, by rw [e x 1 (by simp)]; simp⟩

lemma IsFull.jet (h : P.IsFull) (x : P.Point) (a b : Qbar) :
    ∃ s : P.USec, P.At P.very s ∧ P.uVal x s = a ∧ P.uJet x 1 s = b :=
  h.jet_at le_rfl x a b

lemma IsFull.separate_at (h : P.IsFull) {k : ℕ} (le : P.very ≤ k) {x y : P.Point} (hne : x ≠ y) (a b : Qbar) :
    ∃ s : P.USec, P.At k s ∧ P.uVal x s = a ∧ P.uVal y s = b := by
  obtain ⟨s,hs,e⟩ := h.interpolate k (Finsupp.single x 1 + Finsupp.single y 1)
    (by rw [Finsupp.sum_add_index (by simp) (by simp)]; simpa using P.le_very.trans (Nat.mul_le_mul_right _ le))
    (fun z _ ↦ if x = z then a else b)
  simp only [← P.uJet_zero]
  exact ⟨s,hs,
    by rw [e x 0 (by simp [hne.symm]),_root_.ite_eq_left rfl],
    by rw [e y 0 (by simp [hne]), _root_.ite_eq_right hne]⟩

lemma IsFull.separate (h : P.IsFull) {x y : P.Point} (hne : x ≠ y) (a b : Qbar) :
    ∃ s : P.USec, P.At P.very s ∧ P.uVal x s = a ∧ P.uVal y s = b :=
  h.separate_at le_rfl hne a b

lemma IsFull.taylor (h : P.IsFull)
    {ι : Type} [Fintype ι] (x : ι → P.Point) (hx : Function.Injective x)
    (d : ℕ) (r : ι → ℕ) (hd : (∑ i, r i) + P.jetCost ≤ d * P.deg)
    (f : (i : ι) → Fin (r i) → Qbar) :
    ∃ z, ∀ i, (P.taylor (x i) d (r i)).mulVec z = f i := by
  let D : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm r
  let D' := D.embDomain ⟨x,hx⟩
  have e : D'.sum (fun _ j ↦ j) = ∑ i, r i := by
    rw [Finsupp.sum_embDomain,Finsupp.sum_fintype _ _ (by simp)]
    rfl
  let f' (i) (j : ℕ) := if hj : j < r i then f i ⟨j,hj⟩ else 0
  obtain ⟨s,hs,v⟩ := h.interpolate d D' (by rwa [e]) (Function.extend x f' 0)
  refine ⟨row P d s, fun i ↦ funext fun j ↦ ?_⟩
  have eq : P.inflate d (row P d s) = s.uni := P.inflate_of_pure d ((s.pure_uni_iff _).mpr hs)
  rw [taylor_mulVec,eq,← uExpansion_apply]
  have hxD : D' (x i) = r i := D.embDomain_apply_self ⟨x,hx⟩ _
  change P.uJet (x i) j.val s = _
  rw [v (x i) j (by rw [hxD]; exact j.isLt), hx.extend_apply]
  simp [f',j.isLt]

structure Simple (P : Pencil) (k : ℕ) (s : P.USec) : Prop where
  at_ : P.At k s
  ne : s ≠ 0
  order (x) (hx : P.uVal x s = 0) : s.order () x = 1

variable {k : ℕ} {s : P.USec}

lemma At.mem_zeros_iff (hs : P.At k s) (hne : s ≠ 0) (x) :
    x ∈ s.zeros.support ↔ P.uVal x s = 0 := by
  rw [hs.mem_zeros hne, P.order_ne_zero_iff]

lemma Simple.mem (h : P.Simple k s) (x) :
    x ∈ s.zeros.support ↔ P.uVal x s = 0 :=
  h.at_.mem_zeros_iff h.ne x

lemma Simple.ones (h : P.Simple k s) {x} (hx : x ∈ s.zeros.support) : s.zeros x = 1 := by
  exact_mod_cast (h.at_.zeros_eq h.ne x).trans (h.order x ((h.mem x).mp hx))

lemma Simple.card (h : P.Simple k s) : s.zeros.support.card = k * P.deg := by
  rw [← h.at_.zeros_sum h.ne, Finsupp.sum]
  simpa using Finset.sum_congr (s₁ := s.zeros.support) rfl (fun _ hx ↦ (h.ones hx).symm)

lemma At.simple (hs : P.At k s) (hne : s ≠ 0) (h : k * P.deg ≤ s.zeros.support.card) :
    P.Simple k s := by
  refine ⟨hs,hne,fun x hx ↦ ?_⟩
  rw [← hs.zeros_eq hne, hs.zeros_simple hne ((hs.zeros_card_le hne).antisymm h) x
    ((hs.mem_zeros_iff hne _).mpr hx), Nat.cast_one]

lemma simple_linearForm_iff (P : Pencil) (z : Qbar) :
    P.Simple 1 (P.linearForm z) ↔ P.Clean z := by
  rw [Clean, ← zeros_linearForm_support, Set.ncard_coe_finset]
  constructor
  · intro h; rw [h.card,one_mul]
  · exact fun h ↦ At.simple (P.pure_linearForm z) (P.linearForm_ne_zero z) (by rw [h,one_mul])

/-- Equalities on monomials suffice to infer linear identities. -/
lemma At.zero (hs : P.At k s) (f : P.USec →ₗ[Qbar] Qbar)
    (h : ∀ m : P.HMon k, f (P.uMon m.1) = 0) : f s = 0 := by
  rw [← hs.sum,map_sum]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [map_smul,h,smul_zero]

lemma IsFull.ext (h : P.IsFull) (x y : P.Point) (a : Qbar)
    (he : ∀ m : P.HMon P.very, P.uVal x (P.uMon m.1) = a * P.uVal y (P.uMon m.1)) :
    x = y := by
  by_contra hn
  obtain ⟨s,hs,hx,hy⟩ := h.separate hn 1 0
  have e := hs.zero ((P.uVal x).toLinearMap - a • (P.uVal y).toLinearMap)
    (fun m ↦ sub_eq_zero.mpr (he m))
  simp [hx,hy] at e

lemma IsFull.point_ext (h : P.IsFull) {x y : P.Point}
    (hx : P.x0 x = P.x0 y) (hy : P.y0 x = P.y0 y) (hg : ∀ g, P.g0 x g = P.g0 y g) :
    x = y :=
  h.ext x y 1 fun _ ↦ by rw [uVal_uMon,uVal_uMon,hx,hy,hg,one_mul]

lemma IsFull.jet_not_proportional (h : P.IsFull) (le : P.very ≤ k) (x : P.Point) (a : Qbar)
    (he : ∀ m : P.HMon k, P.uJet x 1 (P.uMon m.1) = a * P.uVal x (P.uMon m.1)) : False := by
  obtain ⟨s,hs,h0,h1⟩ := h.jet_at le x 0 1
  have e := hs.zero (P.uJet x 1 - a • (P.uVal x).toLinearMap)
    (fun m ↦ sub_eq_zero.mpr (he m))
  simp [h0,h1] at e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
