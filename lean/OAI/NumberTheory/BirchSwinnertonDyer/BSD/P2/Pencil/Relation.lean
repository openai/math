module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Interpolation

/-!
# A separable relation

For two independent sections s,t (assume s has a zero not shared with t),
and a third u nonzero (all same weight), produce a homogeneous polynomial
relation with u-Euler-derivative nonzero. This will give simple zeros
of a pencil.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil}

open Finset

/-- Nonproportional sections s,t, certified by one zero of s. -/
structure Duo (P : Pencil) (w : ℕ) (s t : P.USec) : Prop where
  large : P.very ≤ w
  left : P.At w s
  right : P.At w t
  left_ne : s ≠ 0
  spot : ∃ x, P.uVal x s = 0 ∧ P.uVal x t ≠ 0

namespace Duo

variable {w : ℕ} {s t : P.USec}

lemma right_ne (h : P.Duo w s t) : t ≠ 0 := by
  obtain ⟨_,_,ht⟩ := h.spot
  rintro rfl
  simp at ht

lemma sub_ne (h : P.Duo w s t) (z : Qbar) : s - z • t ≠ 0 := by
  obtain ⟨x,hs,ht⟩ := h.spot
  intro he
  obtain rfl := sub_eq_zero.mp he
  simp [ht] at hs
  apply h.left_ne
  rw [hs,zero_smul]

lemma at_sub (h : P.Duo w s t) (z : Qbar) : P.At w (s - z • t) :=
  h.left.sub (h.right.smul z)

abbrev Pair (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

def j (b : Pair n) := b.2.val


def mon (s t u : P.USec) (b : Pair n) : P.USec :=
  (s ^ b.1.val * t ^ (n - b.1.val)) * (u ^ j b * t ^ (n - j b))

def ev (s t u : P.USec) : (Pair n → Qbar) →ₗ[Qbar] P.USec where
  toFun c := ∑ b, c b • mon s t u b
  map_add' := by simp [add_smul,sum_add_distrib]
  map_smul' := by simp [smul_sum, smul_smul]

def euler (c : Pair n → Qbar) : Pair n → Qbar := fun b ↦ j b * c b

structure Rel (P : Pencil) (s t u : P.USec) where
  n : ℕ
  c : Pair n → Qbar
  van : ev s t u c = 0
  ne : ev s t u (euler c) ≠ 0

variable {u : P.USec}

lemma at_mon (h : P.Duo w s t) (hu : P.At w u) (b : Pair n) :
    P.At ((2*n)*w) (mon s t u b) := by
  unfold mon
  have eq : 2*n = b.1.val + (n - b.1.val) + (j b + (n - j b)) := by unfold j; omega
  rw [eq,add_mul,add_mul,add_mul]
  exact ((h.left.power _).times (h.right.power _)).times
    ((hu.power _).times (h.right.power _))

lemma at_ev (h : P.Duo w s t) (hu : P.At w u) (c : Pair n → Qbar) :
    P.At ((2*n)*w) (ev s t u c) := Sec.pure_sum fun _ _ ↦ (h.at_mon hu _).smul _

open Grid in
private lemma dep (h : P.Duo w s t) (hu : P.At w u) :
    ∃ n, Set.Nonempty {c : Pair n → Qbar | c ≠ 0 ∧ ev s t u c = 0} := by
  let m := (2*w + 1)*P.deg
  let n := m + 1
  have lt : Fintype.card (P.HMon ((2*n)*w)) < Fintype.card (Pair n) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ _ := P.card_hMon_upper _
      _ ≤ ((2*n)*w + n)*P.deg := by gcongr; exact Nat.one_le_iff_ne_zero.mpr (by simp [n])
      _ = n*m := by unfold m; ring
      _ < n*n := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
  let f := row P ((2*n)*w) ∘ₗ ev (n := n) s t u
  obtain ⟨c,hc,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simpa [Module.finrank_pi] using lt))
  refine ⟨n,c,ne,?_⟩
  change row P _ (ev s t u c) = 0 at hc
  rw [← assemble_row (h.at_ev hu c),hc,map_zero]

lemma relation (h : P.Duo w s t) (hu : P.At w u) (hne : u ≠ 0) :
    Nonempty (Rel P s t u) := by
  obtain ⟨n,H⟩ := h.dep hu
  let sp (c : Pair n → Qbar) := univ.filter fun b ↦ c b ≠ 0
  have mem (c) (b) : b ∈ sp c ↔ c b ≠ 0 := by simp [sp]
  obtain ⟨c,⟨hc,he⟩,hmin⟩ := (measure (fun c ↦ (sp c).card)).wf.has_min _ H
  refine ⟨⟨n,c,he,?_⟩⟩
  intro bad
  have hsp : (sp c).Nonempty := by
    by_contra h0
    exact hc (funext fun b ↦ by_contra fun ne ↦ h0 ⟨b,(mem c b).mpr ne⟩)
  obtain ⟨a,ha,hmi⟩ := exists_min_image _ (fun b ↦ b.1.val) hsp
  let d := euler c - (j a : Qbar) • c
  have eq (b) : d b = (j b - (j a : Qbar)) * c b := by simp [d,euler,sub_mul]
  have hd : d = 0 := by
    by_contra ne
    apply hmin d ⟨ne,by rw [map_sub,map_smul,bad,he,smul_zero,sub_self]⟩
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨a,ha, by simp [mem,eq]⟩
    · intro b
      rw [mem,mem,eq]; exact right_ne_zero_of_mul
  have hj (b) (hb : c b ≠ 0) : j b = j a := by
    have hv := congrFun hd b
    rwa [eq,Pi.zero_apply,mul_eq_zero,or_iff_left hb,sub_eq_zero,Nat.cast_inj] at hv
  let f (b : Pair n) := s ^ (b.1.val - a.1.val) * t ^ (n - b.1.val)
  let r := s ^ a.1.val * (u ^ j a * t ^ (n - j a))
  have van : ∑ b, c b • f b = 0 := by
    have rn : r ≠ 0 := mul_ne_zero (pow_ne_zero _ h.left_ne)
      (mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ h.right_ne))
    apply mul_left_cancel₀ rn
    rw [mul_sum,mul_zero,← he]
    apply sum_congr rfl
    intro b _
    by_cases hb : c b = 0
    · simp [hb]
    rw [mul_smul_comm]
    unfold r f mon
    rw [hj b hb,mul_mul_mul_comm, ← pow_add,
      Nat.add_sub_of_le (hmi b ((mem c b).mpr hb))]
    ac_rfl
  obtain ⟨x,hx,ht⟩ := h.spot
  have hv := congrArg (P.uVal x) van
  simp only [map_sum,map_smul,smul_eq_mul,f,map_mul,map_pow,hx,map_zero] at hv
  rw [sum_eq_single_of_mem a (mem_univ _)] at hv
  · simp [(mem c a).mp ha,ht] at hv
  · intro b _ hba
    by_cases hb : c b = 0
    · simp [hb]
    have : b.1.val ≠ a.1.val := fun eq ↦
      hba (Prod.ext (Fin.ext eq) (Fin.ext (hj b hb)))
    have := hmi b ((mem c b).mpr hb)
    rw [zero_pow (by omega),zero_mul,mul_zero]

def Rel.der (r : Rel P s t u) := ev s t u (euler r.c)

lemma Rel.der_at (r : Rel P s t u) (h : P.Duo w s t) (hu : P.At w u) :
    P.At ((2*r.n)*w) r.der := h.at_ev hu _

/-- A common logarithmic derivative for s,t is shared by u
at points away from exceptional zeros. -/
lemma Rel.common (r : Rel P s t u) (x : P.Point)
    (hd : P.uVal x r.der ≠ 0) (hu : P.uVal x u ≠ 0)
    (a : Qbar)
    (hs : P.uJet x 1 s = a * P.uVal x s)
    (ht : P.uJet x 1 t = a * P.uVal x t) :
    P.uJet x 1 u = a * P.uVal x u := by
  let W (s : P.USec) (a : Qbar) := P.uJet x 1 s = a * P.uVal x s
  have mul {s t} {a b} (hs : W s a) (ht : W t b) : W (s*t) (a+b) := by
    unfold W
    rw [P.uJet_one_mul, hs,ht,map_mul]
    ring
  have pow {s a} (hs : W s a) (n : ℕ) : W (s^n) (n*a) := by
    induction n with
    | zero => simp [W,uJet]
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact mul ih hs
  let d := P.uJet x 1 u / P.uVal x u - a
  have wu : W u (a+d) := by
    unfold W d; rw [add_sub_cancel,div_mul_cancel₀ _ hu]

  have mon' (b : Pair r.n) : W (mon s t u b) (2*r.n*a + d*j b) := by
    have e : 2*r.n*a + d*j b =
        (b.1.val*a + ↑(r.n-b.1.val)*a) + (j b*(a+d) + ↑(r.n-j b)*a) := by
      rw [Nat.cast_sub b.1.isLt.le,Nat.cast_sub (show j b ≤ r.n from b.2.isLt.le)]
      ring
    rw [e]
    exact mul (mul (pow hs _) (pow ht _)) (mul (pow wu _) (pow ht _))
  have e :
      P.uJet x 1 (ev s t u r.c) = 2*r.n*a * P.uVal x (ev s t u r.c) + d * P.uVal x r.der := by
    simp only [der,ev,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul,mul_sum,
      ← sum_add_distrib,euler]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mon' b]
    ring
  rw [r.van,map_zero,map_zero,mul_zero,zero_add] at e
  have de := (mul_eq_zero.mp e.symm).resolve_right hd
  rwa [de,add_zero] at wu

lemma eventually_simple (full : P.IsFull) (h : P.Duo w s t) :
    ∀ᶠ x in cofinite, ∀ z : Qbar, P.uVal x (s - z • t) = 0 →
      (s - z • t).order () x = 1 := by
  have one (m : P.HMon w) :
      ∀ᶠ x in cofinite, ∀ a : Qbar,
        P.uJet x 1 s = a * P.uVal x s →
        P.uJet x 1 t = a * P.uVal x t →
        P.uJet x 1 (P.uMon m.1) = a * P.uVal x (P.uMon m.1) := by
    have hm : P.At _ _ := Grid.uMon_pure m
    obtain ⟨r⟩ := h.relation hm (P.uMon_ne_zero _)
    filter_upwards [hm.freq (P.uMon_ne_zero _), (r.der_at h hm).freq r.ne]
      with x hu hd
    exact r.common x hd hu
  filter_upwards [h.right.freq h.right_ne, eventually_all.mpr one] with x ht hx
  intro z he
  refine (P.order_one_iff ..).mpr ⟨he,fun hn ↦ ?_⟩
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he hn
  let a := P.uJet x 1 t / P.uVal x t
  apply full.jet_not_proportional h.large x a
  have ta : P.uJet x 1 t = a * P.uVal x t := (div_mul_cancel₀ _ ht).symm
  exact fun m ↦ hx m a (by rw [he,hn,ta]; ring) ta

lemma vary_ne {a b : Qbar} (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ z in cofinite, a - z * b ≠ 0 := by
  by_cases hb : b = 0
  · exact Eventually.of_forall fun _ ↦ by simpa [hb] using h
  filter_upwards [eventually_cofinite_ne (a/b)] with z hz
  rwa [sub_ne_zero,Ne, ← div_eq_iff hb, eq_comm]

lemma simple (full : P.IsFull) (h : P.Duo w s t)
    (hbase : ∀ x, P.uVal x s = 0 → P.uVal x t = 0 → P.uJet x 1 s ≠ 0) :
    ∀ᶠ z : Qbar in cofinite, P.Simple w (s - z • t) := by
  let good (x) (z : Qbar) := P.uVal x (s - z • t) = 0 → (s - z • t).order () x = 1
  have one (x) : ∀ᶠ z in cofinite, good x z := by
    by_cases hn : P.uVal x s ≠ 0 ∨ P.uVal x t ≠ 0
    · filter_upwards [vary_ne hn] with z he
      exact fun hx ↦ (he (by simpa using hx)).elim
    push Not at hn
    filter_upwards [vary_ne (b := P.uJet x 1 t) (.inl (hbase x hn.1 hn.2))] with z hz
    exact fun e ↦ (P.order_one_iff ..).mpr ⟨e,by simpa⟩
  have fin : {x | ¬∀ z, good x z}.Finite := eventually_cofinite.mp (h.eventually_simple full)
  filter_upwards [fin.eventually_all.mpr fun x _ ↦ one x] with z hz
  refine ⟨h.at_sub z,h.sub_ne z,fun x ↦ ?_⟩
  exact by_cases (p := ∀ z, good x z) (· z) (hz x)

end Duo

lemma IsFull.clean (h : P.IsFull) : ∀ᶠ z in cofinite, P.Clean z := by
  let k := P.very - 1
  let u := P.uY^k
  have e : 1 + k = P.very := by have := P.very_pos; omega
  let s := P.uX * u
  let t := P.uY * u
  have d : P.Duo P.very s t := by
    obtain ⟨x,hx⟩ := P.affineFiber_nonempty 0
    refine ⟨le_rfl,?_,?_,mul_ne_zero P.uX_ne_zero (pow_ne_zero _ P.uY_ne_zero), x, ?_⟩
    · rw [← e]; exact At.times P.pure_uX (P.at_Y_pow k)
    · rw [← e]; exact At.times P.pure_uY (P.at_Y_pow k)
    · simp [s,t,u,hx.1,hx.2]
  filter_upwards [((eventually_cofinite.mp (d.eventually_simple h)).image P.x0).eventually_cofinite_notMem]
    with z hz
  refine (P.simple_linearForm_iff z).mp ⟨P.pure_linearForm z,P.linearForm_ne_zero z,?_⟩
  intro x hx
  have mem := (P.order_linearForm_ne_zero z x).mp ((P.order_ne_zero_iff ..).mpr hx)
  have ok : ∀ z : Qbar, P.uVal x (s - z • t) = 0 → (s - z • t).order () x = 1 :=
    by_contra fun hn ↦ hz ⟨x,hn,mem.2⟩
  specialize ok z
  have eu : u.order () x = 0 :=
    not_ne_iff.mp (by rw [P.order_ne_zero_iff]; simp [u,mem.1])
  have eq : s - z • t = P.linearForm z * u := by rw [linearForm,sub_mul,smul_mul_assoc]
  rw [eq,map_mul,hx,zero_mul,Sec.order_mul,eu,add_zero] at ok
  exact ok rfl

lemma IsFull.irregular (h : P.IsFull) : Set.Finite {x | ¬ P.Regular x} := by
  refine (P.finite_y0_ne_one.union ((eventually_cofinite.mp h.clean).biUnion
    fun z _ ↦ P.finite_affineFiber z)).subset ?_
  intro x hx
  by_cases hy : P.y0 x = 1
  · exact Or.inr (Set.mem_biUnion (show ¬ P.Clean (P.x0 x) from fun he ↦ hx ⟨hy,he⟩) ⟨hy,rfl⟩)
  · exact Or.inl hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
