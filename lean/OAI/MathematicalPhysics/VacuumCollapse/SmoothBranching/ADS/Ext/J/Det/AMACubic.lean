module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetAMACombat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Twig

/-!
# Cubic action and quartic pole

ADS jfabric and jbelt. Our normalizations:

* Per oriented coefficient.
* Including, in a tested readout, the normalization counterterms
  at the isolated frequency roots.
* We use `mVar` with **frozen** denominator in the variation
  of the quartic pole. This is because we will make a polar expansion
  only when testing on fields for which `P` is very small on
  the daughter slot, so the denominator variation (`dVar`) has
  a second-order gain in the detuning from the pole.

This file defines

* Leaf-only metric series (no internal profiles);
* `Hand.cVar` and the associated variation of the pole swap;
* The quartic combat for estimating a pole. It is a computation
  **excluding** exactly balanced pairs, thus suited to comparing
  with a station solve which uses a different prescription on
  those pairs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Leaf-only series -/

abbrev Slip := MF × MF

/-- Pair a leaf with its marked response (stationary variation). -/
def shoot (t : Keyboard) (H : MF) (n : Note) : Slip := (t.X n, t.XVar H n)

variable {ι : Type}

open Classical in
/-- Metric series with leaves `u` only. Each leaf has an unmarked
and a marked entry. -/
def flush (head H : MF) (u : ι → Slip) : Duel ι :=
  ⟨fun I =>
    if I = 0 then head
    else if I = mark then H
    else if h : ∃ i, I = leg i then (u h.choose).1
    else if h : ∃ i, I = leg i + mark then (u h.choose).2
    else 0⟩

section

variable (head H : MF) (u : ι → Slip)

@[simp] theorem flush_zero : flush head H u 0 = head := ite_eq_left rfl

@[simp] theorem flush_mark : flush head H u mark = H := by
  unfold flush
  simp [mark]

@[simp] theorem flush_leg (i) : flush head H u (leg i) = (u i).1 := by
  have e : ∃ j, leg i = leg j := ⟨i, rfl⟩
  have h : i = e.choose := Option.some.inj (MI.basis_inj.mp e.choose_spec)
  have z : leg i ≠ 0 := MI.basis_ne_zero _
  have m : leg i ≠ mark := by simp [leg, mark]
  simp only [flush, ite_eq_right z, ite_eq_right m, dite_eq_left e, ← h]

@[simp] theorem flush_marked (i) : flush head H u (leg i + mark) = (u i).2 := by
  have n : ¬ ∃ j, leg i + mark = leg j := by
    classical
    rintro ⟨j, e⟩
    simpa [leg, mark, MI.basis_apply] using congrFun e none
  have e : ∃ j, leg i + mark = leg j + mark := ⟨i, rfl⟩
  have h : i = e.choose := Option.some.inj (MI.basis_inj.mp (add_right_cancel e.choose_spec))
  have z : leg i + mark ≠ 0 := by simp [leg]
  have m : leg i + mark ≠ mark := by simp [leg]
  simp only [flush, ite_eq_right z, ite_eq_right m, dite_eq_right n, dite_eq_left e, ← h]

theorem flush_other {I : Code ι} (h₀ : I ≠ 0) (hm : I ≠ mark)
    (h : ∀ i, I ≠ leg i) (he : ∀ i, I ≠ leg i + mark) :
    flush head H u I = 0 := by simp [flush, h₀, hm, h, he]

theorem flush_support {I : Code ι} (hne : flush head H u I ≠ 0) :
    I = 0 ∨ I = mark ∨ (∃ i, I = leg i) ∨ (∃ i, I = leg i + mark) := by
  by_contra! hc
  exact hne (flush_other _ _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)

theorem flush_wear {l : Option ι → Label} [Finite ι] (hH : Wear (l none) H)
    (hu : ∀ i, Wear (l (some i)) (u i).1)
    (hv : ∀ i, Wear (l (some i) + l none) (u i).2) :
    ∀ I, I ≠ 0 → flush head H u I ≠ 0 → Wear (MI.weight l I) (flush head H u I) := by
  intro I h hne
  rcases (flush_support _ _ _ hne).resolve_left h with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rwa [flush_mark, MI.weight_basis]
  · rw [flush_leg, MI.weight_basis]
    exact hu i
  · rw [flush_marked, MI.weight_add, MI.weight_basis, MI.weight_basis]
    exact hv i

end

section

/-!
Opening one leaf of a leaf-only computation by the Euler
identity. For example this expresses a cubic action, and its marked
version, in terms of second variations of the Euler density.
-/

variable {G : Rest} [Finite ι] {l : Option ι → Label} {u : ι → Slip} {H : MF}

open CombatTheory

theorem flush_open (hG : ActionRule G) (pair : PairRules)
    (hH : Wear (l none) H)
    (hu : ∀ i, Wear (l (some i)) (u i).1)
    (hv : ∀ i, Wear (l (some i) + l none) (u i).2)
    (hshort : ∃ i, Short (u i).1 ∧ Short (u i).2)
    (i : ι) :
    let g := flush G.gc H u
    (Neutral (MI.weight l war) →
      pave (G.bill g war) = couple (u i).1 (G.hit g (war - leg i))) ∧
    (Neutral (MI.weight l bout) →
      pave (G.bill g bout) =
        couple (u i).1 (G.hit g ((war - leg i) + mark))
          + couple (u i).2 (G.hit g (war - leg i))) := by
  intro g
  have leaf : leg i (some i) = 1 := MI.basis_self _
  obtain ⟨b, bu, bv⟩ := hshort
  have hsupp (i : ι) (I : Code ι) (hp : 0 < I (some i)) (hne : g I ≠ 0) :
      I = leg i ∨ I = leg i + mark := by
    classical
    rcases flush_support _ _ _ hne with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp at hp
    · simp [mark, MI.basis_apply] at hp
    · left
      by_cases h : i = j
      · rw [h]
      · simp [leg, MI.basis_apply, h] at hp
    · right
      by_cases h : i = j
      · rw [h]
      · simp [leg, mark, MI.basis_apply, h] at hp

  have sh (I : Code ι) (hp : 0 < I (some b)) (hn : g I ≠ 0) : Short (g I) := by
    rcases hsupp b I hp hn with rfl | rfl
    · rw [flush_leg]; exact bu
    · rw [flush_marked]; exact bv
  have he (m : Code ι) (hm : m (some b) = 1) (hn : Neutral (MI.weight l m)) :=
    hG.euler l g m (some b) (some i)
      (flush_zero ..)
      (flush_wear _ _ _ hH hu hv)
      sh hn (hm.symm ▸ Nat.one_pos)
  have hz (m I : Code ι) (ha : I ≠ leg i) (hb : I ≠ leg i + mark) :
      I (some i) • couple (g I) (G.hit g (m - I)) = 0 := by
    by_cases h : I (some i) = 0
    · rw [h, zero_smul]
    have : g I = 0 := by
      by_contra hn
      exact hb ((hsupp i I (Nat.pos_of_ne_zero h) hn).resolve_left ha)
    rw [this, pair.symm, pair.zero, smul_zero]
  constructor
  · intro h
    specialize he war rfl h
    rw [show war (some i) = 1 from rfl, one_smul] at he
    rw [he, Finset.sum_eq_single_of_mem (leg i) (MI.mem_box.mpr (Code.leg_le_war i))]
    · rw [leaf, one_smul, flush_leg]
    · intro I hI ha
      exact hz war I ha (by
        classical
        rintro rfl
        simpa [leg, mark, MI.basis_apply] using Code.none_eq_zero (MI.mem_box.mp hI))

  · classical
    intro h
    specialize he bout (Code.bout_apply _) h
    rw [Code.bout_apply, one_smul] at he
    have ha := (Code.leg_le_war i).trans Code.war_le_bout
    have hb : leg i + mark ≤ bout := add_le_add_left (Code.leg_le_war i) _
    have hab : leg i + mark ≠ leg i := by simp [mark]
    have eb := Finset.mem_erase.mpr ⟨hab, MI.mem_box.mpr hb⟩
    rw [he, ← Finset.add_sum_erase _ _ (MI.mem_box.mpr ha), Finset.sum_eq_single_of_mem _ eb]
    · have hb' : (leg i + mark : Code ι) (some i) = 1 := by simp [leg, mark, MI.basis_apply]
      rw [leaf, hb', one_smul, one_smul, flush_leg, flush_marked,
        bout, add_tsub_add_eq_tsub_right, add_comm war mark,
        add_tsub_assoc_of_le (Code.leg_le_war i), add_comm mark]
    · intro I hI
      exact hz bout I (Finset.mem_erase.mp hI).1

end

/-- Variation of the cubic action. This includes the variations
of each leaf. No cosmological term variation. -/
def trioVar (G : Rest) (H : MF) (u v w : Slip) : KC :=
  pave (G.bill (flush G.gc H ![u, v, w]) bout)

namespace Hand

/-- Cubic response. -/
def cVar (h : Hand) (t : Keyboard) (H : MF) : KC :=
  trioVar t.G H (shoot t H h.a) (shoot t H h.b) (shoot t H h.d.opp)

/-- Variation of pole coefficient, **omitting denominator variation**. -/
def mVar (h : Hand) (t : Keyboard) (H : MF) : KC :=
  - (h.cVar t H * h.opp.c t + h.c t * h.opp.cVar t H) / t.d h.d

def kappa (h : Hand) (t : Keyboard) (H : MF) : KC :=
  h.mVar t H / h.m t

theorem kappa_eq (h : Hand) (t : Keyboard) (H : MF) (hm : h.m t ≠ 0) :
    h.kappa t H = h.cVar t H / h.c t + h.opp.cVar t H / h.opp.c t := by
  unfold kappa mVar
  unfold m at *
  have hprod : h.c t * h.opp.c t ≠ 0 := fun he => hm (by simp [he])
  have hd : (t.d h.d : KC) ≠ 0 := fun he => hm (by rw [he, div_zero])
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hprod
  field_simp

/-! ## Quartic combat -/

/-- Leaf ordering. -/
def four (h : Hand) : Fin 4 → Note := ![h.a, h.b, h.a.opp, h.b.opp]

/-- Exclude the balanced pairs. -/
def alive (I : Code (Fin 4)) : Prop :=
  I ≠ leg 0 + leg 2 ∧ I ≠ leg 1 + leg 3

def ring (h : Hand) (t : Keyboard) : Battle (Fin 4) := ⟨t, h.four, alive⟩

omit [Zoom] in
theorem pair_compl : (leg 0 + leg 2 : Code (Fin 4)) + (leg 1 + leg 3) = war := by
  apply funext; rintro (_ | i)
  · simp [leg, MI.basis_apply, war]
  · fin_cases i <;> simp [leg, MI.basis_apply, war]

omit [Zoom] in
theorem alive_co {I : Code (Fin 4)} (ha : Active I) : alive I → alive (war - I) := by
  intro hk
  have e := tsub_add_cancel_of_le ha.le
  constructor <;> intro h
  · rw [h, ← pair_compl] at e
    exact hk.2 (add_left_cancel e)
  · rw [h, ← pair_compl, add_comm _ I] at e
    exact hk.1 (add_right_cancel e)

omit [Zoom] in
theorem alive_of_size {I : Code (Fin 4)} (h : I.size ≠ 2) : alive I := by
  constructor <;> rintro rfl <;> simp [leg] at h

theorem ring_duty (h : Hand) (t : Keyboard) : (h.ring t).Duty where
  size := by simp
  lives i := alive_of_size (by simp [leg])
  co {I} ha := ⟨alive_co ha, fun h' =>
    tsub_tsub_cancel_of_le ha.le ▸ alive_co ha.co h'⟩

theorem ring_top (h : Hand) (t : Keyboard) : (h.ring t).topLabel = 0 := by
  have hn (n : Note) : n.opp.lab = -n.lab := rfl
  unfold Battle.topLabel ring
  have : MI.letters (Fin 4) = Finset.univ := Finset.ext fun _ => by simp
  simp [this, Fin.sum_univ_four, four, hn]

theorem ring_still (h : Hand) (t : Keyboard) : (h.ring t).Still := by
  unfold Battle.Still
  rw [ring_top]
  exact ⟨rfl, IntK.zero⟩

/-- For quartic expansion keep pairs containing leaf 0. -/
def early (I : Code (Fin 4)) : Prop :=
  I.size < 2 ∨ I.size = 2 ∧ leg 0 ≤ I

omit [Zoom]

theorem minority_early : Minority early where
  leaf i := .inl (by simp [leg])
  down h he := by
    rcases lt_or_eq_of_le h with hlt | rfl
    · have := MI.size_lt_size hlt
      left
      unfold early at he
      omega
    exact he
  split {I} ha := by
    have hs := congrArg MI.size (tsub_add_cancel_of_le ha.le)
    rw [MI.size_add, Code.size_war, Nat.card_fin] at hs
    have hl : leg 0 ≤ war - I ↔ ¬leg 0 ≤ I := by
      have : I (some 0) ≤ 1 := ha.le (some 0)
      simp only [leg, MI.basis_le_iff]
      change 0 < 1 - I (some 0) ↔ _
      omega
    simp only [early, hl]
    by_cases e : leg 0 ≤ I <;> simp [e] <;> omega

theorem early_pair (j : Fin 4) : early (leg 0 + leg j) :=
  .inr ⟨by simp [leg], le_self_add⟩

theorem alive_early {I : Code (Fin 4)} (ha : Active I) (hk : alive I)
    (he : early I) (hs : 2 ≤ I.size) :
    I = leg 0 + leg 1 ∨ I = leg 0 + leg 3 := by
  obtain ⟨hn, hl⟩ := he.resolve_left hs.not_gt
  have e := add_tsub_cancel_of_le hl
  have hs := congrArg MI.size e
  rw [MI.size_add, hn, show (leg (0 : Fin 4)).size = 1 from MI.size_basis _] at hs
  obtain ⟨j, hj⟩ := Code.eq_leg ((tsub_le_self : I - leg 0 ≤ I).trans ha.le) (by omega)
  rw [hj] at e
  subst I
  fin_cases j
  · have := ha.le (some 0)
    simp [leg, war] at this
  · exact .inl rfl
  · exact (hk.1 rfl).elim
  · exact .inr rfl

theorem active_pair {i j : Fin 4} (hn : i ≠ j) : Active (leg i + leg j) := by
  constructor
  · simp [leg]
  · refine lt_of_le_of_ne ?_ ?_
    · rintro (_ | k)
      · simp [leg, MI.basis_apply, war]
      simp [leg, MI.basis_apply, war]
      by_cases h : k = i
      · subst k; simp [hn]
      · simp [h]
        split <;> simp
    · intro e
      have := congrArg MI.size e
      simp [Code.size_war, leg] at this

theorem alive_pair {j : Fin 4} (hn : j ≠ 2) : alive (leg 0 + leg j) := by

  constructor
  · simp [leg, hn]
  · intro e
    have := congrFun e (some 0)
    simp [leg, MI.basis_apply] at this

end Hand

/-! ## Quartic estimates -/

variable [Request] [Design] [Forecast]

/-- A stationary test field under crude bounds. -/
structure Medic (s : Stage) (H : MF) : Prop extends Scion s 0 H where
  price (X : K4) : X 2 ∈ rink s → Price (s.ny (-s.v 230.39)) (H X)

/-- Hands we will use. -/
structure Hand.Sound (h : Hand) (s : Stage) : Prop where
  a : s.Tuned h.a
  b : s.Tuned h.b
  d : s.Tuned h.d
  key : h.a.lab + h.b.lab = h.d.lab

theorem Hand.sound_of {n₁ n₂ : Note} {s : Stage}
    (a : s.Tuned n₁.opp) (b : s.Tuned n₂) (d : s.Tuned (of n₁ n₂).d) :
    (of n₁ n₂).Sound s := by
  refine ⟨a, b, d, ?_⟩
  change -n₁.lab + n₂.lab = n₂.lab - n₁.lab
  rw [add_comm, sub_eq_add_neg]

open scoped ComplexConjugate

/-- Symmetries, variations and crude bounds. Here `R` stands
for reversibility of the pilot. -/
structure License (s : Stage) (t : Keyboard) (R : Prop) (h : Hand) : Prop where
  d_opp : t.d h.d.opp = t.d h.d
  c_opp : h.opp.c t = conj (h.c t)
  c_rev : R → h.opp.c t = h.c t
  cVar_bar {H : MF} : Scion s 0 H →
    h.opp.cVar t (bar H) = conj (h.cVar t H) ∧
    h.cVar t (bar H) = conj (h.opp.cVar t H)
  cVar_rev {H : MF} : Scion s 0 H → R →
    h.opp.cVar t (revF H) = h.cVar t H ∧
    h.cVar t (revF H) = h.opp.cVar t H
  cVar_add {H J : MF} : Scion s 0 H → Scion s 0 J →
    h.cVar t (H + J) = h.cVar t H + h.cVar t J ∧
    h.opp.cVar t (H + J) = h.opp.cVar t H + h.opp.cVar t J
  cVar_smul {H : MF} : Scion s 0 H → ∀ z : KC,
    h.cVar t (z • H) = z * h.cVar t H ∧
    h.opp.cVar t (z • H) = z * h.opp.cVar t H
  mVar_price {E : ℝ} {H : MF} :
    Bond.Range s E → ExactPrice E (s.Λ h.d) → Medic s H →
    Price (-E - s.ny (s.v 230.453)) (h.mVar t H)

/-- Approximation of the combat. -/
structure Quartic (s : Stage) (t : Keyboard) (h : Hand)
    (E : ℝ) (g : Duel (Fin 4)) : Prop where
  signal : Price (s.ny (-s.v 230.467)) ((h.ring t).signal g - h.m t)
  test {H : MF} : Medic s H → Price (2*E) (t.P H (t.reed h.d)) →
    Price (s.ny (-s.v 230.467)) ((h.ring t).test g H - h.mVar t H)

structure CoreRules (s : Stage) (t : Keyboard) (R : Prop) : Prop where
  license {h : Hand} : h.Sound s → License s t R h
  m_lifts : LiftsOn (fun h : Hand => h.m t) {h | h.Sound s ∧ t.d h.d ≠ 0}
  kappa_lifts {H : MF} : Scion s 0 H →
    LiftsOn (fun h : Hand => h.kappa t H) {h | h.Sound s ∧ h.m t ≠ 0}
  joint {A R' : Type} [Reps A R'] {S : Set A} {h : A → Hand} {H : A → MF} {w : ℝ} :
    LiftsOn h S →
    LiftsOn (Function.uncurry H) (S ×ˢ Set.univ) →
    (∀ x ∈ S, (h x).Sound s ∧ (h x).m t ≠ 0 ∧ Scion s 0 (H x) ∧ UniformZ w (H x)) →
    LiftsOn (fun x => (h x).kappa t (H x)) S
  quartic {h : Hand} {E : ℝ} {y : K} {g : Duel (Fin 4)} :
    h.Sound s → Bond.Range s E → ExactPrice E (s.Λ h.d) →
    (h.ring t).Ready s → (h.ring t).Near y →
    s.Gap (h.a.lab - h.b.lab) (s.ny (s.v 230.465)) →
    HardCombat s (h.ring t) g →
    Quartic s t h E g

class CoreTheory : Prop where
  rules [Request] [Design] [Forecast] [Zoom] {s : Stage} {G : Rest} :
    s.Valid → s.Timber G → CoreRules s (s.keys G) G.Reversible

/-! ## Consequences -/

omit [Request] [Design] [Forecast] in
@[simp] theorem Hand.opp_opp (h : Hand) : h.opp.opp = h := by
  have hn (n : Note) : n.opp.opp = n := by simp [Note.opp, Voice.opp, Voice.spin, Voice.level, Voice.key]
  exact Prod.ext (hn _) (Prod.ext (hn _) (hn _))

namespace License

variable {s : Stage} {t : Keyboard} {h : Hand} {R : Prop} (v : License s t R h) {H J : MF}
include v

theorem m_conj : conj (h.m t) = h.m t := by
  simp [Hand.m, v.c_opp, mul_comm]

theorem m_opp : h.opp.m t = h.m t := by
  have : t.d h.opp.d = t.d h.d := v.d_opp
  rw [Hand.m, Hand.m, Hand.opp_opp, this, mul_comm]

theorem mVar_opp : h.opp.mVar t H = h.mVar t H := by
  have : t.d h.opp.d = t.d h.d := v.d_opp
  rw [Hand.mVar, Hand.mVar, Hand.opp_opp, this]
  ring

theorem mVar_bar (hH : Scion s 0 H) :
    h.mVar t (bar H) = conj (h.mVar t H) := by
  obtain ⟨a, b⟩ := v.cVar_bar hH
  simp [Hand.mVar, v.c_opp, a, b]
  ring

theorem mVar_rev (hH : Scion s 0 H) (hR : R) :
    h.mVar t (revF H) = h.mVar t H := by
  obtain ⟨a, b⟩ := v.cVar_rev hH hR
  rw [Hand.mVar, Hand.mVar, a, b, v.c_rev hR]
  ring

theorem mVar_add (hH : Scion s 0 H) (hJ : Scion s 0 J) :
    h.mVar t (H + J) = h.mVar t H + h.mVar t J := by
  obtain ⟨a, b⟩ := v.cVar_add hH hJ
  rw [Hand.mVar, Hand.mVar, Hand.mVar, a, b]
  ring

theorem mVar_smul (hH : Scion s 0 H) (z : KC) :
    h.mVar t (z • H) = z * h.mVar t H := by
  obtain ⟨a, b⟩ := v.cVar_smul hH z
  rw [Hand.mVar, Hand.mVar, a, b]
  ring

theorem kappa_opp : h.opp.kappa t H = h.kappa t H := by
  rw [Hand.kappa, Hand.kappa, v.mVar_opp, v.m_opp]

theorem kappa_bar (hH : Scion s 0 H) :
    h.kappa t (bar H) = conj (h.kappa t H) := by
  rw [Hand.kappa, Hand.kappa, map_div₀, v.mVar_bar hH, v.m_conj]

theorem kappa_rev (hH : Scion s 0 H) (hR : R) :
    h.kappa t (revF H) = h.kappa t H := by
  rw [Hand.kappa, Hand.kappa, v.mVar_rev hH hR]

theorem kappa_add (hH : Scion s 0 H) (hJ : Scion s 0 J) :
    h.kappa t (H + J) = h.kappa t H + h.kappa t J := by
  rw [Hand.kappa, Hand.kappa, Hand.kappa, v.mVar_add hH hJ, add_div]

theorem kappa_smul (hH : Scion s 0 H) (z : KC) :
    h.kappa t (z • H) = z * h.kappa t H := by
  rw [Hand.kappa, Hand.kappa, v.mVar_smul hH, mul_div_assoc]

end License

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
