module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Turn

/-!
# From finite intersections to arbitrary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)

variable {R} (H : Subgroup R.Γ) (Z : R.W.arch.Space)

local notation "π" => R.archAction.spacePerm

def core := ⨅ g : H, π g Z

theorem core_le : core H Z ≤ Z := by
  simpa only [OneMemClass.coe_one, map_one, Equiv.Perm.one_apply]
    using! iInf_le (fun g : H => π g Z) 1

theorem core_fixed {g : R.Γ} (hg : g ∈ H) : π g (core H Z) = core H Z := by
  suffices ∀ g ∈ H, core H Z ≤ π g (core H Z) by
    refine le_antisymm ?_ (this g hg)
    have e := (R.archAction.reiso g).space.monotone (this _ (H.inv_mem hg))
    change π g _ ≤ π g _ at e
    rwa [← Equiv.Perm.mul_apply, ← map_mul,mul_inv_cancel,map_one] at e
  intro g hg
  unfold core
  change _ ≤ (R.archAction.reiso g).space _
  rw [OrderIso.map_iInf]
  apply le_iInf
  intro x
  change _ ≤ π g (π x Z)
  rw [← Equiv.Perm.mul_apply, ← map_mul]
  exact iInf_le (fun g : H => π g Z) ⟨_, H.mul_mem hg x.2⟩

variable {Z}

private theorem iInf_path {I : Type} {s : I → R.W.arch.Space} (h : ∀ i, PathStable (s i)) :
    PathStable (⨅ i, s i) := by
  intro U f k p b V a x hx
  rw [Ban.Space.part_iInf, Part.iInf_apply] at hx ⊢
  exact fun i => h i p b a (hx i)

theorem core_path (h : PathStable Z) : PathStable (core H Z) :=
  iInf_path fun _ => turn _ h

private theorem finite_meet {I : Type} {s : I → R.W.arch.Space}
    (hs : ∀ i, PathStable (s i)) (J : Finset I) :
    PathStable (J.inf s) ∧ ∀ S q, (∀ i ∈ J, h S (s i).part ≤ q) →
      h S (J.inf s).part ≤ J.card * q := by
  classical
  induction J using Finset.induction with
  | empty =>
    rw [Finset.inf_empty]
    refine ⟨fun _ _ _ _ _ _ _ _ _ => ?_, ?_⟩ <;> simp
  | insert i J ne ih =>
    rw [Finset.inf_insert]
    constructor
    · intro U f k p b V a x hx
      rw [Ban.Space.part_inf] at hx ⊢
      exact ⟨hs i p b a hx.1, ih.1 p b a hx.2⟩
    · intro S q l
      rw [Ban.Space.part_inf, Finset.card_insert_of_notMem ne,
        Nat.cast_add,Nat.cast_one,add_comm _ 1,add_mul,one_mul]
      exact (h_inf_le ..).trans (add_le_add (l i (by simp))
        (ih.2 S q fun j e => l j (by simp [e])))

theorem core_price (z : PathStable Z) {ε : ℝ≥0∞} (e : ε ≠ 0) :
    ∃ (J : Finset H) (C : ℝ≥0∞), C ≠ ∞ ∧ ∀ {t : ℝ}, 0 ≤ t → ∀ {S},
      Fragment R t S → ∀ q, (∀ g ∈ J, h S (π g.1 Z).part ≤ q) →
      h S (core H Z).part ≤ J.card*q + ε*ENNReal.ofReal t + C := by
  have fin (U : R.W.arch.Space) : U.rank ≠ ∞ :=
    Ban.finite_iff.mp (U.finite R.W.finite)
  let U := core H Z
  let s (g : H) := π g Z
  obtain ⟨J,lt⟩ : ∃ J : Finset H, (J.inf s).rank < U.rank + ε := by
    rw [← iInf_lt_iff, ← Ban.Space.rank_iInf_eq_finset R.W.finite]
    exact ENNReal.lt_add_right (fin U) e
  obtain ⟨v,m⟩ := finite_meet (s := s) (fun _ => turn _ z) J
  have le : U ≤ J.inf s := Finset.le_inf fun i _ => iInf_le s i
  obtain ⟨c,f,p⟩ := padding R (core_path H z) v le
  refine ⟨J,c,f,fun {t} ht {S} a q b => (p ht a).trans
    (add_le_add (add_le_add (m _ _ b) ?_) le_rfl)⟩
  rw [ENNReal.ofReal_mul' ht, ← Ban.Space.toReal_rank, ← Ban.Space.toReal_rank,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (fin _),
    ENNReal.ofReal_toReal (fin _)]
  gcongr
  exact tsub_le_iff_left.mpr lt.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
