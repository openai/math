module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Ledge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Cost

/-!
# Class-group tally and torsion cancellation
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]

variable [NumberField L]
variable [Algebra K L] (σ : G ≃* Gal(L/K))

section Cut
variable (a b : G) (q : ℕ) [NeZero q]

private lemma class_delta (a : G) (x : V L q) :
    delta (classRide q σ) a (siphon q x) =
      siphon q ⟨_, (stable_V σ).delta_mem _ a x.property⟩ := by
  rw [delta_apply, classRide_apply, ← map_sub]
  rfl

private lemma class_mask (x : V L q) :
    mask (classRide q σ) a b (siphon q x) =
      siphon q ⟨_, (stable_V σ).mask_mem _ a b x.property⟩ := by
  rw [mask_apply, class_delta, class_delta]
  rfl

private def cut : PV q σ a b →+ Piece L q :=
  (siphon q).comp (AddSubgroup.inclusion (PV_le σ a b))

private lemma cut_range :
    (cut σ a b q).range = (⊤ : AddSubgroup _).map (mask (classRide q σ) a b) := by
  ext
  constructor
  · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
    exact ⟨siphon q ⟨_, hx⟩, trivial, class_mask σ a b q _⟩
  · rintro ⟨z, -, rfl⟩
    obtain ⟨x, rfl⟩ := siphon_surjective q z
    exact ⟨⟨_, _, x.property, rfl⟩, (class_mask σ a b q x).symm⟩

lemma cut_index (hq : (Nat.card G).Coprime q) :
    (((U L q).map (mask (ride q σ) a b)).relIndex (PV q σ a b) : ℝ) =
      qty ((⊤ : AddSubgroup _).map (mask (classRide q σ) a b)) := by
  rw [qty, ← cut_range, ← AddSubgroup.index_ker, AddSubgroup.relIndex]
  congr 2
  ext x
  rw [AddMonoidHom.mem_ker]
  change x.val ∈ (U L q).map (mask (ride q σ) a b) ↔ siphon q ⟨_, PV_le σ a b x.property⟩ = 0
  rw [siphon_eq_zero]
  rcases x with ⟨_, y, hy, rfl⟩
  constructor
  · rintro ⟨z, hz, e⟩
    change mask (ride q σ) a b z = mask (ride q σ) a b y at e
    change mask (ride q σ) a b y ∈ U L q
    rw [← e]
    exact (stable_U σ).mask_mem _ _ _ hz
  · exact mask_sat _ _ (stable_U σ) hq a b

end Cut

variable [NumberField K] [Fintype G]

/-- Book of fixed fields. -/
structure Book where
  field : Subgroup G → IntermediateField K L
  action : ∀ J, G ⧸ J ≃* Gal((field J)/K)
  gal : ∀ J, IsGalois K (field J)
  ledge : ∀ J, Ledge σ J (field J) (action J)

lemma book_nonempty [IsGalois K L] : Nonempty (Book σ) := by
  choose F τ hg using exists_ledge σ
  exact ⟨⟨F, τ, fun J => (hg J).1, fun J => (hg J).2⟩⟩

variable {σ}
attribute [instance] Book.gal

namespace Book

variable (B : Book σ) {p : Nat.Primes} (hp : p.val.Coprime (Nat.card G))
include hp

private lemma late_class (J : Subgroup G) :
    ∀ᶠ n : ℕ in atTop,
      qty (lock (classRide (p.val^n) σ) ⊤ J) = cost p (classNumber (B.field J)) := by
  rw [cost_nat p (classNumber_pos _).ne', classNumber, ← Nat.card_eq_fintype_card]
  filter_upwards [eventually_ge_atTop
    ((Nat.card (ClassGroup (𝓞 (B.field J)))).factorization p.val)] with n hn
  rw [(B.ledge J).qty_class ((hp.symm.of_dvd_left J.card_subgroup_dvd_card).pow_right n),
    qty, AddSubgroup.card_top, ← Nat.cast_pow]
  exact congrArg (Nat.cast (R := ℝ)) (Rill.card_ker _ p n hn)

lemma tally (a b : G) :
    ∀ᶠ n : ℕ in atTop,
      let q := p.val ^ n
      (((U L q).map (mask (ride q σ) a b)).relIndex (PV q σ a b) : ℝ) =
        ie a b (fun J => cost p (classNumber (B.field J))) := by
  filter_upwards [eventually_all.mpr (B.late_class hp)] with n hn
  dsimp only
  have hq := hp.symm.pow_right n
  rw [cut_index σ a b _ hq,
    qty_mask _ ⊤ (fun _ _ _ => trivial) hq]
  exact congrArg (ie a b) (funext hn)

private lemma late_torsion (J : Subgroup G) :
    ∀ᶠ n : ℕ in atTop,
      qty (lock (ride (p.val^n) σ) (T L _) J) = cost p (Units.torsionOrder (B.field J)) := by
  rw [cost_nat p (Units.torsionOrder_pos _).ne']
  filter_upwards [eventually_ge_atTop
    ((Units.torsionOrder (B.field J)).factorization p.val)] with n hn
  rw [(B.ledge J).qty_T ((hp.symm.of_dvd_left J.card_subgroup_dvd_card).pow_right n),
    qty, ← Nat.cast_pow]
  exact congrArg (Nat.cast (R := ℝ)) (Rill.card_image_torsion _ p hn)

lemma torsion_cancel (a b : G)
    (ht : ∀ (n : ℕ), ∀ x ∈ T L (p.val^n), mask (ride (p.val^n) σ) a b x = 0) :
    ie a b (fun J => cost p (Units.torsionOrder (B.field J))) = 1 := by
  obtain ⟨n, hn⟩ := (eventually_all.mpr (B.late_torsion hp)).exists
  rw [← funext hn, ← qty_mask _ _ (stable_T σ) (hp.symm.pow_right n),
    ← qty_bot (X := M L (p.val^n))]
  apply congrArg qty
  apply eq_bot_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact ht n x hx

end Book

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
