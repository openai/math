module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Desk.Exact

/-!
# The Laurent length formula

Use prime filtration and the family of Mahler bills at the
height-one primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

open scoped LP

variable {d : ℕ}

abbrev Spots (d : ℕ) := FG.Place (LP d)

def Generates (s : Spots d → LP d) : Prop :=
  ∀ v, v.I = Ideal.span {s v}

private lemma low {P : Ideal (LP d)} [P.IsPrime] (n : P ≠ ⊥) (h : P.IsPrincipal) :
    P.height = 1 := by
  refine ((LP.principal_iff_small _).mp h).antisymm ?_
  rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  exact n

private lemma proper (v : Spots d) : v.I ≠ ⊥ := by
  rw [Ne, ← Ideal.height_eq_zero_iff_eq_bot, v.height]
  exact one_ne_zero

private lemma principal (v : Spots d) : v.I.IsPrincipal :=
  (LP.principal_iff_small _).mpr v.height.le

lemma generators : ∃ s : Spots d → LP d, Generates s :=
  Classical.skolem.mp (fun v => (principal v).principal)

def verticalSpot (d : ℕ) (p : Nat.Primes) : Spots d where
  I := Ideal.span {(p.val : LP d)}
  prime := by
    have h := LP.prime_cast (d := d) p.property
    exact (Ideal.span_singleton_prime h.ne_zero).mpr h
  height := by
    have h := LP.prime_cast (d := d) p.property
    have := (Ideal.span_singleton_prime h.ne_zero).mpr h
    exact low (by simpa using h.ne_zero) inferInstance

namespace Generates

variable {s : Spots d → LP d} (hs : Generates s)
include hs

lemma ne (v) : s v ≠ 0 := fun e => proper v (by rw [hs, e]; simp)

lemma vertical (p) : LP.content (s (verticalSpot d p)) = p.val :=
  (LP.content_eq (Ideal.span_singleton_eq_span_singleton.mp (hs (verticalSpot d p)).symm)).trans
    (LP.content_natCast _)

lemma primitive (v) : LP.content (s v) = 1 ↔ ∀ p, v ≠ verticalSpot d p := by
  constructor
  · rintro h p rfl
    exact p.property.ne_one ((hs.vertical p).symm.trans h)
  · contrapose!
    intro h
    obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd h
    let u := verticalSpot d ⟨p, hp⟩
    have le : v.I ≤ u.I := by
      rw [hs v, Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_span_singleton.mpr (LP.dvd_content_iff.mp hdiv)
    refine ⟨⟨p, hp⟩, FG.Place.ext ?_⟩
    by_contra hn
    have lt := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne le hn)
    rw [v.height, u.height] at lt
    exact lt.false

end Generates

lemma vertical_injective : Function.Injective (verticalSpot d) := by
  obtain ⟨s, hs⟩ := generators (d := d)
  intro p q h
  exact Subtype.ext (by rw [← hs.vertical p, ← hs.vertical q, h])

open Vol _root_.CategoryTheory CategoryTheory Limits

variable {T : Probe} [T.Saturated] {W : Lat T}

namespace Desk

/-- Contribution per copy. -/
def contribution (W : Lat T) (m : LP d → ℝ) (s : Spots d → LP d) (v : Spots d) : ℝ :=
  W.arch.dim * m (s v)

def primitiveContribution (W : Lat T) (m : LP d → ℝ) (s : Spots d → LP d) (v : Spots d) : ℝ :=
  if LP.content (s v) = 1 then contribution W m s v else 0

/-- Profile and its split into primary and uniquely divisible
contributions. -/
structure Values (W : Lat T) (m : LP d → ℝ) (s : Spots d → LP d)
    (X : Form T) (n : Spots d →₀ ℕ) : Prop where
  profile : Profile X
    (n.sum (fun v k => k * contribution W m s v))
    (fun p => n (verticalSpot d p) * contribution W m s (verticalSpot d p))
  residue : (diffuse X).toReal =
    n.sum (fun v k => k * primitiveContribution W m s v)

variable {m : LP d → ℝ} {s : Spots d → LP d}

private lemma val_zero {X : Form T} (h : IsZero X) : Values W m s X 0 where
  profile := by simpa using Profile.of_isZero h
  residue := by simp [diffuse.len_of_isZero h]

private lemma val_add {S : ShortComplex (Form T)} (h : S.ShortExact) {n₁ n₃}
    (l : Values W m s S.X₁ n₁) (r : Values W m s S.X₃ n₃) :
    Values W m s S.X₂ (n₁ + n₃) where
  profile := by
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    simpa [add_mul] using Profile.add h l.profile r.profile
  residue := by
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), diffuse.len_shortExact h,
      ENNReal.toReal_add (diffuse_ne_top.mpr l.profile.zero) (diffuse_ne_top.mpr r.profile.zero),
      l.residue, r.residue]

open Classical in
private lemma val_one (hs : Generates s) {X : Form T} (v : Spots d)
    (h : Profile X (contribution W m s v)
      (fun p => if v = verticalSpot d p then contribution W m s v else 0)) :
    Values W m s X (Finsupp.single v 1) where
  profile := by
    have k (p : Nat.Primes) : (Finsupp.single v (1 : ℕ) (verticalSpot d p) : ℝ)
          * contribution W m s (verticalSpot d p) =
        if v = verticalSpot d p then contribution W m s v else 0 := by
      split
      · rename_i e; subst v; simp
      · rename_i ne; simp [ne]
    simpa [k]
  residue := by
    rw [h.val_diffuse]
    by_cases hv : LP.content (s v) = 1
    · simp [primitiveContribution, hv, (hs.primitive v).mp hv]
    · simp [primitiveContribution, hv]
      rw [hs.primitive] at hv
      push Not at hv
      obtain ⟨p, rfl⟩ := hv
      simp [vertical_injective.eq_iff]

variable (D : Desk W.A d) (F : D.Tensor) (hs : Generates s)
  (B : D.MahlerBills m) (N : ∀ p : Nat.Primes, m p.val = Real.log p)
include B

private lemma profile_at {v : Spots d} {x} (g : v.I = Ideal.span {x}) :
    Profile (F.E.obj (FG.quot v.I)) (W.arch.dim * m x)
      (fun p => W.arch.dim * tax (LP.content x) p) :=
  (B x (fun e => proper v (by rw [g, e]; simp))).profile.iso
    (D.tensor_principal F (proper v) g).some

include hs N

lemma vertical_contribution (p) :
    contribution W m s (verticalSpot d p) = W.arch.dim * Real.log p := by
  rw [← N p]
  have gp : (verticalSpot d p).I = Ideal.span {(p.val : LP d)} := rfl
  let F := D.hasTensor.some
  exact (D.profile_at F B (hs _)).val_total.symm.trans (D.profile_at F B gp).val_total

private lemma spot_values (v : Spots d) :
    Values W m s (F.E.obj (FG.quot v.I)) (Finsupp.single v 1) := by
  classical
  refine val_one hs _ ?_
  suffices e : ∀ p, W.arch.dim * tax (LP.content (s v)) p =
      if v = verticalSpot d p then contribution W m s v else 0 from by
    simp_rw [← e]
    exact D.profile_at F B (hs v)
  by_cases hv : LP.content (s v) = 1
  · simp [hv, (hs.primitive v).mp hv]
  rw [hs.primitive] at hv
  push Not at hv
  obtain ⟨q, rfl⟩ := hv
  intro p
  rw [hs.vertical, tax, q.property.factorization, vertical_injective.eq_iff,
    D.vertical_contribution hs B N q]
  obtain rfl | ne := eq_or_ne q p
  · simp
  · simp [ne, (Subtype.val_injective.ne ne)]

/-- Height-one length formula for torsion modules. -/
theorem values (M : FGModuleCat.{0} (LP d)) :
    Module.IsTorsion (LP d) M →
    ∃ n : Spots d →₀ ℕ, (∀ v, FG.mult M v = n v) ∧ Values W m s (F.E.obj M) n := by
  have := (D.exact_high F).1
  refine FG.torsion_filtration
    (fun X => ∃ n : Spots d →₀ ℕ, (∀ v, FG.mult X v = n v) ∧ Values W m s (F.E.obj X) n)
    ?_ ?_ ?_ M
  · intro X h
    exact ⟨0, fun v => by simp [FG.mult_zero h], val_zero (F.E.map_isZero h)⟩
  · intro P hp ne
    by_cases h : P.IsPrincipal
    · let v : Spots d := ⟨P, hp, low ne h⟩
      refine ⟨_, ?_, D.spot_values F hs B N v⟩
      intro u
      obtain rfl | nu := eq_or_ne v u
      · simpa using FG.mult_one v
      · simpa [nu] using FG.mult_away ne u (fun e => nu (FG.Place.ext e))
    · refine ⟨0, fun v => ?_, val_zero ((D.exact_high F).2 P hp h)⟩
      simpa using FG.mult_away ne v (fun e => h (e.symm ▸ principal v))
  · rintro X Y Z i p h ⟨_, h₁, l⟩ ⟨_, h₃, r⟩
    refine ⟨_, fun v => ?_, val_add (h.map F.E).shortExact l r⟩
    rw [FG.mult_ses h, h₁, h₃, Finsupp.add_apply, Nat.cast_add]

end Desk

namespace Desk

structure LaurentLaw (D : Desk W.A d) (m : LP d → ℝ) : Prop where
  tensors : Nonempty D.Tensor
  exact_tensor (F : D.Tensor) : PreservesFiniteLimits F.E
  rank (F : D.Tensor) (M) : sizeT (F.E.obj M) = W.arch.dim * Module.finrank (LP d) M
  finite_kernel (F : D.Tensor) (M) :
    IsZero (F.E.obj (FG.tor M)).tgt ∧
    Mono (Form.srcMap (F.E.map (FG.torIn M))) ∧
    ExactPair (Form.srcMap (F.E.map (FG.torIn M))) (F.E.obj M).hom
  gen : ∃ s : Spots d → LP d, Generates s
  vertical {s} (hs : Generates s) (p) :
    contribution W m s (verticalSpot d p) = W.arch.dim * Real.log p
  lengths (F : D.Tensor) {s} (hs : Generates s) (M : FGModuleCat.{0} (LP d)) :
    Module.IsTorsion (LP d) M →
    ∃ n : Spots d →₀ ℕ, (∀ v, FG.mult M v = n v) ∧ Values W m s (F.E.obj M) n

theorem laurent_of {D : Desk W.A d} {m : LP d → ℝ} (B : D.MahlerBills m)
    (N : ∀ p : Nat.Primes, m p.val = Real.log p) : D.LaurentLaw m where
  tensors := D.hasTensor
  exact_tensor F := (D.exact_high F).1
  rank := D.tensor_rank
  finite_kernel := D.tensor_kernel
  gen := generators
  vertical hs := D.vertical_contribution hs B N
  lengths F _ hs := D.values F hs B N

end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
