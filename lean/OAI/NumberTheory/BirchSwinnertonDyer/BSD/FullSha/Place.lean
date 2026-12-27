module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SeedClose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl

/-!
# Places and inertia
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

open MeasureTheory

namespace Above

abbrev μ (q : Nat.Primes) : Measure (Above q) := PlaceOver.μ _

variable {q : Nat.Primes} (u : Above q) {σ : GQ}

abbrev decomp : Subgroup GQ := MulAction.stabilizer GQ u

lemma abs_decomp (h : σ ∈ u.decomp) (x) : u.abs (σ x) = u.abs x := by
  have : σ • u.val = u.val := congrArg Subtype.val h
  simpa only [this] using (u.val.abs_smul_apply σ x)

lemma add_lt {x y : Qbar} {r} (hx : u.abs x < r) (hy : u.abs y < r) :
    u.abs (x+y) < r :=
  (u.nonarch x y).trans_lt (max_lt hx hy)

lemma sub_lt {x y : Qbar} {r} (hx : u.abs x < r) (hy : u.abs y < r) :
    u.abs (x-y) < r := by
  rw [sub_eq_add_neg]
  exact u.add_lt hx (by simpa)

def inertia : Subgroup GQ where
  carrier := {σ | σ ∈ u.decomp ∧ ∀ x, u.abs x ≤ 1 → u.abs (σ x - x) < 1}
  one_mem' := ⟨one_mem _, fun x _ => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨hs,hs'⟩ ⟨ht,ht'⟩
    refine ⟨mul_mem hs ht, fun x hx => ?_⟩
    rw [← sub_add_sub_cancel ((σ * τ) x) (τ x)]
    exact u.add_lt (hs' _ ((u.abs_decomp ht _).trans_le hx)) (ht' _ hx)
  inv_mem' := by
    rintro σ ⟨hs,hs'⟩
    refine ⟨inv_mem hs, fun x hx => ?_⟩
    rw [← u.abs_decomp hs, map_sub, show σ (σ⁻¹ x) = x from σ.apply_symm_apply _,
      ← neg_sub, AbsoluteValue.map_neg]
    exact hs' _ hx

lemma inertia_le : u.inertia ≤ u.decomp := fun _ h => h.1

lemma abs_smul_apply (g : GQ) (x : Qbar) :
    (g • u).abs (g x) = u.abs x := u.val.abs_smul_apply g x

lemma mem_decomp_smul {g : GQ} :
    σ ∈ (g • u).decomp ↔ g⁻¹ * σ * g ∈ u.decomp := by
  change σ • (g • u) = _ ↔ _ • u = u
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

lemma mem_inertia_smul {g : GQ} :
    σ ∈ (g • u).inertia ↔ g⁻¹ * σ * g ∈ u.inertia := by
  constructor
  · intro h
    refine ⟨u.mem_decomp_smul.mp h.1, fun x hx => ?_⟩
    rw [← u.abs_smul_apply g, map_sub]
    simpa using h.2 (g x) (by rwa [abs_smul_apply])
  · intro h
    refine ⟨u.mem_decomp_smul.mpr h.1, ?_⟩
    rintro x hx
    obtain ⟨x, rfl⟩ := g.surjective x
    rw [abs_smul_apply] at hx
    have h' := h.2 x hx
    rw [← u.abs_smul_apply g, map_sub] at h'
    simpa using h'

end Above

namespace Surface

variable {X : Surface} {q : Nat.Primes} {u : Above q} {σ : Gal X.K}

lemma inertia_close (h : σ.val ∈ u.inertia) (x : X.Pt) :
    ∃ r < 1, X.Close u r (X.act σ x) x := by
  obtain ⟨z,hz⟩ := X.exists_normal u x
  obtain ⟨i,hi⟩ := Finite.exists_max fun i => u.abs (σ.val (z i) - z i)
  refine ⟨_, h.2 _ (hz.small i), Close.of_sub ?_ hz hi⟩
  have e : σ.val • u.val = u.val := congrArg Subtype.val h.1
  exact e ▸ hz.act σ

lemma Good.inertia_fix (g : X.Good q) (h : σ.val ∈ u.inertia)
    {x : X.Pt} {m : ℕ} (hm : ¬ q.val ∣ m) (hx : X.act σ (m • x) = m • x) :
    X.act σ x = x :=
  let ⟨_,hr,hc⟩ := inertia_close h x
  g.tors_eq hm hr hc ((map_nsmul _ _ _).symm.trans hx)

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
