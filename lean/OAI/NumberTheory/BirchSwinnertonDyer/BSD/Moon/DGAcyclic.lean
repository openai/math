module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.DGOps

/-!
# Acyclicity criteria for dgCot

If B acyclic bounded below:
* If B divisible, dgCot A B acyclic for any A.
* If B is p-divisible modulo primary part, dgCot A B acyclic
  for divisible A.

Indeed in both cases the vertical differential `z ↦ map id d z`
is exact (write z as sum of symbols with second argument in the
range of z; then individually lift each). To find a primitive
of a total cycle, clear successively its highest vertical-degree
component.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Plate Modular.Auto

@[expose]
def DivMod (p : Nat.Primes) (M : Type) [AddCommGroup M] : Prop :=
  ∀ (n : ℕ) (x : M), ∃ y, Tors p (x - p.val ^ n • y)

variable {p : Nat.Primes}

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem primary.divMod (h : primary p A) : DivMod p A :=
  fun _ _ => ⟨0, h _⟩

theorem Divisible.divMod (h : Divisible A) : DivMod p A := by
  intro n x
  obtain ⟨y, rfl⟩ := h.div p n x
  exact ⟨y, by simp⟩

theorem Tors.prod {x : A} {y : B} (hx : Tors p x) (hy : Tors p y) : Tors p (x,y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨max n m, Prod.ext (hn.mono (le_max_left ..)) (hm.mono (le_max_right ..))⟩

theorem primary.prod (ha : primary p A) (hb : primary p B) : primary p (A × B) :=
  fun x => (ha x.1).prod (hb x.2)

theorem DivMod.prod (ha : DivMod p A) (hb : DivMod p B) : DivMod p (A × B) := by
  rintro n ⟨x, y⟩
  obtain ⟨a, ha⟩ := ha n x
  obtain ⟨b, hb⟩ := hb n y
  exact ⟨(a,b), ha.prod hb⟩

theorem Divisible.prod (ha : Divisible A) (hb : Divisible B) : Divisible (A × B) := by
  rintro n h ⟨x, y⟩
  obtain ⟨a, rfl⟩ := ha n h x
  obtain ⟨b, rfl⟩ := hb n h y
  exact ⟨(a,b), rfl⟩

end

namespace dgCot

variable {A B : DG}

theorem d_eq (z : Cot p A B) :
    Cot.d p A B z = Cot.map p A.d (.id _) z + Cot.map p A.odd B.d z := by
  induction z using Cot.induction with
  | sym _ _ _ hx hy =>
    rw [Cot.d_sym hx hy, Cot.map_sym _ _ hx hy, Cot.map_sym _ _ hx hy]
    rfl
  | add _ _ ih ih' =>
    rw [map_add, map_add, map_add, ih, ih', add_add_add_comm]

theorem d_apply (z : Cot p A B) (χ) :
    Cot.d p A B z χ = z (χ.comp A.d) + B.d (z (χ.comp A.odd)) := by simp [d_eq]

private theorem high (z : Cot p A B) :
    ∃ i, ∀ j > i, ∀ χ, B.part j (z χ) = 0 := by
  have hs := z.finite_range.biUnion (fun y _ => B.finite_part y)
  obtain ⟨i, hi⟩ := hs.bddAbove
  refine ⟨i, fun j hj χ => ?_⟩
  by_contra h
  exact hj.not_ge (hi (Set.mem_iUnion₂.mpr ⟨z χ, ⟨_, rfl⟩, h⟩))

private theorem odd_odd (χ : A →+ PMod p) : (χ.comp A.odd).comp A.odd = χ := by ext; simp

theorem acyclic_vertical (bb : B.BddBelow)
    (exact : ∀ z : Cot p A B, (∀ χ, B.d (z χ) = 0) → ∃ t : Cot p A B, ∀ χ, B.d (t χ) = z χ) :
    (dgCot p A B).Acyclic := by
  obtain ⟨b, hb⟩ := bb
  intro (z : Cot p A B) (cz : Cot.d p A B z = 0)
  obtain ⟨i, hi⟩ := high z
  induction hl : (i+1-b).toNat using Nat.strong_induction_on generalizing z i with
  | h l ih =>
    by_cases lt : i < b
    · have hz : z = 0 := by
        refine Cot.ext (fun χ => DG.part_ext fun j => ?_)
        rw [Cot.zero_apply, map_zero]
        rcases lt_or_ge i j with h|h
        · exact hi _ h _
        · exact (hb (h.trans_lt lt)).part _
      rw [hz]
      exact DG.boundary_zero _
    have c (χ) : B.d (B.part i (z χ)) = 0 := by
      have h := congrArg (B.part (i+1)) (DFunLike.congr_fun cz (χ.comp A.odd))
      rwa [d_apply, odd_odd, map_add, hi (i+1) (by omega), zero_add, Cot.zero_apply,
        map_zero, DG.part_d, add_sub_cancel_right] at h
    obtain ⟨t, ht⟩ := exact (Cot.map p (.id _) (B.part i) z) (by simpa using c)
    simp only [Cot.map_apply, AddMonoidHom.comp_id] at ht
    let w := Cot.map p A.odd (B.part (i-1)) t
    have hw (χ) : Cot.d p A B w χ = w (χ.comp A.d) + B.part i (z χ) := by
      rw [d_apply, Cot.map_apply (χ := χ.comp A.odd), odd_odd, DG.d_part, ht]
      simp
    rw [← sub_add_cancel z (Cot.d p A B w)]
    refine DG.Boundary.add (ih (i-1+1-b).toNat (by omega) ?_ (i-1) ?_ rfl)
      (DG.boundary_d ..)
    · rw [map_sub, Cot.d_d, cz, sub_self]
    · intro j hj χ
      rw [Cot.sub_apply, hw, map_sub, map_add, Cot.map_apply, DG.part_part,
        _root_.ite_eq_right (by omega), zero_add, DG.part_part]
      split
      · rw [sub_self]
      · rw [hi j (by omega), sub_self]

theorem acyclic_step (bb : B.BddBelow)
    (h : ∀ n (x : A) (y : B), Killed p n x → Killed p n y → B.Cycle y →
      Cot.sym p n x y ∈ (Cot.map p (.id _) B.d).range) :
    (dgCot p A B).Acyclic := by
  refine acyclic_vertical bb fun z hz => ?_
  let F := Cot.map p (.id (A : Type)) B.d
  have hr : z ∈ F.range := by
    refine Cot.generate (fun z => z ∈ F.range) z (zero_mem _) (fun _ _ => add_mem) ?_
    rintro n x y hx hy ⟨χ, rfl⟩
    exact h _ _ _ hx hy (hz χ)
  obtain ⟨t, rfl⟩ := hr
  exact ⟨t, by simp [F]⟩

theorem acyclic_divisible (bb : B.BddBelow) (ac : B.Acyclic) (hd : Divisible B) :
    (dgCot p A B).Acyclic := by
  refine acyclic_step bb ?_
  intro n x y hx hy cy
  obtain ⟨z, rfl⟩ := ac cy
  have c : B.Cycle (p.val ^ n • z) := by rw [DG.cycle_iff, map_nsmul, hy.eq]
  obtain ⟨t, ht⟩ := ac c
  obtain ⟨u, rfl⟩ := hd.div p n t
  have k : Killed p n (z - B.d u) := by rw [killed_iff, smul_sub, ← map_nsmul, ht, sub_self]
  exact ⟨Cot.sym p n x (z - B.d u), by rw [Cot.map_sym _ _ hx k]; simp⟩

theorem acyclic_divMod (bb : B.BddBelow) (ac : B.Acyclic) (hd : DivMod p B)
    (ha : Divisible A) : (dgCot p A B).Acyclic := by
  refine acyclic_step bb ?_
  intro n x y hx hy cy
  obtain ⟨z, rfl⟩ := ac cy
  have c : B.Cycle (p.val ^ n • z) := by rw [DG.cycle_iff, map_nsmul, hy.eq]
  obtain ⟨t, ht⟩ := ac c
  obtain ⟨u, m, hu⟩ := hd n t
  have k : Killed p (n+m) (z - B.d u) := by
    rw [add_comm, ← killed_shift, smul_sub, ← map_nsmul, ← ht, ← map_sub]
    exact hu.map B.d
  obtain ⟨a, rfl⟩ := ha.div p m x
  rw [← Cot.transfer_left (killed_shift.mp hx) hy]
  exact ⟨Cot.sym p (n+m) a (z - B.d u), by rw [Cot.map_sym _ _ (killed_shift.mp hx) k]; simp⟩

theorem acyclic_flip (h : (dgCot p B A).Acyclic) : (dgCot p A B).Acyclic := by
  intro z cz
  rw [← flip_flip z]
  exact (flip p B A).boundary (h ((flip p A B).cycle cz))

end dgCot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
