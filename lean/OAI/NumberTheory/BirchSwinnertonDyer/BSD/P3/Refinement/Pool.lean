module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Ink

/-!
Enlarge a system of ink generators at the compatible-tower level,
retaining ordinary support plus the reserve axis, and disjoint
commutation. Take it maximal, and use resulting ink at each finite
level separately.

This will guarantee *saturation* for the eventual plus palette.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

variable {R : P2.Realization} {z : ℝ} {c : Nat.Primes}

/-- Bound on extra ink via the single reserved axis. -/
def Safe (s : Set (Axis z)) (x : R.Fi c) :=
  x ∈ R.paletteFi c (insert z (incl z '' s))

structure IsPool (P : Set (Set (Axis z) × R.Fi c)) : Prop where
  safe {w} : w ∈ P → Safe w.1 w.2
  commute {u v} : u ∈ P → v ∈ P → Disjoint u.1 v.1 → Commute u.2 v.2

def Pool (R : P2.Realization) (z : ℝ) (c : Nat.Primes) :=
  {P : Set (Set (Axis z) × R.Fi c) // IsPool P}

namespace Pool

variable (P : Pool R z c) {s : Set (Axis z)} {x : R.Fi c}

def Has (P : Pool R z c) (s : Set (Axis z)) (x : R.Fi c) : Prop :=
  (s,x) ∈ P.1

def ink (P : Pool R z c) : Ink R z c where
  gen n s := {u | ∃ t ⊆ s, ∃ x, P.Has t x ∧ R.redF c n x = u}
  mono := by
    rintro _ _ _ h _ ⟨t,ht,x,hx,rfl⟩
    exact ⟨t,ht.trans h,x,hx,rfl⟩
  reserve := by
    rintro n _ _ ⟨t,ht,x,hx,rfl⟩
    have h := P.2.safe hx
    have k := (R.paletteFi c).mono
      (Set.insert_subset_insert (Set.image_mono ht)) h
    exact (R.mem_paletteFi c x).mp k n
  red := by
    rintro _ _ h _ _ ⟨t,ht,x,hx,rfl⟩
    exact ⟨t,ht,x,hx,(R.red_redF c h x).symm⟩
  commute := by
    rintro _ _ _ h _ ⟨t,ht,x,hx,rfl⟩ _ ⟨u,hu,y,hy,rfl⟩
    exact (P.2.commute hx hy (h.mono ht hu)).map _

theorem ink_of_has (n) (h : P.Has s x) : R.redF c n x ∈ P.ink.gen n s :=
  ⟨s, subset_rfl, x, h, rfl⟩

def Full (P : Pool R z c) : Prop := Maximal IsPool P.1

theorem full_has (hP : P.Full) (hx : Safe s x)
    (h : ∀ t y, P.Has t y → Disjoint s t → Commute x y) :
    P.Has s x := by
  have k : IsPool (insert (s,x) P.1) := by
    constructor
    · rintro _ (rfl | hw)
      · exact hx
      · exact P.2.safe hw
    · rintro _ _ (rfl|hu) (rfl|hv) hd
      · exact Commute.refl _
      · exact h _ _ hv hd
      · exact (h _ _ hu hd.symm).symm
      · exact P.2.commute hu hv hd
  exact hP.2 k (Set.subset_insert _ _) (Set.mem_insert _ _)

theorem enlarge : ∃ Q : Pool R z c, P.1 ⊆ Q.1 ∧ Q.Full := by
  refine (zorn_subset_nonempty {Q | IsPool Q} ?_ P.1 P.2).elim
    (fun Q h => ⟨⟨Q,h.2.1⟩, h.1, h.2⟩)
  intro C hC k _
  refine ⟨⋃₀ C, ?_, fun _ hu => Set.subset_sUnion_of_mem hu⟩
  show IsPool _
  replace hC : ∀ u ∈ C, IsPool u := fun _ hu => hC hu
  constructor
  · rintro _ ⟨u,hu,hw⟩
    exact (hC _ hu).safe hw
  · rintro _ _ ⟨u,hu,hi⟩ ⟨v,hv,hj⟩ hd
    obtain ⟨w,hw,hi',hj'⟩ := k.directedOn u hu v hv
    exact (hC _ hw).commute (hi' hi) (hj' hj) hd

open _root_.CategoryTheory CategoryTheory

theorem saturated (hP : P.Full)
    (Q : ∀ n : ℕ, Log.Support (Axis z) (End (R.Wmod (c.val ^ n))))
    (sub : ∀ n s, Q n s ≤ R.paletteMod _ (insert z (incl z '' s)))
    (add : ∀ {n s u}, u ∈ P.ink.gen n s → u ∈ Q n s) (s) :
    (R.tower c).Saturated (fun n => Q n s) := by
  intro x k hx n
  apply add
  apply P.ink_of_has
  apply P.full_has hP
  · rw [Safe, R.mem_paletteFi]
    exact R.Fsupport_saturated c _ x k (fun m => sub m s (hx m))
  · intro t y hy hd
    have comm : (c.val ^ k) • x * y = y * (c.val ^ k) • x := by
      apply R.redF_ext c
      intro m
      rw [map_mul, map_mul]
      exact (Q m).commute hd _ (hx m) _ (add (P.ink_of_has m hy))
    rw [smul_mul_assoc, mul_smul_comm] at comm
    apply Subtype.ext
    have hn : ((c.val ^ k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero k c.property.ne_zero
    apply smul_right_injective (R.F c) hn
    simp only [Nat.cast_smul_eq_nsmul]
    exact congrArg Subtype.val comm

end Pool
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
