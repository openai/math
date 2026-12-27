module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PackPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ

/-!
# Trial criterion on many auxiliary supports

Supports of the arithmetic maps are live. At p we use the plus
palette, consistent with disjoint-support commutation and
support of the jet operators. Auxiliary supports are pools
disjoint from the fixed pool P and pairwise disjoint. As each
is nonempty (`active_subset_supp`), in particular they are distinct.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open Filter P5.Lie

@[expose] public section

variable {C : Context}

/-- Live support, on arithmetic maps. -/
abbrev paint (C : Context) (s : Set ℝ) :=
  C.R.aqSupport (physical s)

/-- Plus support, on towers. -/
abbrev dye (C : Context) (p : Nat.Primes) (s : Set ℝ) :=
  (C.R.FsupportPlus p (physical s)).restrictScalars ℚ

variable (p : Nat.Primes) (s : Set ℝ)

lemma af_dye {x : C.R.AQ} (h : x ∈ paint C s) :
    C.R.af p x ∈ dye C p s :=
  C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF ..).mpr h)

lemma stable_dye : (C.R.lie p).Stable (dye C p s) :=
  fun X => (C.R.tower p).neumann_rat (C.R.FsupportPlus_saturated p _) X

variable (P : Pool C)
variable {x y : Type} [Fintype x] [Fintype y]
variable (E : Matrix x x (C.R.lie p).A) (cp : Matrix y x (C.R.lie p).F)
variable (cr : Matrix y x (C.R.lie p).R)

/-- Simultaneous trial criterion. -/
def Choir : Prop :=
  ∃ k d h : ℕ, 0 < h ∧
  ∃ R : ℕ → Pool C, (∀ i, Disjoint P.supp (R i).supp) ∧
    Pairwise (fun i j => Disjoint (R i).supp (R j).supp) ∧
    ∀ᶠ n in atTop, ∀ i, ∃ T : (C.R.lie p).Show E cp cr k d h n,
      T.Support (paint C (P.supp ∪ (R i).supp))
        (paint C (R i).supp) (dye C p (R i).supp)

variable {p P E cp cr} in
theorem Choir.teams (choir : P.Choir p E cp cr) :
    (C.R.lie p).Teams E cp cr := by
  obtain ⟨k,d,h,pos,R,-,dis,hs⟩ := choir
  refine ⟨k,d,h,pos,?_⟩
  filter_upwards [hs] with n hn
  choose T over using hn
  exact ⟨T, fun i j ne a b =>
    ⟨C.R.paletteAQ.live.commute (dis ne) _ ((over i).f a) _ ((over j).f b),
      (C.R.paletteFPlus p).live.commute (dis ne) _ ((over i).L a) _
        (af_dye p _ ((over j).f b))⟩⟩


private lemma draw {α : Type} [Countable α] (Good : α → Pool C → Prop)
    (h : ∀ R : Pool C, Disjoint P.supp R.supp → ∃ a, Good a R) :
    ∃ a, ∃ R : ℕ → Pool C, Pairwise (fun i j => Disjoint (R i).supp (R j).supp) ∧
      ∀ i, Good a (R i) := by
  -- Some choice of parameters stays available avoiding any countable set.
  have : ∃ a, ∀ s : Set ℝ, s.Countable → ∃ R, Good a R ∧ Disjoint s R.supp := by
    by_contra! bad
    choose S cnt bad using bad
    obtain ⟨R,hR⟩ := exists_disjoint C (P.countable_supp.union (Set.countable_iUnion cnt))
    obtain ⟨a,ga⟩ := h R (hR.symm.mono_left Set.subset_union_left)
    exact bad a R ga
      (hR.symm.mono_left ((Set.subset_iUnion S a).trans Set.subset_union_right))
  obtain ⟨a,ha⟩ := this

  -- Repeated selection avoiding earlier supports.
  choose pick g d using fun s : {s : Set ℝ // s.Countable} => ha s.val s.property
  let S : ℕ → {s : Set ℝ // s.Countable} :=
    Nat.rec ⟨∅,Set.countable_empty⟩
      fun _ s => ⟨_,s.property.union (pick s).countable_supp⟩
  have mono : Monotone (fun n => (S n).val) :=
    monotone_nat_of_le_succ (fun _ => Set.subset_union_left)
  have hd i j (h : i < j) : Disjoint (pick (S i)).supp (pick (S j)).supp :=
    (d _).mono_left (le_trans (b := (S (i+1)).val) Set.subset_union_right (mono h))

  exact ⟨a, fun i => pick (S i),
    fun i j ne => ne.lt_or_gt.elim (hd i j) (fun h => (hd j i h).symm), fun _ => g _⟩

theorem choir_of_score
    (hs : ∀ R : Pool C, Disjoint P.supp R.supp →
      (C.R.lie p).Score E cp cr (paint C (P.supp ∪ R.supp))
        (paint C R.supp) (dye C p R.supp)) :
    P.Choir p E cp cr := by
  let Good (a : ℕ × ℕ × ℕ × ℕ) (R : Pool C) :=
    Disjoint P.supp R.supp ∧ 0 < a.2.2.1 ∧ ∀ n, a.2.2.2 ≤ n →
      ∃ T : (C.R.lie p).Show E cp cr a.1 a.2.1 a.2.2.1 n,
        T.Support (paint C (P.supp ∪ R.supp)) (paint C R.supp) (dye C p R.supp)
  have initial (R : Pool C) (hd : Disjoint P.supp R.supp) : ∃ a, Good a R := by
    obtain ⟨k,d,h,pos,g⟩ := hs R hd
    obtain ⟨n₀,hn⟩ := eventually_atTop.mp g
    exact ⟨(k,d,h,n₀),hd,pos,hn⟩
  obtain ⟨⟨k,d,h,n₀⟩,R,dis,g⟩ := draw P Good initial
  exact ⟨k,d,h,(g 0).2.1,R,fun i => (g i).1,dis,
    (eventually_ge_atTop n₀).mono fun n hn i => (g i).2.2 n hn⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
