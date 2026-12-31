module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.Slosh

/-! Separated pack of low hearings. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup

open Filter ArithmeticIntersections

variable {G : Type} [TopologicalSpace G] [Group G]
variable {B : Base} {m : PrimeMotion B.P G} {E : GField} {M : Type}

private theorem hit_time (c : Cup G) :
    ∃ C, ∀ {a b} {i : Cell E}, c.Hit m b a i →
      |a.1.toAdd - logPrime i.1 - b.1.toAdd| ≤ C := by
  obtain ⟨C,h⟩ := c.compact.bddAbove_image
    (f := fun x => |x.1.toAdd|) (by fun_prop)
  refine ⟨C,?_⟩
  rintro a b i ⟨_,e,_,he⟩
  exact h ⟨_,he,rfl⟩

variable {c : Cup G} {t : Request M (Cell E)} {z : M → TimeGroup G}

theorem pack (hs : c.Sloshes m z t) (n : ℕ) :
    ∃ b : Fin n → M, (∀ i, t.low (b i)) ∧
      ∀ {j : Cell E} {a i k}, c.Hit m (z (b i)) a j → c.Hit m (z (b k)) a j → i = k := by
  obtain ⟨C,h⟩ := hit_time (E := E) (m := m) c
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun {_ _ i} => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,l,f⟩ := ih
    obtain ⟨B,hB⟩ := (Set.finite_range (fun i => (z (b i)).1.toAdd)).bddAbove
    obtain ⟨x,hx,e⟩ := hs.high (B + 2*C+1)
    refine ⟨Fin.cons x b, ?_, ?_⟩
    · intro i
      cases i using Fin.cases <;> simp [hx,l]
    intro j a
    have g {i} (h1 : c.Hit m (z (b i)) a j) (h2 : c.Hit m (z x) a j) : False := by
      have le : (z (b i)).1.toAdd ≤ B := hB (Set.mem_range_self i)
      linarith only [le,e,(abs_le.mp (h h1)).2,(abs_le.mp (h h2)).1]
    intro i k
    cases i using Fin.cases <;> cases k using Fin.cases <;>
      simp only [Fin.cons_succ, Fin.cons_zero] <;> intro h₁ h₂
    · trivial
    · exact (g h₂ h₁).elim
    · exact (g h₁ h₂).elim
    · rw [f h₁ h₂]

theorem safe (hs : c.Sloshes m z t) {l : Filter M}
    (late : Tendsto (fun a => (z a).1.toAdd) l atTop) (b : M) :
    ∀ᶠ a in l, ∀ j, c.Hit m (z b) (z a) j →
      c.Solid m (z b) (z a) j ∧ t.claim b a j (c.due (z a) j) := by
  obtain ⟨D,H⟩ := hs.claim
  obtain ⟨C,h⟩ := hit_time (E := E) (m := m) c
  obtain ⟨r,hr⟩ := (D.finite_toSet.image logPrime).bddAbove
  filter_upwards [late.eventually (eventually_gt_atTop ((z b).1.toAdd + r + C))]
    with a ha j hj
  refine H b a j (fun bad => ?_) hj
  linarith [(abs_le.mp (h hj)).2, hr ⟨_,bad,rfl⟩]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
