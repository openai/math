module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Density
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Folner
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Blocks of averaging cells and the master limit index

Given a signed offset group `G`, we use
`(Finset G × ℕ) × ℕ` with an ultrafilter refining iterated
at-top limits (last index goes to infinity for fixed outer
index). The finite block of cells only depends on the outer
index. Thus e.g. we can go to infinity in the width even after
all cells have been planned.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter

/-- Block of cells with locations and moves. -/
structure Block (G : Type) where
  Cell : Type
  [finite : Finite Cell]
  [nonempty : Nonempty Cell]
  pos : Cell → G
  inj : Function.Injective pos
  move : G → Equiv.Perm Cell

namespace Block

attribute [instance] finite nonempty

variable {I G : Type} [AddCommGroup G]

/-- Most cellwise moves (for a fixed increment) have the correct effect
on positions. -/
def Regular (b : I → Block G) (F : Filter I) : Prop :=
  ∀ g, Most F fun i j => (b i).pos ((b i).move g j) = (b i).pos j + g

namespace Regular

variable {b : I → Block G} {F : Filter I}

theorem zero (h : Regular b F) : Most F fun i j => (b i).move 0 j = j :=
  (h 0).mono fun i _ hj => (b i).inj (hj.trans (add_zero _))

theorem add (h : Regular b F) (g g' : G) :
    Most F fun i j => (b i).move g' ((b i).move g j) = (b i).move (g+g') j := by
  refine (((h g).and ((h g').perm (fun i => (b i).move g))).and (h (g+g'))).mono ?_
  rintro i j ⟨⟨a,d⟩,e⟩
  apply (b i).inj
  rw [d, a, e, add_assoc]

end Regular

theorem exists_good [SemilatticeSup G] [IsOrderedAddMonoid G]
    (S : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Block G, (∀ j, 0 ≤ b.pos j) ∧
      ∃ s : Finset b.Cell,
        (s.card : ℝ) ≤ ε * Nat.card b.Cell ∧
        ∀ g ∈ S, ∀ j, j ∉ s → b.pos (b.move g j) = b.pos j + g := by
  classical
  obtain ⟨c⟩ := cells_nonempty S hε
  obtain ⟨a,ha⟩ := (c.cells.image Neg.neg).bddAbove
  have : Nonempty (↥c.cells) := c.nonempty.to_subtype
  refine ⟨{ Cell := c.cells
            pos := fun x => a + x.val
            inj := fun _ _ h => Subtype.ext (add_left_cancel h)
            move := c.move },
          ?_, c.bad, ?_, ?_⟩
  · intro j
    change 0 ≤ a + j.val
    have hh : -j.val ≤ a := ha (Finset.mem_image_of_mem _ j.property)
    exact (neg_add_cancel _).symm.trans_le (add_le_add_left hh _)
  · change (c.bad.card : ℝ) ≤ ε * Nat.card (↥c.cells)
    simpa using c.small
  · intro g hg j hj
    dsimp
    rw [c.moved j g (c.translates_mem j hj g hg), add_assoc]

end Block

namespace Atlas

abbrev Outer (G : Type) := Finset G × ℕ
abbrev Index (G : Type) := Outer G × ℕ

section

variable {I G : Type} [AddCommGroup G] [SemilatticeSup G] [IsOrderedAddMonoid G]

theorem prec (n : ℕ) : 0 < 1 / ((n:ℝ)+1) :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

/-- Standard block, depending only on the outer index. -/
def block (i : Outer G) : Block G :=
  (Block.exists_good i.1 (prec i.2)).choose

theorem nonneg (i : Outer G) (j) : 0 ≤ (block i).pos j :=
  (Block.exists_good i.1 (prec i.2)).choose_spec.1 _

theorem regular {F : Filter I} {f : I → Outer G} (h : Tendsto f F atTop) :
    Block.Regular (fun i => block (f i)) F := by
  intro g ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [h.eventually (eventually_ge_atTop ({g}, n))] with i hi
  obtain ⟨s,hs,hm⟩ := (Block.exists_good (f i).1 (prec (f i).2)).choose_spec.2
  refine ⟨s, hs.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)),
    hm g (hi.1 (Finset.mem_singleton_self g))⟩

  exact (one_div_le_one_div_of_le
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    (add_le_add_left (Nat.cast_le.mpr hi.2) _)).trans hn.le

end

local instance neBot_curry {X Y : Type} {F : Filter X} {H : Filter Y}
    [F.NeBot] [H.NeBot] : (F.curry H).NeBot := by
  rw [neBot_iff]
  intro eq
  have h : ∀ᶠ _ in F.curry H, False := by rw [eq]; simp
  obtain ⟨_,hh⟩ := (eventually_curry_iff.mp h).exists
  exact hh.exists.choose_spec

def master (G : Type) : UFrame (Index G) :=
  open Classical in
  ⟨Ultrafilter.of (Filter.curry atTop atTop)⟩

variable {G : Type}

theorem eventually {P : Index G → Prop}
    (h : ∀ᶠ i in atTop, ∀ᶠ n in atTop, P (i,n)) :
    ∀ᶠ j in (master G).f, P j := by
  classical
  exact (eventually_curry_iff.mpr h).filter_mono (Ultrafilter.of_le _)

theorem fst (G : Type) : Tendsto Prod.fst (master G).f atTop := by
  exact fun s hs => eventually (P := fun j => j.1 ∈ s)
    ((eventually_mem_set.mpr hs).mono fun _ h => Eventually.of_forall fun _ => h)

theorem snd (G : Type) : Tendsto Prod.snd (master G).f atTop := by
  exact fun s hs => eventually (P := fun j => j.2 ∈ s)
    (Eventually.of_forall fun _ => eventually_mem_set.mpr hs)

instance (G : Type) : (master G).CI := ⟨_, snd G⟩

open Cardinal

theorem small (h : #G ≤ 𝔠) : #(Index G) ≤ 𝔠 := by
  have hF : #(Finset G) ≤ 𝔠 := by
    cases finite_or_infinite G with
    | inl _ => exact mk_le_aleph0.trans aleph0_le_continuum
    | inr _ => rwa [mk_finset_of_infinite]
  unfold Index Outer
  simp only [mk_prod, mk_nat, lift_id]
  exact mul_le_of_le aleph0_le_continuum
    (mul_le_of_le aleph0_le_continuum hF aleph0_le_continuum)
    aleph0_le_continuum

end Atlas

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
