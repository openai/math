module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Hem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Fly

/-!
# Competing stencils
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open Filter ED Poles ArithmeticGeometry.Langlands.Script Compiler
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b}

variable [Fintype α] [IsOrderedAddMonoid P]
  {ρ : Rate} {d : Ruler} {p : α → P}

private theorem cube_hem {y : d.foot p → D.R}
    (hy : ∀ z, D.Shift (d.cube z.val) (y z)) :
    D.Hem d (cover ∘ p) (Stencil.pour Finset.univ Subtype.val y) :=
  Hem.pour (fun z => (d.mem_foot).mp z.property) (fun z => (hy z).mono (d.cube_room _))

variable [Measured C] (R : b.grid.Rect)

private theorem ev_x {x : b.Sample} (hg : d.Good ρ p) (hx : ρ.Within p x) :
    ∀ᶠ F in D.pilot, ∃ s, D.Hem d (cover ∘ p) s ∧ s.total = F x ∧
      ∀ i k, s.slice i k = F (R.scan d i k x) :=
  (fly R hg hx).mono fun _ ⟨_, hy, he, h⟩ =>
    ⟨_, cube_hem hy, (Stencil.total_pour ..).trans he,
      fun i k => (Stencil.slice_pour ..).trans (h i k)⟩

private theorem ev_z {J : Type} [Finite J] {line : (J → _) → Prop} {c s}
    (hc : D.Opens line s c) (hs : D.Steers line)
    (hg : d.Good ρ (p - s)) {x : J → b.Sample} (hx : ∀ j, ρ.Within p (x j))
    (hl : ∀ ε, line (fun j => x j ε)) :
    ∀ᶠ F in D.pilot, ∃ z, D.Hem d (cover ∘ (p - s)) z ∧
      ∀ j i k, s i = 0 →
        c j * z.slice i k = F (R.scan d i k (x j)) :=
  (hc.fly R hs hg (by rwa [sub_add_cancel]) hl).mono fun _ ⟨_, hy, h⟩ =>
    ⟨_, cube_hem hy, fun j i k hi => by rw [Stencil.slice_pour, h j i k hi]⟩

include R

/-- Produce stencils X for constrained samples, and Z per block
by dividing out the driver. The linear equations hold on all X slices.
The driver times Z slice gives X slice in every untouched slicing axis.
The selected X total acts injectively and with exact shift. -/
theorem race (d : Ruler)
    {J K : Type} {T : J → Type} [Fintype J] [∀ j, Fintype (T j)]
    (line : (j : J) → (T j → b.grid.Space) → Prop)
    (p s : J → α → P)
    (c : (j : J) → T j → D.R)
    (eqn : K → (Σ j, T j) → K0)
    (sel : Σ j, T j)
    (hc : ∀ j, D.Opens (line j) (s j) (c j))
    (hs : ∀ j, D.Steers (line j))
    (hx : ∀ ε : ℝ, 0 < ε → ∃ x : (Σ j, T j) → b.grid.Space,
      (∀ t, x t ∈ b.grid.wire (p t.1 + fun _ => strip ε)) ∧
      (∀ j, line j (fun k => x ⟨j, k⟩)) ∧
      (∀ u, ∑ t, eqn u t • x t = 0) ∧ x sel ≠ 0) :
    ∃ (X : (Σ j, T j) → Stencil α D.R) (Z : J → Stencil α D.R),
      (∀ t, D.Hem d (cover ∘ p t.1) (X t)) ∧
      (∀ j, D.Hem d (cover ∘ (p j - s j)) (Z j)) ∧
      (∀ i k u, ∑ t, eqn u t • (X t).slice i k = 0) ∧
      (∀ j a i k, s j i = 0 → c j a * (Z j).slice i k = (X ⟨j,a⟩).slice i k) ∧
      D.Shift (p sel.1) (X sel).total ∧ D.Inj (X sel).total := by
  obtain ⟨ρ, hg⟩ := d.exists_good (Sum.elim p (fun j => p j - s j))
  choose y hy hl he hn using fun ε => hx _ (ρ.pos ε)
  let x (t) : b.Sample := fun ε => y ε t
  have hw t : ρ.Within (p t.1) (x t) := fun ε => hy ε t
  have hw' := (hw sel).trial
  obtain ⟨F, hi, hshift, hX, hZ⟩ :=
    ((D.frequently_inj hw' hn).and_eventually
      ((D.ev_shift hw').and ((eventually_all.mpr fun t : Σ j, T j =>
        ev_x R (p := p t.1) (x := x t) (hg (.inl t.1)) (hw t)).and
          (eventually_all.mpr fun j => ev_z R (p := p j)
            (x := fun k => x ⟨j,k⟩) (hc j) (hs j) (hg (.inr j))
            (fun k => hw ⟨j,k⟩) (fun ε => hl ε j))))).exists
  choose X hX heq heX using hX
  choose Z hZ heZ using hZ
  refine ⟨X, Z, hX, hZ, ?_, ?_, by rwa [heq], by rwa [heq]⟩
  · intro i k u
    have he' : ∑ t, eqn u t • x t = 0 := by
      ext ε; rw [Finset.sum_apply]; exact he ε u
    simp_rw [heX, ← map_smul, ← map_sum, he', map_zero]
  · intro j a i k hi
    rw [heX, heZ j a i k hi]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
