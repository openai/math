module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Photo
public import OAI.NumberTheory.Langlands.Revenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Voucher economics

An assembly on measured coupons, and its row when read on wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.Filter LatticeModifications Replay Anchor UV Origin
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {o : Origin l a} {Ω : Plaque S}
    {K : Ac.{0}} [Tensor K] {Store' : Store} {W : Stock K Store'} {x y : K}
    {A : Type} {G : Sweep.Grid}

/-- An assembly on the given cuts, mask bound small on small areas.
Implicit choice of fee. -/
def Abundant {C : Ac.{0}} [Abel C] [Measured C] {V Z : C}
    (Ω : Plaque S) (k : Plaque S → Sb V) (b : Plaque S → Mor V Z) : Prop :=
  ∃ μ, Assembly Ω k μ b ∧ Revenue k μ ∧
    ∀ c : ℕ → Plaque S, Tendsto (fun n => area (c n)) atTop (𝓝 0) →
      Tendsto (fun n => μ (c n)) atTop (𝓝 0)

def encoded {V Z : W.C} (ι : IsoA (W.F (x ⊗ₒ y)) V) {z : K} (ζ : IsoA (W.F z) Z)
    (b : Plaque S → Mor V Z) (m : Plaque S) : W.arr (x ⊗ₒ y) z :=
  ι.hom ≫ₐ b m ≫ₐ ζ.inv

theorem quot_pull_iso {C : Ac.{0}} [Abel C] [Measured C] {V Z : C}
    (i : IsoA V Z) (u : Sb Z) :
    len C (i.hom.pull u).quot = len C u.quot := by
  have h {V : C} (u : Sb V) : len C u.quot = gap ⊤ u := by
    rw [gap,top_inf_eq,Sb.rk_top,Sb.rk_eq]
    exact eq_sub_of_add_eq' ((len C).sb_add_quot _)
  rw [h,h,← Mor.gap_gc,Mor.push_top,i.hom_epic.range]

variable [LengthComplete W.C] {V Z : W.C} (ι : IsoA (W.F (x ⊗ₒ y)) V)
    {z : K} (ζ : IsoA (W.F z) Z)
    {b : Plaque S → Mor V Z} {k : Plaque S → Sb V}

theorem Abundant.ker (h : Abundant Ω k b) {m} (hm : m ≤ Ω) :
    (encoded ι ζ b m).ker = ι.hom.pull (k m) := by
  obtain ⟨_,a,r,_⟩ := h
  rw [encoded, Mor.ker_seq, Mor.ker_seq, ζ.inv_monic.ker, Mor.pull_bot,
    r.ker_eq a, inf_of_le_right hm]

theorem Abundant.bill [W.Sound] (h : Abundant Ω k b) : Bill ⟨y, z, encoded ι ζ b⟩ Ω := by
  have e m (hm : m ≤ Ω) :
      len _ (encoded ι ζ b m).ker.quot = len _ (k m).quot := by
    rw [h.ker _ _ hm, quot_pull_iso]
  obtain ⟨μ,a,r,t⟩ := h
  constructor
  · intro u hu
    change ∀ m, (encoded ι ζ b m).range ≤ u at hu
    apply ζ.inv_epic.pull_injective
    rw [Mor.pull_top]
    exact a.generates _ fun m => by
      simpa only [encoded, ι.hom_epic.range_seq, Mor.range_seq, Mor.push_le_iff] using hu m
  · simp [encoded,a.add.bot]
  · intro w
    refine ⟨ζ.hom ≫ₐ projector b w ≫ₐ ζ.inv, fun m => ?_⟩
    simp only [encoded, Mor.seq_assoc]
    rw [← Mor.seq_assoc ζ.inv,ζ.inv_hom,Mor.aid_seq,
      ← Mor.seq_assoc (b m),a.seq_projector,inf_comm]
  · intro δ pos
    obtain ⟨π,hπ⟩ := r.attain Ω δ pos
    refine ⟨π,?_⟩
    change W.rank z ≤ _ + _
    rw [← W.len_eq,(len _).iso ζ,a.attains]
    exact sub_le_iff_le_add.mp (le_trans hπ (Finset.sum_le_sum fun m hm => (e m (π.le hm)).ge))
  · intro c hc ht
    refine squeeze_zero (fun _ => (len _).nonneg _) (fun n =>
      le_trans (e _ (hc n)).le (r.bound _)) (t c ht)
