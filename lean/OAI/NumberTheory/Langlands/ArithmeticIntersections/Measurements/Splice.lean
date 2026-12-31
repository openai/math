module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Relabel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Normal

/-!
# Halving a spooled flag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter
open scoped Ac

variable {I : Type} {c : Clock I}

namespace Relabel

/-- Shuffle four tensor factors. -/
def shuffle (X Y Z W : PureWire c) :
    Relabel ((X.tensor Y).tensor (Z.tensor W)) ((X.tensor Z).tensor (Y.tensor W)) :=
  (assoc _ _ _).trans (((refl _).ten ((assoc _ _ _).symm.trans
    (((swap _ _).ten (refl _)).trans (assoc _ _ _)))).trans (assoc _ _ _).symm)

theorem shuffle_pack {K : Ac} [Tensor K] [Abel K] [Measured K] [LengthComplete K]
    [TensorMeasured K] {F : Frame c K} (h : F.Valid) {X Y Z W}
    (x : F.Flag X) (y : F.Flag Y) (z : F.Flag Z) (w : F.Flag W) :
    (shuffle X Y Z W).act h (F.pack _ _ (F.pack _ _ x y) (F.pack _ _ z w)) =
      F.pack _ _ (F.pack _ _ x z) (F.pack _ _ y w) := by
  simp [shuffle, trans_act]

end Relabel
namespace Spool

variable {b d : I → ℕ} {α β : Type} {X Y Z W : PureWire c}

/-- Assign the positions of each block into two half blocks. -/
abbrev Pattern (b d : I → ℕ) := ∀ i, Fin (b i) → Fin (d i) ⊕ Fin (d i)

variable (p : Pattern b d)

/-- Splice the half registers together into the target. -/
def splice (e : Layout b α X) (f : Layout d α Y) (i : I) :
    (Y.tensor Y).idx i → X.idx i :=
  fun x => (e i).symm (Sum.elim (f i x.1) (f i x.2) ∘ p i)

theorem splice_run (e : Layout b α X) (f : Layout d α Y) (i : I) (x : (Y.tensor Y).idx i) :
    e i (splice p e f i x) = Sum.elim (f i x.1) (f i x.2) ∘ p i :=
  (e i).apply_symm_apply _

theorem splice_zip (e : Layout b α X) (f : Layout d α Y) (g : Layout b β Z) (h : Layout d β W)
    (i : I) (x) :
    splice p (zip e g) (zip f h) i x =
      Prod.map (splice p e f i) (splice p g h i) ((Relabel.shuffle Y W Y W).run i x) := by
  apply (zip e g i).injective
  rw [splice_run]
  funext j
  change Sum.elim _ _ (p i j) =
    (e i (splice p e f i _) j, g i (splice p g h i _) j)
  erw [splice_run, splice_run, Function.comp_apply, Function.comp_apply]
  cases p i j <;> rfl

theorem splice_code (e : Layout b α X) (f : Layout d α Y) (k : α ≃ β) :
    splice p (code e k) (code f k) = splice p e f := by
  funext i x
  apply (code e k i).injective
  rw [splice_run]
  funext j
  change Sum.elim _ _ (p i j) = k (e i (splice p e f i _) j)
  rw [splice_run, Function.comp_apply]
  cases p i j <;> rfl

theorem splice_bijective (e : Layout b α X) (f : Layout d α Y) (i : I)
    (hp : Function.Bijective (p i)) : Function.Bijective (splice p e f i) :=
  (((f i).prodCongr (f i)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    ((Equiv.arrowCongr (Equiv.ofBijective _ hp).symm (Equiv.refl α)).trans (e i).symm))).bijective

private theorem massAt_one [Finite α] [Nonempty α] (k : ℕ) :
    Nat.card (Fin k → α) * Real.exp (-(k * Real.log (Nat.card α))) = 1 := by
  have hp : (0 : ℝ) < Nat.card α := by exact_mod_cast Nat.card_pos
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]
  exact mul_inv_cancel₀ (pow_ne_zero _ hp.ne')

variable {K : Ac} [Tensor K] [Abel K] [Measured K] [LengthComplete K] [TensorMeasured K]
variable {F : Frame c K} (h : F.Valid)

theorem mass {e} {x} (hs : Spool F b α X e x) : X.mass = 1 := by
  induction hs with
  | @single α _ _ X e he =>
    refine tendsto_nhds_unique X.tendsto_mass (tendsto_const_nhds.congr' ?_)
    filter_upwards [he] with i hi
    rw [PureWire.massAt, PureWire.size, Nat.card_congr (e i), hi, massAt_one]
  | tensor _ _ ih jh => rw [PureWire.mass_tensor, ih, jh, one_mul]
  | recode _ _ ih => exact ih

include h

omit [LengthComplete K] [TensorMeasured K] in
private theorem splice_iso [Nonempty α] (hp : ∀ᶠ i in c.U.f, Function.Bijective (p i))
    (e : Layout b α X) (f : Layout d α Y) (he : (Y.tensor Y).Matches X) :
    ∃ g : F.Iso (Y.tensor Y) X, g.hom = F.move _ _ (splice p e f) := by
  have n (i) : Nonempty (Y.idx i) := ⟨(f i).symm (Classical.ofNonempty)⟩
  have n (i) : Nonempty ((Y.tensor Y).idx i) := inferInstanceAs (Nonempty (Y.idx i × Y.idx i))
  have t := hp.mono fun i hi => splice_bijective p e f i hi
  refine ⟨⟨⟨_, F.move _ _ (fun i => Function.invFun (splice p e f i)), ?_, ?_⟩,
    Frame.has_map he _, Frame.has_map he.symm _⟩, rfl⟩
  · exact h.move_seq_eq_aid he _ _ (t.mono fun _ hi => Function.leftInverse_invFun hi.1)
  · exact h.move_seq_eq_aid he.symm _ _ (t.mono fun _ hi => Function.rightInverse_invFun hi.2)

omit h in
private theorem half_energy [Finite α] [Nonempty α]
    (hp : ∀ᶠ i in c.U.f, Function.Bijective (p i))
    (energy : ∀ᶠ i in c.U.f, X.energy i = b i * Real.log (Nat.card α)) :
    ∃ (Y : PureWire c) (_ : Layout d α Y), (Y.tensor Y).Matches X ∧
      ∀ᶠ i in c.U.f, Y.energy i = d i * Real.log (Nat.card α) := by
  let e (i : I) := d i * Real.log (Nat.card α)
  have he : ∀ᶠ i in c.U.f, e i + e i = X.energy i := by
    filter_upwards [hp, energy] with i hi hi'
    have n := Nat.card_congr (Equiv.ofBijective _ hi)
    rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at n
    rw [hi', n, Nat.cast_add, add_mul]
  let Y : PureWire c := {
    idx := fun i => Fin (d i) → α
    energy := e
    bounded_energy := by
      obtain ⟨M, hm⟩ := X.bounded_energy
      use M/2
      filter_upwards [he, hm] with i hi hx
      rw [← hi] at hx
      constructor
      · linarith [hx.1]
      · linarith [hx.2]
    bounded_mass := ⟨1, .of_forall fun _ => (massAt_one _).le⟩
  }
  exact ⟨Y, fun _ => .refl _, he, .of_forall fun _ => rfl⟩

theorem halve {e} {x} (hs : Spool F b α X e x)
    (hp : ∀ᶠ i in c.U.f, Function.Bijective (p i)) :
    ∃ (Y : PureWire c) (f : Layout d α Y) (y : F.Flag Y) (g : F.Iso (Y.tensor Y) X),
      Spool F d α Y f y ∧ g.hom = F.move _ _ (splice p e f) ∧
      x = carry g.toIsoA (F.pack _ _ y y) := by
  induction hs with
  | @single α _ _ X e energy x _ hx =>
    obtain ⟨Y, f, he, hY⟩ := half_energy p hp energy
    obtain ⟨g, hg⟩ := splice_iso p h hp e f he
    refine ⟨Y, f, x.flag Y, g, .single f hY hx, hg, ?_⟩
    rw [← hx.tensor, hx.regular.iso]
  | @tensor α X e x β Y f y _ _ ih jh =>
    obtain ⟨Z, e', x', a, hx, ha, rfl⟩ := ih
    obtain ⟨W, f', y', b', hy, hb, rfl⟩ := jh
    let s := Relabel.shuffle Z W Z W
    let i := h.moveIso s.matches' s.run
    refine ⟨_, _, _, h.trans i (h.tensor a b'), hx.tensor hy, ?_, ?_⟩
    · change F.move _ _ (fun j u => s.run j u) ≫ₐ
        (F.mul _ _).inv ≫ₐ a.hom ⊗ₐ b'.hom ≫ₐ (F.mul _ _).hom = _
      erw [ha, hb, h.move_tensor a.matches' b'.matches', IsoA.inv_hom_seq,
        h.move_seq s.matches' (a.matches'.tensor b'.matches')]
      exact h.move_congr (.of_forall fun j => (funext (splice_zip p e e' f f' j)).symm)
    · rw [← h.pack_nat]
      change _ = carry (i.toIsoA.trans _) _
      rw [carry_trans]
      exact congrArg _ (Relabel.shuffle_pack h x' y' x' y').symm
  | recode _ k ih =>
    obtain ⟨Y, f, y, g, hf, hg, rfl⟩ := ih
    exact ⟨Y, _, y, g, hf.recode k, by rwa [splice_code], rfl⟩

end Spool
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
