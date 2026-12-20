module

public import OAI.NumberTheory.BSD.C10.Local.Readout
public import OAI.NumberTheory.BSD.C05.Sep.Pooled
public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Statistics of the initial flags as finite linear combinations

A small device to exploit the linearity twice: continuity and then
commutation with the integral.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C11.Entry

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

/-! ### Splitting levels -/

private def coeff (g : Levels) (i : Fin (g.n + 1)) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) g.lo g.jump i

section
variable {L : Type*} [RankLat L] {g h : Levels} {x : ShaFiniteness.F L}

private lemma atoms (hx : g.Supports x) (y : ShaFiniteness.F L) :
    pair x y = ∑ i, coeff g i * pair (ind (cut x (g i))) y := by
  rw [hx.pair_eq, Fin.sum_univ_succ, Levels.val_zero, hx.lo le_rfl]
  simp [coeff]

private lemma pair_steps (hx : g.Supports x) {y : ShaFiniteness.F L} (hy : h.Supports y) :
    pair x y =
      ∑ i, coeff g i * ∑ j, coeff h j * len (cut x (g i) ⊓ cut y (h j)) := by
  rw [atoms hx]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [pair_comm, atoms hy]
  simp only [pair_ind, inf_comm]

private lemma len_steps (hx : g.Supports x) :
    len x = ∑ i, coeff g i * len (cut x (g i)) := by
  rw [hx.len_eq, Fin.sum_univ_succ, Levels.val_zero, hx.lo le_rfl, ← total_obj]
  simp [coeff]

variable {S : Type} [Fintype S]

private lemma pair_flag (hx : g.Supports x) (b : Blocks L S)
    (c : S → ℝ) (hc : Set.range c ⊆ Set.range h) :
    pair x (b.flag c) =
      ∑ i, coeff g i *
        ∑ j, coeff h j * len (cut x (g i) ⊓ b.mask {s | h j ≤ c s}) := by
  have hs : h.Supports (b.flag c) := by
    intro s t hst
    rw [b.cut_flag, b.cut_flag]
    apply congrArg b.mask
    ext a
    obtain ⟨j,e⟩ := hc (Set.mem_range_self a)
    simpa only [Set.mem_ofPred, ← e] using hst j
  simp only [pair_steps hx hs, b.cut_flag]
end

section
variable {C : Stage} [C.Full] {S P : Type} [Fintype S] [Finite P]
  {a : S → C.Obj}

private def bitPair (x : (C.pi a).Flt) (π : S → Equiv.Perm P) : ℝ :=
  pair (Flt.copies (Bits P) x) ((bitPerm a π).mapF (Flt.copies (Bits P) x))

private lemma cost_steps (x : (C.pi a).Flt) (π : S → Equiv.Perm P) :
    permCost π x = (2 * bitPair x (1 : S → Equiv.Perm P) - 2 * bitPair x π) /
      Nat.card (Bits P) := by
  rw [permCost, dist_sq_eq, Iso.size_mapF]
  unfold bitPair
  rw [bitPerm_one, Iso.mapF_refl, pair_self, ← two_mul]

private lemma bit_steps {x : (C.pi a).Flt} {g : Levels}
    (hx : g.Supports x) (π : S → Equiv.Perm P) :
    bitPair x π =
      ∑ i, coeff g i * ∑ j, coeff g j *
        C10.permLen (fun s => Bits.reindex (π s)) (cut x (g i)) (cut x (g j)) := by
  have h₁ : g.Supports (Flt.copies (Bits P) x) := by
    intro s t hst; rw [Flt.cut_copies, Flt.cut_copies, hx hst]
  have h₂ : g.Supports ((bitPerm a π).mapF (Flt.copies (Bits P) x)) := by
    intro s t hst; rw [Iso.cut_mapF, Iso.cut_mapF, h₁ hst]
  simp only [bitPair, pair_steps h₁ h₂, Iso.cut_mapF, Flt.cut_copies]
  rfl

end

@[expose] public section

/-- Linear relation comparing a family with a single value. -/
structure Tracks (Ω : Type) where
  tracks : (Ω → ℝ) → ℝ → Prop
  zero : tracks (fun _ => 0) 0
  add {f g x y} : tracks f x → tracks g y → tracks (fun ω => f ω + g ω) (x + y)
  mul (c : ℝ) {f x} : tracks f x → tracks (fun ω => c * f ω) (c * x)

namespace Tracks
open scoped BigOperators

variable {Ω : Type} (T : Tracks Ω)
section
variable {f g : Ω → ℝ} {x y : ℝ}

private lemma neg (h : T.tracks f x) : T.tracks (fun ω => -f ω) (-x) := by
  simpa using T.mul (-1) h

private lemma sub (h : T.tracks f x) (j : T.tracks g y) :
    T.tracks (fun ω => f ω - g ω) (x - y) := by
  simpa only [sub_eq_add_neg] using T.add h (T.neg j)

private lemma div (c : ℝ) (h : T.tracks f x) :
    T.tracks (fun ω => f ω / c) (x / c) := by
  simpa only [div_eq_inv_mul] using T.mul c⁻¹ h

end

lemma sum {ι : Type} {f : Ω → ι → ℝ} {z : ι → ℝ}
    {s : Finset ι} (h : ∀ i, T.tracks (fun ω => f ω i) (z i)) :
    T.tracks (fun ω => ∑ i ∈ s, f ω i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using T.zero
  | insert i s his ih => simpa only [Finset.sum_insert his] using T.add (h i) ih

private lemma expect {ι : Type} [Fintype ι] {f : Ω → ι → ℝ} {z : ι → ℝ}
    (h : ∀ i, T.tracks (fun ω => f ω i) (z i)) :
    T.tracks (fun ω => 𝔼 i, f ω i) (𝔼 i, z i) := by
  simp only [Finset.expect_eq_sum_div_card]
  exact T.div _ (T.sum h)

variable {C M : Stage} [C.Full] [M.Full] {S : Type} [Fintype S]
  {a : Ω → S → C.Obj} {b : S → M.Obj} {g : Levels}
  {u : (ω : Ω) → (C.pi (a ω)).Flt} {v : (M.pi b).Flt}

/-- The input statistics that determine all metrics needed here. -/
structure Input (g : Levels) (u : (ω : Ω) → (C.pi (a ω)).Flt) (v : (M.pi b).Flt) :
    Prop where
  src (ω) : g.Supports (u ω)
  tgt : g.Supports v
  mask (t : ℝ) (s : Set S) :
    T.tracks (fun ω => len (cut (u ω) t ⊓ (sectors (a ω)).mask s))
      (len (cut v t ⊓ (sectors b).mask s))
  perm {I : Type} [Finite I] (σ : S → Equiv.Perm I) (t t' : ℝ) :
    T.tracks (fun ω => C10.permLen σ (cut (u ω) t) (cut (u ω) t'))
      (C10.permLen σ (cut v t) (cut v t'))

namespace Input
variable {T} (H : T.Input g u v)
include H

lemma cutLen (t : ℝ) :
    T.tracks (fun ω => len (cut (u ω) t)) (len (cut v t)) := by
  simpa only [Blocks.mask_univ, inf_top_eq] using H.mask t Set.univ

lemma length :
    T.tracks (fun ω => len (u ω)) (len v) := by
  simp only [len_steps (H.src _), len_steps H.tgt]
  apply T.sum
  intro
  exact T.mul _ (H.cutLen _)

lemma pairing (c : S → ℝ) :
    T.tracks (fun ω => pair (u ω) ((sectors (a ω)).flag c))
      (pair v ((sectors b).flag c)) := by
  obtain ⟨h, hh⟩ := Levels.exists_range ((Set.finite_range c).insert 0) (Set.insert_nonempty ..)
  have incl : Set.range c ⊆ Set.range h := hh.symm ▸ Set.subset_insert _ _
  simp only [pair_flag (H.src _) _ c incl, pair_flag H.tgt _ c incl]
  apply T.sum
  intro
  apply T.mul
  apply T.sum
  intro
  exact T.mul _ (H.mask ..)

lemma widths (c : S → ℝ) :
    T.tracks (fun ω => (sectors (a ω)).width (u ω) c)
      ((sectors b).width v c) :=
  T.sub (T.neg (H.pairing c)) (H.pairing (-c))

lemma pooled {P : Type} [Fintype P] (n : ℕ) (π : S → Equiv.Perm P) :
    T.tracks (fun ω => (sectors (a ω)).pooled n π (u ω))
      ((sectors b).pooled n π v) := by
  classical
  simp only [Blocks.pooled_eq]
  apply T.expect
  exact fun _ => H.widths _

lemma cost {P : Type} [Finite P] (π : S → Equiv.Perm P) :
    T.tracks (fun ω => permCost π (u ω)) (permCost π v) := by
  have bits (ρ : S → Equiv.Perm P) :
      T.tracks (fun ω => bitPair (u ω) ρ) (bitPair v ρ) := by
    simp only [bit_steps (H.src _), bit_steps H.tgt]
    apply T.sum; intro; apply T.mul
    apply T.sum; intro
    exact T.mul _ (H.perm ..)
  simp only [cost_steps]
  exact T.div _ (T.sub (T.mul _ (bits 1)) (T.mul _ (bits π)))

end Input

variable (Ω) in
/-- To prove continuity, the target value can just be ignored. -/
def continuity [TopologicalSpace Ω] : Tracks Ω where
  tracks f _ := Continuous f
  zero := continuous_const
  add h k := h.add k
  mul _ _ _ h := continuous_const.mul h

open MeasureTheory

variable [MeasurableSpace Ω]

/-- Preservation of integrability and value of integral. -/
def integral (μ : Measure Ω) (scale : ℝ) : Tracks Ω where
  tracks f t := Integrable f μ ∧ t = (∫ x, f x ∂μ) / scale
  zero := by simp
  add h k := ⟨h.1.add k.1, by rw [h.2, k.2, integral_add h.1 k.1, add_div]⟩
  mul _ _ _ h := ⟨h.1.const_mul _, by rw [h.2, integral_const_mul, mul_div_assoc]⟩

end Tracks

end
end OAI.NumberTheory.BSD.C11.Entry
