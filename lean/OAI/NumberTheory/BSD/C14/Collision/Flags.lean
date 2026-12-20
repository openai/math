module

public import OAI.NumberTheory.ShaFiniteness.Flags.LivesProj
public import OAI.NumberTheory.BSD.C14.Collision.Thermal
public import OAI.NumberTheory.ShaFiniteness.Tensor.Block
public import OAI.NumberTheory.BSD.C14.Collision.Weights
import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra

/-!
# More flag lemmas

## Stacking weighted flags on independent rows

Repeated external sum. The API for clients boils down to
`stack_zero/stack_one/stack_add`, matching induction on weights.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C14.Collision.Weights

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]
variable {f : ℕ → F L} {c d : Weights} {S : BlockSystem L} {a : ℕ} {t : ℝ}

def sumBelow (c : Weights) (f : ℕ → F L) : ℕ → F L
| 0 => 0
| n+1 => cadd (c.sumBelow f n) (dil (c.wt n) (f n))

lemma sumBelow_on (h : ∀ a, S.On {a} (f a)) (c : Weights) (n : ℕ) :
    S.On (Set.Iio n) (c.sumBelow f n) := by
  induction n with
  | zero => exact S.on_zero _
  | succ n ih =>
    exact (ih.mono (Set.Iio_subset_Iio (Nat.le_succ n))).cadd
      (((h n).dil _).mono (Set.singleton_subset_iff.mpr (Set.mem_Iio.mpr (Nat.lt_succ_self n))))

lemma sumBelow_add (h : ∀ a, S.On {a} (f a)) (c d : Weights) (n : ℕ) :
    (c+d).sumBelow f n = cadd (c.sumBelow f n) (d.sumBelow f n) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    rw [sumBelow, sumBelow, sumBelow, ih, wt_add, dil_add (wt_nonneg ..) (wt_nonneg ..)]
    exact (S.interchange (by simp) (sumBelow_on h c n) ((h n).dil _)
      (sumBelow_on h d n) ((h n).dil _)).symm

def stack (c : Weights) (f : ℕ → F L) : F L :=
  c.sumBelow f (c.rows.sup Nat.succ)

lemma sumBelow_eq {n : ℕ} (h : c.rows.sup Nat.succ ≤ n) :
    c.sumBelow f n = c.stack f := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hz := c.off (a := n) (fun ha => Nat.not_succ_le_self _
      ((Finset.le_sup (f := Nat.succ) ha).trans hn))
    simp [sumBelow, ih, hz]

@[simp] lemma stack_zero : stack 0 f = 0 := rfl

lemma stack_one (ht : 0 < t) : (oneRow a t).stack f = dil t (f a) := by
  have z {n} (h : n ≤ a) : (oneRow a t).sumBelow f n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have : (oneRow a t).wt n = 0 := off _ (by simpa using (Nat.ne_of_lt h))
      simp [sumBelow,this,ih (Nat.le_of_succ_le h)]
  simp [stack, sumBelow, wt_oneRow ht, z le_rfl]

lemma stack_add (h : ∀ a, S.On {a} (f a)) (c d : Weights) :
    (c+d).stack f = cadd (c.stack f) (d.stack f) := by
  rw [stack, rows_add, Finset.sup_union, sumBelow_add h, sumBelow_eq le_sup_left,
      sumBelow_eq le_sup_right]

lemma stack_scale (ht : 0 < t) : (c.scale t).stack f = dil t (c.stack f) := by
  suffices ∀ n, (c.scale t).sumBelow f n = dil t (c.sumBelow f n) from this _
  intro n
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    rw [sumBelow, sumBelow, wt_scale ht, ih, dil_cadd, dil_mul ht.le (wt_nonneg ..)]

end OAI.NumberTheory.BSD.C14.Collision.Weights

/-! ## Envelope under projection to smaller support -/

namespace OAI.NumberTheory.BSD.C14.Collision

variable {X : Type*} [Flags X] (D : CompleteSublattice (Obj X))

lemma len_livesProj (x : X) : len (livesProj D x) = len x := by
  have h (s : ℝ) : s * len x ≤ s * len (livesProj D x) := by
    simpa [pair_anchor] using livesProj_pair D x (lives_anchor D s)
  linarith [h 1, h (-1)]

lemma proj_shift (x : X) (s : ℝ) :
    livesProj D (shift x s) = shift (livesProj D x) s := by
  symm
  refine (livesProj_projects D (shift x s)).unique ((livesProj_lives D x).shift s) ?_
  rw [dist_shift, dist_shift_left]
  exact (livesProj_projects D x).dist_le ((livesProj_lives D _).shift (-s))

lemma proj_call (x y : X) (s : ℝ) :
    call (livesProj D x) (livesProj D y) s ≤ call x y s := by
  rw [call_left, call_left, ← proj_shift, gap_eq_sup, gap_eq_sup, len_livesProj]
  exact sub_le_sub ((len_mono (sup_le
    (livesProj_mono D le_sup_left) (livesProj_mono D le_sup_right))).trans_eq
      (len_livesProj D _)) le_rfl

lemma proj_zero (x : X) (h : ∀ y : X, Lives D y → pair x y = 0) : livesProj D x = 0 := by
  symm
  refine (livesProj_projects D x).unique (lives_zero D)
    (le_of_sq_le_sq ?_ dist_nonneg)
  rw [dist_origin, dist_sq_eq, h _ (livesProj_lives D _)]
  nlinarith

lemma Envelope.project [LawTheory X] {x y : X} {v} (h : Envelope x y v) :
    Envelope (livesProj D x) (livesProj D y) v :=
  ⟨fun hr => (h.up hr).of_call_le (proj_call D _ _), fun hr => (h.down hr).of_call_le (proj_call D _ _)⟩

/-- Envelope for the limit, when baselines are external to blocks supporting the limit. -/
lemma envelope_baseline [LawTheory X] {x : X} {a : ℕ → X} {v : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds x))
    (h : ∀ n, ∃ (b : X) (D : CompleteSublattice (Obj X)),
      Envelope b (a n) v ∧ Lives D x ∧ ∀ y : X, Lives D y → pair b y = 0) :
    Envelope 0 x v := by
  choose b L e l p using h
  let z n := livesProj (L n) (a n)
  have hz (n) : dist (z n) x ≤ dist (a n) x := by
    simpa [z,livesProj_fixed _ (l n)] using livesProj_lip (L n) (a n) x
  refine Envelope.limit (a := fun _ => 0) (b := z) (fun n => ?_) tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hz
      (tendsto_iff_dist_tendsto_zero.mp ha)))
  rw [← proj_zero (L n) (b n) (p n)]
  exact (e n).project _

/-! ## Finite joins -/

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def peak (x : ι → X) : X := Finset.univ.sup' Finset.univ_nonempty x

lemma le_peak (x : ι → X) (i) : x i ≤ peak x :=
  Finset.le_sup' x (Finset.mem_univ i)

lemma peak_le {x : ι → X} {y : X} (h : ∀ i, x i ≤ y) : peak x ≤ y :=
  Finset.sup'_le _ _ (fun i _ => h i)

lemma peak_chord (x y : ι → X) (u : unitInterval) :
    peak (fun i => chord (x i) (y i) u) ≤ chord (peak x) (peak y) u :=
  peak_le fun i => chord_mono (le_peak _ i) (le_peak _ i) u

lemma peak_ind {p : X → Prop} {x : ι → X}
    (h : ∀ {a b}, p a → p b → p (a ⊔ b)) (hx : ∀ i, p (x i)) :
    p (peak x) :=
  Finset.sup'_induction _ _ (fun _ ha _ hb => h ha hb) (fun i _ => hx i)

lemma capped_peak {x : ι → X} (h : ∀ i, Capped (x i)) : Capped (peak x) :=
  peak_ind (fun ha hb => Capped.sup ha hb) h

lemma peak_map (f : X → X) (h : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (x : ι → X) : f (peak x) = peak (fun i => f (x i)) :=
  Finset.apply_sup'_eq_sup'_comp _ f h

lemma dil_peak (t) (x : ι → X) : dil t (peak x) = peak (fun i => dil t (x i)) :=
  peak_map _ (dil_sup t) x

lemma tendsto_peak {x : ℕ → ι → X} {y : ι → X}
    (h : ∀ i, Filter.Tendsto (fun n => x n i) Filter.atTop (nhds (y i))) :
    Filter.Tendsto (fun n => peak (x n)) Filter.atTop (nhds (peak y)) := by
  unfold peak
  exact Filter.Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun i _ => h i

open Edge
variable [LawTheory X]

lemma bnd_peak {x y : ι → X} {r d} (h : ∀ i, Bnd (x i) (y i) r d) :
    Bnd (peak x) (peak y) r (d + r * Real.log (Nat.card ι)) :=
  Bnd.union fun i => (h i).mono_left (le_peak ..)

/-- If endpoints split into classes, pay to cover just representatives,
then cover endpoints from their representatives (at colder temperature). -/
lemma bnd_classes {γ : Type*} [Fintype γ] [Nonempty γ] (code : ι → γ)
    {x : X} {y : ι → X} {r s d e}
    (h : ∀ i, Bnd x (y i) r d)
    (k : ∀ i j, code i = code j → Bnd (y i) (y j) s e) :
    Bnd x (peak y) (r+s)
      ((d + r * Real.log (Nat.card γ)) + (e + s * Real.log (Nat.card ι))) := by
  let rep := Function.invFun code
  let z := fun a => y (rep a)
  have a : Bnd x (peak z) r (d + r * Real.log (Nat.card γ)) :=
    Bnd.union fun _ => h _
  exact a.trans (Bnd.union fun i =>
    (k _ i (Function.invFun_eq ⟨i,rfl⟩)).mono_left (le_peak z (code i)))

end OAI.NumberTheory.BSD.C14.Collision
