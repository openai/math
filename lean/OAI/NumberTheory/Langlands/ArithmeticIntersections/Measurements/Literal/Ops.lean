module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Iso

/-!
# Basic operations on literal matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal


open OC Filter

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Erasure)
variable {s : Scale}
variable {F : Type} [CommRing F] {p : Budget s F}
variable {A B A' B' C : Bundle s}

namespace Allowed

variable {f : Block F A B}

theorem of_bool (hg : A.grade = B.grade)
    (h : ∀ k b a, f k b a = 0 ∨ f k b a = 1) : Allowed p A B f := by
  refine ⟨hg, p.adm_mono p.adm_bool (.of_forall fun k => ?_)⟩
  rintro _ ⟨b,a,rfl⟩
  exact h k b a

theorem zero (hg : A.grade = B.grade) : Allowed p A B (fun _ _ _ => 0) :=
  of_bool hg fun _ _ _ => .inl rfl

theorem one (hg : A.grade = B.grade) : Allowed p A B (fun _ _ _ => 1) :=
  of_bool hg fun _ _ _ => .inr rfl

theorem add (hf : Allowed p A B f) {g} (hg : Allowed p A B g) :
    Allowed p A B (fun k b a => f k b a + g k b a) := by
  refine ⟨hf.grade, p.adm_mono (p.adm_add hf.adm hg.adm) (.of_forall fun k => ?_)⟩
  rintro _ ⟨b,a,rfl⟩
  exact ⟨_,⟨b,a,rfl⟩,_,⟨b,a,rfl⟩,rfl⟩

theorem tensor (hf : Allowed p A B f) {g} (hg : Allowed p A' B' g) :
    Allowed p (A ⊗ᵦ A') (B ⊗ᵦ B') (fun k b a => f k b.1 a.1 * g k b.2 a.2) := by
  refine ⟨by simp [hf.grade, hg.grade], p.adm_mono (p.adm_mul hf.adm hg.adm)
    (.of_forall fun k => ?_)⟩
  rintro _ ⟨b,a,rfl⟩
  exact ⟨_,⟨b.1,a.1,rfl⟩,_,⟨b.2,a.2,rfl⟩,rfl⟩

theorem seq (hf : Allowed p A B f) {g} (hg : Allowed p B C g) :
    Allowed p A C (fun k c a => ∑ᶠ b, g k c b * f k b a) := by
  refine ⟨hf.grade.trans hg.grade,
    p.adm_mono (p.adm_sum (p.adm_mul hg.adm hf.adm) B) (.of_forall fun k => ?_)⟩
  rintro _ ⟨c,a,rfl⟩
  exact ⟨_, fun b => ⟨_,⟨c,b,rfl⟩,_,⟨b,a,rfl⟩,rfl⟩, rfl⟩

theorem pull_rows (hf : Allowed p A B f) (hg : A'.grade = B'.grade)
    (i : ∀ k, A'.Row k → A.Row k) (j : ∀ k, B'.Row k → B.Row k) :
    Allowed p A' B' (fun k b a => f k (j k b) (i k a)) := by
  refine ⟨hg, p.adm_mono hf.adm (.of_forall fun k => ?_)⟩
  rintro _ ⟨b,a,rfl⟩
  exact ⟨j _ b,i _ a,rfl⟩

theorem pull (hf : Allowed p A B f) (i : Route A' A) (j : Route B' B) :
    Allowed p A' B' (fun k b a => f k (j.row k b) (i.row k a)) :=
  hf.pull_rows (by rw [i.grades, j.grades, hf.grade]) i.row j.row

theorem congr (hf : Allowed p A B f) {g} (h : ∀ᶠ k in s.U, ∀ b a, f k b a = g k b a) :
    Allowed p A B g := by
  refine ⟨hf.grade, p.adm_mono hf.adm (h.mono fun k e => ?_)⟩
  rintro _ ⟨b,a,rfl⟩
  exact ⟨b,a,(e ..).symm⟩

end Allowed

namespace Runs

variable {f : Block F A B}

theorem allowed (hf : Runs p A B f) : Allowed p A B f := by
  induction hf with
  | forward h => exact h
  | zero h => exact .zero h
  | add _ _ h h' => exact h.add h'
  | tensor _ _ h h' => exact h.tensor h'
  | seq _ _ h h' => exact h.seq h'
  | pull _ i j h => exact h.pull i j
  | congr _ e h => exact h.congr e

theorem grade (hf : Runs p A B f) : A.grade = B.grade := hf.allowed.grade

theorem rescore (hf : Runs p A B f) (c d) :
    Runs p (A.rescore c) (B.rescore d) f :=
  hf.pull (.rescore A c) (.rescore B d)

theorem ite (hf : Runs p A B f) (P : Prop) [Decidable P] :
    Runs p A B (fun k b a => if P then f k b a else 0) := by
  by_cases h : P
  · simpa only [ite_eq_left h] using hf
  · simp only [ite_eq_right h]
    exact .zero hf.grade

theorem sum {J : Type} [Finite J] (hg : A.grade = B.grade)
    (f : J → Block F A B) (hf : ∀ j, Runs p A B (f j)) :
    Runs p A B (fun k b a => ∑ᶠ j, f j k b a) := by
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype]
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact .zero hg
  | cons j S _ ih => simp only [Finset.sum_cons]; exact (hf j).add ih

end Runs

variable {N L : Type} {T U : Tag N}
variable {f : Entries F L A B T}

namespace Valid

theorem congr (hf : Valid p A B T f) {g}
    (h : ∀ l t, ∀ᶠ k in s.U, ∀ b a, f l t k b a = g l t k b a) :
    Valid p A B T g :=
  ⟨hf.grade, fun l t => (hf.runs l t).congr (h l t)⟩

theorem zero (hg : A.grade = B.grade) :
    Valid p A B T (fun (_ : L) _ _ _ _ => 0) :=
  ⟨hg, fun _ _ => .zero hg⟩

theorem forward (hg : A.grade = B.grade) (h : ∀ i j, A.time i ≤ B.time j)
    (hf : ∀ l t, Allowed p A B (f l t)) : Valid p A B T f :=
  ⟨hg, fun l t => .forward (hf l t) h⟩

theorem tensor (hf : Valid p A B T f) {g : Entries F L A' B' U} (hg : Valid p A' B' U g) :
    Valid p (A ⊗ᵦ A') (B ⊗ᵦ B') (T ⊗ₜₛ U)
      (fun l t k b a => f l t.1 k b.1 a.1 * g l t.2 k b.2 a.2) :=
  ⟨by simp [hf.grade, hg.grade], fun l t => (hf.runs l t.1).tensor (hg.runs l t.2)⟩

theorem seq (hf : Valid p A B T f) {g : Entries F L B.opp C U} (hg : Valid p B.opp C U g) :
    Valid p A C (T ⊗ₜₛ U) (fun l t k c a => ∑ᶠ b, g l t.2 k c b * f l t.1 k b a) :=
  ⟨hf.grade.trans hg.grade, fun l t =>
    (hf.runs l t.1).seq ((hg.runs l t.2).rescore B.scores C.scores)⟩

theorem route (hf : Valid p A B T f) (i : Route A' A) (j : Route B' B) :
    Valid p A' B' T (fun l t k b a => f l t k (j.row k b) (i.row k a)) :=
  ⟨by rw [i.grades, j.grades, hf.grade], fun l t => (hf.runs l t).pull i j⟩

theorem sum {J : Type} [Finite J] (hg : A.grade = B.grade)
    (f : J → Entries F L A B T) (hf : ∀ j, Valid p A B T (f j)) :
    Valid p A B T (fun l t k b a => ∑ᶠ j, f j l t k b a) :=
  ⟨hg, fun l t => .sum hg _ fun j => (hf j).runs l t⟩

theorem pull (hf : Valid p A B T f) {M : Type} (g : M → L) :
    Valid p A B T (fun m => f (g m)) :=
  ⟨hf.grade, fun m => hf.runs (g m)⟩

open Classical in
theorem push [Finite L] (hf : Valid p A B T f) {M : Type} (g : L → M) :
    Valid p A B T (fun m t k b a => ∑ᶠ l, if g l = m then f l t k b a else 0) :=
  ⟨hf.grade, fun _ t => .sum hf.grade _ fun l => (hf.runs l t).ite _⟩

open Classical in
theorem erased (hf : Valid p A B T f) (U : Tag N) (e : T.Val → Option U.Val) :
    Valid p A B U (fun l u k b a => ∑ᶠ t, if e t = some u then f l t k b a else 0) :=
  ⟨hf.grade, fun l _ => .sum hf.grade _ fun t => (hf.runs l t).ite _⟩

end Valid

namespace Reader.Law

variable {D : ProbeData.{1}} {r : Reader s F N D}
variable (h : r.Law p)
include h
variable [Finite L]

open Classical

theorem squeeze (hf : Valid p A B T f) (i : Route A' A) (j : Route B' B)
    (e : T.Val → Option U.Val) (live : T.Val → Prop)
    (erase : Erasure T.fmt U.fmt live e)
    (supp : ∀ l t, ∀ᶠ k in s.U, ∀ b a, f l t k (j.row k b) (i.row k a) ≠ 0 → live t)
    (score : ∀ l t u, e t = some u → ∀ᶠ k in s.U, ∀ b a,
      f l t k (j.row k b) (i.row k a) ≠ 0 →
      A'.score k a + B'.score k b + U.score u ≤
        A.score k (i.row k a) + B.score k (j.row k b) + T.score t)
    {g : Entries F L A' B' U} (hg : ∀ l u, ∀ᶠ k in s.U, ∀ b a, g l u k b a =
      ∑ᶠ t, if e t = some u then f l t k (j.row k b) (i.row k a) else 0) :
    Valid p A' B' U g ∧ r.read A' B' U g ≤ r.read A B T f := by
  have hv := (hf.route i j).erased U e
  have vs := hv.congr (g := g) fun l u => (hg l u).mono fun _ h b a => (h b a).symm
  refine ⟨vs, ?_⟩
  rw [h.congr vs hg]

  simpa only [EReal.coe_zero, Probe.shift_zero] using
    h.thin hf i j e live erase supp 0 fun _ hr l t u he =>
      (score l t u he).mono fun _ s b a h0 => (s b a h0).trans (le_add_of_nonneg_right hr.le)

theorem squeeze_tag (hf : Valid p A B T f)
    (e : T.Val → Option U.Val) (live : T.Val → Prop)
    (erase : Erasure T.fmt U.fmt live e)
    (supp : ∀ l t, ∀ᶠ k in s.U, ∀ b a, f l t k b a ≠ 0 → live t)
    (score : ∀ t u, live t → e t = some u → U.score u ≤ T.score t)
    {g : Entries F L A B U} (hg : ∀ l u, ∀ᶠ k in s.U, ∀ b a, g l u k b a =
      ∑ᶠ t, if e t = some u then f l t k b a else 0) :
    Valid p A B U g ∧ r.read A B U g ≤ r.read A B T f :=
  h.squeeze hf (.refl A) (.refl B) e live erase supp
    (fun l t u he => (supp l t).mono fun k s b a h0 =>
      add_le_add (le_refl (A.score k a + B.score k b)) (score t u (s b a h0) he)) hg

theorem squeeze_equiv (hf : Valid p A B T f) (i : Route A' A) (j : Route B' B)
    (e : U.Val ≃ T.Val)
    (fmt : ∀ x u v, T.fmt.eqAt x (e u) (e v) → U.fmt.eqAt x u v)
    {g : Entries F L A' B' U}
    (hg : ∀ l u, ∀ᶠ k in s.U, ∀ b a, g l u k b a = f l (e u) k (j.row k b) (i.row k a))
    (score : ∀ l u, ∀ᶠ k in s.U, ∀ b a, g l u k b a ≠ 0 →
      A'.score k a + B'.score k b + U.score u ≤
        A.score k (i.row k a) + B.score k (j.row k b) + T.score (e u)) :
    Valid p A' B' U g ∧ r.read A' B' U g ≤ r.read A B T f := by
  refine h.squeeze hf i j (fun t => some (e.symm t)) (fun _ => True) ⟨?_, ?_⟩
    (fun _ _ => .of_forall fun _ _ _ _ => trivial) ?_ ?_
  · intro _ _ h; cases h
  · rintro t t' _ _ _ _ ⟨⟩ ⟨⟩ x h
    exact fmt _ _ _ (by simpa)
  · rintro l t u he
    obtain rfl := e.symm_apply_eq.mp (Option.some.inj he)
    filter_upwards [score l u, hg l u] with k s h b a h0
    exact s b a (by rwa [h])
  · intro l u
    filter_upwards [hg l u] with k h b a
    simp only [Option.some.injEq, Equiv.symm_apply_eq]
    rw [finsum_eq_single _ (e u) (fun _ hn => ite_eq_right hn), ite_eq_left rfl, h]

theorem squeeze_route (hf : Valid p A B T f) (i : Route A' A) (j : Route B' B)
    {g : Entries F L A' B' T}
    (hg : ∀ l t, ∀ᶠ k in s.U, ∀ b a, g l t k b a = f l t k (j.row k b) (i.row k a))
    (score : ∀ l t, ∀ᶠ k in s.U, ∀ b a, g l t k b a ≠ 0 →
      A'.score k a + B'.score k b ≤ A.score k (i.row k a) + B.score k (j.row k b)) :
    Valid p A' B' T g ∧ r.read A' B' T g ≤ r.read A B T f :=
  h.squeeze_equiv hf i j (.refl _) (fun _ _ _ => id) hg fun l t =>
    (score l t).mono fun _ s b a h0 => add_le_add (s b a h0) le_rfl

theorem iso (hf : Valid p A B T f) (i : Iso A' A) (j : Iso B' B) (e : U.Val ≃ T.Val)
    (fmt : ∀ x u v, U.fmt.eqAt x u v ↔ T.fmt.eqAt x (e u) (e v))
    (score : ∀ u, U.score u = T.score (e u))
    {g : Entries F L A' B' U}
    (hg : ∀ l u, ∀ᶠ k in s.U, ∀ b a, g l u k b a = f l (e u) k (j.row k b) (i.row k a)) :
    Valid p A' B' U g ∧ r.read A' B' U g = r.read A B T f := by

  obtain ⟨vg,h₁⟩ := h.squeeze_equiv hf i.route j.route e (fun x u v => (fmt x u v).mpr) hg
    (fun _ u => .of_forall fun k b a _ => add_le_add
      (add_le_add (i.score k a).ge (j.score k b).ge) (score u).le)
  refine ⟨vg, le_antisymm h₁ (h.squeeze_equiv vg i.symm.route j.symm.route e.symm ?_ ?_ ?_).2⟩
  · intro x t t' h
    simpa using (fmt ..).mp h
  · intro l t
    filter_upwards [hg l (e.symm t)] with k h b a
    simpa using! (h ((j.row k).symm b) ((i.row k).symm a)).symm
  · intro _ t
    exact .of_forall fun k b a _ => add_le_add
      (add_le_add (i.symm.score k a).ge (j.symm.score k b).ge)
      (by rw [score]; simp)

theorem rewire (hf : Valid p A B T f) (i : Iso A' A) (j : Iso B' B)
    {g : Entries F L A' B' T}
    (hg : ∀ l t, ∀ᶠ k in s.U, ∀ b a, g l t k b a = f l t k (j.row k b) (i.row k a)) :
    Valid p A' B' T g ∧ r.read A' B' T g = r.read A B T f :=
  h.iso hf i j (.refl _) (fun _ _ _ => Iff.rfl) (fun _ => rfl) hg

theorem seq {g : Entries F L B.opp C U} (hf : Valid p A B T f)
    (hg : Valid p B.opp C U g) :
    r.read A C (T ⊗ₜₛ U) (fun l t k c a => ∑ᶠ b, g l t.2 k c b * f l t.1 k b a) ≤
      r.read A B T f * r.read B.opp C U g := by
  let m : Entries F L (A ⊗ᵦ B.opp) (C ⊗ᵦ B) (T ⊗ₜₛ U) :=
    fun l t k b a => g l t.2 k b.1 a.2 * f l t.1 k b.2 a.1
  obtain ⟨vm,em⟩ := h.rewire (hf.tensor hg) (.refl _) (.comm ..) (g := m)
    fun _ _ => .of_forall fun _ _ _ => mul_comm ..
  rw [← h.tensor hf hg, ← em]
  refine h.feedback vm (hf.seq hg) ?_ (fun _ _ => .of_forall fun _ _ _ => rfl)
  intro l t
  refine ⟨.one, (fun k b a => f l t.1 k b.2 a), (fun k c b => g l t.2 k c b.2),
    (hf.runs l t.1).allowed.pull (.refl _) (Iso.left B).route,
    (hg.runs l t.2).allowed.pull_rows (A' := .one ⊗ᵦ B) (B' := C)
      (by simp [← hg.grade]) (fun _ => Prod.snd) (fun _ => id),
    .of_forall fun k c z a w => ?_⟩
  simp [m, finsum_eq_single _ ()]

end Reader.Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
