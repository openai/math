module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.Basic
import Mathlib.Order.Zorn

/-!
# Saturating a scene

A scene is funded at a given cost if every finite part is contained in a finite part
reached at that cost. Use Zorn to saturate with zero-cost steps. Reserve a row per
split request; allow its use only after completing that request. Also preserve a
commutation invariant (to allow an initial phase with central signals).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact

open Tap MeasureTheory

abbrev Request (ι A Row : Type) [Ring A] :=
  Signal A Row × (Bundle ι × Dir ι × ℝ)

/-- Parameters and starting scene for funding. -/
structure Plan (ι A Row : Type) [Ring A] where
  μ : Measure (Mom ι)
  a : ℝ
  pos : 0 < a
  start : Scene ι A Row
  slot : Request ι A Row ↪ Row

variable {ι A Row : Type} [Ring A] (P : Plan ι A Row)

def Plan.reward (r : Request ι A Row) : Scene ι A Row :=
  r.2.1.split r.1 (P.slot r) r.2.2.1 r.2.2.2

def orth (G : Set (Signal A Row)) : Set (Signal A Row) :=
  {f | ∀ g ∈ G, Commute f g}

/-- Permission applies at target scene, not necessarily any finite subrun. -/
structure Permit (G : Set (Signal A Row)) (S : Scene ι A Row) (f : Signal A Row) : Prop where
  positive : apex f = 0
  fence : f ∈ orth (G ∪ orth G)
  fresh : ∀ r, ¬ P.reward r ⊆ S → f ∈ avoid (P.slot r)

variable {P} {G : Set (Signal A Row)} {S T : Scene ι A Row} {f g : Signal A Row}

namespace Permit

lemma commute (h : Permit P G S f) (k : Permit P G S g) : Commute f g :=
  h.fence g (.inr (fun _ m => k.fence _ (.inl m)))

lemma mono (h : Permit P G S f) (l : S ⊆ T) : Permit P G T f :=
  ⟨h.positive, h.fence, fun r n => h.fresh r (fun m => n (m.trans l))⟩

lemma zero : Permit P G S 0 :=
  ⟨map_zero _, fun _ _ => .zero_left _, fun _ _ => zero_mem _⟩

lemma add (h : Permit P G S f) (k : Permit P G S g) : Permit P G S (f + g) :=
  ⟨by simp [h.positive, k.positive], fun x m => (h.fence x m).add_left (k.fence x m),
    fun r n => add_mem (h.fresh r n) (k.fresh r n)⟩

lemma sub (h : Permit P G S f) (k : Permit P G S g) : Permit P G S (f - g) :=
  ⟨by simp [h.positive, k.positive], fun x m => (h.fence x m).sub_left (k.fence x m),
    fun r n => sub_mem (h.fresh r n) (k.fresh r n)⟩

lemma mul (h : Permit P G S f) (k : Permit P G S g) : Permit P G S (f * g) :=
  ⟨by simp [h.positive], fun x m => (h.fence x m).mul_left (k.fence x m),
    fun r n => mul_mem (h.fresh r n) (k.fresh r n)⟩

lemma row {i} (ok : ∀ r, i = P.slot r → P.reward r ⊆ S) : Permit P G S (X i) :=
  ⟨apex_X _, fun _ _ => commute_X .., fun r n => avoid_X (fun e => n (ok r e))⟩

variable [Algebra ℚ A]

lemma smul (h : Permit P G S f) (q : ℚ) : Permit P G S (q • f) := by
  rw [Algebra.smul_def]
  exact ⟨by simp [h.positive], fun x m =>
      Commute.mul_left (Algebra.commutes q x) (h.fence x m),
    fun r n => mul_mem (avoid_single (m := 0) rfl _) (h.fresh r n)⟩

lemma free {a t} (ded : Free a T t) (h : ∀ t ∈ T, Permit P G S t.1) :
    T.Finite ∧ Permit P G S t.1 := by
  cases ded
  case zero => exact ⟨Set.finite_empty, zero⟩
  case mark f B _ _ _ =>
    exact ⟨taps_finite .., h (f, .mark 0, B.base) (.inl rfl)⟩
  all_goals
    constructor
    · simp
    simp at h
  case weaken => exact h
  case smul => exact h.smul _
  case add => exact h.1.add h.2
  case mul => exact h.1.mul h.2
  case root => exact h.1

end Permit

lemma legal_of_ok (h : ∀ t ∈ S, Permit P G T t.1) : Legal S :=
  ⟨fun t m => (apex_zero_iff _).mp (h t m).positive, fun t m u n => (h t m).commute (h u n)⟩

variable [Algebra ℚ A]

structure Funded (P : Plan ι A Row) (G : Set (Signal A Row)) (c : ℝ)
    (S : Scene ι A Row) : Prop where
  ok : ∀ t ∈ S, Permit P G S t.1
  run {U} : U ⊆ S → U.Finite → ∃ T, U ⊆ T ∧ T ⊆ S ∧ Run P.μ P.a P.start T c

namespace Funded

variable {c d : ℝ}

lemma init (fin : P.start.Finite) (h : ∀ t ∈ P.start, Permit P G P.start t.1) :
    Funded P G 0 P.start :=
  ⟨h, fun l _ => ⟨_, l, Set.Subset.rfl, .init fin (legal_of_ok h)⟩⟩

lemma step (h : Funded P G c S) {A' : Scene ι A Row} (old : A' ⊆ S) (fin : A'.Finite)
    (st : ∀ V, A' ⊆ V → V ⊆ S → Step P.μ P.a V (V ∪ T) d)
    (ft : T.Finite) (ok : ∀ t ∈ T, Permit P G (S ∪ T) t.1) :
    Funded P G (c + d) (S ∪ T) := by
  have ok' (t) (m : t ∈ S ∪ T) : Permit P G (S ∪ T) t.1 :=
    Or.elim m (fun l => (h.ok t l).mono Set.subset_union_left) (ok t)
  refine ⟨ok', fun {U} u fu => ?_⟩
  obtain ⟨V, uv, vs, r⟩ := h.run (Set.union_subset old Set.inter_subset_right)
    (fin.union (fu.inter_of_left S))
  have fv : V.Finite := by cases r <;> assumption
  have m := Set.union_subset_union vs (Set.Subset.refl T)
  refine ⟨V ∪ T, fun x l => ?_, m, r.next (st V (Set.union_subset_iff.mp uv).1 vs)
    (fv.union ft) (legal_of_ok (fun t l => ok' t (m l)))⟩
  exact (u l).imp_left fun v => uv (.inr ⟨l, v⟩)

lemma insert_entry (h : Funded P G c S) {t : Entry ι A Row} (old : T ⊆ S) (fin : T.Finite)
    (st : ∀ V, T ⊆ V → Step P.μ P.a V (insert t V) d)
    (ok : Permit P G S t.1) :
    Funded P G (c + d) (insert t S) := by
  rw [← Set.union_singleton]
  apply h.step old fin _ (Set.finite_singleton _)
  · rintro _ rfl
    exact ok.mono Set.subset_union_left
  · intro V v _
    rw [Set.union_singleton]
    exact st V v

lemma central (h : Funded P Set.univ c S) {t} (mt : t ∈ S) (x) : Commute t.1 x :=
  (h.ok t mt).fence x (.inl trivial)

lemma fence (h : Funded P Set.univ c S) (G) : Funded P G c S :=
  ⟨fun t m => ⟨(h.ok t m).positive, fun x _ => h.central m x, (h.ok t m).fresh⟩, h.run⟩

lemma pay (h : Funded P G c S) (B : Bundle ι) (c2 : B.c = 2) (x : ℝ) (le : B.h ≤ x)
    (cap : B.plot.capped P.a) (old : B.taps f ⊆ S) :
    Funded P G (c + B.plot.fee P.μ P.a (x - B.h)) (insert (f, .mark 1, x) S) :=
  h.insert_entry old (taps_finite ..) (fun _ => Step.pay B c2 x le cap f)
    (h.ok (f, .mark 0, B.base) (taps_iff.mp old).1)

open AddMonoidAlgebra

lemma op (h : Funded P G c S) {σ : Type} [Fintype σ] (f : σ → Signal A Row) (r : σ → A)
    (cent : ∀ j g, Commute (f j) g) (x : ℝ)
    (old : ∀ j, (f j, .mark 0, x) ∈ S)
    (g : Signal A Row) (eq : g = ∑ j, f j * single 0 (r j))
    (fence : g ∈ orth (G ∪ orth G)) :
    Funded P G c (insert (g, .mark 0, x) S) := by
  let pre (j) : Entry ι A Row := (f j, .mark 0, x)
  have ok j : Permit P G S (f j) := h.ok (pre j) (old j)
  rw [← add_zero c]
  apply h.insert_entry (Set.range_subset_iff.mpr old) (Set.finite_range pre)
  · intro V sub
    rw [eq]
    exact Step.operator σ f r cent x (Set.range_subset_iff.mp sub)
  · change Permit P G S g
    refine ⟨?_, fence, fun i n => ?_⟩
    · rw [eq, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_mul, (ok j).positive, zero_mul]
    · rw [eq]
      exact sum_mem (fun j _ => mul_mem ((ok j).fresh i n) (avoid_single rfl _))

private lemma maximal (h : Funded P G c S) :
    ∃ T, S ⊆ T ∧ Maximal (Funded P G c) T := by
  apply zorn_subset_nonempty {T | Funded P G c T} _ S h
  intro C hh ch ne
  have hf {V} (m : V ∈ C) : Funded P G c V := hh m
  refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
  · rintro t ⟨V, m, l⟩
    exact ((hf m).ok _ l).mono (Set.subset_sUnion_of_mem m)
  · intro U l fin
    obtain ⟨V, m, v⟩ := ch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion ne fin l
    obtain ⟨T, u, v, r⟩ := (hf m).run v fin
    exact ⟨T, u, v.trans (Set.subset_sUnion_of_mem m), r⟩

private lemma free (h : Maximal (Funded P G c) S)
    {t} (ded : Free P.a T t) (old : T ⊆ S) : t ∈ S := by
  obtain ⟨fin, ok⟩ := Permit.free ded (fun u m => h.1.ok u (old m))
  have w := h.1.insert_entry old fin (fun _ l => Step.free l ded) ok
  rw [add_zero] at w
  exact h.2 w (Set.subset_insert ..) (Set.mem_insert ..)

private lemma split (h : Maximal (Funded P G c) S)
    (B : Bundle ι) (f) (old : B.taps f ⊆ S) (d : Dir ι) (b : ℝ) :
    ∃ i, B.split f i d b ⊆ S := by
  let r : Request ι A Row := (f, B, d, b)
  let i := P.slot r
  let U := P.reward r
  refine ⟨i, ?_⟩
  change U ⊆ S
  by_contra n
  have w : Funded P G (c + 0) (S ∪ U) := by
    apply h.1.step old (taps_finite ..)
    · intro V v l
      apply Step.split B f v i _ d b
      exact fun t m => (h.1.ok t (l m)).fresh r n
    · exact (((taps_finite ..).union (taps_finite ..)).insert _).insert _
    · have x : Permit P G (S ∪ U) (X i) := by
        apply Permit.row
        intro s e
        rw [← P.slot.injective e]
        exact Set.subset_union_right
      have y : Permit P G (S ∪ U) (f - X i) :=
        ((h.1.ok (f, .mark 0, B.base) (taps_iff.mp old).1).mono Set.subset_union_left).sub x
      rintro t (rfl | rfl | l | l)
      · exact x
      · exact y
      · rw [fst_tap l]; exact x
      · rw [fst_tap l]; exact y
  rw [add_zero] at w
  exact n ((Set.union_subset_iff.mp (h.2 w Set.subset_union_left)).2)

lemma saturate (h : Funded P G c S) :
    ∃ W : World ι A Row, S ⊆ W.scene ∧ Funded P G c W.scene := by
  obtain ⟨T, st, m⟩ := h.maximal
  exact ⟨⟨_, P.pos, T, legal_of_ok m.1.ok, free m, split m⟩, st, m.1⟩

/-- Finite batch of transactions then saturate. -/
lemma batch {σ : Type} [Fintype σ] (h : Funded P G c S) (t : σ → Entry ι A Row) (fee : σ → ℝ)
    (step : ∀ j T d, S ⊆ T → Funded P G d T →
      Funded P G (d + fee j) (insert (t j) T)) :
    ∃ W : World ι A Row, S ⊆ W.scene ∧ (∀ j, t j ∈ W.scene) ∧
      Funded P G (c + ∑ j, fee j) W.scene := by
  classical
  have aux (s : Finset σ) :
      ∃ T, S ⊆ T ∧ (∀ j ∈ s, t j ∈ T) ∧ Funded P G (c + ∑ j ∈ s, fee j) T := by
    induction s using Finset.induction_on with
    | empty => exact ⟨S, .rfl, by simp, by simpa⟩
    | @insert j s m ih =>
      obtain ⟨T, l, p, f⟩ := ih
      rw [Finset.sum_insert m, add_comm (fee j), ← add_assoc]
      refine ⟨_, l.trans (Set.subset_insert ..), ?_, step j _ _ l f⟩
      intro k mk
      rcases Finset.mem_insert.mp mk with rfl | m
      · exact Set.mem_insert ..
      · exact Set.mem_insert_of_mem _ (p k m)
  obtain ⟨T, l, p, f⟩ := aux Finset.univ
  obtain ⟨W, m, f⟩ := f.saturate
  exact ⟨W, l.trans m, fun j => m (p j (Finset.mem_univ _)), f⟩

end Funded

lemma start_funded {σ : Type} [Finite σ] (plots : σ → Plot ι) (base : σ → ℝ)
    (row : σ → Row) (apart : ∀ j r, row j ≠ P.slot r)
    (start : P.start = Tap.start plots base row) : Funded P Set.univ 0 P.start := by
  apply Funded.init
  · rw [start]
    exact Set.finite_iUnion (fun _ => taps_finite ..)
  · intro t m
    rw [start] at m
    obtain ⟨j, m⟩ := Set.mem_iUnion.mp m
    rw [fst_tap m]
    exact Permit.row fun r e => (apart j r e).elim

open Cardinal

lemma supply (ι A σ : Type) [Ring A] [Finite σ] :
    ∃ R : Type, Nonempty ((σ ⊕ Request ι A R) ↪ R) := by
  let D := Bundle ι × Dir ι × ℝ
  let R := (A ⊕ D) ⊕ ℕ
  have h : ℵ₀ ≤ #R := aleph0_le_mk R
  have l : #(A ⊕ D) ≤ #R := mk_le_of_injective Sum.inl_injective
  have b : #(Signal A R) ≤ #R := by
    refine (mk_le_of_injective AddMonoidAlgebra.coeff_injective).trans ?_
    rcases subsingleton_or_nontrivial A with _ | _
    · exact mk_le_aleph0.trans h
    rw [mk_finsupp_of_infinite, mk_finsupp_nat]
    exact max_le (max_le le_rfl h) ((mk_le_of_injective Sum.inl_injective).trans l)
  refine ⟨R, show #(σ ⊕ (Signal A R × D)) ≤ #R from ?_⟩
  simp only [mk_sum, mk_prod, lift_id]
  exact Cardinal.add_le_of_le h (mk_le_aleph0.trans h)
    (Cardinal.mul_le_of_le h b ((mk_le_of_injective Sum.inr_injective).trans l))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact
