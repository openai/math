module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Rows

/-!
# Batching linear maps and predicates
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter

variable {E : Point} {κ : ℕ → Cardinal.{0}} (T : Transfer (fun _ => E) κ)

abbrev Chorus (I X : ℕ → Type) [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)] :=
  T.Obj (fun n => I n → X n)

variable {X Y Z : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
  [∀ n, AddCommGroup (Z n)] [∀ n, Module E.R (Z n)]

def row (I : ℕ → Type) (f : ∀ n, X n →ₗ[E.R] Y n) :
    Chorus T I X →ₗ[T.target.R] Chorus T I Y :=
  T.lin fun n => LinearMap.piMap fun _ : I n => f n

variable {I : ℕ → Type}

lemma rep_row (f : ∀ n, X n →ₗ[E.R] Y n) (x : Chorus T I X) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (row T I f x) ω i = f (T.idx ω) (T.rep x ω i) := by
  unfold row
  filter_upwards [T.rep_lin
    (fun n => LinearMap.piMap fun _ : I n => f n) x]
    with ω h i
  rw [h]
  rfl

lemma row_hz (f : ∀ n, X n →ₗ[E.R] Y n) (a : HZ) (x : Chorus T I X) :
    row T I f (T.hz _ a x) = T.hz _ a (row T I f x) :=
  T.lin_hz _ _ _

lemma row_comp (f : ∀ n, X n →ₗ[E.R] Y n) (g : ∀ n, Y n →ₗ[E.R] Z n)
    (x : Chorus T I X) :
    row T I g (row T I f x) = row T I (fun n => (g n).comp (f n)) x := by
  apply T.ext
  filter_upwards [rep_row T f x, rep_row T g (row T I f x),
    rep_row T (fun n => (g n).comp (f n)) x] with ω hf hg hc
  ext i
  rw [hg, hf, hc]
  rfl

lemma row_id (x : Chorus T I X) : row T I (fun _ => LinearMap.id) x = x := by
  apply T.ext
  filter_upwards [rep_row T (fun _ => LinearMap.id) x] with ω h
  exact funext h

variable {T} {x : Chorus T I X} {s : ∀ n, Finset (I n)}
  {A : ∀ n, Set (X n)} {B : ∀ n, Set (Y n)}

variable (f : ∀ n, X n →ₗ[E.R] Y n)

lemma Rows.map (hx : Rows T A x)
    (h : ∀ᶠ n in uf.f, Set.MapsTo (f n) (A n) (B n)) :
    Rows T B (row T I f x) := by
  filter_upwards [hx, T.eventually h, rep_row T f x] with ω hx h hf i
  rw [hf]
  exact h (hx i)

lemma rows_preimage :
    Rows T (fun n => (f n) ⁻¹' B n) x ↔ Rows T B (row T I f x) := by
  constructor
  · exact fun hx => hx.map f (.of_forall fun _ _ => id)
  · intro hx
    filter_upwards [hx, rep_row T f x] with ω hx hf i
    change f _ (T.rep x ω i) ∈ B _
    rw [← hf]
    exact hx i

lemma On.map (hx : On T s A x)
    (h : ∀ᶠ n in uf.f, Set.MapsTo (f n) (A n) (B n)) :
    On T s B (row T I f x) := by
  filter_upwards [hx, T.eventually h, rep_row T f x] with ω hx h hf i hi
  rw [hf]
  exact h (hx i hi)

lemma Silent.map (hx : Silent T s x) : Silent T s (row T I f x) := by
  filter_upwards [hx, rep_row T f x] with ω hx hf i hi
  rw [hf, hx i hi, map_zero]

lemma Rows.eq (hx : Rows T A x)
    (g : ∀ n, X n →ₗ[E.R] Y n) (h : ∀ᶠ n in uf.f, (A n).EqOn (f n) (g n)) :
    row T I f x = row T I g x := by
  apply T.ext
  filter_upwards [hx, T.eventually h, rep_row T f x, rep_row T g x]
    with ω hx h hf hg
  ext i
  rw [hf, hg, h (hx i)]

lemma Rows.lift {y : Chorus T I Y}
    (hy : Rows T B y)
    (a : ∀ᶠ n in uf.f, E.Stable (A n))
    (h : ∀ᶠ n in uf.f, B n ⊆ f n '' A n) :
    ∃ x : Chorus T I X, Rows T A x ∧ row T I f x = y := by
  let R (n : ℕ) : Set ((I n → Y n) × (I n → X n)) :=
    {z | ∀ i, z.2 i ∈ A n ∧ f n (z.2 i) = z.1 i}
  have st : ∀ᶠ n in uf.f, E.Stable (R n) := by
    filter_upwards [a] with n a
    intro m x hx i
    refine ⟨a m (hx i).1, ?_⟩
    exact (E.equivar_linearMap (f n) m _).trans (congrArg _ (hx i).2)
  have sol : ∀ᶠ ω in T.env, ∃ x, (T.rep y ω, x) ∈ R (T.idx ω) := by
    filter_upwards [hy, T.eventually h] with ω hy h
    choose x xa xe using fun i => h (hy i)
    exact ⟨x, fun i => ⟨xa i, xe i⟩⟩
  obtain ⟨x,hx⟩ := T.solve R st y sol
  refine ⟨x, hx.mono (fun _ hx i => (hx i).1), T.ext ?_⟩
  filter_upwards [hx, rep_row T f x] with ω hx hf
  ext i
  exact (hf i).trans (hx i).2

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
