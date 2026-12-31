module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.RowMap

/-!
# Pairing batches
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter

variable {E : Point} {κ : ℕ → Cardinal.{0}} (T : Transfer (fun _ => E) κ)

variable {X Y Z : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
  [∀ n, AddCommGroup (Z n)] [∀ n, Module E.R (Z n)]
variable {I : ℕ → Type}

def leftRows : Chorus T I (fun n => X n × Y n) →ₗ[T.target.R] Chorus T I X :=
  row T I fun n => LinearMap.fst E.R (X n) (Y n)

def rightRows : Chorus T I (fun n => X n × Y n) →ₗ[T.target.R] Chorus T I Y :=
  row T I fun n => LinearMap.snd E.R (X n) (Y n)

def pairRows (x : Chorus T I X) (y : Chorus T I Y) :
    Chorus T I (fun n => X n × Y n) :=
  row T I (fun n => LinearMap.inl E.R (X n) (Y n)) x +
  row T I (fun n => LinearMap.inr E.R (X n) (Y n)) y

variable (x : Chorus T I X) (y : Chorus T I Y) (z : Chorus T I (fun n => X n × Y n))

lemma rep_leftRows :
    ∀ᶠ ω in T.env, ∀ i, T.rep (leftRows T z) ω i = (T.rep z ω i).1 :=
  rep_row T (fun n => LinearMap.fst E.R (X n) (Y n)) z

lemma rep_rightRows :
    ∀ᶠ ω in T.env, ∀ i, T.rep (rightRows T z) ω i = (T.rep z ω i).2 :=
  rep_row T (fun n => LinearMap.snd E.R (X n) (Y n)) z

lemma rep_pairRows :
    ∀ᶠ ω in T.env, ∀ i, T.rep (pairRows T x y) ω i = (T.rep x ω i, T.rep y ω i) := by
  let a n := LinearMap.inl E.R (X n) (Y n)
  let b n := LinearMap.inr E.R (X n) (Y n)
  filter_upwards [T.rep_add (row T I a x) (row T I b y), rep_row T a x, rep_row T b y]
    with ω h ha hb i
  unfold pairRows
  rw [h, Pi.add_apply, ha, hb]
  simp [a,b]

lemma left_pairRows : leftRows T (pairRows T x y) = x := by
  apply T.ext
  filter_upwards [rep_leftRows T (pairRows T x y), rep_pairRows T x y] with ω hl hp
  funext i
  rw [hl,hp]

lemma right_pairRows : rightRows T (pairRows T x y) = y := by
  apply T.ext
  filter_upwards [rep_rightRows T (pairRows T x y), rep_pairRows T x y] with ω hr hp
  funext i
  rw [hr,hp]

lemma pair_left_rightRows : pairRows T (leftRows T z) (rightRows T z) = z := by
  apply T.ext
  filter_upwards [rep_leftRows T z, rep_rightRows T z,
    rep_pairRows T (leftRows T z) (rightRows T z)]
    with ω hl hr hp
  funext i
  rw [hp, hl, hr]

lemma rows_ext {z z' : Chorus T I (fun n => X n × Y n)}
    (hl : leftRows T z = leftRows T z') (hr : rightRows T z = rightRows T z') : z = z' :=
  (pair_left_rightRows T z).symm.trans (by rw [hl, hr, pair_left_rightRows])

def splitRows : Chorus T I (fun n => X n × Y n) ≃ₗ[T.target.R] Chorus T I X × Chorus T I Y where
  __ := (leftRows T).prod (rightRows T)
  invFun p := pairRows T p.1 p.2
  left_inv := pair_left_rightRows T
  right_inv _ := Prod.ext (left_pairRows T _ _) (right_pairRows T _ _)

lemma rows_pair_iff {R : ∀ n, Set (X n × Y n)} :
    Rows T R (pairRows T x y) ↔
      ∀ᶠ ω in T.env, ∀ i, (T.rep x ω i, T.rep y ω i) ∈ R (T.idx ω) := by
  constructor
  · intro h
    filter_upwards [h, rep_pairRows T x y] with ω h hp i
    rw [← hp]
    exact h i
  · intro h
    filter_upwards [h, rep_pairRows T x y] with ω h hp i
    rw [hp]
    exact h i

variable {T x y z} {A : ∀ n, Set (X n)} {B : ∀ n, Set (Y n)}

lemma Rows.pair (hx : Rows T A x) (hy : Rows T B y) :
    Rows T (fun n => A n ×ˢ B n) (pairRows T x y) := by
  rw [rows_pair_iff]
  filter_upwards [hx, hy] with ω hx hy i
  exact ⟨hx i, hy i⟩

lemma Rows.left (hz : Rows T (fun n => A n ×ˢ B n) z) : Rows T A (leftRows T z) :=
  hz.map (fun n => LinearMap.fst E.R (X n) (Y n)) (.of_forall fun _ _ h => h.1)

lemma Rows.right (hz : Rows T (fun n => A n ×ˢ B n) z) : Rows T B (rightRows T z) :=
  hz.map (fun n => LinearMap.snd E.R (X n) (Y n)) (.of_forall fun _ _ h => h.2)

lemma Silent.pair {s : ∀ n, Finset (I n)}
    (hx : Silent T s x) (hy : Silent T s y) : Silent T s (pairRows T x y) := by
  filter_upwards [hx, hy, rep_pairRows T x y] with ω hx hy hp i hi
  rw [hp, hx i hi, hy i hi]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
