module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Cells

/-!
# Horizontal propagation on frequency cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF

variable {p : ℕ} [Fact p.Prime]
variable {l u v : IndexFn p}

lemma jumpFn_comp (lu : ∀ i, l i ≤ u i) (uv : ∀ i, u i ≤ v i) :
    jumpFn l u * jumpFn u v = jumpFn l v :=
  Steps.ext fun i => Jq_comp p (lu i) (uv i)

lemma jumpFn_cop (lu : ∀ i, l i ≤ u i) (uv : ∀ i, u i ≤ v i) :
    IsCoprime (jumpFn l u) (jumpFn u v) :=
  cop_st fun i => Jq_sep p (lu i) le_rfl (uv i)

lemma jumpFn_self (l : IndexFn p) : jumpFn l l = 1 :=
  Steps.ext fun i => by
    change incQ p (jump p (l i) (l i)) = 1
    rw [jump_self,map_one]

/-- Successive cells from low endpoint to C, truncated at C. -/
structure Walk (d : Panel p) where
  n : ℕ → IndexFn p
  start : n 0 = d.l
  mono : ∀ i x, n i x ≤ n (i+1) x
  bounded : ∀ i x, n i x ≤ d.u x
  finish : ∃ i, n i = d.u

variable {d : Panel p}

namespace Walk

variable (c : Walk d)

abbrev piece (i) := jumpFn (c.n i) (c.n (i+1))
abbrev prev (i) := jumpFn d.l (c.n i)

lemma lower (i x) : d.l x ≤ c.n i x := by
  induction i with
  | zero => rw [c.start]
  | succ i ih => exact ih.trans (c.mono i x)

lemma prev_dvd (i) : c.prev i ∣ d.low :=
  ⟨_,(jumpFn_comp (c.lower i) (c.bounded i)).symm⟩

lemma piece_dvd (i) : c.piece i ∣ d.low :=
  dvd_trans (by
    rw [prev,← jumpFn_comp (c.lower i) (c.mono i)]
    exact dvd_mul_left ..) (c.prev_dvd (i+1))

lemma step_kernel {V : Type} [AddCommGroup V] (a : Act (Torch p) V) (i w : ℕ) :
    ran (a (c.prev (i+1)^w)) = ran (a (c.prev i^w)) ⊓ ran (a (c.piece i^w)) := by
  rw [prev,← jumpFn_comp (c.lower i) (c.mono i),mul_pow]
  exact ran_inf a (jumpFn_cop (c.lower i) (c.mono i)).pow

end Walk

variable {J : Finset ℕ}

/-- Compatibility and uniqueness of horizontal values. The edge relation need not
be bundled: the network acts on any compatible tuple via the rules. -/
def Consensus {V : J → Type} [∀ x, AddCommGroup (V x)]
    (d : Panel p) (w : ℕ)
    (a : ∀ x, Act (Torch p) (V x))
    {N : Type} (nom : ∀ x, N → V x)
    (edge : ∀ e : Edge J, V e.x → V e.y → Prop) : Prop :=
  (∀ x t t', nom x t - nom x t' ∈ ran (a x (d.low^w)) → t = t') ∧
  (∀ v : ∀ x, V x, (∀ e, edge e (v e.x) (v e.y)) →
    ∃ t, ∀ x, v x - nom x t ∈ ran (a x (d.low^w)))

variable {V : J → Type} [∀ x, AddCommGroup (V x)] {N : Type} {b : Board}

theorem consensus (hj : J.card = 4) (r : b.Ready)
    (c : Walk d) (w : ℕ)
    (a : ∀ x, Act (Torch p) (V x))
    (nom : ∀ x, N → V x)
    (edge : ∀ e : Edge J, V e.x → V e.y → Prop)
    (uniq : ∀ x i, i < 2*b.m → ∀ t t',
      nom x t - nom x t' ∈ ran (a x (c.piece i^w)) → t = t')
    (link : ∀ e : Edge J, e.step = 1 → ∀ u v, edge e u v → ∀ i j, b.Linked i j →
      ∃ t, u - nom e.x t ∈ ran (a e.x (c.piece i^w)) ∧
           v - nom e.y t ∈ ran (a e.y (c.piece j^w)))
    (later : ∀ e : Edge J, e.step = 1 → ∀ u v, edge e u v → ∀ i, 2*b.m ≤ i →
      ∀ t, v - nom e.y t ∈ ran (a e.y (c.prev i^w)) →
        u - nom e.x t ∈ ran (a e.x (c.piece i^w))) :
    Consensus d w a nom edge := by
  constructor
  · have := r.mLarge
    exact fun x t t' h =>
      uniq x 0 (by omega) t t' (ran_le _ (pow_dvd_pow_of_dvd (c.piece_dvd _) _) h)
  · intro v hv
    obtain ⟨t,first⟩ := r.connect hj
      (fun x i t => v x - nom x t ∈ ran (a x (c.piece i^w)))
      (fun x i h u t hu ht => uniq x i h u t (by
        have := sub_mem ht hu
        rwa [sub_sub_sub_cancel_left] at this))
      (fun e he => link e he _ _ (hv e))
    have all (i) : ∀ x, v x - nom x t ∈ ran (a x (c.prev i^w)) := by
      induction i with
      | zero =>
        intro x
        rw [Walk.prev,c.start,jumpFn_self,one_pow,act_one]
        exact ⟨_,rfl⟩
      | succ i ih =>
        intro x
        rw [c.step_kernel]
        refine ⟨ih x,?_⟩
        rcases lt_or_ge i (2*b.m) with hi|hi
        · exact first x i hi
        obtain ⟨e,rfl,he⟩ := Edge.exists_step hj x 1 le_rfl (by decide)
        exact later e he _ _ (hv e) i hi t (ih e.y)
    obtain ⟨i,hi⟩ := c.finish
    exact ⟨t,fun x => by rw [Panel.low,← hi]; exact all i x⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
