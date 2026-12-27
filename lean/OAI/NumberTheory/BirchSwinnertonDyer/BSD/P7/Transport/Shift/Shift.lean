module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cube.Activate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Move.Move


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Shift

open Arch NumberField Cube

variable {p : Plan} {n : ℕ} {Y Z D : Type}
variable [Fintype D] (w : Grid (Arch p.E) D)

local notation "Src" => Fin p.N × Y
local notation "M" => Arch p.E
local notation "I" => Fin p.u
local notation "B" => p.B n
local notation "P" => p.main n
local notation "Ω" => p.Strings n

def stamp (p : Plan) (n : ℕ) (x : Arch p.E) := cut (x * p.unit n)

def schedule (S : Source p n Y) (i : I) (t : Src → I → M) :
    Schedule M D Src (Obs Ω) (p.V n) (𝓞 p.E) :=
  ⟨w, stamp p n, fun y => Move.moved i S y (t y)⟩

lemma stamp_phase (x : M) (c : 𝓞 p.E) :
    stamp p n (x + embed c / p.unit n) = stamp p n x + c := by
  have e : embed c / p.unit n * p.unit n = embed c := by
    funext j; exact div_mul_cancel₀ _ (p.unit_ne n j)
  rw [stamp, add_mul, e, cut_add]
  rfl

lemma stamp_close (good : p.Good n) (x : M) : ‖embed (stamp p n x) / p.unit n - x‖ ≤ B := by
  have e : embed (stamp p n x) / p.unit n - x =
      (embed (stamp p n x) - x * p.unit n) * (p.unit n)⁻¹ := by
    funext j
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.inv_apply]
    field_simp [p.unit_ne n j]
  rw [e]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) good.unit).trans (cut_B good _))

variable [Fintype Y] [Fintype Z]

/-- Compatibility of source and far sink activations: invariance for
sinks, distribution of marginals, and robustness for the full source cost. -/
structure Compatible (p : Plan) (n : ℕ)
    (g : Bip (Fin p.N) (Fin 2) Y Z (p.farErr n))
    (A : Activation (Fin p.N × Y) (Obs (p.Strings n)))
    (L : Z → Activation (Fin p.N × Y) (Obs (p.Strings n))) (d e : ℝ) : Prop where
  invariant (z : Z) (o o') (perm : Equiv.Perm (p.Strings n))
    (h : ∀ y, 0 < g.f y (0,z) → o y = Obs.comap (o' y) perm) :
      (L z).C o = (L z).C o'
  distribution (o) (k : (Fin p.N × Y) ↪ ℝ ×ₗ ℕ) :
    ∑ y, ∑ z, |marginal k ((L z).C o) y - g.f y (0,z) * marginal k (A.C o) y| ≤ d
  robustness (o o') (h : ∀ y, Close p n (o y) (o' y)) :
    |A.C o Finset.univ - A.C o' Finset.univ| ≤ e

variable {S : Source p n Y} {g : Bip (Fin p.N) (Fin 2) Y Z (p.farErr n)}
    (G : Far S g)
    {A : Activation (Fin p.N × Y) (Obs (p.Strings n))}
    {L : Z → Activation (Fin p.N × Y) (Obs (p.Strings n))} {d e : ℝ}
    (i : Fin p.u)

def V (y : Src) := ∑ z, g.f y (0,z) • G.ω i z y

def W (a : G.Phase) (y : Src) := embed (G.per a y) / p.unit n

lemma cube_shift (s : G.Phase → UnitAddCircle) (y : Src) :
    ‖theta (W G) s y‖ ≤ 1 := by
  rw [theta, Finset.sum_apply]
  apply (norm_sum_le ..).trans (le_trans _ (G.per_le y))
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (rep_mem _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (rep_mem _).2.le

variable (compat : Compatible p n g A L d e)
include G compat
section
variable [MeasurableSpace (p.V n)] [MeasurableSingletonClass (p.V n)]
    (t : Fin p.N × Y → Fin p.u → Arch p.E)

local notation "s" => schedule w S i t

lemma spans (z : Z) :
    G.ω i z ∈ Submodule.span ℝ (W G '' {a | Function.Periodic ((s).smooth (L z)) (W G a)}) := by
  refine Submodule.span_mono (Set.image_mono ?_) (G.span i z)
  rintro a ⟨R,hR⟩
  apply (s).period _ _ (fun _ => -R)
  intro row J
  apply compat.invariant _ _ _ (Move.translate i (-Move.row i R))
  intro y hy
  change Move.moved i S y (t y) (row y + -R)
    (stamp p n (J y + embed (G.per a y) / p.unit n)) = _
  rw [stamp_phase, ← sub_eq_add_neg]
  exact Move.moved_period _ _ _ _ _ _ _ _ (hR y hy)

end

variable [Nonempty D]

/-- Move one high word, comparing deterministic costs at the two ends
to the phase-averaged smoothed cost. -/
lemma step (good : p.Good n) (bound : ‖w.e.symm.toContinuousLinearMap‖ ≤ B)
    (hi : 0 < p.e n i)
    (t u : Src → I → M) (ht : ∀ y, t y i = 0)
    (hu : ∀ y, u y i = S.target y i)
    (same : ∀ y j, j ≠ i → t y j = u y j) :
    |A.C (fun y => (S.stage y (t y)).fst) Finset.univ -
     A.C (fun y => (S.stage y (u y)).fst) Finset.univ| ≤
      2 * (A.budget * w.deficit + e) + d * (w.lip * p.vel n) := by
  borelize (Arch p.E)
  let : MeasurableSpace (p.V n) := ⊤
  let : MeasurableSpace (𝓞 p.E) := ⊤
  have : Countable (𝓞 p.E) := (Arch.basis p.E).ints.injective.countable
  let s := schedule w S i t
  have hs : Measurable s.stamp := fun _ _ =>
    (cut_measurable _).preimage (show Measurable (fun x => x * p.unit n) from
      (continuous_id.mul continuous_const).measurable)
  have move : |bar (W G) (s.smooth A) (V G i) - bar (W G) (s.smooth A) 0| ≤
      d * (w.lip * p.vel n) :=
    (s.smooth_nice A hs).motion (fun z => s.smooth_nice (L z) hs) _
      (s.direction A hs L _ _ _ _ _ (fun _ => rfl) (p.vel_pos n).le (G.ω_le i)
        compat.distribution)
      (spans w G i compat t)
  have endpoint (f : Src → I → M) (he : ∀ y j, j ≠ i → t y j = f y j) (x : Src → M)
      (hx : ∀ y, ‖x y - f y i * (P).arch‖ ≤ B) :
      |bar (W G) (s.smooth A) x - A.C (fun y => (S.stage y (f y)).fst) Finset.univ| ≤
        A.budget * w.deficit + e := by
    apply ((s.smooth_nice A hs).regular (W G)).endpoint
    intro q
    apply s.endpoint A hs
    intro r
    apply compat.robustness
    intro y
    let z := x y + theta (W G) q y
    let c := w.corner (r.1 y) z
    apply Move.close i S y (t y) (r.2 y) (stamp p n c) good (ht y) (f y) (he y)
    have hc : ‖c - z‖ ≤ B := (w.corner_close ..).trans bound
    have hz : ‖z - x y‖ ≤ B := by
      rw [show z - x y = theta (W G) q y by simp [z]]
      exact (cube_shift G q y).trans (p.one_le_B n)
    apply (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
    exact (add_le_add (stamp_close good c)
      ((norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add hc
        ((norm_sub_le_norm_sub_add_norm_sub _ (x y) _).trans (add_le_add hz (hx y)))))).trans
      (by linarith)
  have a := endpoint t (fun _ _ _ => rfl) 0 (by simpa [ht] using fun _ => (p.B_pos n).le)
  have b := endpoint u same (V G i) (fun y => by
    simpa only [V,hu,Source.target,div_eq_mul_inv,mul_right_comm] using G.kick i hi y)
  rw [abs_le] at a b move ⊢
  constructor <;> linarith only [a,b,move]

omit G compat [Fintype Y] in
lemma skip (hi : p.e n i = 0) (t u : Src → I → M)
    (same : ∀ y j, j ≠ i → t y j = u y j) (y : Src) :
    S.stage y (t y) = S.stage y (u y) := by
  suffices h : S.delta y (t y) = S.delta y (u y) by
    ext; simp only [Source.stage_rel,h]
  funext m
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : j = i
  · subst j
    have : Subsingleton (p.W (p.e n i)) := by rw [hi]; infer_instance
    exact Subsingleton.elim ..
  · simp [Source.delta, Source.boost, same y j hj]

lemma transport (good : p.Good n) (bound : ‖w.e.symm.toContinuousLinearMap‖ ≤ B)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    |A.C (fun y => (S.initial y).fst) Finset.univ -
     A.C (fun y => (S.finish y).fst) Finset.univ| ≤
      p.u * (2 * (A.budget * w.deficit + e) + d * (w.lip * p.vel n)) := by
  let t (k : ℕ) (y) (j : I) := if j.val < k then S.target y j else 0
  let f k := A.C (fun y => (S.stage y (t k y)).fst) Finset.univ
  have hu : t p.u = S.target := funext fun _ => funext fun j => _root_.ite_eq_left j.isLt
  have hz : t 0 = 0 := funext fun _ => funext fun j => _root_.ite_eq_right (Nat.not_lt_zero _)
  unfold Source.initial Source.finish
  simp_rw [← hu, show ∀ y : Src, S.stage y 0 = S.stage y (t 0 y) by simp [hz]]
  rw [← Real.dist_eq, ← Finset.card_range p.u, ← nsmul_eq_mul, ← Finset.sum_const, Finset.card_range]
  apply dist_le_range_sum_of_dist_le (f := f)
  intro k hk
  let i : I := ⟨k,hk⟩
  have same (y) (j : I) (h : j ≠ i) : t k y j = t (k+1) y j := by
    unfold t
    split_ifs <;> try rfl
    all_goals have : i.val = k := rfl; omega
  rcases (p.e n i).eq_zero_or_pos with hi | hi
  · have hf : f k = f (k+1) := by
      unfold f; simp only [skip (S := S) i hi (t k) (t (k+1)) same]
    rw [hf, dist_self]
    have := A.budget_nonneg
    have := w.lip_nonneg
    have := p.vel_pos n
    unfold Grid.deficit
    positivity
  · exact step w G i compat good bound hi _ _ (by simp [t,i]) (by simp [t,i]) same

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Shift
