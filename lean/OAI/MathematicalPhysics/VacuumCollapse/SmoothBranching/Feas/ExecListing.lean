module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform

/-!
# Indexed access

For row-dependent shapes (especially matrices depending on the length of
a passage). A listing gives a way to specify an index by a number. Access
means `Comp` of the entry when the index has executable rank; as usual with
refinements. We also separately ask for a `Comp` count (number of indices).

Here we generally assume nonempty index type (at *all* rows).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra

variable {M : Model} {P : Plan} {U W : Work}

/-- Variable of a row-dependent type. -/
abbrev Slice (ι : Var Type) := [i : UIdx] → [Query i] → ι

/-- Numbering an index type. -/
structure Listing (ι : Type) where
  n : ℕ
  enum : ι ≃ Fin n

namespace Listing

variable {ι κ : Type}

def rank (L : Listing ι) (i : ι) : ℕ := L.enum i

def ofNat [Nonempty ι] (L : Listing ι) (j : ℕ) : ι :=
  if h : j < L.n then L.enum.symm ⟨j, h⟩ else Classical.ofNonempty

theorem rank_lt (L : Listing ι) (i : ι) : L.rank i < L.n :=
  (L.enum i).isLt

@[simp] theorem rank_eq (L : Listing ι) {i j : ι} : L.rank i = L.rank j ↔ i = j :=
  Fin.val_inj.trans L.enum.injective.eq_iff

theorem card [Fintype ι] (L : Listing ι) : Fintype.card ι = L.n :=
  (Fintype.card_congr L.enum).trans (Fintype.card_fin L.n)

theorem rank_ofNat [Nonempty ι] (L : Listing ι) {j : ℕ} (h : j < L.n) :
    L.rank (L.ofNat j) = j := by simp [rank, ofNat, h]

@[simp] theorem ofNat_rank [Nonempty ι] (L : Listing ι) (i : ι) :
    L.ofNat (L.rank i) = i :=
  L.rank_eq.mp (L.rank_ofNat (L.rank_lt i))

theorem sum_range {G : Type} [AddCommMonoid G] [Fintype ι] [Nonempty ι]
    (L : Listing ι) (x : ι → G) :
    ∑ j ∈ Finset.range L.n, x (L.ofNat j) = ∑ i, x i := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv L.enum _ _ fun i => ?_).symm
  exact congrArg x (L.ofNat_rank i).symm

def fin (n : ℕ) : Listing (Fin n) := ⟨n, .refl _⟩

def fixed (ι : Type) [Fintype ι] : Listing ι :=
  ⟨_, Fintype.equivFin _⟩

def reindex (L : Listing κ) (e : ι ≃ κ) : Listing ι :=
  ⟨_, e.trans L.enum⟩

def prod (L : Listing ι) (N : Listing κ) : Listing (ι × κ) :=
  ⟨_, (L.enum.prodCongr N.enum).trans finProdFinEquiv⟩

def sum (L : Listing ι) (N : Listing κ) : Listing (ι ⊕ κ) :=
  ⟨_, (L.enum.sumCongr N.enum).trans finSumFinEquiv⟩

variable (L : Listing ι) (N : Listing κ)

theorem prod_rank (x : ι × κ) :
    (L.prod N).rank x = N.rank x.2 + N.n * L.rank x.1 := rfl

theorem prod_rank_div (x : ι × κ) :
    (L.prod N).rank x / N.n = L.rank x.1 :=
  congrArg (fun t : Fin L.n × Fin N.n => t.1.val)
    (finProdFinEquiv.symm_apply_apply (L.enum x.1, N.enum x.2))

theorem prod_rank_mod (x : ι × κ) :
    (L.prod N).rank x % N.n = N.rank x.2 :=
  congrArg (fun t : Fin L.n × Fin N.n => t.2.val)
    (finProdFinEquiv.symm_apply_apply (L.enum x.1, N.enum x.2))

theorem rank_inl (i : ι) : (L.sum N).rank (.inl i) = L.rank i := rfl

theorem rank_inr (i : κ) : (L.sum N).rank (.inr i) = L.n + N.rank i := rfl

theorem rank_sum_lt (x : ι ⊕ κ) :
    (L.sum N).rank x < L.n ↔ x.isLeft := by
  cases x with
  | inl i => simp [rank_inl, L.rank_lt]
  | inr j => simp [rank_inr]

end Listing

variable {ι κ : Var Type} {L : Slice (Listing ι)} {N : Slice (Listing κ)}

theorem Flag.of_rank_eq {i j : Slice ι}
    (hi : Runs M W (L.rank i)) (hj : Runs M W (L.rank j)) :
    Flag M W (i = j) :=
  (hi.eq hj).congr (here_all L.rank_eq)

namespace Runs

theorem rank_ofNat [∀ [p : UIdx] [Query p], Nonempty ι] {j : Var ℕ}
    (hj : Runs M W j) (b : Here W (j < L.n)) :
    Runs M W (L.rank (L.ofNat j)) :=
  hj.congr (here_all (L.rank_ofNat ¿b).symm)

theorem fst_rank {x : Slice (ι × κ)}
    (h : Runs M W ((L.prod N).rank x)) (b : Runs M W N.n) :
    Runs M W (L.rank x.1) :=
  (h.div b).congr (here_all L.prod_rank_div N x)

theorem snd_rank {x : Slice (ι × κ)}
    (h : Runs M W ((L.prod N).rank x)) (b : Runs M W N.n) :
    Runs M W (N.rank x.2) :=
  (h.mod b).congr (here_all L.prod_rank_mod N x)

theorem safe_rank {i : Slice ι} (h : Runs M W (L.rank i)) (b : Safe M W L.n) :
    Safe M W (L.rank i) :=
  b.down h (here_all (L.rank_lt i).le)

theorem rank_pair {i : Slice ι} {j : Slice κ}
    (hi : Runs M W (L.rank i)) (hj : Runs M W (N.rank j))
    (b : Safe M W L.n) (c : Safe M W N.n) :
    Runs M W ((L.prod N).rank (i, j)) :=
  ((hj.safe_rank c).add (c.mul (hi.safe_rank b))).run

theorem rank_inr {j : Slice κ}
    (hj : Runs M W (N.rank j)) (b : Safe M W L.n) (c : Safe M W N.n) :
    Runs M W ((L.sum N).rank (.inr j)) :=
  (b.add (hj.safe_rank c)).run

theorem rank_isLeft {x : Slice (ι ⊕ κ)}
    (h : Runs M W ((L.sum N).rank x)) (b : Runs M W L.n) :
    Flag M W (x.isLeft = true) :=
  (h.lt b).congr (here_all L.rank_sum_lt N x)

theorem rank_unright {x : Slice (ι ⊕ κ)}
    (h : Runs M W ((L.sum N).rank x)) (b : Runs M W L.n)
    {j : Slice κ} (e : Here W (x = .inr j)) :
    Runs M W (N.rank j) :=
  (h.sub b).congr (here_all by dsimp only at *; rw [¿e, L.rank_inr, Nat.add_sub_cancel_left])

end Runs

section few

variable {τ : Hy Type} {K : Family (Listing τ)}

theorem Few.rank {i : Vars τ} (hi : Few M W i) (b : Std M.stage K.n) :
    Safe M W (K.rank i) :=
  (hi.map K.rank).safe b (here_all K.rank_lt i)

theorem Runs.rank_fixed (b : Std M.stage K.n) (i : Family τ) :
    Runs M W (K.rank i) :=
  ((Few.fixed i).rank b).run

theorem Few.of_rank {i : Vars τ} (b : Std M.stage K.n)
    (hi : Runs M W (K.rank i)) :
    Few M W i :=
  letI : ∀ [UIdx], Nonempty τ := ⟨@i _ ⟨0⟩⟩
  ((hi.few b (here_all K.rank_lt i)).map K.ofNat).congr (here_all K.ofNat_rank i)

end few

/-! ### Access -/

/-- Entry access, for arrays with listed indices. Assumes a nonempty index
type at all rows. -/
def VecAccess (P : Plan) (W : Work) (L : Slice (Listing ι))
    {E : Hy Type} [∀ [UIdx], Coords E] (x : Slice (ι → E)) : Prop :=
  ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Slice ι, Runs P U (L.rank i) → Comp P U (x i)

theorem here_exists' [∀ [p : UIdx] [Query p], Nonempty ι] {p : Slice (ι → Prop)} :
    Here W (∃ i, p i) ↔ ∃ i : Slice ι, Here W (p i) :=
  ⟨fun h => ⟨Classical.epsilon p, here_all Classical.epsilon_spec ¿h⟩,
   fun ⟨x, hx⟩ => here_all ⟨x, ¿hx⟩⟩

namespace VecAccess
open scoped FilterAll Ultra.Grow

variable {E : Hy Type} [∀ [UIdx], Coords E]
    {x y : Slice (ι → E)}

theorem mono (h : VecAccess P W L x) (e : U ⊒[P] W) : VecAccess P U L x :=
  fun _ r => h (r.trans e)

theorem congr (h : VecAccess P W L x) (e : Here W (x = y)) : VecAccess P W L y :=
  fun _ r i hi => (h r i hi).congr (here_all congrFun ¿(e.mono r) i)

section few
variable {τ : Hy Type} {K : Family (Listing τ)} [∀ [UIdx], Finite τ]
    {z : Vars (τ → E)}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.Comp.vecAccess (h : Comp P W z) (b : Std P.stage K.n) :
    VecAccess P W K z :=
  fun _ r _ hi => (h.mono r).app_few (.of_rank b hi)

theorem feasible [∀ [UIdx], Nonempty τ] (h : VecAccess P W K z)
    (b : Std P.stage K.n) :
    Comp P W z :=
  .pi fun i => h .rfl i (.rank_fixed b i)

end few

theorem of_prod {z : Slice (ι × κ → E)} (c : Runs P W N.n)
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ (i : Slice ι) (j : Slice κ),
      Runs P U (L.rank i) → Runs P U (N.rank j) → Comp P U (z (i, j))) :
    VecAccess P W (L.prod N) z :=
  fun _ r ij ht => h r ij.1 ij.2 (ht.fst_rank (c.mono r)) (ht.snd_rank (c.mono r))

variable [∀ [p : UIdx] [Query p], Nonempty ι] [∀ [p : UIdx] [Query p], Nonempty κ]

theorem of_sum {z : Slice (ι ⊕ κ → E)} (b : Runs P W L.n)
    (hl : VecAccess P W L (fun i => z (.inl i)))
    (hr : VecAccess P W N (fun i => z (.inr i))) :
    VecAccess P W (L.sum N) z := by
  intro U r t ht
  refine Comp.branch (ht.rank_isLeft (b.mono r)) ?_ ?_
  · have : Here (cut U (t.isLeft = true)) (∃ i, t = .inl i) :=
      here_all Sum.isLeft_iff.mp ¿(here_cut _)
    obtain ⟨i, e⟩ := here_exists'.mp this
    refine (hl ((Ref.cut _).trans r) i ?_).congr (here_all congrArg z (¿e).symm)
    exact (ht.mono (.cut _)).congr (here_all by dsimp only at *; rw [¿e, L.rank_inl])
  · have : Here (cut U (¬t.isLeft = true)) (∃ j, t = .inr j) :=
      here_all Sum.isRight_iff.mp (by simpa using (¿(here_cut _)))
    obtain ⟨j, e⟩ := here_exists'.mp this
    refine (hr ((Ref.cut _).trans r) j ?_).congr (here_all congrArg z (¿e).symm)
    exact (ht.mono (.cut _)).rank_unright (b.mono ((Ref.cut _).trans r)) e

theorem of_max {f : Slice (ι → ℝ)} (h : VecAccess P W L f) (b : Runs P W L.n)
    {v : Var ℝ} (upper : Here W (∀ i, f i ≤ v)) (attain : Here W (∃ i, f i = v)) :
    Comp P W v :=
  .of_max_range P b (fun j => f (L.ofNat j)) (here_all fun _ _ => (¿upper) _)
    (here_all by
      dsimp only at *
      obtain ⟨i, e⟩ := (¿attain)
      exact ⟨L.rank i, L.rank_lt i, by rwa [L.ofNat_rank]⟩)
    (fun _ r _ hj bj => h r _ (hj.rank_ofNat bj))

variable [∀ [p : UIdx] [Query p], Fintype ι]

theorem sup' {f : Slice (ι → ℝ)} (h : VecAccess P W L f) (b : Runs P W L.n) :
    Comp P W (Finset.univ.sup' Finset.univ_nonempty f) :=
  h.of_max b (here_all fun i => Finset.le_sup' f (Finset.mem_univ i))
    (here_all by
      obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      exact ⟨i, e.symm⟩)

private theorem attain {I G : Type} [Nonempty I] [Fintype I] [SeminormedAddGroup G]
    (z : I → G) : ∃ i, ‖z i‖ = ‖z‖ :=
  let ⟨i, b⟩ := Finite.exists_max (fun i => ‖z i‖)
  ⟨i, (norm_le_pi_norm z i).antisymm ((pi_norm_le_iff_of_nonempty z).mpr b)⟩

theorem norm {G : Type} [SeminormedAddGroup G] [Coords G] [CompNorm G]
    {z : Slice (ι → G)} (h : VecAccess P W L z) (b : Runs P W L.n) :
    Comp P W ‖z‖ :=
  have s : VecAccess P W L (fun i => ‖z i‖) := fun _ r i hi => (h r i hi).norm
  s.of_max b (here_all norm_le_pi_norm z) (here_all attain z)

variable [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], CoordSpace E]

theorem sum (h : VecAccess P W L x) (b : Comp P W (L.n : Var ℝ)) :
    Comp P W (∑ i, x i) :=
  (b.sum_range (fun j => x (L.ofNat j))
    (fun _ r _ hj bj => h r _ (hj.rank_ofNat bj))).congr (here_all L.sum_range x)

theorem modest_norm (h : VecAccess P W L x) (b : Runs P W L.n) :
    Modest P W ‖x‖ := by
  refine .of fun a => ?_
  let i : Slice ι := (attain x).choose
  obtain ⟨U, r, ac, hi, _⟩ := a.give (M := P) (i := L.rank i)
    (filter_all _ => (L.rank_lt i).trans ¡(b.bound.ev a)) (p := True) (.of_forall trivial)
  have : Ev (‖x i‖ = ‖x‖) := .of_forall (attain x).choose_spec
  ugrow [this, (h r i hi).bound_norm ac]

omit [∀ [p : UIdx] [Query p], Nonempty ι] in
theorem close (h : VecAccess P W L x)
    (e : ∀ [Point], Active W → ‖y - x‖ ≺[P.poly] 1) :
    VecAccess P W L y :=
  fun _ r i hi => (h r i hi).close (fun a => by
    have : Ev (‖y i - x i‖ ≤ ‖y - x‖) := .of_forall (norm_le_pi_norm (y - x) i)
    ugrow [this, e (a.up r)])

end VecAccess

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
