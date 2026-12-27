module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Factor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Faces

/-!
# Local decomposition by number of marked log factors

For a set of marked cuts (remaining 'free' cuts allowed
in coefficients). Also weight decomposition.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R]
variable {X Y Z : QP R}


namespace Boundary.Plaque

variable {D A B : Boundary X} [LinearOrder D.I]
variable {v : View R} {x : v.site X} {α β : X.Raw}

inductive Scatter (p : D.Plaque) (B : Boundary X) (v : View R) (x : v.site X)
    (S : Set (Finset D.I)) : X.Raw → Prop
  | zero : Scatter p B v x S 0
  | add {a b : X.Raw} : Scatter p B v x S a → Scatter p B v x S b → Scatter p B v x S (a+b)
  | term {K : Finset D.I} {a : X.Raw} :
      K ∈ S → B.Valid v a x → Scatter p B v x S (p.log K * a)
  | congr {a b : X.Raw} :
      Scatter p B v x S a → X.Match (D.punct v x) b a → Scatter p B v x S b

namespace Scatter

variable {p : D.Plaque} {S S' : Set (Finset D.I)}

lemma mono (h : p.Scatter B v x S α) (le : S ⊆ S') : p.Scatter B v x S' α := by
  induction h with
  | zero => exact .zero
  | add _ _ ih ik => exact ih.add ik
  | term k ha => exact .term (le k) ha
  | congr _ e ih => exact ih.congr e

lemma only (h : B.Valid v α x) (k : ∅ ∈ S) : p.Scatter B v x S α := by
  simpa only [log_empty,one_mul] using term (p := p) k h

lemma free (h : p.Scatter B v x S β) (ha : B.Valid v α x) (deg : X.Deg 1 α) :
    p.Scatter B v x S (α * β) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ik => rw [mul_add]; exact ih.add ik
  | @term K b k hb =>
    rw [← mul_assoc, X.deg_one_mul deg, X.odd_of_deg (p.deg_log K), mul_assoc,
      smul_mul_assoc, ← mul_smul_comm]
    exact .term k ((ha.mul hb).sign _)
  | congr _ e ih => exact ih.congr ((QP.Match.refl _).mul e)

lemma marked (h : p.Scatter B v x S β) (i : D.I)
    (k : ∀ K ∈ S, i ∉ K → insert i K ∈ S') :
    p.Scatter B v x S' (X.dLog (p.eqn i) * β) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ik => rw [mul_add]; exact ih.add ik
  | @term K b m hb =>
    rw [← mul_assoc]
    by_cases hi : i ∈ K
    · rw [p.dLog_mul_log_zero hi, zero_mul]
      exact .zero
    rw [p.dLog_mul_log hi, smul_mul_assoc, ← mul_smul_comm]
    exact .term (k K m hi) (hb.sign _)
  | congr _ e ih => exact ih.congr ((QP.Match.refl _).mul e)

lemma sum (h : p.Scatter B v x S α) (F : Finset (Finset D.I)) (k : ∀ K ∈ S, K ∈ F) :
    ∃ b : Finset D.I → X.Raw, (∀ K, B.Valid v (b K) x) ∧
      X.Match (D.punct v x) α (∑ K ∈ F, p.log K * b K) := by
  induction h with
  | zero =>
    refine ⟨fun _ => 0, fun _ => .zero, ?_⟩
    simp only [mul_zero, Finset.sum_const_zero]; exact .rfl
  | add _ _ ih ik =>
    obtain ⟨a,ha,e⟩ := ih
    obtain ⟨b,hb,f⟩ := ik
    refine ⟨fun K => a K + b K, fun K => (ha K).add (hb K), ?_⟩
    simp only [mul_add,Finset.sum_add_distrib]
    exact e.add f
  | @term K a m ha =>
    refine ⟨fun L => if L=K then a else 0, fun L => ?_, ?_⟩
    · beta_reduce; split
      · exact ha
      · exact .zero
    · simp [mul_ite, k K m]; exact .rfl
  | congr _ e ih =>
    obtain ⟨a,ha,f⟩ := ih
    exact ⟨a,ha,e.trans f⟩

end Scatter

variable [GoodBase R] (p : D.Plaque) (hx : v.atPt x ∈ p.c.region)
include hx

lemma scatter {s t : Set D.I} (a : D.Picks s A) (b : D.Picks t B)
    (J : Finset D.I) (k : ∀ i ∈ s, i ∈ J ∨ i ∈ t)
    (h : A.Valid v α x) :
    p.Scatter B v x {K | K ⊆ J} α := by
  refine (p.pick a).induct_valid hx _ (fun hf => .only (.fn hf) (Finset.empty_subset _))
    Scatter.add (fun hf ih => ih.free (.df hf) (X.deg_df _))
    ?_ (fun ih e => ih.congr (e.filter_mono (a.maps.punct_le _ _))) h
  intro _ i ih
  rw [pick_eqn]
  rcases k _ (a.mem i) with hi|hi
  · exact ih.marked _ (fun _ k _ => Finset.insert_subset hi k)
  · exact ih.free (.dLog (b.clears p hx hi)) (X.deg_dLog _)

lemma scatter_weight {m : ℤ} (h : D.Weighs v x m α) :
    p.Scatter (none X) v x {K | K ⊆ p.active ∧ (K.card : ℤ) ≤ m} α := by
  refine p.induct_weighs hx
    (fun m => p.Scatter (none X) v x {K | K ⊆ p.active ∧ (K.card : ℤ) ≤ m})
    .zero (fun hf hm => .only (.fn hf) ⟨Finset.empty_subset _, by simpa⟩)
    Scatter.add (fun hf ih => ih.free (.df hf) (X.deg_df _))
    ?_ Scatter.congr h
  intro m _ i ih
  apply ih.marked
  rintro K ⟨k,u⟩ hi
  exact ⟨Finset.insert_subset i.property k, by rw [Finset.card_insert_of_notMem hi]; omega⟩

end Boundary.Plaque

namespace Boundary

variable {D B : Boundary X} {J K : Finset D.I}
variable {v : View R} {x : v.site X} {α β γ : X.Raw}

/-- Delete one component. -/
abbrev minusOne (D : Boundary X) (i : D.I) : Boundary X :=
  D.sub {i}ᶜ

lemma Picks.minusOne (D : Boundary X) (i : D.I) :
    D.Picks {i}ᶜ (D.minusOne i) := .sub ..

lemma Plaque.valid_minusOne (p : D.Plaque) (hx : v.atPt x ∈ p.c.region)
    {i j : D.I} (ne : j ≠ i) :
    (D.minusOne i).Valid v (X.dLog (p.eqn j)) x :=
  .dLog ((Picks.minusOne D i).clears p hx ne)

lemma Plaque.valid_log_minusOne [LinearOrder D.I]
    (p : D.Plaque) (hx : v.atPt x ∈ p.c.region)
    {i : D.I} (hi : i ∉ K) :
    (D.minusOne i).Valid v (p.log K) x :=
  .word K fun _ hj => p.valid_minusOne hx (fun e => hi (e ▸ hj))

lemma Picks.valid_minusOne (k : D.Picks (J : Set D.I)ᶜ B)
    (h : B.Valid v β x) {i} (hi : i ∈ J) : (D.minusOne i).Valid v β x :=
  h.reaches ((k.maps_of (.minusOne D i) (Set.compl_subset_compl.mpr
    (Set.singleton_subset_iff.mpr hi))).reaches _)

/-- Sums of terms missing at least one designated log factor,
modulo null on the puncture. -/
inductive Miss (D : Boundary X) (J : Finset D.I) (v : View R) (x : v.site X) :
    X.Raw → Prop
  | zero : Miss D J v x 0
  | add {a b : X.Raw} : Miss D J v x a → Miss D J v x b → Miss D J v x (a+b)
  | absent {a : X.Raw} {i : D.I} :
      i ∈ J → (D.minusOne i).Valid v a x → Miss D J v x a
  | congr {a b : X.Raw} :
      Miss D J v x a → X.Match (D.punct v x) b a → Miss D J v x b

namespace Miss

lemma mono (h : D.Miss J v x α) (le : J ⊆ K) : D.Miss K v x α := by
  induction h with
  | zero => exact .zero
  | add _ _ ih ik => exact ih.add ik
  | absent hi h => exact .absent (le hi) h
  | congr _ e ih => exact ih.congr e

lemma d (h : D.Miss J v x α) : D.Miss J v x (X.d α) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | absent hi h => exact .absent hi h.d
  | congr _ e ih => exact ih.congr (d_match e)

lemma part (h : D.Miss J v x α) (i : ℤ) : D.Miss J v x (X.part i α) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | absent hi h => exact .absent hi (h.part _)
  | congr _ e ih => exact ih.congr (e.part _)

lemma mul (h : D.Miss J v x α)
    (hb : ∀ i ∈ J, (D.minusOne i).Valid v β x) :
    D.Miss J v x (α * β) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ik => rw [add_mul]; exact ih.add ik
  | absent hi h => exact .absent hi (h.mul (hb _ hi))
  | congr _ e ih => exact ih.congr (e.mul .rfl)

lemma mul_left (h : D.Miss J v x α)
    (hb : ∀ i ∈ J, (D.minusOne i).Valid v β x) :
    D.Miss J v x (β * α) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ik => rw [mul_add]; exact ih.add ik
  | absent hi h => exact .absent hi ((hb _ hi).mul h)
  | congr _ e ih => exact ih.congr ((QP.Match.refl β).mul e)

lemma smul (h : D.Miss J v x α) {f : X.space.All → ℂ} (hf : v.Reg f x) :
    D.Miss J v x (f • α) := by
  rw [← X.fn_mul]
  exact h.mul_left fun _ _ => .fn hf

lemma neg (h : D.Miss J v x α) : D.Miss J v x (-α) := by
  rw [← neg_one_mul]
  exact h.mul_left fun _ _ => .neg .one

lemma sub (h : D.Miss J v x α) (k : D.Miss J v x β) : D.Miss J v x (α-β) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma eventually (h : D.Miss J v x α) : ∀ᶠ y in 𝓝 x, D.Miss J v y α := by
  induction h with
  | zero => exact Eventually.of_forall fun _ => .zero
  | add _ _ ih ik => exact (ih.and ik).mono fun _ k => k.1.add k.2
  | absent hi h => exact h.eventually.mono fun _ k => .absent hi k
  | congr _ e ih => exact (ih.and (D.punct_persistent v e)).mono fun _ k => k.1.congr k.2

lemma of_alg (h : D.Miss J .alg (v.atPt x) α) : D.Miss J v x α := by
  induction h with
  | zero => exact .zero
  | add _ _ ih ik => exact ih.add ik
  | absent hi h => exact .absent hi (.of_alg h)
  | congr _ e ih => exact ih.congr (e.filter_mono (D.punct_le_alg v x))

end Miss

variable [LinearOrder D.I]

lemma Plaque.miss_log (p : D.Plaque) (hx : v.atPt x ∈ p.c.region)
    (ne : ¬ J ⊆ K) : D.Miss J v x (p.log K) :=
  let ⟨_,hi,k⟩ := Finset.not_subset.mp ne
  .absent hi (p.valid_log_minusOne hx k)

lemma Plaque.miss_log_diff [GoodBase R] (p q : D.Plaque)
    (hx : v.atPt x ∈ p.c.region) (kx : v.atPt x ∈ q.c.region)
    (J : Finset D.I) : D.Miss J v x (p.log J - q.log J) := by
  induction J using Finset.induction_on_min with
  | empty => rw [log_empty, log_empty, sub_self]; exact .zero
  | insert i J hi ih =>
    rw [p.log_insert hi, q.log_insert hi]
    obtain ⟨a,ha,e⟩ := p.dLog_change hx q kx i
    refine Miss.congr ?_ ((e.mul .rfl).sub .rfl)
    rw [add_mul,add_sub_assoc,← mul_sub]
    refine Miss.add (.absent (Finset.mem_insert_self i _) ?_)
      ((ih.mul_left ?_).mono (Finset.subset_insert _ _))
    · exact ha.of_none.mul (p.valid_log_minusOne hx (fun k => lt_irrefl _ (hi i k)))
    · exact fun j hj => q.valid_minusOne kx (hi j hj).ne

/-- Residue representative: β valid on remaining boundary;
α is log(J) β modulo terms missing some J-factor. -/
structure Candidate (D : Boundary X) [LinearOrder D.I]
    (J : Finset D.I) (B : Boundary X) (v : View R) (x : v.site X)
    (α β : X.Raw) : Prop where
  valid : B.Valid v β x
  miss (p : D.Plaque) (hx : v.atPt x ∈ p.c.region) :
    D.Miss J v x (α - p.log J * β)

namespace Candidate

variable {δ : X.Raw}

lemma add (h : D.Candidate J B v x α β) (k : D.Candidate J B v x γ δ) :
    D.Candidate J B v x (α+γ) (β+δ) where
  valid := h.valid.add k.valid
  miss p hx := by rw [mul_add, add_sub_add_comm]; exact (h.miss p hx).add (k.miss p hx)

lemma sub (h : D.Candidate J B v x α β) (k : D.Candidate J B v x γ δ) :
    D.Candidate J B v x (α-γ) (β-δ) where
  valid := h.valid.sub k.valid
  miss p hx := by rw [mul_sub, sub_sub_sub_comm]; exact (h.miss p hx).sub (k.miss p hx)

lemma congr (h : D.Candidate J B v x α β) (e : X.Match (D.punct v x) γ α) :
    D.Candidate J B v x γ β where
  valid := h.valid
  miss p hx := (h.miss p hx).congr (e.sub .rfl)

lemma of_miss (h : D.Miss J v x α) :
    D.Candidate J B v x α 0 where
  valid := .zero
  miss _ _ := by rwa [mul_zero,sub_zero]

lemma part (h : D.Candidate J B v x α β) (i : ℤ) :
    D.Candidate J B v x (X.part i α) (X.part (i-J.card) β) where
  valid := h.valid.part _
  miss p hx := by
    have k := (h.miss p hx).part i
    rwa [map_sub, (p.deg_log J).part_mul] at k

lemma smul (h : D.Candidate J B v x α β) {f : X.space.All → ℂ} (hf : v.Reg f x) :
    D.Candidate J B v x (f • α) (f • β) where
  valid := h.valid.smul hf
  miss p hx := by rw [mul_smul_comm, ← smul_sub]; exact (h.miss p hx).smul hf

variable (k : D.Picks (J : Set D.I)ᶜ B)
include k

lemma d (h : D.Candidate J B v x α β) :
    D.Candidate J B v x (X.d α) ((-1:ℂ)^(J.card:ℤ) • X.d β) where
  valid := h.valid.d.sign _
  miss p hx := by
    have m := (h.miss p hx).d
    rw [map_sub] at m
    refine m.congr ((QP.Match.refl _).sub ?_)
    have e := (p.valid_log hx J).d_mul_closed (p.d_log hx J)
      (h.valid.reaches (k.maps.reaches _))
    rw [X.odd_of_deg (p.deg_log J), smul_mul_assoc, ← mul_smul_comm] at e
    exact e.symm

variable [GoodBase R]

lemma mk_at (p : D.Plaque) (hx : v.atPt x ∈ p.c.region)
    (h : B.Valid v β x) (m : D.Miss J v x (α - p.log J * β)) :
    D.Candidate J B v x α β where
  valid := h
  miss q qx := by
    rw [← sub_add_sub_cancel α (p.log J * β), ← sub_mul]
    exact m.add ((p.miss_log_diff q hx qx J).mul (fun _ => k.valid_minusOne h))

lemma log (p : D.Plaque) (hx : v.atPt x ∈ p.c.region)
    (h : B.Valid v β x) : D.Candidate J B v x (p.log J * β) β :=
  mk_at k p hx h (by rw [sub_self]; exact .zero)

lemma eventually (h : D.Candidate J B v x α β) :
    ∀ᶠ y in 𝓝 x, D.Candidate J B v y α β := by
  obtain ⟨p,hx⟩ := D.exists_plaque (v.atPt x)
  filter_upwards [h.valid.eventually,
    v.continuous_atPt.continuousAt.eventually (p.c.region_mem hx.mem),
    (h.miss p hx.mem).eventually]
    with _ hy hp hm
  exact mk_at k p hp hy hm

lemma exists_of_valid (h : D.Valid v α x) :
    ∃ β, D.Candidate J B v x α β := by
  obtain ⟨p,hx⟩ := D.exists_plaque (v.atPt x)
  have s := p.scatter hx.mem (.refl D) k J (fun i _ => em (i ∈ J)) h
  clear h
  induction s with
  | zero => exact ⟨_, of_miss .zero⟩
  | add _ _ ih ik =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ik
    exact ⟨_, h.add k⟩
  | congr _ e ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_, h.congr e⟩
  | @term K a le h =>
    by_cases he : J ⊆ K
    · have := Finset.Subset.antisymm he le; subst K
      exact ⟨_, log k p hx.mem h⟩
    · exact ⟨_, of_miss
        ((p.miss_log hx.mem he).mul (fun _ => k.valid_minusOne h))⟩

end Candidate

lemma Candidate.of_alg (h : D.Candidate J B .alg (v.atPt x) α β) :
    D.Candidate J B v x α β where
  valid := .of_alg h.valid
  miss p hx := .of_alg (h.miss p hx)

end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
