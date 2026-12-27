module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Certified

/-!
# Density of rational redistributions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table

open Filter P2
open scoped Topology Classical

variable {P : Pencil} {a : ℚ} {I : Type}
  {T : Table P a I} {S : Set I} {t : ℝ}

lemma jet_mono {K : Type} [Field K] {e : Qbar →+* K} {k : ℕ} {x z} {d d' : ℝ}
    (le : d ≤ d') (h : JetZero P a e k x d' z) : JetZero P a e k x d z :=
  funext fun i => congrFun h ⟨i, i.2.trans_le (Nat.floor_mono (by gcongr))⟩

variable [Fintype I]

private def stream (t : ℝ) : Filter ℚ := Filter.comap (↑) (𝓝 t)

private instance (t : ℝ) : (stream t).NeBot := by
  apply comap_neBot_iff.mpr
  intro s hs
  obtain ⟨_,h,q,rfl⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast t) s hs
  exact ⟨q,h⟩

private lemma t_stream : Tendsto (↑) (stream t) (𝓝 t) := tendsto_comap

private lemma small (ht : |t| < 1) : ∀ᶠ q in stream t, |q| < 1 := by
  filter_upwards [t_stream.abs.eventually (gt_mem_nhds ht)] with q h
  exact_mod_cast show |(q : ℝ)| < 1 from h

omit [Fintype I] in
private lemma depth (i : I) :
    Tendsto (fun q : ℚ => (T.perturb S q).dep i) (stream t)
      (𝓝 ((T.perturb S t).dep i)) := by
  by_cases hi : i ∈ S
  · simp_rw [perturb_on _ hi]
    exact (t_stream.const_add _).const_mul _
  · simp_rw [perturb_off _ hi]
    exact (t_stream.const_sub _).const_mul _

lemma Full.density (h : ∀ q : ℚ, |q| < 1 → (T.perturb S q).Full)
    (ht : |t| < 1) : (T.perturb S t).Full := by
  have ht₀ : T.Full := by simpa [perturb_zero] using h 0 (by simp)
  refine ⟨ht₀.pos, fun i => ?_, tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => depth i) ?_⟩
  · rw [abs_lt] at ht
    simp [perturb]
    split <;> exact mul_pos (ht₀.dep_pos _) (by linarith)
  · exact tendsto_const_nhds.congr' ((small ht).mono fun q hq => (h q hq).total.symm)

variable {K : Type} {ε : ℝ}

private lemma extends_inv [Field K] (e : Qbar →+* K)
    (S : Set I) (T : Table P a I)
    (ht : |t| < 1) (hε : 0 < ε) :
    ∃ q : ℚ, |q| < 1 ∧
      ∀ {k R}, (T.perturb S q).Inverse e (ε/2) k R →
        (T.perturb S t).Inverse e ε k R := by
  apply Eventually.exists (f := stream t)
  have close : ∀ᶠ q : ℚ in stream t, ∀ i,
      (T.perturb S q).dep i + ε/2 < (T.perturb S t).dep i + ε := by
    rw [eventually_all]
    intro i
    exact ((depth i).add_const (ε/2)).eventually
      (gt_mem_nhds (by linarith))
  filter_upwards [small ht, close] with q hq near
  exact ⟨hq, fun h => ⟨fun i z h' => h.kills i z (jet_mono (near i).le h'),
    h.loss.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩⟩

lemma LocalRec.density [NormedField K] {e : Qbar →+* K} {c : ℝ}
    (h : ∀ q : ℚ, |q| < 1 → (T.perturb S q).LocalRec e c)
    (ht : |t| < 1) : (T.perturb S t).LocalRec e c := by
  intro ε hε
  obtain ⟨q,hq,p⟩ := extends_inv e S T ht hε
  filter_upwards [h q hq (ε/2) (by positivity)]
  rintro n ⟨R,inv,bd⟩
  refine ⟨R,p inv,fun i r s => (bd i r s).trans ?_⟩
  gcongr
  linarith

lemma Rec.density {F E c}
    (h : ∀ q : ℚ, |q| < 1 → (T.perturb S q).Rec F E c)
    (ht : |t| < 1) : (T.perturb S t).Rec F E c := by
  intro ε hε
  obtain ⟨q,hq,p⟩ := extends_inv (RingHom.id Qbar) S T ht hε
  filter_upwards [h q hq (ε/2) (by positivity)]
  rintro n ⟨R,inv,bd⟩
  refine ⟨R,p inv,fun i r s => ⟨(bd i r s).1,fun x => ((bd i r s).2 x).trans ?_⟩⟩
  gcongr
  split
  · linarith
  · exact le_rfl

omit [Fintype I] in
lemma Sep.close {d : ℕ} {sets : Set (Set I)}
    {G : Type*} [AddCommMonoid G] {c : G} {Q : Set I → G → Prop}
    (h : Sep d sets) (univ : Q Set.univ 0)
    (inter : ∀ {A B a b}, Q A a → Q B b → Q (A ∩ B) (a+b))
    (start : ∀ A ∈ sets, Q A c) (i : I) : Q {i} (d • c) := by
  obtain ⟨A,hA,eq⟩ := h i
  suffices ∀ s : Finset (Fin d), Q (⋂ j ∈ s, A j) (s.card • c) by
    simpa [eq] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using univ
  | @insert j s hj ih =>
    rw [Finset.set_biInter_insert, Finset.card_insert_of_notMem hj, succ_nsmul']
    exact inter (start (A j) (hA j)) ih

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
