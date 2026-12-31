module

public import OAI.NumberTheory.Langlands.Jensen.Relay
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Relax lift relation by asymptotically vanishing rank-distance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter Topology Jensen

variable {I J : Type*} {D : I → Ac} [∀ i, Tensor (D i)] [∀ i, Rows (D i)]
  {C : Ac} [Tensor C] [Rows C]
  {F : Filter J} {σ : J → I} {S : ∀ j, LMS (D (σ j))} {T : LMS C}

@[instance_reducible] def relax (r : Flue F σ S T) : Flue F σ S T where
  Link := r.Link
  Rel k x u := ∃ y, r.Rel k y u ∧ Tendsto (fun j => rdist (x j) (y j)) F (𝓝 0)

variable {r : Flue F σ S T}

theorem rel_relax {B A} {k : r.Link B A} {x u} (hx : r.Rel k x u) :
    (relax r).Rel k x u :=
  ⟨_,hx, by simp only [rdist_self]; exact tendsto_const_nhds⟩

theorem lift_relax {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {U : Set (BLine K)} {g A} {u : K → T A}
    (h : r.Lift U g u) : (relax r).Lift U g u where
  tame := h.tame
  rank := h.rank
  witness := by
    obtain ⟨B,k,x,hg,rel,hx⟩ := h.witness
    exact ⟨B,k,x,hg,fun _ hz => rel_relax (rel _ hz),hx⟩

private theorem gap_move {X : Type*} [Lattice X] [Ranked X] (x y a b : X) :
    dist (gap a b) (gap x y) ≤ rdist x a + rdist y b := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [rdist_comm x a]
    exact (show gap a b - gap x y ≤ gap a x + gap y b by
      linarith [gap_triangle a x b, gap_triangle x y b]).trans
        (add_le_add (gap_le_rdist ..) (gap_le_rdist ..))
  · rw [rdist_comm y b]
    exact (show gap x y - gap a b ≤ gap x a + gap b y by
      linarith [gap_triangle x a y, gap_triangle a b y]).trans
        (add_le_add (gap_le_rdist ..) (gap_le_rdist ..))

theorem valid_relax (h : r.Valid 1) : (relax r).Valid 1 where
  pos := h.pos
  zero k := rel_relax (h.zero k)
  tends hx hy := by
    obtain ⟨_,hx,ta⟩ := hx
    obtain ⟨_,hy,tb⟩ := hy
    have t := h.tends hx hy
    simp only [one_mul] at t ⊢
    exact t.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun _ => gap_move ..) (by simpa using ta.add tb))
  sh hx t := by
    obtain ⟨_,hx,ta⟩ := hx
    exact ⟨_,h.sh hx t,by simpa only [rdist_shift_shift]⟩
  inf hx hy := by
    obtain ⟨_,hx,ta⟩ := hx
    obtain ⟨_,hy,tb⟩ := hy
    exact ⟨_,h.inf hx hy,squeeze_zero (fun _ => rdist_nonneg ..)
      (fun _ => le_of_add_le_of_nonneg_right (rdist_sup_add_rdist_inf ..) (rdist_nonneg ..))
      (by simpa using ta.add tb)⟩

  mul k k' := by
    obtain ⟨l,hl⟩ := h.mul k k'
    refine ⟨l, ?_⟩
    rintro x y _ _ ⟨a,hx,ta⟩ ⟨b,hy,tb⟩
    refine ⟨_,hl hx hy, squeeze_zero (fun _ => rdist_nonneg ..)
      (fun j => rdist_triangle _ ((S j).mul (a j) (y j)) _) ?_⟩
    · simpa [rdist] using ta.add tb

theorem tender_rank (h : r.Valid 1) {B A} {k : r.Link B A} {x u}
    (hx : r.Rel k x u) : Tendsto (fun j => rk (x j)) F (𝓝 (rk u)) := by
  have z := h.zero k
  simpa only [one_mul, gap_eq, LMS.rk_zero, sup_comm, sub_zero, sub_sub_cancel]
    using (h.tends hx z).sub (h.tends z hx)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
