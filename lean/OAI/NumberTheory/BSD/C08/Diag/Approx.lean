module

public import OAI.NumberTheory.BSD.C08.Diag.Exhaust
import OAI.NumberTheory.BSD.C07.Profile.Approx
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Density of regular profiles; approximation of rectangles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open Filter Topology Set Metric Profile

variable {G : PhaseGroup} {P Q F H : Profile G}

namespace Cost.Good

variable {C : Cost G}

/-- Density beneath a lower semicontinuous ceiling. -/
theorem exists_regular_inside (g : C.Good) (h : Q.Lsc) (hle : P ≤ Q)
    {ε : ℝ} (hε : 0 < ε) : ∃ A, C.Regular A ∧ A.Inside Q ∧ dist P A < ε := by
  obtain ⟨R,hR,pr,rq,r⟩ := P.exists_lsc_between h hle (half_pos hε)
  obtain ⟨S,_,_,s,δ,hδ,i⟩ := R.exists_continuous_inside hR le_rfl (half_pos hε)
  have inside : S.Inside R := ⟨δ,hδ,fun x y hx hy => i x y hx (by rwa [dist_comm])⟩
  obtain ⟨A,a,sa,ar⟩ := g.interpolate_inside inside hR
  have clos : dist R A ≤ dist R S := by
    rw [dist_comm R A,dist_comm R S,dist_of_le ar.le,dist_of_le inside.le]
    exact sub_le_sub_left (mass_mono sa.le) _
  exact ⟨A,a,ar.mono le_rfl rq, by cash only [clos,r,s,dist_triangle P R A]⟩

theorem dense_regular (g : C.Good) : Dense {P | C.Regular P} := by
  intro P
  obtain ⟨Q,h,hpq⟩ := P.exists_lsc_ceiling
  refine Metric.mem_closure_iff.mpr fun _ hε => ?_
  obtain ⟨A,a,_,d⟩ := g.exists_regular_inside h hpq hε
  exact ⟨A,a,d⟩

theorem regular_seq (g : C.Good) (P : Profile G) :
    ∃ A : ℕ → Profile G, (∀ n, C.Regular (A n)) ∧ Tendsto A atTop (𝓝 P) :=
  mem_closure_iff_seq_limit.mp (g.dense_regular P)

end Cost.Good

namespace Profile

/-- From compact step approximation we can ensure the closed hypograph
(closure of strict nonnegative one) stays inside the strict hypograph,
even without any lower semicontinuity. -/
theorem approx_hypo (P : Profile G) :
    P ∈ closure {Q | Q ≤ P ∧ closure Q.hypo ⊆ P.hypo} := by
  refine P.mem_closure_of_boxes (fun Q => closure Q.hypo ⊆ P.hypo) ?_ ?_ one_pos ?_
  · exact (zero_inside P).closure_hypo
  · intro A B _ _ _ a b
    have e : (A ⊔ B).hypo = A.hypo ∪ B.hypo := by
      ext
      simp [hypo, and_or_left]
    rw [e, closure_union]
    exact union_subset a b
  · intro V t hc _ _ ht hl
    let K := (V : Set (Z G)) ×ˢ Icc 0 t
    have s : (box V t).hypo ⊆ K := by
      rintro ⟨x,r⟩ ⟨h,hx⟩
      have xv := box_on t (V : Set (Z G)) (h.trans_lt hx).ne'
      exact ⟨xv,h,hx.le.trans (V.box_of_mem ht.le xv).le⟩
    have sub : K ⊆ P.hypo := fun _ h => ⟨h.2.1,h.2.2.trans_lt (hl _ h.1)⟩
    exact (closure_minimal s (hc.isClosed.prod isClosed_Icc)).trans sub

theorem peak_mem_closure_hypo {x : Z G} (hx : 0 < P x) :
    (x, P x) ∈ closure P.hypo := by
  have mem : P x ∈ closure (Ico 0 (P x)) := by
    rw [closure_Ico hx.ne]; exact right_mem_Icc.mpr hx.le
  exact closure_minimal (s := Ico 0 (P x)) (t := (fun y => (x,y)) ⁻¹' closure P.hypo)
    (fun _ h => subset_closure ⟨h.1,h.2⟩)
    (isClosed_closure.preimage (continuous_const.prodMk continuous_id')) mem

/-- Approximate a rectangle, to apply it at some stage of monotone increasing
pointwise convergence. -/
theorem Rect.approx {A : ℕ → Profile G}
    (r : P.Rect F H) (hl : ∀ n, (A n).Lsc) (hm : Monotone A)
    (ht : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (P x))) :
    (F,H) ∈ closure {p | ∃ n, (A n).Rect p.1 p.2} := by
  have aux : ∀ {s t : Set (Profile G)}, F ∈ closure s → H ∈ closure t →
      (F,H) ∈ closure (s ×ˢ t) := fun h k => by rw [closure_prod_eq]; exact ⟨h,k⟩
  refine closure_mono ?_ (aux F.approx_hypo H.approx_hypo)
  rintro ⟨F',H'⟩ ⟨⟨_,sF⟩,⟨_,sH⟩⟩
  let X := (Z G × ℝ) × (Z G × ℝ)
  let diff : X → Z G := fun p => p.2.1 * p.1.1⁻¹
  let bound : X → ℝ := fun p =>
    (p.1.1.freq * p.1.2 + p.2.1.freq * p.2.2) / p.2.1.freq
  let U (n) := {p | bound p < A n (diff p)}
  have op (n) : IsOpen (U n) :=
    (hl n).open_strict.preimage (show Continuous (fun p => (diff p, bound p)) by
      unfold diff bound; fun_prop (disch := simp))
  have dir : Monotone U := fun _ _ h _ hz => lt_of_lt_of_le hz (hm h _)
  have cover : closure F'.hypo ×ˢ closure H'.hypo ⊆ ⋃ i, U i := by
    intro p hp
    obtain ⟨h0,hx⟩ := sF hp.1
    obtain ⟨k0,hy⟩ := sH hp.2
    have b : bound p < P (diff p) := by
      unfold bound diff
      rw [div_lt_iff₀ p.2.1.freq_pos]
      cash only [hx,hy,r _ _ (h0.trans_lt hx) (k0.trans_lt hy),p.1.1.freq_pos,p.2.1.freq_pos]
    exact mem_iUnion.mpr ((ht (diff p)).eventually_const_lt b).exists
  obtain ⟨n,inc⟩ := (F'.hypoCompact.prod H'.hypoCompact).elim_directed_cover U op cover dir.directed_le
  refine ⟨n,fun x y hx hy => ?_⟩
  have b : (x.freq * F' x + y.freq * H' y) / y.freq < A n (y*x⁻¹) :=
    inc (a := ((x,F' x),(y,H' y))) ⟨peak_mem_closure_hypo hx,peak_mem_closure_hypo hy⟩
  exact ((div_lt_iff₀' y.freq_pos).mp b).le

end Profile
end OAI.NumberTheory.BSD
