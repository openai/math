module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Split

/-!
# Adapted bases in vacuum

In vacuum we split both branches simultaneously. Among the basis vectors
we ensure the sections and all their symbol shifts are literal basis
elements (of the expected weights).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

variable {s : Stage k C q} {S : Slot k C ι} (v : Vacuum s S)

/-- Our splitting in vacuum. -/
structure VacBasis extends Split s ι where
  hor : toSplit.Splits S.H
  ver : toSplit.Splits S.V
  sec : v.σ → Idx
  symb : s.Z → v.σ → Idx
  b_sec : ∀ a, b (sec a) = v.v a
  b_symb : ∀ z a, b (symb z a) = s.zeta z • v.v a

namespace Vacuum

lemma span_sec : Submodule.span k (Set.range v.v) = S.H ⊓ S.V :=
  le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact v.v_mem a))
    (by simpa [s.fil_end] using v.v_span _ s.pos le_rfl)

lemma sep_sec [DecidableEq v.σ] (a : v.σ) :
    ∃ f : (ι → C) →ₗ[k] k, (∀ b, f (v.v b) = if a = b then 1 else 0) ∧
      s.fil 1 ≤ LinearMap.ker f :=
  Adapt.sep_family _ _ a (fun c hc => v.v_ind c hc a)

lemma sep_symb [DecidableEq (s.Z × v.σ)] (z : s.Z) (a : v.σ) :
    ∃ f : (ι → C) →ₗ[k] k,
      (∀ i : s.Z × v.σ, f (s.zeta i.1 • v.v i.2) = if (z,a) = i then 1 else 0) ∧
      S.H ⊔ S.V ⊔ s.fil (s.wt z + 1) ≤ LinearMap.ker f :=
  Adapt.sep_family _ (fun i => s.zeta i.1 • v.v i.2) (z,a) (by
    intro c hc
    rw [Fintype.sum_prod_type] at hc
    exact v.E_ind _ (Nat.succ_pos _) (s.wt_lt z) (fun x y => c (x,y)) hc z
      (Nat.lt_succ_self _) a)

instance [FiniteDimensional k C] [Fintype ι] : Nonempty (VacBasis v) := by
  classical
  choose f hf kf using v.sep_sec
  choose g hg kg using v.sep_symb
  let W := Adapt.constraints s.fil S.H S.V
  have hw : Adapt.Rich W := by
    apply Adapt.rich_pair _ _ _ s.fil_zero s.fil_end s.fil_anti
    simpa only [v.span_sec] using v.v_span
  let u : Adapt.Frame W := {
    Idx := v.σ ⊕ (s.Z × v.σ)
    v := Sum.elim v.v (fun i => s.zeta i.1 • v.v i.2)
    f := Sum.elim f (fun i => g i.1 i.2)
    diag := by
      rintro (a | ⟨z,a⟩)
      · exact (hf a a).trans (ite_eq_left rfl)
      · exact (hg z a (z,a)).trans (ite_eq_left rfl)
    orth := by
      rintro (a | ⟨z,a⟩) (b | ⟨y,b⟩) h
      · exact (hf a b).trans (ite_eq_right (fun e => h (congrArg _ e)))
      · exact kf a (s.fil_anti (s.wt_pos y) (s.zeta_fil y (v.v b)))
      · exact kg z a (Submodule.mem_sup_left (Submodule.mem_sup_left (v.v_mem b).1))
      · exact (hg z a (y,b)).trans (ite_eq_right (fun e => h (congrArg _ e)))
    safe := by
      rintro P hP (a | ⟨z,a⟩) h
      · rcases hP with rfl | rfl | ⟨n,rfl⟩
        · exact (h (v.v_mem a).1).elim
        · exact (h (v.v_mem a).2).elim
        · cases n with
          | zero => simp [s.fil_zero] at h
          | succ n => exact (s.fil_anti (Nat.succ_pos n)).trans (kf a)
      · refine le_trans ?_ (kg z a)
        rcases hP with rfl | rfl | ⟨n,rfl⟩
        · exact le_trans le_sup_left le_sup_left
        · exact le_trans le_sup_right le_sup_left
        · have hn : s.wt z < n := lt_of_not_ge (fun le =>
            h (s.fil_anti le (s.zeta_fil z (v.v a))))
          exact le_trans (s.fil_anti hn) le_sup_right
  }
  obtain ⟨a, ha⟩ := u.extend hw
  choose i hi using fun j => ha (Set.mem_range_self j)
  exact ⟨⟨.ofAdapt a, (Split.ofAdapt_splits a).1, (Split.ofAdapt_splits a).2,
    fun x => i (.inl x), fun z x => i (.inr (z,x)),
    fun _ => hi _, fun _ _ => hi _⟩⟩

end Vacuum

namespace VacBasis

variable {v} (d : VacBasis v)

lemma sec_inj : Function.Injective d.sec := by
  classical
  intro a b e
  by_contra h
  obtain ⟨f, hf, -⟩ := v.sep_sec a
  have := congrArg f (congrArg d.b e)
  simp [d.b_sec, hf, h] at this

lemma symb_inj {z y : s.Z} {a b : v.σ} (e : d.symb z a = d.symb y b) : z = y ∧ a = b := by
  classical
  apply Prod.mk.inj
  obtain ⟨f, hf, -⟩ := v.sep_symb z a
  have he := congrArg f (congrArg d.b e)
  by_contra h
  rw [b_symb, b_symb, hf (z,a), hf (y,b), ite_eq_left rfl, ite_eq_right h] at he
  exact one_ne_zero he

lemma wt_sec (a : v.σ) : d.wt (d.sec a) = 0 := by
  classical
  obtain ⟨f, hf, hk⟩ := v.sep_sec a
  by_contra he
  have hm := (d.fil 1).basis (Nat.pos_of_ne_zero he)
  rw [b_sec] at hm
  exact one_ne_zero (((hf a).trans (ite_eq_left rfl)).symm.trans (hk hm))

lemma symb_notMem (z : s.Z) (a : v.σ) :
    d.b (d.symb z a) ∉ S.H ⊔ S.V ⊔ s.fil (s.wt z + 1) := by
  classical
  obtain ⟨f, hf, hk⟩ := v.sep_symb z a
  rw [b_symb]
  exact fun hm => one_ne_zero (((hf (z,a)).trans (ite_eq_left rfl)).symm.trans (hk hm))

lemma wt_symb (z : s.Z) (a : v.σ) : d.wt (d.symb z a) = s.wt z := by
  apply le_antisymm
  · exact le_of_not_gt fun h =>
      d.symb_notMem z a (Submodule.mem_sup_right ((d.fil _).basis h))
  · apply (d.fil _).basis_iff.mp
    rw [b_symb]
    exact s.zeta_fil z _

lemma sec_mem (a : v.σ) : d.b (d.sec a) ∈ S.H ∧ d.b (d.sec a) ∈ S.V := by
  rw [b_sec]
  exact v.v_mem a

lemma is_sec {i} (hh : d.b i ∈ S.H) (hv : d.b i ∈ S.V) :
    i ∈ Set.range d.sec := by
  apply d.b.self_mem_span_image.mp
  have e : d.b '' Set.range d.sec = Set.range v.v := by
    rw [← Set.range_comp]
    congr 1
    exact funext d.b_sec
  rw [e, v.span_sec]
  exact ⟨hh, hv⟩

/-- Outside letters. -/
def Out (i : d.Idx) : Prop := d.b i ∉ S.H ∧ d.b i ∉ S.V

lemma out_symb (z) (a) : d.Out (d.symb z a) := by
  have h : d.b (d.symb z a) ∉ S.H ⊔ S.V :=
    fun hm => d.symb_notMem z a (Submodule.mem_sup_left hm)
  exact ⟨fun hm => h (Submodule.mem_sup_left hm), fun hm => h (Submodule.mem_sup_right hm)⟩

lemma not_out_sec (a) : ¬d.Out (d.sec a) := fun h => h.1 (d.sec_mem a).1

end VacBasis
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
