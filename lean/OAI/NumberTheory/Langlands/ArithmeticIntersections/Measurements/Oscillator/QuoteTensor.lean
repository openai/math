module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackFlat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.KernelIso

/-!
Quote functoriality in labels and variables; tensor product.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}


lemma tensor_valid {s : Scale} {F N L : Type} [CommRing F]
    {p : Budget s F} {A B C E} {T U : Tag N}
    {f : Entries F L A B T} {g : Entries F L C E U}
    (hf : Valid p A B T f) (hg : Valid p C E U g) :
    Valid p (A ⊗ᵦ C) (B ⊗ᵦ E) (T ⊗ₜₛ U)
      (fun l t k b a => f l t.1 k b.1 a.1 * g l t.2 k b.2 a.2) :=
  ⟨by simp [hf.grade, hg.grade], fun l t ↦ (hf.runs l t.1).tensor (hg.runs l t.2)⟩

namespace Frame

variable {f : Frame s} {r : Reader s (QpBar p) N D} [Finite L]
variable {M : Osc p L} {T U : Stamp s p N L}

variable [Process]
variable (law : r.Law (localBudget f p))
include law

variable (d : Penalty) (c : Caps)
variable {L' : Type} [Finite L']

lemma cap_pull (g : L' → L) (hm : M.Valid) (ht : T.Legal M) :
    f.cap r (M.pull g) d c (T.pull g) = (f.cap r M d c T).pull g :=
  law.pull g (Process.valid f d c hm ht)

lemma damp_pull (g : L' → L) (hm : M.Valid) (ht : T.Legal M) :
    f.damp r (M.pull g) d (T.pull g) = (f.damp r M d T).pull g := by
  simp only [damp, Probe.pull_iSup, cap_pull law d _ g hm ht]

variable {R : Rack s p L}

open Classical in
lemma cap_push (g : L' → L) {A : Tag N}
    (v : L → A.Val → s.ι → Poly p Var) (w : L' → A.Val → s.ι → Poly p Var)
    (hm : M.Valid) (hv : (Stamp.mk A v R).Legal M)
    (hw : (Stamp.mk A w (R.pull g)).Legal (M.pull g))
    (eq : ∀ l t, ∀ᶠ i in s.U, v l t i = ∑ᶠ l', if g l' = l then w l' t i else 0) :
    f.cap r M d c ⟨A, v, R⟩ = (f.cap r (M.pull g) d c ⟨A, w, R.pull g⟩).push g := by
  refine Eq.trans ?_ (law.push g (Process.valid f d c (hm.pull g) hw))
  refine law.congr (Process.valid f d c hm hv) fun l t ↦ ?_
  filter_upwards [eq l t] with i hi y x
  let K (l : L) := f.kernel M c l i y.1 x.1
  let z (l : L) := R.val l i y.2 x.2
  change K l (v l t i * z l) =
    ∑ᶠ l', if g l' = l then K (g l') (w l' t i * z (g l')) else 0
  let := Fintype.ofFinite L'
  rw [hi, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  by_cases h : g l' = l <;> simp [h]

open Classical in
lemma damp_push (g : L' → L) {A : Tag N} {S : Rack s p L'} (hr : R.pull g = S)
    (v : L → A.Val → s.ι → Poly p Var) (w : L' → A.Val → s.ι → Poly p Var)
    (hm : M.Valid) (hv : (Stamp.mk A v R).Legal M)
    (hw : (Stamp.mk A w S).Legal (M.pull g))
    (eq : ∀ l t, ∀ᶠ i in s.U, v l t i = ∑ᶠ l', if g l' = l then w l' t i else 0) :
    f.damp r M d ⟨A, v, R⟩ = (f.damp r (M.pull g) d ⟨A, w, S⟩).push g := by
  subst S
  unfold damp
  rw [Probe.push_iSup]
  exact iSup_congr fun _ ↦ cap_push law d _ g v w hm hv hw eq

variable [Helpers]

lemma cap_rename (e : Equiv.Perm Var) (hm : M.Valid) (ht : T.Legal M) :
    f.cap r (M.rename e) d c (T.rename e) =
      f.cap r M (d ∘ e) (c.pull e) T := by
  obtain ⟨u, v, h⟩ := f.kernel_rename M d c e
  exact (Helpers.iso law (Process.valid f _ _ hm ht) (u.pair (.refl _))
    (v.pair (.refl _)) (.refl _)
    (fun _ _ _ ↦ .rfl) (fun _ ↦ rfl)
    (fun l t ↦ .of_forall fun i y x ↦ by
      rw [entries, T.tile_rename]
      exact h l i y.1 x.1 (T.tile l t i y.2 x.2))).2

lemma damp_rename (e : Equiv.Perm Var) (hm : M.Valid) (ht : T.Legal M) :
    f.damp r (M.rename e) d (T.rename e) = f.damp r M (d ∘ e) T := by
  unfold damp
  simp_rw [cap_rename law d _ e hm ht]
  exact (Caps.surjective_pull e).iSup_comp (fun c ↦ f.cap r M (d ∘ e) c T)

lemma quote_rename (e : Equiv.Perm Var) (hm : M.Valid) (ht : T.Legal M) :
    f.quote r (M.rename e) (T.rename e) = f.quote r M T :=
  damp_rename law noPenalty e hm ht

/-- On an empty oscillator forest with no rack, this is the literal reader on the
constant coefficients. -/
lemma cap_empty (ht : T.Legal .empty) (hn : T.rack = .nil) :
    f.cap r .empty d c T = r.read .one .one T.tag
      (fun l t i _ _ ↦ (T.val l t i).coeff 0) := by
  let u : Iso (f.lhs (Osc.empty : Osc p L) d c) .one := f.emptyIso d c.1 true
  let v : Iso (f.rhs (Osc.empty : Osc p L) d c) .one := f.emptyIso d c.2 false
  obtain ⟨hv, eq⟩ := cap_flat d c law Osc.valid_empty ht hn
  rw [← eq]
  exact (Helpers.iso law hv
    u.symm v.symm (.refl _) (fun _ _ _ ↦ .rfl) (fun _ ↦ rfl)
    (fun l t ↦ .of_forall fun i y x ↦
      (f.kernel_empty c l i (v.symm.row i y) (u.symm.row i x) (T.val l t i)).symm)).2.symm

lemma damp_empty (ht : T.Legal .empty) (hn : T.rack = .nil) :
    f.damp r .empty d T = r.read .one .one T.tag
      (fun l t i _ _ ↦ (T.val l t i).coeff 0) := by
  simp [damp, cap_empty law d _ ht hn]

lemma cap_unit : f.cap r (Osc.empty : Osc p L) d c .one = 1 := by
  rw [cap_empty law d c Stamp.legal_one rfl]
  simpa [Stamp.one] using (law.unit (L := L))

lemma damp_unit : f.damp r (Osc.empty : Osc p L) d .one = 1 := by
  simp [damp, cap_unit law]

variable {M' : Osc p L}

lemma cap_union_agree
    (hm : M.Valid) (hn : M'.Valid) (hd : Disjoint M.dom M'.dom)
    (ht : T.Legal M) (hu : U.Legal M')
    {a b : Caps} (h₁ : Caps.Agrees M.dom c a) (h₂ : Caps.Agrees M'.dom c b) :
    f.cap r (M.union M') d c (T.pair U) = f.cap r M d a T * f.cap r M' d b U := by
  have hv := Process.valid f d a hm ht
  have hw := Process.valid f d b hn hu
  refine Eq.trans ?_ (law.tensor hv hw)
  obtain ⟨u, v, h⟩ := f.kernel_union d hm hn hd h₁ h₂
  obtain ⟨u', v', htile⟩ := T.tile_pair U
  obtain ⟨A, ha⟩ := cross_ports u u'
  obtain ⟨B, hb⟩ := cross_ports v v'
  refine (Helpers.iso law (tensor_valid hv hw) A B (.refl _)
    (fun _ _ _ ↦ .rfl) (fun _ ↦ rfl)
    (fun l t ↦ .of_forall fun i y x ↦ ?_)).2
  rw [entries, htile, ha, hb]
  exact h l i y.1 x.1 _ _ (ht.tile_dom hm _ _ _ _ _) (hu.tile_dom hn _ _ _ _ _)

lemma cap_union
    (hm : M.Valid) (hn : M'.Valid) (hd : Disjoint M.dom M'.dom)
    (ht : T.Legal M) (hu : U.Legal M') :
    f.cap r (M.union M') d c (T.pair U) = f.cap r M d c T * f.cap r M' d c U :=
  cap_union_agree law d c hm hn hd ht hu .refl .refl

lemma damp_union
    (hm : M.Valid) (hn : M'.Valid) (hd : Disjoint M.dom M'.dom)
    (ht : T.Legal M) (hu : U.Legal M') :
    f.damp r (M.union M') d (T.pair U) = f.damp r M d T * f.damp r M' d U := by
  simp_rw [damp, Probe.iSup_mul, Probe.mul_iSup]
  apply le_antisymm
  · exact iSup_le fun c ↦ le_iSup₂_of_le c c
      (cap_union law d c hm hn hd ht hu).le
  · exact iSup₂_le fun a b ↦ le_iSup_of_le (Caps.merge M.dom a b)
      (cap_union_agree law d _ hm hn hd ht hu Caps.merge_left
        (Caps.merge_right hd)).ge

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
