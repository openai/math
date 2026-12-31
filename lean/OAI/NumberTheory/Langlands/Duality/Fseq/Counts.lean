module

public import OAI.NumberTheory.Langlands.Duality.Fseq.StSeq
public import OAI.NumberTheory.Langlands.PeriodOps
public import OAI.NumberTheory.Langlands.LocalConditions

/-!
# Local dimensions e and f; lower bound for st from the dual φ-fixed space
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality.Fseq

open ArithmeticGeometry.Langlands

open DFun Function Module

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G]
variable (i : G →* Gp p) (X Y : FRep ℚ_[p] G)

/-- Finiteness and Fil-lifting in the de Rham case. -/
structure Good : Prop where
  dR : FiniteDimensional ℚ_[p] (X.DdR i)
  lift : Surjective (D X (q i))

def t : ℕ := finrank ℚ_[p] (X.periods (T i))

variable {i X Y}

namespace Good

variable (g : Good i X)
include g

theorem finT : FiniteDimensional ℚ_[p] (X.periods (T i)) := by
  have := g.dR
  exact FiniteDimensional.of_surjective _ g.lift

theorem st : FiniteDimensional ℚ_[p] (X.DSt i) := by
  have := g.dR
  exact FiniteDimensional.of_injective (D X (inclS i)) (D_injective X _ (BSt.injective p))

theorem cris : FiniteDimensional ℚ_[p] (X.DCris i) := by
  have := g.dR
  exact FiniteDimensional.of_injective (D X (inclC i)) (D_injective X _ (BCris.injective p))

theorem be : FiniteDimensional ℚ_[p] (X.periods (Be.rep i)) := by
  have := g.cris
  exact FiniteDimensional.of_injective (D X (inclE i)) (D_injective X _ (inclE_inj i))

variable [TopologicalSpace G] (ci : Continuous i) (hX : X.IsContinuous)
include ci hX

theorem e :
    finrank ℚ_[p] (X.pCondition i .e) + finrank ℚ_[p] (X.periods (Be.rep i)) =
      t i X + X.h0 := by
  have := g.finT
  have := g.be
  have h := (e_res i ci).count hX
  rw [Resolution.target_top X (e_surj i), finrank_top] at h
  exact h

theorem f :
    finrank ℚ_[p] (X.pCondition i .f) = X.h0 + t i X := by
  have := g.finT
  have := g.cris
  let iso := pairIso (BCris.rep i) (T i) X
  have := iso.symm.finiteDimensional
  have h := (f_res i ci).count hX
  rw [Resolution.target_top X (f_surj i), finrank_top, iso.finrank_eq, finrank_prod] at h
  rw [add_assoc, add_comm (finrank _ (X.periods (T i))), add_comm (finrank _ (X.periods (BCris.rep i))),
    Nat.add_right_cancel_iff] at h
  exact h

end Good

variable (i X Y)

/-- Pairing equations needed, in terms of the induced operators on Dst.
Only a lower bound, so nondegeneracy on one side suffices. -/
def StPair : Prop :=
  ∃ b : X.DSt i →ₗ[ℚ_[p]] Y.DSt i →ₗ[ℚ_[p]] ℚ_[p],
    Injective b.flip ∧
    (∀ x y, b ((p : ℚ_[p]) • D X (φS i) x) (D Y (φS i) y) = b x y) ∧
    ∀ x y, b (D X (mon i) x) y = -b x (D Y (mon i) y)

private theorem image_fixed (z) : let y := D Y (up i) (D Y (inclE i) z)
    D Y (φS i) y = y ∧ D Y (mon i) y = 0 := by
  constructor
  · apply Subtype.ext
    rw [D_val, D_val, D_val]
    generalize z.val = w
    induction w using PT.induction_on with
    | zero => simp
    | add _ _ h j => simp only [map_add, h, j]
    | tmul x a =>
      rw [right_tmul, right_tmul, right_tmul]
      have h : φC i (inclE i a) = inclE i a := Be.phi_val _
      exact congrArg (PT.tmul _ _ x) ((phi_up i _).trans (congrArg (up i) h))
  · exact (D_exact Y _ _ (up_inj i) (up_exact i) _).mpr ⟨_, rfl⟩

def proj1 : (big i).IntertwiningMap (BSt.rep i) :=
  (Representation.IntertwiningMap.fst _ _ _).comp (.fst _ _ _)

def proj2 : (big i).IntertwiningMap (BSt.rep i) :=
  (Representation.IntertwiningMap.snd _ _ _).comp (.fst _ _ _)

theorem tail_apply (w) :
    D X (tailMap i) w =
      D X (mon i) (D X (proj1 i) w) -
      ((p : ℚ_[p]) • D X (φS i) (D X (proj2 i) w) - D X (proj2 i) w) := by
  apply Subtype.ext
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, D_val]
  generalize w.val = v
  induction v using PT.induction_on with
  | zero => simp
  | add _ _ h j =>
    simp only [map_add, h, j, smul_add]
    abel
  | tmul x a =>
    simp only [right_tmul, ← map_smul (PT.tmul ℚ_[p] ℚ_[p] x), ← map_sub (PT.tmul ℚ_[p] ℚ_[p] x)]
    rfl

omit [PeriodRings] [PeriodRingFacts] in
private theorem rank_bound {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    (M : Submodule k B) (f : A →ₗ[k] Module.Dual k B) (hi : Injective f)
    (h : ∀ x, ∀ y ∈ M, f x y = 0) :
    finrank k M + finrank k A ≤ finrank k B := by
  let l := f.codRestrict M.dualAnnihilator (fun x => (Submodule.mem_dualAnnihilator _).mpr (h x))
  have hl : Injective l := fun _ _ e => hi (congrArg Subtype.val e)
  rw [← Subspace.finrank_add_finrank_dualAnnihilator_eq M]
  gcongr
  exact LinearMap.finrank_le_finrank_of_injective hl

variable {i X Y}

theorem tail_rank [FiniteDimensional ℚ_[p] (X.DSt i)] (h : StPair i X Y) :
    finrank ℚ_[p] (D X (tailMap i)).range + finrank ℚ_[p] (Y.periods (Be.rep i)) ≤
      finrank ℚ_[p] (X.DSt i) := by
  obtain ⟨b, bi, bφ, bN⟩ := h
  refine rank_bound _ (b.flip ∘ₗ D Y (up i) ∘ₗ D Y (inclE i)) (bi.comp
    ((D_injective Y _ (up_inj i)).comp (D_injective Y _ (inclE_inj i)))) ?_
  rintro z _ ⟨w, rfl⟩
  let y := D Y (up i) (D Y (inclE i) z)
  change b (D X (tailMap i) w) y = 0
  obtain ⟨yf, yn⟩ := image_fixed i Y z

  have hf := bφ (D X (proj2 i) w) y
  rw [yf] at hf
  rw [tail_apply, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, bN, yn,
    map_zero, neg_zero, hf, sub_self, sub_self]

theorem Good.st_ge [TopologicalSpace G] (g : Good i X) (ci : Continuous i) (hX : X.IsContinuous)
    (h : StPair i X Y) :
    X.h0 + t i X + finrank ℚ_[p] (Y.periods (Be.rep i)) ≤
      finrank ℚ_[p] (X.trivialized (BSt.rep i) 1) := by
  have := g.st
  have := g.finT
  let e := pairIso (BSt.rep i) (BSt.rep i) X
  let d := pairIso ((BSt.rep i).prod (BSt.rep i)) (T i) X
  have := e.symm.finiteDimensional
  have : FiniteDimensional ℚ_[p] (X.periods (big i)) := d.symm.finiteDimensional
  have hs := (s_res i ci).count hX
  rw [Resolution.target_ker X _ (st_exact i)] at hs
  have hr := tail_rank h
  have hn := LinearMap.finrank_range_add_finrank_ker
    (K := ℚ_[p]) (V := X.periods (big i)) (V₂ := X.DSt i) (D X (tailMap i))
  unfold t
  rw [d.finrank_eq, finrank_prod, e.finrank_eq, finrank_prod] at hn
  have combine {z d k a r y t : ℕ}
      (hc : z + d = k + a) (hr : r + y ≤ d) (hn : r + k = d + d + t) : a+t+y ≤ z := by omega
  exact combine hs hr hn

variable (i X)

private theorem F_apply (z) :
    (D X (F i) z).val = PT.crisPhi p ℚ_[p] X z.val - z.val := by
  rw [D_val]
  generalize z.val = v
  induction v using PT.induction_on with
  | zero => simp
  | add _ _ h j => rw [map_add, map_add, h, j]; abel
  | tmul x a =>
    rw [right_tmul, PT.crisPhi_tmul, ← map_sub]
    rfl

theorem be_dim :
    finrank ℚ_[p] (X.periods (Be.rep i)) = finrank ℚ_[p] (X.DCrisFixed i) := by
  rw [← LinearMap.finrank_range_of_inj (D_injective X _ (inclE_inj i)),
    ← (D_exact X _ _ (inclE_inj i) (inclE_exact i)).linearMap_ker_eq]
  have le : X.DCrisFixed i ≤ X.periods (BCris.rep i) := inf_le_left
  have h : (D X (F i)).ker = (X.DCrisFixed i).comap (X.periods (BCris.rep i)).subtype := by
    ext z
    rw [LinearMap.mem_ker, Subtype.ext_iff, F_apply, Submodule.mem_comap,
      FRep.mem_DCrisFixed]
    exact sub_eq_zero.trans (and_iff_right z.prop).symm
  rw [h]
  exact (Submodule.comapSubtypeEquivOfLe le).finrank_eq

theorem q_zero_fil (z) :
    right X (q i).toLinearMap z = 0 ↔ z ∈ PT.fil p ℚ_[p] X 0 :=
  right_exact X (BdR.fil p 0).subtype (BdR.fil p 0).mkQ
    (LinearMap.exact_subtype_mkQ _) z

theorem surjective_Dq
    (h : ∀ z, (∀ g, X.diag (BdR.rep i) g z - z ∈ PT.fil p ℚ_[p] X 0) →
      ∃ y ∈ X.DdR i, z - y ∈ PT.fil p ℚ_[p] X 0) :
    Surjective (D X (q i)) := by
  intro w
  obtain ⟨z, hz⟩ := right_surj X (q i).toLinearMap (q_surj i) w.val
  have hg g : X.diag (BdR.rep i) g z - z ∈ PT.fil p ℚ_[p] X 0 := by
    rw [← q_zero_fil i X, map_sub, right_diag, hz, w.prop g, sub_self]
  obtain ⟨y, hy, he⟩ := h z hg
  rw [← q_zero_fil i X, map_sub, hz, sub_eq_zero] at he
  exact ⟨⟨y, hy⟩, Subtype.ext he.symm⟩

variable {i X}

theorem Good.t_eq (g : Good i X) :
    t i X + finrank ℚ_[p] (X.DdRFil i 0) = finrank ℚ_[p] (X.DdR i) := by
  have := g.dR
  have h : (D X (q i)).ker = (X.DdRFil i 0).comap (X.DdR i).subtype := by
    ext z
    rw [LinearMap.mem_ker, Subtype.ext_iff, D_val, Submodule.mem_comap,
      FRep.DdRFil, Submodule.mem_inf]
    exact (q_zero_fil i X _).trans (and_iff_right z.prop).symm
  have le : X.DdRFil i 0 ≤ X.DdR i := inf_le_left
  have hn := LinearMap.finrank_range_add_finrank_ker
    (K := ℚ_[p]) (V := X.DdR i) (V₂ := X.periods (T i)) (D X (q i))
  rw [h, (Submodule.comapSubtypeEquivOfLe le).finrank_eq,
    LinearMap.range_eq_top.mpr g.lift, finrank_top] at hn
  exact hn

end OAI.NumberTheory.Langlands.Duality.Fseq
