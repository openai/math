module

public import OAI.NumberTheory.Langlands.AG.GLocalization
public import OAI.NumberTheory.Langlands.AG.G.Dev.Retract

/-!
# Frobenius scaling of the boundary and cycles

An abstract calculation, isolating remaining geometric inputs.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.G.Dev

variable {k : Type} [Field k] {X : Space k} {i : ℤ} {x : X.Pt} {M N P : QC X}

open SimpleStalk

local notation "q" => ringChar k

/-- Boundary representatives. -/
class BeadBoundary (k : Type) [Field k] [SkyAPI k] : Prop where
  boundary {X : Space k} [QP X] {i : ℤ} {x : X.Pt} (hx : iDim x = i) (u : (stalk x)ˣ) :
    bead i x u ∈ boundaries X i

/-- Frobenius inputs at one scheme. -/
structure Ember (F : QC X ⥤ QC X) : Prop where
  left : PreservesFiniteLimits F
  right : PreservesFiniteColimits F
  coh {s : Set X.Pt} {M : QC X} : M.CohOn s → (F.obj M).CohOn s
  action {s : Set X.Pt} {M : QC X} : M.CohOn s → fr s (cl s M) = cl _ (F.obj M)
  restrict (x : X.Pt) :
    ∃ f : stalk x →+* stalk x, (∀ a, f a = a^q) ∧
      Nonempty (F ⋙ St x ≅ St x ⋙ ModuleCat.restrictScalars f)
  size (x : X.Pt) {M : QC X} (h : M.stalkLength x = 1) :
    Nonempty (At x (F.obj M) ≅ copies _ (q ^ (iDim x).toNat))

variable {F : QC X ⥤ QC X}

namespace Ember

variable [FTSep X] [GBasic k]

lemma index (h : Ember F) {s : Set X.Pt} (a : M ⟶ N) (ha : K0.IsSmall (QC.CohOn s) a) :
    fr s (K0.index _ a) = K0.index _ (F.map a) := by
  have := h.left
  have := h.right
  rw [K0.index_eq, K0.index_eq, map_sub]
  change fr s (cl _ _) - fr s (cl _ _) = _
  rw [h.action ha.coker, h.action ha.ker,
    cl_iso _ (PreservesKernel.iso F a), cl_iso _ (PreservesCokernel.iso F a)]

variable [GLengthAPI k] [SkyAPI k]

lemma scale (h : Ember F) (hm : Focus i x M) (u : (stalk x)ˣ) :
    fr _ (dscale i M (u^q)) = dscale i (F.obj M) u := by
  obtain ⟨S,a,b,hs,ha,hb,w⟩ := span hm hm (SimpleStalk.scale _ (u^q))
  unfold dscale
  rw [delta_span hm hm _ hs _ _ ha w, map_sub, h.index _ (small hs hm a ha),
    h.index _ (small hs hm b hb)]
  obtain ⟨f,hf,⟨e⟩⟩ := h.restrict x
  let g (T : QC X) : At x (F.obj T) ≅ (ModuleCat.restrictScalars f).obj (At x T) := e.app T
  have nat (l : S ⟶ M) : (St x).map (F.map l) ≫ (g M).hom =
      (g S).hom ≫ (ModuleCat.restrictScalars f).map ((St x).map l) :=
    e.hom.naturality l
  symm
  apply delta_span (h.coh hm) (h.coh hm) _ (h.coh hs)
  · rw [((g M).eq_comp_inv).mpr (nat a)]
    infer_instance
  · rw [← cancel_mono (g M).hom, nat b, Category.assoc, scale_nat,
      ← Category.assoc, nat a, ← restrict_scale f u (u^q) (hf u),
      Functor.mapIso_hom, Category.assoc, ← Functor.map_comp, w]

omit [FTSep X] [GBasic k] [GLengthAPI k] [SkyAPI k] in
private lemma size_weight (hx : iDim x = i) :
    ((q ^ (iDim x).toNat : ℕ) : ℚ) = weight k i := by
  rw [weight, ← hx, Nat.cast_pow,
    ← zpow_natCast, Int.toNat_of_nonneg (iDim_nonneg x)]

lemma bead_scale [Fact (q).Prime] (h : Ember F) (hx : iDim x = i) (u : (stalk x)ˣ) :
    fr _ (bead i x u) = weight k (i-1) • bead i x u := by
  have p := pearl_point hx
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : (q).Prime).ne_zero
  apply smul_right_injective _ hq
  have eq : (q : ℚ) * weight k (i - 1) = weight k i := by
    rw [weight, zpow_sub₀ hq, zpow_one, mul_div_cancel₀ _ hq]
    rfl
  dsimp only
  rw [smul_smul, eq, ← size_weight hx, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    ← map_nsmul, ← bead_pow hx, bead,
    h.scale p.focus, dscale_copies hx (h.coh p.focus) (h.size _ p.length).some]

omit [GBasic k] [SkyAPI k] in
lemma cycle_focus (hx : iDim x = i) (hm : Focus i x M) :
    cycle X i (cl _ M) = M.qLength x • Cy.gen x := by
  have h := rein hx hm
  rw [cycle_cl h]
  ext y
  by_cases e : y = x
  · simp [e,h.cycle_apply hx]
  · rw [Finsupp.smul_apply, Cy.gen_of_ne e, smul_zero]
    by_contra ne
    obtain ⟨hy,hd⟩ := (h.cycle_support y).mp (Finsupp.mem_support_iff.mpr ne)
    have : iDim y ≤ i-1 := (hm.support hy).resolve_left e
    omega

omit [GBasic k] [SkyAPI k] in
lemma cycle_thin (h : Ember F) (hm : Thin i M) :
    cycle X i (fr _ (cl _ M)) = weight k i • cycle X i (cl _ M) := by
  rw [h.action hm.high]
  rcases hm.cases with l|⟨y,p⟩
  · rw [cycle_cl hm.high, cycle_cl (h.coh hm.high), l.cycle_zero, (h.coh l).cycle_zero, smul_zero]
  · have size : (F.obj M).stalkLength y = (q ^ (iDim y).toNat : ℕ) :=
      (h.size y p.length).some.toLinearEquiv.length_eq.trans (length_copies _ _)
    rw [cycle_focus p.dim p.focus, cycle_focus p.dim (h.coh p.focus)]
    simp only [QC.qLength, size, ENat.toNat_natCast, p.length, ENat.toNat_one, Nat.cast_one,
      one_smul, size_weight p.dim]

lemma cycles (h : Ember F) (z : filt X i) :
    cycle X i (fr _ z) = weight k i • cycle X i z := by
  obtain ⟨z,rfl⟩ := thin_dev.2 z
  induction z using K0.induction with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | smul r a ha => simp only [map_smul,ha]; rw [smul_comm]
  | cl M hm => rw [K0.incl_cl thin_le hm]; exact h.cycle_thin hm

end Ember

theorem localization (k : Type) [Field k] [Fact (ringChar k).Prime]
    [GBasic k] [GLengthAPI k] [SkyAPI k] [BeadBoundary k]
    (he : ∀ (X : Space k) [QP X], ∃ F : QC X ⥤ QC X, Ember F) :
    GLocalization k where
  toGLengthExact := exactAPI k
  cycle_fr X _ i z := (he X).choose_spec.cycles z
  ker_boundary X _ i w hw := by
    obtain ⟨r,hr⟩ := extend (i := i) (Submodule.span ℚ (boundaries X i)).mkQ
      (fun _ hd u => Submodule.Quotient.mk_eq_zero _ |>.mpr
        (Submodule.subset_span (BeadBoundary.boundary hd u)))
    exact (Submodule.Quotient.mk_eq_zero _).mp ((LinearMap.congr_fun hr.symm w).trans (by simp [hw]))
  ker_eigen X _ i w hw := by
    obtain ⟨F,h⟩ := he X
    obtain ⟨r,hr⟩ := extend (X := X) (i := i) (fr _ - weight k (i-1) • LinearMap.id)
      (fun _ hd u => sub_eq_zero.mpr (h.bead_scale hd u))
    exact sub_eq_zero.mp ((LinearMap.congr_fun hr.symm w).trans (by simp [hw]))

end OAI.NumberTheory.Langlands.AG.G.Dev
