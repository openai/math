module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DiskTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open BSD.Common BSD.Common.Hodge P3

namespace P4.Disk

variable {p : Nat.Primes}

namespace Mer

/-- Twisted action of the Weil group on meromorphic coefficients. -/
def weil (σ : WeilGroup p) : Mer p →+* Mer p :=
  (gal (WeilGroup.gal σ)).comp (phi p (-σ.deg))

variable (σ : WeilGroup p)

lemma weil_of (a : AInf p) : weil σ (of p a) = of p (σ.hat a) := by
  rw [weil, RingHom.comp_apply, phi_of, gal_of, WeilGroup.hat_apply]

lemma weil_algebraMap (a : ℤ_[p]) :
    weil σ (algebraMap _ _ a) = algebraMap _ _ a := by
  change weil σ (of p (algebraMap _ _ a)) = _
  rw [weil_of, WeilGroup.hat_algebraMap]
  rfl

lemma weil_one : weil (1 : WeilGroup p) = RingHom.id _ :=
  ringHom_ext fun _ => by simp only [weil_of, WeilGroup.hat_one, RingAut.one_apply]; rfl

lemma weil_mul (τ : WeilGroup p) : weil (σ * τ) = (weil σ).comp (weil τ) :=
  ringHom_ext fun _ => by
    rw [RingHom.comp_apply, weil_of, weil_of, weil_of, WeilGroup.hat_mul, RingAut.mul_apply]

end Mer

lemma Dir.Covers.align {h : EdgeProfile p} {o : Dir} {i j : ℤ} (hc : o.Covers h i j)
    (σ : WeilGroup p) : o.Covers (h.align σ) i (j+σ.deg) := by
  intro d md
  rw [← EdgeProfile.height_pos, EdgeProfile.height_align] at md
  rw [EdgeProfile.height_align, show j+σ.deg-d = j-(d-σ.deg) by omega]
  exact hc _ (h.height_pos.mp md)

end P4.Disk

namespace P3.EdgeProfile

open P4.Disk

variable {p : Nat.Primes} (h : EdgeProfile p) (σ : WeilGroup p)

lemma align_xMer (a : Mer p) :
    h.alignEquivL σ (h.xMer a) = (h.align σ).xMer a := by
  suffices (h.alignEquivL σ).toAlgHom.toRingHom.comp h.xMer = (h.align σ).xMer
    from RingHom.congr_fun this a
  refine Mer.ringHom_ext fun b => ?_
  change h.alignEquivL σ (h.xMer _) = _
  rw [xMer_of, xMer_of, alignEquivL_toLaurent, alignEquiv_x]

lemma align_yMer (a : Mer p) :
    h.alignEquivL σ (h.yMer a) = (h.align σ).yMer (Mer.weil σ⁻¹ a) := by
  suffices (h.alignEquivL σ).toAlgHom.toRingHom.comp h.yMer =
      (h.align σ).yMer.comp (Mer.weil σ⁻¹) from RingHom.congr_fun this a
  refine Mer.ringHom_ext fun b => ?_
  change h.alignEquivL σ (h.yMer _) = _
  rw [RingHom.comp_apply, Mer.weil_of, yMer_of, yMer_of,
    alignEquivL_toLaurent, alignEquiv_y, WeilGroup.hat_inv, WeilGroup.hat_inv_apply]

end P3.EdgeProfile

namespace P4.MatRep

open Disk

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : LocalRep p ι) (h : EdgeProfile p) (σ : WeilGroup p)

/-- Action with coefficient twist on the frame. -/
def weilFrame (σ : WeilGroup p) (C : MIso ι ι (Mer p)) : MIso ι ι (Mer p) :=
  (X.actIso (WeilGroup.gal σ)).map (algebraMap ℤ_[p] (Mer p)) * C.map (Mer.weil σ)

lemma IsFrame.weil {X : LocalRep p ι} {j : ℤ} {C : MIso ι ι (Mer p)}
    (hC : X.IsFrame j C) (σ : WeilGroup p) :
    X.IsFrame (j - σ.deg) (X.weilFrame σ C) :=
  (hC.phi _).gal _

lemma IsFrame.weil_inv {X : LocalRep p ι} {j : ℤ} {C : MIso ι ι (Mer p)}
    (hC : X.IsFrame j C) (σ : WeilGroup p) :
    X.IsFrame (j + σ.deg) (X.weilFrame σ⁻¹ C) := by
  simpa only [WeilGroup.deg_inv, sub_neg_eq_add] using hC.weil σ⁻¹

lemma align_maskAct :
    (X.maskAct h).map (h.alignEquivL σ) =
      X.maskAct (h.align σ) * (X.actIso (WeilGroup.gal σ⁻¹)).map (algebraMap ℤ_[p] (h.align σ).Laurent) := by
  let CM := C(WeilGroup p, ℤ_[p])
  let A := X.act (WeilGroup.gal σ⁻¹)
  let M : Matrix ι ι CM := A.map (algebraMap ℤ_[p] CM)
  have c : M.map (h.align σ).maskCont = A.map (algebraMap _ _) :=
    Matrix.ext fun i j => (h.align σ).maskCont.commutes (A i j)
  apply MIso.ext
  rw [MIso.val_map, val_maskAct, MIso.val_mul, val_maskAct, MIso.val_map, val_actIso,
    ← c, ← Matrix.map_mul]
  refine Matrix.ext fun i j => h.align_maskCont _ _ _ ?_
  intro g _
  let f := ContinuousMap.evalAlgHom ℤ_[p] ℤ_[p] (g*σ)
  change ((X.contAct .toX * M).map f) i j = _
  rw [Matrix.map_mul]
  change (X.act (WeilGroup.gal (g*σ)) * X.act (WeilGroup.gal σ⁻¹)) i j =
    X.act (WeilGroup.gal g) i j
  rw [← map_mul, ← map_mul, mul_inv_cancel_right]

lemma align_transport (B C : MIso ι ι (Mer p)) :
    (X.transport h B C).map (h.alignEquivL σ) =
      X.transport (h.align σ) B (X.weilFrame σ⁻¹ C) := by
  have x : (B.map h.xMer).map (h.alignEquivL σ) = B.map (h.align σ).xMer :=
    MIso.ext (Matrix.ext fun _ _ => h.align_xMer ..)
  have y : (C.map h.yMer).map (h.alignEquivL σ) =
      (C.map (Mer.weil σ⁻¹)).map (h.align σ).yMer :=
    MIso.ext (Matrix.ext fun _ _ => h.align_yMer ..)
  have z (A : MIso ι ι ℤ_[p]) :
      (A.map (algebraMap ℤ_[p] (Mer p))).map (h.align σ).yMer = A.map (algebraMap _ _) :=
    MIso.ext (Matrix.ext fun _ _ => (h.align σ).yMer_algebraMap ..)
  simp only [transport, MIso.map_mul, MIso.map_symm, x, y, align_maskAct, weilFrame, z,
    MIso.mul_assoc]

lemma isClear_align {o : Dir} {B C : MIso ι ι (Mer p)} {w : h.R} {T : Matrix ι ι h.R} :
    X.IsClear (h.align σ) o B (X.weilFrame σ⁻¹ C) (h.alignEquiv σ w) (T.map (h.alignEquiv σ)) ↔
    X.IsClear h o B C w T := by
  rw [IsClear, IsClear, ← align_transport, ← Dir.map_mat]
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    ← h.alignEquivL_toLaurent σ, ← map_mul, (h.alignEquivL σ).injective.eq_iff]

lemma singleBound_of_inertia (c : ℝ)
    (h0 : ∀ (k : EdgeProfile p) (o : Dir) {i j : ℤ} {B C : MIso ι ι (Mer p)} {m : ℕ},
      X.DRWeights 0 m → X.IsFrame i B → X.IsFrame j C →
      o.Covers k i j → k.OnDegree 0 →
      ∀ r : ℚ≥0, (c * k.height 0 < r ∨ X.IsCris) →
      ∃ T, X.IsClear k o B C (k.x (AInf.zPow p r)) T) :
    X.SingleBound c := by
  intro h o i j d B C m hw hB hC hc hd r hr
  obtain ⟨σ,e⟩ := WeilGroup.deg_surjective (p := p) (-d)
  obtain ⟨T,ht⟩ := h0 _ _ hw hB (hC.weil_inv σ) (hc.align σ) (hd.align e) r (by
    rwa [EdgeProfile.height_align, e, sub_neg_eq_add, zero_add])
  refine ⟨T.map (h.alignEquiv σ).symm, (X.isClear_align h σ).mp ?_⟩
  have ht' : (T.map (h.alignEquiv σ).symm).map (h.alignEquiv σ) = T :=
    Matrix.ext fun _ _ => (h.alignEquiv σ).apply_symm_apply _
  rwa [ht', EdgeProfile.alignEquiv_x]

open TopologicalSpace

/-- For the pole estimate it suffices to work on profiles with all labels
on a single branch. In the crystalline case we use one branch. -/
lemma exists_singleBound_of_branch {J : Type*} [Finite J]
    (tag : WeilGroup p → J) (ht : IsLocallyConstant tag) :
    ∃ C : ℝ, 0 ≤ C ∧ ((∀ g, tag g = tag 1) → C = 1) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : LocalRep p ι),
    (∀ (k : EdgeProfile p) (o : Dir) {i j : ℤ} {B C : MIso ι ι (Mer p)} {m : ℕ},
      X.DRWeights 0 m → X.IsFrame i B → X.IsFrame j C →
      o.Covers k i j → k.OnDegree 0 →
      (X.IsCris ∨ ∃ t, ∀ g ∈ k.support, tag g = t) →
      ∀ r : ℚ≥0, (k.height 0 < r ∨ X.IsCris) →
      ∃ T, X.IsClear k o B C (k.x (AInf.zPow p r)) T) →
      X.SingleBound C := by
  by_cases one : ∀ g, tag g = tag 1
  · refine ⟨1, zero_le_one, fun _ => rfl, fun X h0 => X.singleBound_of_inertia 1 ?_⟩
    intro k o i j B C m hw hB hC hc hd r hr
    exact h0 _ _ hw hB hC hc hd (.inr ⟨_, fun g _ => one g⟩) r (by rwa [one_mul] at hr)
  let V (t : J) : Clopens (WeilGroup p) := ⟨_,ht.isClopen_fiber t⟩
  choose c pos e using fun t => EdgeProfile.canExtend_inertia (V t)
  obtain ⟨D,hD⟩ := (Set.finite_range c).bddAbove
  have posD := (pos (tag 1)).le.trans (hD (Set.mem_range_self _))
  refine ⟨D+1, add_nonneg posD zero_le_one, fun h => (one h).elim, fun X h0 => X.singleBound_of_inertia _ ?_⟩
  intro h o i j B C m hw hB hC hc hd r hr
  by_cases cr : X.IsCris
  · exact h0 _ _ hw hB hC hc hd (.inl cr) r (.inr cr)
  rw [add_mul, one_mul] at hr
  have posH := h.height_nonneg 0
  obtain ⟨s,u,hs,hu,rfl⟩ := EdgeProfile.nnrat_split (mul_nonneg posD posH) posH (hr.resolve_right cr)
  change Matrix.Descends _ h.toLaurent.toRingHom
  apply Matrix.Descends.of_entry
  intro a b
  have := Fintype.ofFinite J
  rw [Matrix.smul_apply, smul_eq_mul, AInf.zPow_add, map_mul, map_mul, mul_assoc]
  refine h.integralL_cover Finset.univ V (fun g _ => ⟨tag g, Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ ne _ _ mi mj => ne (Eq.trans (Eq.symm mi) mj)) _ ?_ _ ?_
  · intro t _
    exact e t _ hd _ ((mul_le_mul_of_nonneg_right (hD (Set.mem_range_self t)) posH).trans_lt hs)
  intro t _
  have le := h.restrict_le (V t)
  obtain ⟨T,H⟩ := h0 _ _ hw hB hC (hc.mono le) (hd.mono le)
    (.inr ⟨t, by rw [EdgeProfile.support_restrict]; exact fun _ m => m.1⟩) u
    (.inl ((EdgeProfile.height_mono le 0).trans_lt hu))
  rw [map_mul, EdgeProfile.resL_toLaurent, EdgeProfile.res_x]
  refine ⟨T a b, ?_⟩
  have eq := H.map
  rw [← resL_transport X h _ B C le, ← Dir.map_mat] at eq
  exact congrArg (· a b) eq

end P4.MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
