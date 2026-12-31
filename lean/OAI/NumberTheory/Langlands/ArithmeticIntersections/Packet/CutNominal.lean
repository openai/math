module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutMove

/-! Nominal action and operations on cuts. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
variable (g : Sym) {a b : Mat}

@[simp] theorem Key.rename_pushBit (i k) :
    rename g (Key.pushBit i k) = Key.pushBit i (rename g k) := rfl

private noncomputable abbrev ren (g : Sym) := (Key.rename g).toEquiv.toEmbedding

private theorem ren_pair (i k) :
    ren g (Key.pushBit i k) = Key.pushBit i (ren g k) := rfl

private theorem ren_add (k l) : ren g (k+l) = ren g k + ren g l :=
  map_add (Key.rename g) ..

namespace Frame

@[simp] theorem smul_single (k : Key) :
    g • single k = single (Key.rename g k) := Frame.ext fun _ => rfl

@[simp] theorem smul_pair (e : Frame a) (f : Frame b) :
    g • e.pair f = (g • e).pair (g • f) := rekey_pair (ren_pair g) ..

@[simp] theorem range_smul (e : Frame a) :
    (g • e).range = Key.rename g '' e.range := range_rekey ..

end Frame

variable {A : Type} [CommRing A] [LinearOrder A] {S : MobilePP A}

namespace Cut

@[simp] theorem smul_le_smul {X Y : Cut S} : g • X ≤ g • Y ↔ X ≤ Y :=
  ⟨fun h => by simpa using smul_mono g⁻¹ h, fun h => smul_mono g h⟩

@[simp] theorem shadow_smul (e : Frame a) (X : Cut S) :
    shadow (g • e) (g • X) = g • shadow e X := by
  rw [smul_def]
  change shadow (e.rekey (ren g)) _ = _
  rw [shadow_rekey, shadow_map]
  rfl

theorem In.smul {X : Cut S} {s} (h : X.In s) :
    (g • X).In (Key.rename g '' s) :=
  (h.map (S.rename g)).rekey (ren g)

@[simp] theorem smul_in {X : Cut S} {s} :
    (g • X).In s ↔ X.In (Key.rename g ⁻¹' s) := by
  constructor
  · intro h
    rw [← inv_smul_smul g X]
    refine (h.smul g⁻¹).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    change Key.rename g (Key.rename g⁻¹ k) ∈ s
    simpa [← Key.rename_mul]
  · intro h
    exact (h.smul g).mono (Set.image_preimage_subset ..)

@[simp] theorem smul_bare {X : Cut S} :
    (g • X).Bare ↔ X.Bare := smul_in g

theorem Bare.smul {X : Cut S} (h : X.Bare) :
    (g • X).Bare := (smul_bare g).mpr h

@[simp] theorem keys_smul (X : Cut S) :
    (g • X).keys = X.keys.map (Key.rename g).toEquiv.toEmbedding := by
  rw [← Finset.coe_inj, Finset.coe_map]
  apply Set.Subset.antisymm
  · exact in_iff.mp (X.in_keys.smul g)
  · exact Set.image_subset_iff.mpr (in_iff.mp ((smul_in g).mp (in_keys _)))

@[simp] protected theorem smul_bot : g • (⊥ : Cut S) = ⊥ := by simp [smul_def]

@[simp] protected theorem smul_axis (s : Finset Key) :
    g • (axis s : Cut S) = axis (s.map (Key.rename g).toEquiv.toEmbedding) := by simp [smul_def]

@[simp] protected theorem smul_unit :
    g • (unit : Cut S) = unit := by
  rw [smul_def, Cut.map_unit, rekey_unit]
  exact map_zero (Key.rename g)

@[simp] protected theorem smul_graph (e : Frame a) (f : Frame b) (u : Mor a b) :
    g • (graph e f u : Cut S) = graph (g • e) (g • f) u := by
  rw [smul_def, Cut.map_graph]
  exact rekey_graph (ren g) (ren_pair g) ..

@[simp] protected theorem smul_axTo (k : Key) :
    g • (axTo k : Cut S) = axTo (Key.rename g k) := by simp [axTo]

@[simp] protected theorem smul_push (u : Idx a → Key) (p : S.pred a) :
    g • push u p = push (Key.rename g ∘ u) (g • p) := by
  rw [smul_def, Cut.map_push, rekey_push]
  rfl

@[simp] protected theorem smul_sup (X Y : Cut S) :
    g • (X ⊔ Y) = (g • X) ⊔ (g • Y) := by
  simp [smul_def]

@[simp] protected theorem smul_inf (X Y : Cut S) :
    g • (X ⊓ Y) = (g • X) ⊓ (g • Y) := by
  simp [smul_def]

@[simp] protected theorem smul_prod (X Y : Cut S) :
    g • (X.prod Y) = (g • X).prod (g • Y) := by
  rw [smul_def, Cut.map_prod]
  exact rekey_prod (ren g) (ren_pair g) ..

@[simp] protected theorem smul_diag (X : Cut S) :
    g • (X.diag) = (g • X).diag := by
  rw [smul_def, Cut.map_diag]
  exact rekey_diag (ren g) (ren_pair g) ..

@[simp] protected theorem smul_seq (R V : Cut S) :
    g • (R ≫ₖ V) = (g • R) ≫ₖ (g • V) := by
  rw [smul_def, Cut.map_seq]
  exact rekey_seq (ren g) (ren_pair g) ..

@[simp] protected theorem smul_image (R X : Cut S) :
    g • (R.image X) = (g • R).image (g • X) := by
  rw [smul_def, Cut.map_image]
  exact rekey_image (ren g) (ren_pair g) ..

@[simp] protected theorem smul_dom (R : Cut S) :
    g • (R.dom) = (g • R).dom := by
  rw [smul_def, Cut.map_dom]
  exact rekey_dom (ren g) (ren_pair g) ..

@[simp] protected theorem smul_ran (R : Cut S) :
    g • (R.ran) = (g • R).ran := by
  rw [smul_def, Cut.map_ran]
  exact rekey_ran (ren g) (ren_pair g) ..

@[simp] protected theorem smul_ker (R : Cut S) :
    g • (R.ker) = (g • R).ker := by
  rw [smul_def, Cut.map_ker]
  exact rekey_ker (ren g) (ren_pair g) ..

@[simp] protected theorem smul_mulVal (R : Cut S) :
    g • (R.mulVal) = (g • R).mulVal := by
  rw [smul_def, Cut.map_mulVal]
  exact rekey_mulVal (ren g) (ren_pair g) ..

@[simp] protected theorem smul_rev (R : Cut S) :
    g • (R.rev) = (g • R).rev := by
  rw [smul_def, Cut.map_rev]
  exact rekey_rev (ren g) (ren_pair g) ..

@[simp] protected theorem smul_add (R V : Cut S) :
    g • (R + V) = (g • R) + (g • V) := by
  rw [smul_def, Cut.map_add]
  exact rekey_add (ren g) (ren_pair g) ..

@[simp] protected theorem smul_neg (R : Cut S) :
    g • (-R) = -(g • R) := by
  rw [smul_def, Cut.map_neg]
  exact rekey_neg (ren g) (ren_pair g) ..

@[simp] protected theorem smul_sub (R V : Cut S) :
    g • (R - V) = (g • R) - (g • V) := by
  rw [smul_def, Cut.map_sub]
  exact rekey_sub (ren g) (ren_pair g) ..

@[simp] protected theorem smul_tensor (X Y : Cut S) :
    g • (X ⊗ᵤ Y) = (g • X) ⊗ᵤ (g • Y) := by
  rw [smul_def, Cut.map_tensor]
  exact rekey_tensor (ren g) (ren_add g) ..

@[simp] protected theorem smul_ident (I : Ivl S) :
    g • (I.ident) = (g • I).ident := by
  simp [Ivl.ident_eq]

@[simp] protected theorem smul_zero (I J : Ivl S) :
    g • (I.zero J) = (g • I).zero (g • J) := by
  simp [Ivl.zero]

@[simp] protected theorem smul_clamp (I : Ivl S) (X : Cut S) :
    g • (I.clamp X) = (g • I).clamp (g • X) := by
  simp [Ivl.clamp]

@[simp] protected theorem smul_rect (I J : Ivl S) (X Y : Cut S) :
    g • (I.rect J X Y) = (g • I).rect (g • J) (g • X) (g • Y) := by
  simp [Ivl.rect, Ivl.tensor_lo]

@[simp] protected theorem smul_corect (I J : Ivl S) (X Y : Cut S) :
    g • (I.corect J X Y) = (g • I).corect (g • J) (g • X) (g • Y) := by
  simp [Ivl.corect]

@[simp] protected theorem smul_wk (I J : Ivl S) (R : Cut S) (K : Ivl S) :
    g • (I.wk J R K) = (g • I).wk (g • J) (g • R) (g • K) := by
  simp [Ivl.wk, Ivl.tensor_lo]

end Cut

namespace Ivl

@[simp] protected theorem smul_ivl (X : Cut S) :
    g • (X.ivl) = (g • X).ivl := by
  apply Ivl.ext <;> simp

@[simp] protected theorem smul_prod (I J : Ivl S) :
    g • (I.prod J) = (g • I).prod (g • J) := by
  apply Ivl.ext <;> simp

@[simp] protected theorem smul_sub (I : Ivl S) (X : Cut S) :
    g • (I.sub X) = (g • I).sub (g • X) := by
  apply Ivl.ext <;> simp

@[simp] protected theorem smul_quot (I : Ivl S) (X : Cut S) :
    g • (I.quot X) = (g • I).quot (g • X) := by
  apply Ivl.ext <;> simp

@[simp] protected theorem smul_tensor (I J : Ivl S) :
    g • (I ⊗ᵥ J) = (g • I) ⊗ᵥ (g • J) := by
  apply Ivl.ext <;> simp [tensor_lo, tensor_hi]

variable {I : Ivl S} {X : Cut S}

@[simp] theorem smul_in {s} : (g • I).In s ↔ I.In (Key.rename g ⁻¹' s) := Cut.smul_in ..

theorem In.smul {s} (h : I.In s) : (g • I).In (Key.rename g '' s) :=
  Cut.In.smul g h

@[simp] theorem smul_bare : (g • I).Bare ↔ I.Bare := Cut.smul_bare ..

theorem Bare.smul (h : I.Bare) : (g • I).Bare := (smul_bare g).mpr h

@[simp] theorem smul_has_smul : (g • I).Has (g • X) ↔ I.Has X := by simp [Has]

theorem Has.smul (h : I.Has X) : (g • I).Has (g • X) :=
  (smul_has_smul g).mpr h

@[simp] theorem rk_smul (I : Ivl S) : (g • I).rk = I.rk := by simp [Ivl.rk]

@[simp] theorem size_smul (I : Ivl S) (X : Cut S) :
    (g • I).size (g • X) = I.size X := by simp [size]

end Ivl
namespace Cut

@[simp] protected theorem smul_put (k : Key) (X : Cut S) :
    g • put k X = put (Key.rename g k) (g • X) := by simp [put]

variable {I J : Ivl S} {R : Cut S}

@[simp] theorem smul_rel : (g • R).Rel (g • I) (g • J) ↔ R.Rel I J := by
  simp only [Rel, ← Ivl.smul_prod, Ivl.smul_has_smul]

theorem Rel.smul (h : R.Rel I J) : (g • R).Rel (g • I) (g • J) :=
  (smul_rel g).mpr h

theorem Hom.smul (h : R.Hom I J) : (g • R).Hom (g • I) (g • J) where
  rel := h.rel.smul g
  dom := by rw [← Cut.smul_dom, h.dom, Ivl.smul_hi]
  mulVal := by rw [← Cut.smul_mulVal, h.mulVal, Ivl.smul_lo]

theorem Iso.smul (h : R.Iso I J) : (g • R).Iso (g • I) (g • J) where
  hom := h.hom.smul g
  rev_hom := by rw [← Cut.smul_rev]; exact h.rev_hom.smul g

@[simp] theorem smul_hom : (g • R).Hom (g • I) (g • J) ↔ R.Hom I J :=
  ⟨fun h => by simpa using h.smul g⁻¹, fun h => h.smul g⟩

@[simp] theorem smul_iso : (g • R).Iso (g • I) (g • J) ↔ R.Iso I J :=
  ⟨fun h => by simpa using h.smul g⁻¹, fun h => h.smul g⟩

@[simp] theorem gap_smul (X Y : Cut S) : (g • X).gap (g • Y) = X.gap Y := by
  simp only [Cut.gap, ← Cut.smul_inf, rk_smul]

variable {P : MobilePP ℝ}

protected theorem dist_smul (X Y : Cut P) : dist (g • X) (g • Y) = dist X Y := by
  change (g • X).gap (g • Y) + (g • Y).gap (g • X) = X.gap Y + Y.gap X
  simp

protected theorem isometry_smul : Isometry (fun X : Cut P => g • X) :=
  Isometry.of_dist_eq (Cut.dist_smul g)
instance : IsIsometricSMul Sym (Cut P) := ⟨fun g => Cut.isometry_smul g⟩

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
