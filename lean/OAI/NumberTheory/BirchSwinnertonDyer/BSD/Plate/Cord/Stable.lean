module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops

/-!
# Cord stability and exact sequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Function

variable {G H : Mesh} {X Y Z : Cord G}

/-! ## Stable subspaces -/

theorem stable_of_map {p : ∀ v, Submodule ℚ (X v)}
    (h : ∀ {v w} (e : G.E v w),
      ((p v).baseChange ℂ).map (X.fly e).toLinearMap = (p w).baseChange ℂ) :
    X.Stable p where
  mem e x := by rw [← h e, Submodule.map_equiv_eq_comap_symm]; simp

theorem Stable.comap {p f} (hp : Y.Stable p) (hf : X.Hom Y f) :
    X.Stable (fun v => (p v).comap (f v)) where
  mem _ _ := by simp [BC.bc_comap, hf.comm, hp.mem]

theorem Stable.map {p f} (hp : X.Stable p) (hf : X.Hom Y f) :
    Y.Stable (fun v => (p v).map (f v)) := by
  apply stable_of_map
  intro v w e
  rw [BC.bc_map, BC.bc_map, ← hp.map_fly e, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun x => (hf.comm e x).symm

theorem stable_bot (X : Cord G) : X.Stable (fun _ => ⊥) where
  mem _ _ := by simp

theorem stable_top (X : Cord G) : X.Stable (fun _ => ⊤) where
  mem _ _ := by simp

theorem Hom.ker {f} (hf : X.Hom Y f) : X.Stable (fun v => (f v).ker) :=
  (stable_bot Y).comap hf

theorem Hom.range {f} (hf : X.Hom Y f) : Y.Stable (fun v => (f v).range) := by
  simp only [LinearMap.range_eq_map]
  exact (stable_top X).map hf

theorem Stable.inf {p q} (hp : X.Stable p) (hq : X.Stable q) :
    X.Stable (fun v => p v ⊓ q v) where
  mem _ _ := by simp [BC.bc_inf, hp.mem, hq.mem]

theorem Stable.sup {p q} (hp : X.Stable p) (hq : X.Stable q) :
    X.Stable (fun v => p v ⊔ q v) :=
  stable_of_map (by simp [BC.bc_sup, Submodule.map_sup, hp.map_fly, hq.map_fly])

theorem stable_iInf {ι : Sort*} {p : ι → ∀ v, Submodule ℚ (X v)}
    (hp : ∀ i, X.Stable (p i)) : X.Stable (fun v => ⨅ i, p i v) where
  mem e _ := by simp [BC.bc_iInf, fun i => (hp i).mem e]

theorem stable_iSup {ι : Sort*} {p : ι → ∀ v, Submodule ℚ (X v)}
    (hp : ∀ i, X.Stable (p i)) : X.Stable (fun v => ⨆ i, p i v) :=
  stable_of_map fun e => by simp [BC.bc_iSup, Submodule.map_iSup, fun i => (hp i).map_fly e]

theorem Stable.twist {p} (hp : X.Stable p) (n) : (X.twist n).Stable p where
  mem _ _ := by rw [twist_fly, Submodule.smul_mem_iff _ (zpow_ne_zero _ (Units.ne_zero _)), hp.mem]

theorem Stable.restrict {p} (hp : X.Stable p) (m : H.Map G) :
    (X.restrict m).Stable (fun v => p (m.vert v)) where
  mem e := hp.mem (m.edge e)

theorem Stable.prod {p q} (hp : X.Stable p) (hq : Y.Stable q) :
    (X.prod Y).Stable (fun v => (p v).prod (q v)) where
  mem {v w} e x := by
    rw [BC.mem_bc_prod, BC.mem_bc_prod]
    exact and_congr
      ((iff_of_eq (congrArg (· ∈ (p w).baseChange ℂ) ((hom_fst X Y).comm e x))).trans (hp.mem e _))
      ((iff_of_eq (congrArg (· ∈ (q w).baseChange ℂ) ((hom_snd X Y).comm e x))).trans (hq.mem e _))

theorem stable_pi {ι : Type} [Finite ι] (W : ι → Cord G)
    {p : ∀ i v, Submodule ℚ (W i v)} (hp : ∀ i, (W i).Stable (p i)) (s : Set ι) :
    (pi W).Stable (fun v => Submodule.pi s (fun i => p i v)) where
  mem {v w} e x := by
    rw [BC.mem_bc_pi, BC.mem_bc_pi]
    exact forall₂_congr fun i _ =>
      (iff_of_eq (congrArg (· ∈ (p i w).baseChange ℂ) ((hom_proj W i).comm e x))).trans
        ((hp i).mem e _)

theorem Stable.subtype {p} (hp : X.Stable p) :
    (X.sub p hp).Hom X (fun v => (p v).subtype) where
  comm _ _ := by simp [← BC.subspace_apply, sub]

theorem Stable.mkQ {p} (hp : X.Stable p) :
    X.Hom (X.quot p hp) (fun v => (p v).mkQ) where
  comm _ _ := by simp [← quotient_mk, quot]

theorem Hom.codRestrict {f p} (hf : X.Hom Y f) (hp : Y.Stable p)
    (h : ∀ v x, f v x ∈ p v) :
    X.Hom (Y.sub p hp) (fun v => (f v).codRestrict (p v) (h v)) := by
  apply hp.subtype.of_injective (fun _ => Subtype.val_injective)
  exact hf

theorem Hom.liftQ {f p} (hf : X.Hom Y f) (hp : X.Stable p)
    (h : ∀ v, p v ≤ (f v).ker) :
    (X.quot p hp).Hom Y (fun v => (p v).liftQ (f v) (h v)) := by
  apply hp.mkQ.of_surjective (fun v => (p v).mkQ_surjective)
  exact hf

theorem Hom.rangeRestrict {f} (hf : X.Hom Y f) :
    X.Hom (Y.sub _ hf.range) (fun v => (f v).rangeRestrict) :=
  hf.codRestrict hf.range (fun _ x => ⟨x,rfl⟩)

section
variable (X) {A : G.V → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module ℚ (A v)]

/-- Induced structure via injection with stable range. -/
abbrev induced (f : ∀ v, A v →ₗ[ℚ] X v) (inj : ∀ v, Injective (f v))
    (h : X.Stable (fun v => (f v).range)) :=
  (X.sub _ h).map (W := A) (fun v => (LinearEquiv.ofInjective (f v) (inj v)).symm)

theorem hom_induced (f : ∀ v, A v →ₗ[ℚ] X v) (inj h) :
    (X.induced f inj h).Hom X f :=
  h.subtype.comp ((X.sub _ h).over_map (W := A)
    (fun v => (LinearEquiv.ofInjective (f v) (inj v)).symm)).symm

/-- Coinduced structure via surjection with stable kernel. -/
abbrev coinduced (f : ∀ v, X v →ₗ[ℚ] A v) (surj : ∀ v, Surjective (f v))
    (h : X.Stable (fun v => (f v).ker)) :=
  (X.quot _ h).map (W := A) (fun v => (f v).quotKerEquivOfSurjective (surj v))

theorem hom_coinduced (f : ∀ v, X v →ₗ[ℚ] A v) (surj h) :
    X.Hom (X.coinduced f surj h) f :=
  ((X.quot _ h).over_map (W := A)
    (fun v => (f v).quotKerEquivOfSurjective (surj v))).comp h.mkQ

end

/-! ## Exact sequences -/

theorem Stable.seq {p} (hp : X.Stable p) :
    (X.sub p hp).Seq X (X.quot p hp) (fun v => (p v).subtype) (fun v => (p v).mkQ) := by
  exact ⟨hp.subtype, hp.mkQ, fun _ => Subtype.val_injective, fun _ => by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype],
    fun _ => Submodule.mkQ_surjective _⟩

theorem Hom.seq_of_surjective {f} (hf : X.Hom Y f) (surj : ∀ v, Surjective (f v)) :
    (X.sub _ hf.ker).Seq X Y (fun v => (f v).ker.subtype) f :=
  ⟨hf.ker.subtype, hf, fun _ => Subtype.val_injective, fun _ => by
    rw [LinearMap.exact_iff, Submodule.range_subtype], surj⟩

theorem Hom.seq_of_injective {f} (hf : X.Hom Y f) (inj : ∀ v, Injective (f v)) :
    X.Seq Y (Y.quot _ hf.range) f (fun v => (f v).range.mkQ) :=
  ⟨hf, hf.range.mkQ, inj, fun _ => by rw [LinearMap.exact_iff, Submodule.ker_mkQ],
    fun _ => Submodule.mkQ_surjective _⟩

namespace Seq
variable {i p} (h : X.Seq Y Z i p)
include h

theorem twist (n) : (X.twist n).Seq (Y.twist n) (Z.twist n) i p :=
  ⟨h.left.twist n, h.right.twist n, h.inj, h.ex, h.surj⟩

theorem restrict (m : H.Map G) :
    (X.restrict m).Seq (Y.restrict m) (Z.restrict m)
      (fun v => i (m.vert v)) (fun v => p (m.vert v)) :=
  ⟨h.left.restrict m, h.right.restrict m, fun _ => h.inj _, fun _ => h.ex _, fun _ => h.surj _⟩

theorem zero (v x) : p v (i v x) = 0 := (h.ex v _).mpr ⟨x,rfl⟩

section
variable (k : Type) [Field k] [CharZero k]

theorem bc_inj (v) : Injective ((i v).baseChange k) := (BC.injective_bc k).mpr (h.inj v)

theorem bc_surj (v) : Surjective ((p v).baseChange k) := (BC.surjective_bc k).mpr (h.surj v)

theorem bc_ex (v) : Exact ((i v).baseChange k) ((p v).baseChange k) := by
  rw [LinearMap.exact_iff, ← BC.bc_ker, ← BC.bc_range, (h.ex v).linearMap_ker_eq]

theorem bc_zero (v x) : (p v).baseChange k ((i v).baseChange k x) = 0 :=
  (h.bc_ex k v _).mpr ⟨x,rfl⟩

end

private def splitting (h : X.Seq Y Z i p) (v : G.V) : {e : Y v ≃ₗ[ℚ] X v × Z v //
    i v = e.symm.toLinearMap ∘ₗ LinearMap.inl ℚ _ _ ∧
    p v = LinearMap.snd ℚ _ _ ∘ₗ e.toLinearMap} :=
  let H := (i v).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (h.inj v))
  (h.ex v).splitInjectiveEquiv (h.surj v) ⟨H.choose, H.choose_spec⟩

/-- An arbitrary rational section (need not be a Hom). -/
@[no_expose] def s (h : X.Seq Y Z i p) (v) : Z v →ₗ[ℚ] Y v :=
  (h.splitting v).1.symm.toLinearMap ∘ₗ LinearMap.inr ℚ _ _

/-- Retraction corresponding to our section. -/
@[no_expose] def r (h : X.Seq Y Z i p) (v) : Y v →ₗ[ℚ] X v :=
  LinearMap.fst ℚ _ _ ∘ₗ (h.splitting v).1.toLinearMap

theorem ps (v z) : p v (h.s v z) = z := by
  rw [(h.splitting v).2.2]
  simp [s]

theorem ri (v x) : h.r v (i v x) = x := by
  rw [(h.splitting v).2.1]
  simp [r]

theorem rs (v z) : h.r v (h.s v z) = 0 := by simp [r, s]

theorem ir_sp (v y) : i v (h.r v y) + h.s v (p v y) = y := by
  rw [← eq_sub_iff_add_eq]
  obtain ⟨x,hx⟩ := (h.ex v (y - h.s v (p v y))).mp (by rw [map_sub, h.ps, sub_self])
  have : x = h.r v y := by rw [← h.ri v x, hx, map_sub, h.rs, sub_zero]
  rw [← this, hx]

theorem ir (v y) (e : p v y = 0) : i v (h.r v y) = y := by simpa [e] using h.ir_sp v y

section
variable (k : Type) [Field k] [CharZero k]

theorem bc_ps (v z) : (p v).baseChange k ((h.s v).baseChange k z) = z := by
  induction z using induction_emb <;> simp [h.ps, *]

theorem bc_ri (v x) : (h.r v).baseChange k ((i v).baseChange k x) = x := by
  induction x using induction_emb <;> simp [h.ri, *]

theorem bc_rs (v z) : (h.r v).baseChange k ((h.s v).baseChange k z) = 0 := by
  induction z using induction_emb <;> simp [h.rs, *]

theorem bc_ir_sp (v y) :
    (i v).baseChange k ((h.r v).baseChange k y) + (h.s v).baseChange k ((p v).baseChange k y) = y := by
  have H : i v ∘ₗ h.r v + h.s v ∘ₗ p v = LinearMap.id := LinearMap.ext (h.ir_sp v)
  simpa [LinearMap.baseChange_comp] using
    congrArg (fun f => f.baseChange k y) H

theorem bc_ir (v y) (e : (p v).baseChange k y = 0) :
    (i v).baseChange k ((h.r v).baseChange k y) = y := by
  simpa [e] using h.bc_ir_sp k v y
end

variable {A : Cord G}

theorem lift {f} (hf : A.Hom Y f) (hz : ∀ v x, p v (f v x) = 0) :
    ∃ g, A.Hom X g ∧ ∀ v x, i v (g v x) = f v x := by
  refine ⟨fun v => h.r v ∘ₗ f v, h.left.of_injective h.inj ?_, fun v x => h.ir _ _ (hz v x)⟩
  exact hf.congr_apply fun v x => (h.ir _ _ (hz v x)).symm

theorem desc {f} (hf : Y.Hom A f) (hz : ∀ v x, f v (i v x) = 0) :
    ∃ g, Z.Hom A g ∧ ∀ v x, g v (p v x) = f v x := by
  have H v x : f v x = f v (h.s v (p v x)) := by
    simpa [hz] using congrArg (f v) (h.ir_sp v x).symm
  refine ⟨fun v => f v ∘ₗ h.s v, h.right.of_surjective h.surj ?_, fun v x => (H v x).symm⟩
  exact hf.congr_apply H

end Seq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
