module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Fringe.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Fringe.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cartier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LocalOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ArchSign


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat

namespace BSD.P3.Layers

open BSDSpec.Laurent.Layers Replay Cascade Common Raw

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {D : Type 1} [LargeCategory D] [Abelian D]

variable {r : Ref K}
  {W : ModuleCat ℤ ⥤ D} [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {pg : Side (eRes S r) D} (e : Route (art S r W) pg)

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject mappingFiber

namespace Fringe

variable {e} {d : ℤ} {len : D → ℝ} {fin : D → Prop}

/-! ## Finite and measured inputs -/

lemma read_entry (h : Focus e d) (m : Reads W len fin) (hd : 1 < d)
    (x : EFin K S ℤ) :
    fin (entry pg x) ∧ len (entry pg x) = Real.log (Nat.card (x.obj.H 0)) :=
  m _ (x.obj.finite_H_global x.adm _) _ (entry_iso h hd x).some

lemma read_center (h : Focus e d) (m : Reads W len fin) (hd : 1 < d)
    (x : EFin K S ℤ) :
    fin ((pg.center.obj x).homology 1) ∧
    len ((pg.center.obj x).homology 1) = Real.log (Nat.card (x.obj.Hc r 1)) :=
  m _ (x.obj.finite_Hc r x.adm _) _ (@asIso _ _ _ _ _ (center_iso h x hd))

variable (pg) in
/-- Unshifted indexing. -/
abbrev zH (v : SPlace K S) (x : localCat v) (i : ℤ) :=
  ((pg.zone v).obj x).homology (i+1)

lemma read_zone (h : Focus e d) (m : Reads W len fin)
    (v : SPlace K S) (x : localCat v) (i : ℤ) (hd : i+1 < d) :
    fin (zH pg v x i) ∧ len (zH pg v x i) = Real.log (Nat.card (x.obj.H i)) :=
  m _ (CRep.finite_H_place v.val x.obj _) _ (@asIso _ _ _ _ _ (zone_iso h v x _ hd))

def zoneDual (v : SPlace K S) (x : localCat v) : localCat v :=
  letI : NeZero (Nat.card x.obj) := ⟨Nat.card_pos.ne'⟩
  ⟨x.obj.cartier (muRep _ (Nat.card x.obj)), inferInstance, inferInstance⟩

def globalDual (x : EFin K S ℤ) : EFin K S ℤ :=
  let u := muS K _ x.adm.supported
  ⟨x.obj.cartier u, inferInstance, x.obj.admissible_cartier u x.adm⟩

/-! ## Local tests -/

private lemma zone_run (i : ℤ) (h : Focus e (i+1)) (m : Reads W len fin)
    (v : SPlace K S) {x y : localCat v} (f : x ⟶ y) (hf : Function.Injective f.hom)
    {t : ℝ} (ht : Real.log (Nat.card (x.obj.H i)) = t) :
    Reading len fin (pg.zoneTrial (i+1) v f) (e.zoneImage (i+1) v x) t := by
  rw [zone_trial i h v f hf, ← zone_top]
  have := h.zone_top v x
  exact reading_post m (CRep.finite_H_place v.val x.obj _) _
    (by unfold βz; infer_instance) _ ht

private lemma shift_log {a b c d : ℝ}
    (h : a * b = c * d) (hc : 0 < c) (hd : 0 < d) :
    Real.log a = Real.log c + Real.log d - Real.log b := by
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp (h.symm ▸ (mul_pos hc hd).ne' : a * b ≠ 0)
  rw [eq_sub_iff_add_eq, ← Real.log_mul ha hb, h, Real.log_mul hc.ne' hd.ne']

theorem read_zone_two (h : Focus e 2) (m : Reads W len fin)
    (v : SPlace K S) {x y : localCat v} (f : x ⟶ y) (hf : Function.Injective f.hom) :
    Reading len fin (pg.zoneTrial 2 v f) (e.zoneImage 2 v x)
      (len (zH pg v x 0) + len (zH pg v (zoneDual v x) 0)
        - Real.log (‖(Nat.card x.obj : v.val.Completion)‖ ^ v.val.localDegree)) := by
  let : NeZero (Nat.card x.obj) := ⟨Nat.card_pos.ne'⟩
  refine zone_run 1 h m v f hf ?_
  rw [(read_zone h m v x 0 (by decide)).2, (read_zone h m v (zoneDual v x) 0 (by decide)).2]
  have pos (z : localCat v) : (0 : ℝ) < Nat.card (z.obj.H 0) := by
    have := CRep.finite_H_place v.val z.obj 0
    exact_mod_cast Nat.card_pos
  exact shift_log (CRep.place_formula v.val x.obj (KilledBy.card _))
    (pos _) (pos (zoneDual v x))

theorem read_zone_three (h : Focus e 3) (m : Reads W len fin)
    (w : FPlace K) (hw : w.p ∈ S)
    {x y : localCat (.finite w hw)} (f : x ⟶ y) (hf : Function.Injective f.hom) :
    let v := SPlace.finite w hw
    Reading len fin (pg.zoneTrial 3 v f) (e.zoneImage 3 v x)
      (len (zH pg v (zoneDual v x) 0)) := by
  intro v
  let : NeZero (Nat.card x.obj) := ⟨Nat.card_pos.ne'⟩
  refine zone_run 2 h m v f hf ?_
  rw [(read_zone h m v (zoneDual v x) 0 (by decide)).2]
  exact congrArg (fun n : ℕ ↦ Real.log n)
    (CRep.card_H_local_two (F := w.Completion) x.obj (KilledBy.card _))

lemma exists_bottom (w : IPlace K) :
    ∃ n : Level (GalAbs w.Completion), n.toSubgroup = ⊥ := by
  have := CRep.discrete_arch w
  exact ⟨{ toSubgroup := ⊥, isOpen' := isOpen_discrete _ }, rfl⟩

/-- Also at d=3, for infinite places (indeed when there's a level n
with trivial subgroup). For instance at `w : IPlace K`, take the
level from `exists_bottom w` and use `v := .infinite w`. -/
theorem read_zone_shifted (h : Focus e 3) (m : Reads W len fin)
    (v : SPlace K S) (n : Level (GalAbs v.val.Completion)) (hn : n.toSubgroup = ⊥)
    {x y : localCat v} (f : x ⟶ y) (hf : Function.Injective f.hom) :
    Reading len fin (pg.zoneTrial 3 v f) (e.zoneImage 3 v x)
      (len (zH pg v (((eBranch S r v).out.obj (.op n)).obj x) 1)) := by
  have inj : Function.Injective n.quotient := by
    intro a b h
    have mem : a⁻¹ * b ∈ n.toSubgroup := n.quotient_eq.mp h
    simpa [hn, inv_mul_eq_one] using mem
  refine zone_run 2 h m v f hf ?_
  rw [(read_zone h m v _ 1 (by decide)).2]
  have z (i : ℤ) (hi : 0 < i) : IsZero ((x.obj.table n.quotient).H i) :=
    ModuleCat.isZero_iff_subsingleton.mpr (x.obj.subsingleton_H_table _ inj hi)
  have hh := (x.obj.tableSES n.quotient).cochains.les.isIso_δ' 1 2 rfl
    (z _ (by decide)) (z _ (by decide))
  exact congrArg (fun n : ℕ ↦ Real.log n)
    (Nat.card_congr (@asIso _ _ _ _ _ hh).symm.toLinearEquiv.toEquiv)

/-! ## Compact tests -/

private lemma center_run (h : Focus e d) (m : Reads W len fin)
    {x y : EFin K S ℤ} (f : x ⟶ y) (hf : Function.Injective f.hom)
    {t : ℝ} (ht : Real.log (Nat.card (x.obj.Hc r d)) = t) :
    Reading len fin (e.centerTrial d f) (e.centerImage d x) t := by
  rw [center_trial h f hf, ← center_top]
  have := h.center_top x
  exact reading_post m (x.obj.finite_Hc r x.adm _) _
    (by unfold βc; infer_instance) _ ht

private lemma entry_target (h : Focus e d) (m : Reads W len fin) (hd : 1 < d)
    (x : EFin K S ℤ) :
    Real.log (Nat.card (x.obj.Hc r 3)) = len (entry pg (globalDual x)) := by
  rw [(read_entry h m hd _).2]
  exact congrArg (fun n : ℕ ↦ Real.log n)
    (x.obj.card_Hc_three r x.adm.supported (KilledBy.card _))

theorem read_center_three (h : Focus e 3) (m : Reads W len fin)
    {x y : EFin K S ℤ} (f : x ⟶ y) (hf : Function.Injective f.hom) :
    Reading len fin (e.centerTrial 3 f) (e.centerImage 3 x)
      (len (entry pg (globalDual x))) :=
  center_run h m f hf (entry_target h m (by decide) x)

/-- Here `centerTrial` uses the local prizes on the *target*
coefficient. So certify those first; they can then simply be
replaced by the successful local trials. -/
theorem read_center_two (h : Focus e 2) (m : Reads W len fin)
    {x y : EFin K S ℤ} (f : x ⟶ y) (hf : Function.Injective f.hom) :
    Reading len fin (e.centerTrial 2 f) (e.centerImage 2 x)
      (len ((pg.center.obj x).homology 1) + len (entry pg (globalDual x))) := by
  apply center_run h m f hf
  have nz (i : ℤ) : (Nat.card (x.obj.Hc r i) : ℝ) ≠ 0 := by
    have := x.obj.finite_Hc r x.adm i
    exact_mod_cast Nat.card_pos.ne'
  rw [← entry_target h m (by decide) x, (read_center h m (by decide) x).2,
    ← Real.log_mul (nz _) (nz _), ← Nat.cast_mul, x.obj.euler_compact r x.adm]

end Fringe
end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
