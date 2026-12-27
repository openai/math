module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Frame.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ample
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Frame

open Finset CategoryTheory BSD.Common
open LineBundle

variable {G : GS ℂ} [G.space.IsCurve] {L : LineBundle G.space}
  {D : ℕ}

private theorem stable_set {T : Type*} [AddCommGroup T]
    (hd : 0 < D) (x : T) (hx : addOrderOf x = 0)
    (t : T) (ht : D • t = 0) :
    ∃ s : Finset T, s.card = D ∧ ∀ y ∈ s, y+t ∈ s := by
  have dvd := addOrderOf_dvd_of_nsmul_eq_zero ht
  have pos := Nat.pos_of_dvd_of_pos dvd hd
  let f (p : Fin (D / addOrderOf t) × Fin (addOrderOf t)) :=
    p.1.val • x + p.2.val • t
  have inj : Function.Injective f := by
    have calcD (p) : D • f p = (D * p.1.val) • x := by
      rw [smul_add, smul_comm D p.2.val t, ht, smul_zero, add_zero, mul_smul]
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have e := congrArg (D • ·) h
    rw [calcD, calcD, nsmul_inj_iff_of_addOrderOf_eq_zero hx] at e
    have hik : i = k := Fin.ext (Nat.eq_of_mul_eq_mul_left hd e)
    subst k
    have hjl : j = l := Fin.ext (nsmul_injOn_Iio_addOrderOf
      j.isLt l.isLt (add_left_cancel h))
    rw [hjl]
  refine ⟨univ.map ⟨f, inj⟩, by simpa using Nat.div_mul_cancel dvd, ?_⟩
  intro y hy
  obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_map.mp hy
  refine mem_map.mpr ⟨⟨i, ⟨_, Nat.mod_lt (j.val+1) pos⟩⟩, mem_univ _, ?_⟩
  change i.val • x + ((j.val+1) % addOrderOf t) • t = i.val • x + j.val • t + t
  rw [mod_addOrderOf_nsmul, add_smul, one_smul, add_assoc]

private theorem no_infinite_stabilizer [Nontrivial L.Section]
    (hd : 0 < L.degree) (x : G.pts ℂ) (hx : addOrderOf x = 0)
    (e : (L.pull (G.translate x)).Iso L) : False := by
  -- but using an infinite orbit in place of degree 1.
  let f : Module.End ℂ L.Section :=
    e.sections.toLinearMap ∘ₗ L.pullSection (G.translate x)
  obtain ⟨μ, hμ⟩ := f.exists_eigenvalue
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  obtain ⟨p, hp⟩ := u.exists_zero hd
  have step (y : G.pts ℂ) (hy : u.app y = 0) : u.app (y+x) = 0 := by
    have h : u.app ((G.translate x).onPts ℂ y) = 0 := by
      change (u.pull (G.translate x)).app y = 0
      rw [← Section.one_le_order_iff, ← e.order_sections]
      change 1 ≤ (f u).order y
      rw [hu.apply_eq_smul, Section.one_le_order_iff, Section.smul_app, hy, smul_zero]
    rwa [GS.translate_onPts, GS.extend_self] at h
  change G.pts ℂ at p
  let g (n : ℕ) := p + n • x
  have inj : Function.Injective g :=
    fun _ _ h => (nsmul_inj_iff_of_addOrderOf_eq_zero hx).mp (add_left_cancel h)
  apply (Set.infinite_range_of_injective inj)
  refine (u.finite_vanish hu.2).subset ?_
  rintro _ ⟨n, rfl⟩
  change u.app (p + n • x) = 0
  induction n with
  | zero => rw [zero_smul, add_zero]; exact hp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    exact step _ ih

private theorem deg_iso {X : Sch ℂ} [X.IsCurve] {L : LineBundle X}
    (hd : 0 < L.degree) (i : X ≅ X) :
    (L.pull i.hom).degree = L.degree := by
  have h := L.degree_pull (i.hom ≫ i.inv)
  rw [Sch.NatHom.curveDegree_comp, i.hom_inv_id] at h
  change L.degree = _ at h
  have k : i.hom.curveDegree * i.inv.curveDegree = 1 := by
    exact_mod_cast (mul_right_cancel₀ hd.ne' (h.symm.trans (one_mul _).symm))
  rw [L.degree_pull, (mul_eq_one.mp k).1, Nat.cast_one, one_mul]

private theorem iso_full {X : Sch ℂ} [X.IsCurve] {L M : LineBundle X}
    (s : Finset (X.pts ℂ)) (hd : L.degree = s.card) (eq : M.degree = L.degree)
    (u : L.Section) (hu : u ≠ 0) (vu : ∀ y ∈ s, u.app y = 0)
    (v : M.Section) (hv : v ≠ 0) (vv : ∀ y ∈ s, v.app y = 0) :
    Nonempty (M.Iso L) := by
  have full : u.Realizes (fun i : s => i.val) (fun _ => 1) :=
    Section.realizes_of_le hu Subtype.val_injective (by simpa)
      (fun i => Section.one_le_order_iff.mpr (vu _ i.property))
  obtain ⟨R, ⟨e⟩⟩ := M.exists_residual L
  have deg : R.degree = 0 := by
    have h := e.degree_eq
    rw [degree_mul, eq] at h
    omega
  obtain ⟨r, hr⟩ : ∃ r, e.symm.sections v = u.mul r := by
    apply Section.divides
    intro y
    rw [Iso.order_sections]
    by_cases hy : y ∈ Set.range (fun i : s => i.val)
    · obtain ⟨i, rfl⟩ := hy
      rw [full.order]
      exact Section.one_le_order_iff.mpr (vv _ i.property)
    · rw [full.out _ hy]
      exact bot_le
  have nr : r ≠ 0 := by
    have nv : e.symm.sections v ≠ 0 :=
      (map_ne_zero_iff _ e.symm.sections.injective).mpr hv
    intro hz
    exact nv (hr.trans ((Section.mul_eq_zero _ _).mpr (Or.inr hz)))
  let triv := (Section.frame_of_degree_zero nr deg).trivialize
  exact ⟨e.symm.trans (((Iso.refl L).tensor triv).trans (Iso.rid _))⟩

private theorem pull_translate_nonzero
    (x : G.pts ℂ) {u : L.Section} (hu : u ≠ 0) :
    u.pull (G.translate x) ≠ 0 := by
  have : Infinite (G.pts ℂ) := Sch.infinite_points (X := G.space)
  obtain ⟨y, hy⟩ := (u.finite_vanish hu).exists_notMem
  intro h
  change G.pts ℂ at y
  have zero : u.app ((G.translate x).onPts ℂ (y-x)) = 0 := by
    change (u.pull (G.translate x)).app (y-x) = 0
    rw [h]
    rfl
  rw [GS.translate_onPts, GS.extend_self, sub_add_cancel] at zero
  exact hy zero

/-- MS evaluation set: take complete orbits and shift to success. -/
theorem sample_curve
    (hd : 0 < D) (deg : L.degree = D)
    (ev : G.pts ℂ → L.Section →ₗ[ℂ] ℂ)
    (h : ∀ y v, ev y v = 0 → v.app y = 0)
    (x : G.pts ℂ) (hx : addOrderOf x = 0)
    (t : G.pts ℂ) (ht : D • t = 0) :
    HasSample ev D t := by
  obtain ⟨s, sz, stable⟩ := stable_set hd x hx t ht
  by_cases test : ∀ v, (∀ y ∈ s, ev y v = 0) → v = 0
  · exact ⟨s, sz, stable, test⟩
  push Not at test
  obtain ⟨u, vu, hu⟩ := test
  let e := (Equiv.addRight x).toEmbedding
  refine ⟨s.map e, by simpa, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨p+t, stable _ hp, add_right_comm ..⟩
  · intro v vv
    by_contra hv
    have : Nontrivial L.Section := ⟨u, 0, hu⟩
    have pos : 0 < L.degree := by omega
    have van (y) (hy : y ∈ s) : (v.pull (G.translate x)).app y = 0 := by
      change v.app ((G.translate x).onPts ℂ y) = 0
      rw [GS.translate_onPts, GS.extend_self]
      exact h _ _ (vv _ (mem_map.mpr ⟨y, hy, rfl⟩))
    obtain ⟨iso⟩ := iso_full s (by rw [deg, sz]) (deg_iso pos (G.translateIso x))
      u hu (fun y hy => h _ _ (vu _ hy)) _ (pull_translate_nonzero x hv) van
    exact no_infinite_stabilizer pos x hx iso

/-- More than D points detect sections. -/
theorem detect_curve {X : Sch ℂ} [X.IsCurve] {L : LineBundle X}
    (deg : L.degree = D) {I : Type*} [Fintype I]
    (p : I → X.pts ℂ) (inj : Function.Injective p) (many : D < Fintype.card I)
    (v : L.Section) (van : ∀ i, v.app (p i) = 0) : v = 0 := by
  by_contra hv
  obtain ⟨s, _, sz⟩ := exists_subset_card_eq
    (s := (univ : Finset I)) (n := D) (by simpa using many.le)
  have full : v.Realizes (fun i : s => p i) (fun _ => 1) :=
    Section.realizes_of_le hv (inj.comp Subtype.val_injective) (by simp [deg, sz])
      (fun i => Section.one_le_order_iff.mpr (van i))
  have h : univ ⊆ s := by
    intro i _
    obtain ⟨j, hj⟩ := full.all _ (van i)
    exact inj hj ▸ j.property
  have := card_le_card h
  rw [card_univ, sz] at this
  exact many.not_ge this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Frame
