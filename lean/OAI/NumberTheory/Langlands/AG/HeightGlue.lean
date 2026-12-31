module
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import Mathlib.RingTheory.Flat.TorsionFree

public import OAI.NumberTheory.Langlands.AG.Bears
public import OAI.NumberTheory.Langlands.AG.Taps
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.ValEnv.Dominate

/-! # Amalgamation of valuation environments and gluing of regular heights -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open IsLocalRing

variable {k : Type} [Field k] {A B C : ValEnv k}

namespace ValEnv

open Langlands

lemma Ext.flat (e : A.Ext B) : e.r.hom.toRingHom.Flat := by
  let := e.r.hom.toRingHom.toAlgebra
  change Module.Flat A.R B.R
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot,
    Module.isTorsionFree_iff_algebraMap_injective]
  exact e.inj_r

private lemma extend_flat {T : CommAlgCat.{0} k} {j : A.R ⟶ T}
    (hf : j.hom.toRingHom.Flat) {q : PrimeSpectrum T} (hq : primeMap j q = closedPoint _)
    {t : A.R} (ht : t ≠ 0) (hp : 0 < A.val (A.ι t)) :
    ∃ (D : ValEnv k) (e : A.Ext D) (u : T ⟶ D.R), e.r = j ≫ u := by
  obtain ⟨p, s, eq⟩ := hf.generalizingMap_comap
    ((PrimeSpectrum.le_iff_specializes ⊥ (primeMap j q)).mp bot_le)
  obtain ⟨V, _, _, _, v, a, b⟩ := exists_valuation (s.map (ptSpec T).symm.continuous)
  have e₁ : primeMap (j ≫ v) ⊥ = ⊥ := by
    erw [primeMap_comp, ← ptSpec_point v, a, Homeomorph.apply_symm_apply]
    exact eq
  have e₂ : primeMap (j ≫ v) (closedPoint _) = closedPoint _ := by
    erw [primeMap_comp, ← ptSpec_point v, b, Homeomorph.apply_symm_apply, hq]
  have nz : (j ≫ v).hom t ≠ 0 := by
    change t ∉ (primeMap (j ≫ v) ⊥).asIdeal
    rw [e₁]; exact ht
  have nu : ¬ IsUnit ((j ≫ v).hom t) := by
    change t ∈ (primeMap (j ≫ v) (closedPoint _)).asIdeal
    rw [e₂]; exact fun h => hp.ne' (A.val_isUnit h)
  obtain ⟨D, d, _, n, r⟩ := prescribe nu (fun h => nz h.eq_zero) hp
  obtain ⟨e, he⟩ := Calibrate.yieldsExt (j ≫ v ≫ d) ht hp (D.ι_eq_zero.not.mp n) r
  exact ⟨D, e, _, he⟩

lemma amalgamate {t : A.R} (ht : t ≠ 0) (hn : ¬ IsUnit t)
    (e : A.Ext B) (f : A.Ext C) :
    ∃ (D : ValEnv k) (g : B.Ext D) (l : C.Ext D), e.r ≫ g.r = f.r ≫ l.r := by
  obtain ⟨r, h⟩ := Bears.exists_val ht
  have := e.isLocal_r
  have := f.isLocal_r
  let sq := IsPushout.of_hasPushout e.r f.r
  have hc : primeMap e.r (closedPoint _) = primeMap f.r (closedPoint _) :=
    (comap_closedPoint e.r.hom.toRingHom).trans (comap_closedPoint f.r.hom.toRingHom).symm
  obtain ⟨p, -, hp⟩ := sq.exists_prime hc
  have hb := h.ext e
  have hc' := h.ext f
  obtain ⟨D, l, u, eq⟩ := extend_flat (sq.ring_flat e.flat) hp hc'.1
    (by rw [hc'.2]; exact h.pos hn)
  let v := Limits.pushout.inl e.r f.r ≫ u
  have w : e.r ≫ v = f.r ≫ l.r := by rw [eq]; exact sq.w_assoc u
  have hd : D.Bears (v (e.r t)) r := by
    change D.Bears ((e.r ≫ v) t) r
    rw [w]; exact hc'.ext l
  obtain ⟨g, eqg⟩ := Calibrate.yieldsExt v hb.1
    (by rw [hb.2]; exact h.pos hn) hd.1 (hd.2.trans hb.2.symm)
  exact ⟨D, g, l, by rw [eqg, w]⟩

def Ext.id' (A : ValEnv k) : A.Ext A where
  r := 𝟙 _
  j := 𝟙 _
  comm _ := rfl
  val _ := rfl

end ValEnv

namespace VHeight

variable {X : Space k} {G : GD X} {t : Parameter G}
  {ι : Type*} {Y : ι → Space k} {f : ∀ i, Y i ⟶ X}

lemma regularGlue
    (hlift : ∀ (A : ValEnv k) (x : X A.R), ¬ IsUnit (t.val x) →
      ∃ (B : ValEnv k) (e : A.Ext B) (i : ι) (y : Y i B.R), (f i).app y = X.map e.r x)
    (g : ∀ i, VHeight (t.over (f i))) (hr : ∀ i, (g i).Regular)
    (hc : Compatible (f := f) g) :
    ∃! h : VHeight t, h.Regular ∧ ∀ i, h.over (f i) = g i := by
  let P (A : ValEnv k) (x : X A.R) (r : ℝ) : Prop :=
    (IsUnit (t.val x) → r = 0) ∧
    ∀ (B : ValEnv k) (e : A.Ext B) i (y : Y i B.R), (f i).app y = X.map e.r x →
      ∀ hy, r = g i B ⟨y, hy⟩
  have ne {A B : ValEnv k} {x : X A.R} (hx : t.val x ≠ 0) (e : A.Ext B) i y
      (eq : (f i).app y = X.map e.r x) : (t.over (f i)).val y ≠ 0 := by
    change t.val ((f i).app y) ≠ 0
    rw [eq, ← t.map]; exact e.ne_r hx
  have ex (A : ValEnv k) (x : X A.R) (hx : t.val x ≠ 0) : ∃ r, P A x r := by
    by_cases u : IsUnit (t.val x)
    · refine ⟨0, fun _ => rfl, fun B e i y eq hy => ((hr i).unit y hy ?_).symm⟩
      change IsUnit (t.val ((f i).app y))
      rw [eq, ← t.map]; exact u.map e.r.hom
    obtain ⟨B, e, i, y, eq⟩ := hlift A x u
    have hy := ne hx e i y eq
    refine ⟨g i B ⟨y, hy⟩, fun h => (u h).elim, ?_⟩
    intro C l j z eq' hz
    obtain ⟨D, a, b, w⟩ := ValEnv.amalgamate hx u e l
    have hay : (t.over (f i)).val ((Y i).map a.r y) ≠ 0 := by
      rw [← Parameter.map]; exact a.ne_r hy
    have hbz : (t.over (f j)).val ((Y j).map b.r z) ≠ 0 := by
      rw [← Parameter.map]; exact b.ne_r hz
    rw [(hr i).ext a y hy hay, (hr j).ext b z hz hbz]
    apply hc
    rw [(f i).naturality, (f j).naturality, eq, eq', ← X.map_comp, ← X.map_comp, w]
  choose r hr' using ex
  have uniq {A : ValEnv k} {x : X A.R} (hx : t.val x ≠ 0)
      {s} (hs : P A x s) : s = r A x hx := by
    by_cases u : IsUnit (t.val x)
    · rw [hs.1 u, (hr' A x hx).1 u]
    obtain ⟨B, e, i, y, eq⟩ := hlift A x u
    have hy := ne hx e i y eq
    rw [hs.2 B e i y eq hy, (hr' A x hx).2 B e i y eq hy]
  refine ⟨fun A x => r A x.1 x.2, ⟨⟨?_, fun x hx => (hr' _ x hx).1⟩, ?_⟩, ?_⟩
  · intro A B e x hx hx'
    apply uniq hx'
    constructor
    · intro u
      rw [← t.map] at u
      exact (hr' A x hx).1 (e.isLocal_r.1 _ u)
    · intro C l i y eq
      rw [← X.map_comp] at eq
      exact (hr' A x hx).2 C (e.thenExt l) i y eq
  · intro i
    funext A ⟨y, hy⟩
    exact (hr' A ((f i).app y) hy).2 A (ValEnv.Ext.id' A) i y (X.map_id _).symm hy
  · rintro h ⟨reg, w⟩
    funext A ⟨x, hx⟩
    refine uniq hx ⟨reg.unit _ _, ?_⟩
    intro B e i y eq hy
    rw [← w]
    exact reg.map e eq.symm hx hy

end VHeight

end OAI.NumberTheory.Langlands.AG
