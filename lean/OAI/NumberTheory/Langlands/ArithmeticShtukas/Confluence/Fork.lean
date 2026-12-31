module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.UltraCut
import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.BUP.UltraEvent

/-! Represent a narrow-target test arrow after sampling. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence

open CategoryTheory

open Filter DG CategoryTheory.Limits

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {P : BUP.Prices C} [BUP.Law] [U.CI]

/-- Lift a morphism by a cospan, trimming the new target. -/
theorem sample_test (m : K.MatchesNow P) {a b b' : ℝ} {X : K.pre.Obj}
    (hx : ∀ᶠ i in U.f, (P i).High a (X.1 i)) {Y : K.cat.Obj}
    (hy : (K.nowPrice P m.priced).Ioc a b Y) (hb : b < b')
    (f : K.ob X ⟶ Y) :
    ∃ (Z : K.pre.Obj) (g : X ⟶ Z) (e : Y ≅ K.ob Z),
      f ≫ e.hom = K.q.h.map g ∧ ∀ i, (P i).Ioc a b' (Z.1 i) := by
  let := m.valid.pre_stable
  obtain ⟨Y₀, ⟨r⟩⟩ := m.valid.exists_rep Y
  obtain ⟨T, s, g, h, eq⟩ := m.valid.verdier.cospan (f ≫ r.inv)
  let d : Y ≅ K.ob T := r.symm ≪≫ asIso (K.q.h.map s)
  have eq' : f ≫ d.hom = K.q.h.map g := by
    rw [Category.assoc] at eq
    exact eq
  have z := m.aligned_now T
  let A := m.run (z.upper fun _ => a)
  let B := m.run (z.lower fun _ => a)
  obtain ⟨j, k, t⟩ : K.pre.triCat.ext A T B :=
    K.ext_iff.mpr (fun i => ((P i).cut a (T.1 i)).ext)

  have : IsIso (K.q.h.map j) := by
    apply (K.q.exact t).iso₁
    apply (m.valid.verdier.isZero_iff (X := _)).mpr
    apply (m.neg B.2).mpr
    apply z.neg_lower tendsto_const_nhds
    apply (m.high ..).mp
    exact (K.nowPrice P m.priced).high_iso hy.1 d
  obtain ⟨u, hu⟩ := K.assemble_hom (X := X) (Y := A)
    (p := fun i x => x ≫ (K.eval i).h.map j = (K.eval i).h.map g)
    (hx.mono fun i hi => (P i).lift ((K.eval i).exact t)
      ((P i).cut _ (T.1 i)).low hi _)
  let d' := d ≪≫ (asIso (K.q.h.map j)).symm
  have eq'' : f ≫ d'.hom = K.q.h.map u := by
    apply (cancel_mono (K.q.h.map j)).mp
    simp only [d', Iso.trans_hom, Category.assoc, Iso.symm_hom, asIso_inv,
      IsIso.inv_hom_id, Category.comp_id]
    rw [eq', ← Functor.map_comp]
    exact (m.eventuallyExact.map_eq (hu.mono fun _ e => by rwa [Functor.map_comp])).symm
  have az := m.aligned_now A
  let C' := m.run (az.upper fun _ => b')
  let Z := m.run (az.lower fun _ => b')
  obtain ⟨l, q, t⟩ : K.pre.triCat.ext C' A Z :=
    K.ext_iff.mpr (fun i => ((P i).cut b' (A.1 i)).ext)
  have : IsIso (K.q.h.map q) := by
    apply (K.q.exact t).iso₂
    apply (m.valid.verdier.isZero_iff (X := _)).mpr
    apply (m.neg C'.2).mpr
    refine az.neg_upper_of_lt tendsto_const_nhds ?_ hb
    apply (m.low ..).mp
    exact (K.nowPrice P m.priced).low_iso hy.2 d'
  refine ⟨Z, u ≫ q, d' ≪≫ asIso (K.q.h.map q), ?_, fun i => ?_⟩
  · rw [Iso.trans_hom, ←Category.assoc, eq'', Functor.map_comp]
    rfl
  · have zt := (P i).cut b' (A.1 i)
    exact ⟨zt.high_B ((P i).cut a (T.1 i)).high, zt.low⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
