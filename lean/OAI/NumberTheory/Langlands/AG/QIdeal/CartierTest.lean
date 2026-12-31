module

public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Section
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
import OAI.NumberTheory.Langlands.AG.QIdealDescent

/-! # Testing inclusions on affines with a Cartier equation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QIdeal

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] [CartierAPI] [ChartedAPI k]
variable {X : Space k} (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

lemma le_test_cartier (hx : Charted X) {I J K : QIdeal X} (hd : Dense I.good)
    (hf : I.FG) (hp : I.Principal)
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A) (d : A),
      IsRegular d → I.val x = Ideal.span {d} → J.val x ≤ K.val x) :
    J ≤ K := by
  obtain ⟨Y, f, a, s⟩ := hx.atlas
  have := a.domain.qcSepScheme
  have e := a.etale
  have cy := a.domain.charted
  have o := e.smooth.flat.isOpenMap (etale_iff.mp e).2.2
  have c := CartierAPI.dense cy.reduced (hf.pull f) (hp.pull f)
    (by rw [good_pull]; exact hd.preimage o)
  choose A y g using c
  let xs i := f.app (y i)
  have et i : Etale (ofPoint (xs i)) := by
    rw [show xs i = f.app _ from rfl, ← ofPoint_comp]
    exact (g i).1.etale.comp e
  have sur : FpqcJoint (fun i => ofPoint (xs i)) := by
    refine .of_flat_lfp (fun i => (et i).smooth.flat)
      (fun i => (etale_iff.mp (et i)).2.2) (fun t => ?_)
    obtain ⟨z, rfl⟩ := s t

    obtain ⟨q, w⟩ := (g z).2.1
    refine ⟨z, ?_⟩
    rw [range_ptMap_ofPoint]
    exact ⟨q, (ptMap_point ..).symm.trans (congrArg (ptMap f) w)⟩
  refine sur.ideal_le fun i B φ => ?_
  obtain ⟨d, dr, w⟩ := (g i).2.2
  have := (isPerfect_spec p _).mp ((cy.openImm (g i).1).isPerfect p)
  change J.val (X.map φ (xs i)) ≤ _
  change _ ≤ K.val (X.map φ (xs i))
  erw [J.naturality, K.naturality]
  exact Ideal.map_mono (h (xs i) d dr w)

namespace Stamp

lemma bound_sec (hx : Charted X) (s : Stamp X) (hd : Dense s.ideal.good)
    (v : s.L.sheaf.Sec) (τ : (unit X).Sec)
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A) (d : A),
      s.ideal.val x = Ideal.span {d} →
        (τ.eval x : A) * d ∣ (s.e.app x (v.eval x) : A)) :
    s.L.secIdeal v ≤ (Line.one X).secIdeal τ := by
  apply le_test_cartier p hx hd s.fg s.principal
  intro A _ x d dr w
  obtain ⟨c, hc⟩ := h x d w
  rw [Line.val_secIdeal _ τ (Line.Frame.one x)]
  rintro _ ⟨r, rfl⟩
  apply Ideal.mem_span_singleton'.mpr
  change s.L.sheaf.obj x →ₗ[A] A at r
  change ∃ a : A, a * τ.eval x = r (v.eval x)
  obtain ⟨m, em⟩ : d ∈ s.ideal.val x := by rw [w]; exact Ideal.subset_span rfl
  have e := congrArg (fun z => r z) (s.L.exchange (s.e.appL x) m (v.eval x))
  rw [em, QC.Hom.appL_apply, hc, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
  exact ⟨c * r m, dr.1 ((show d * ((c : A) * r m * τ.eval x) = (τ.eval x : A) * d * c * r m from by ac_rfl).trans e.symm)⟩

lemma zero_bound (hx : Charted X) (s : Stamp X) (hd : Dense s.ideal.good)
    (v : s.L.sheaf.Sec) (τ : (unit X).Sec)
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A) (d : A),
      s.ideal.val x = Ideal.span {d} →
        (τ.eval x : A) * d ∣ (s.e.app x (v.eval x) : A))
    {A} (x : X A) (z : τ.eval x = 0) : v.eval x = 0 := by
  have e := zeros_anti (bound_sec p hx s hd v τ h)
  rw [Line.zeros_secIdeal, Line.zeros_secIdeal] at e
  exact @e A x z

end Stamp
end OAI.NumberTheory.Langlands.AG.QIdeal

