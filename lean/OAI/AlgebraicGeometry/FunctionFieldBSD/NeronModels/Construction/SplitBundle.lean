module
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Basic

/-!
After a field extension, coordinates coming from a downstairs line bundle
expand as finite sums of sections downstairs.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open PSpace

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {A A' : Scheme.{0}} {π : A ⟶ Sp K} {π' : A' ⟶ Sp F} {b : A' ⟶ A}
variable {L : A.Line}

open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli in
lemma section_expansion [CompactSpace A] [QuasiSeparatedSpace A]
    (sq : IsPullback b π' π (Sp.map (algebraMap K F)))
    {g : A'.Raw} (rg : (b.lineMap L).Reg g) :
    ∃ (T : Type) (_ : Fintype T) (m : T → A.Raw) (a : T → F),
      (∀ i, L.Reg (m i)) ∧ ∑ i, π'.spCoord (a i) * b.rawMap (m i) = g := by
  classical
  have f : (algebraMap K F).Flat := (RingHom.flat_algebraMap_iff ..).mpr inferInstance
  have sp := (S.pull_flat (L := L) b f sq rfl).span id (by simp)
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (sp.ge (Submodule.mem_top (x := S.mk g rg)))
  refine ⟨c.support, inferInstance, fun i => S.raw i.val, fun i => c i.val, fun i => S.reg _, ?_⟩
  refine (c.support.sum_attach (fun x => π'.spCoord (c x) * b.rawMap (S.raw x))).trans ?_
  simpa only [Finsupp.sum, map_sum, S.raw_smul, S.raw_pull, id_eq, S.raw_mk] using
    congrArg S.raw hc

lemma expansion [CompactSpace A] [QuasiSeparatedSpace A] {σ : Type}
    (sq : IsPullback b π' π (Sp.map (algebraMap K F)))
    {g : A' ⟶ PSpace σ} (h : (g.lineMap (O1 σ)).Isomorphic (b.lineMap L)) :
    ∃ (T : σ → Type) (_ : ∀ s, Fintype (T s))
      (m : ∀ s, T s → A.Raw) (a : ∀ s, T s → F),
      (∀ s i, L.Reg (m s i)) ∧
      HasCoords g (fun s => ∑ i, π'.spCoord (a s i) * b.rawMap (m s i)) := by
  obtain ⟨u,hu⟩ := LineBundle.isomorphic_iff.mp h
  have e := (generates_pull_X g).scale u
  rw [hu] at e
  choose T ft m a r k using fun s => section_expansion sq (e.reg s)
  exact ⟨T,ft,m,a,r,(hasCoords_pull_X g).scale_of u fun s => (k s).symm⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
