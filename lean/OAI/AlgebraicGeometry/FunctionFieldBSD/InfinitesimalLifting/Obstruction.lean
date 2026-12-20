module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.NormalFrame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.EmbMap
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.BundleH
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.CorrectedLift

/-! # The obstruction classes

First connecting class of 1 is an obstruction to embedded lifting, and
on vanishing we construct a lift. Its image in tangent H² is particularly
well-behaved: on a map it's pushed along the derivative.
 -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Emb

open Bundle

variable {B A k : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B] {s : Step B A k} (d : Emb s)
variable [IsArtinianRing B]

lemma sesT : SES d.deriv d.normal := by
  intro _ _ _ x
  exact ⟨d.deriv_inj x, d.exact_deriv x, d.normal_surj x⟩

lemma sesN : SES d.aug.incl d.aug := by
  intro _ _ _ x
  refine ⟨Subtype.val_injective, fun v => ?_, d.aug_surj x⟩
  exact ⟨fun h => ⟨⟨v,h⟩, rfl⟩, by rintro ⟨w,rfl⟩; exact w.property⟩

def ob : d.N.H 1 := d.sesN.conn (by decide) (oneClass _)

def ob2 : d.T.H 2 := d.sesT.conn (by decide) d.ob

lemma liftable [IsArtinianRing A] [IsLocalRing A] (h : d.ob = 0) : Liftable s.q d.i := by
  obtain ⟨v, hv⟩ := (d.sesN.les.right (show (0 : ℤ) + 1 = 1 by decide) _).mp h
  obtain ⟨w,rfl⟩ := d.E.sheaf.hZero.surjective v
  change d.aug.sheaf.H 0 _ = _ at hv
  rw [ModSh.Hom.H_hZero, oneClass] at hv
  have eq := (unit d.Z.X).sheaf.hZero.injective hv
  exact (d.correction w (fun z => congrArg (fun t => t.app z ()) eq)).some.liftable

lemma liftable₂ [IsArtinianRing A] [IsLocalRing A] (h : d.ob2 = 0)
    (sur : Function.Surjective (d.deriv.H 1)) : Liftable s.q d.i := by
  apply d.liftable
  obtain ⟨v, e⟩ := (d.sesT.les.right (show (1 : ℤ) + 1 = 2 by decide) _).mp h
  exact e.symm.trans ((d.sesT.les.mid 1 v).mpr (sur v))

namespace Map

variable {d} {e : Emb s} (m : d.Map e)

lemma ob_pull : e.N.pullH m.Z.hom 1 e.ob = m.dN.H 1 d.ob := by
  let a : (unit d.Z.X).Hom ((unit e.Z.X).pull m.Z.hom) := (unit _).id
  have k := d.sesN.conn_nat (e.sesN.pull m.Z.hom) m.dN m.dE a
    (Bundle.Hom.ext (fun _ _ => rfl)) (Bundle.Hom.ext (fun x => m.aug_sq x))
    (show (0 : ℤ) + 1 = 1 by decide) (oneClass _)
  rw [ob, ob, ← e.sesN.conn_pull, ← k]
  congr 1
  exact (pullH_one m.Z.hom).trans (Hom.id_H (oneClass d.Z.X)).symm

lemma ob2_pull : e.T.pullH m.Z.hom 2 e.ob2 = m.dT.H 2 d.ob2 := by
  rw [ob2, ob2, ← e.sesT.conn_pull, m.ob_pull]
  exact d.sesT.conn_nat (e.sesT.pull m.Z.hom) m.dT m.dP m.dN
    (Bundle.Hom.ext (fun x => m.deriv_sq x)) (Bundle.Hom.ext (fun x => m.normal_sq x))
    _ _

end Map

lemma ob_eq_zero (pb : IsPullback d.i d.X.π d.Y.π (Sp.map s.q)) : d.ob = 0 := by
  have p : IsPullback d.j d.Z.π d.Y.π (Sp.map s.ρ) := by
    rw [Step.ρ, Sp.map_comp]
    exact d.red.pb.paste_horiz pb
  have e : d.N.id = 0 := Bundle.Hom.ext (fun x v => by
    obtain ⟨u,rfl⟩ := d.normal_surj x v
    exact (d.exact_deriv x u).mpr ((diffIso p x).2 u))
  rw [← Hom.id_H d.ob, e, Hom.zero_H]
  rfl

end Emb

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
