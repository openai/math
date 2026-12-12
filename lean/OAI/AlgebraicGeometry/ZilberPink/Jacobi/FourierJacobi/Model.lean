module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Gauge
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Mahler
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Specialization

/-!
# Open Jacobi model from Fourier coefficients

We send normalized coefficients to the Boundary descent result.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)

variable [DomainLaws] [PureDomainLaws] [QForm (B.Base s KB)] (F : Forms c.venue)

variable [QForm (S.Base s KS)]

structure FourierExpansion where
  marks : c.Marks
  p : F.ι × ℕ
  O : Set (S.Base s KS)
  ne : O.Nonempty
  opens : ZO O
  defined : Defined O
  pin (y) : S.proj s KS y ∈ O → c.C F p.1 p.2 (c.zero y) ≠ 0

open Mahler PowerSeries in
lemma beam (m : c.Marks) : Nonempty (c.FourierExpansion F) := by
  have := DomainLaws.smooth c.crispS s
  have := DomainLaws.manifold S
  have := DomainLaws.t2 S
  have := c.primeS.lights.simply
  refine ( pivot (g:=fun y (i : F.ι × ℕ) => c.C F i.1 i.2 (c.zero y))
    (DomainLaws.proj_hol S s KS) (DomainLaws.cover c.crispS s)
    (fun i j x => regAt_pi.mp ((c.C_hol F _ _ _).comp (c.dom.zero_hol x)) j)
    (fun y => by obtain ⟨i,n,h⟩ := c.C_ne F (c.zero y); exact ⟨(i,n),h⟩) ?_).elim (by rintro p ⟨O,n,o,d,h⟩; exact ⟨⟨m,p,O,n,o,d,h⟩⟩)
  intro y p h
  let v := c.C F p.1 p.2 (c.zero y)
  have b : c.basisVec F (c.zero y) v := ⟨c.C_mem ..,h⟩
  refine ⟨fun j => coeff j.2 (T (c.solo F (c.zero y) v j.1)),
    fun j => b.C_eq _ _,fun L hL => ?_⟩
  have e (i) := c.tidy F m b rfl (c.W1,i) hL
  simp_rw [c.bars_one] at e
  exact (eventually_all.mpr e).mono fun _ hr j => hr j.1 j.2

namespace FourierExpansion
variable {c F} (b : c.FourierExpansion F)

lemma basis {x} (h : S.proj s KS (c.r x) ∈ b.O) : c.gauge_ok F b.p x :=
  c.gauge_basis F b.p (b.pin _ h)

lemma alg (i n) {y} (h : S.proj s KS y ∈ b.O) (r : c.Wrat) :
    IsAlgebraic (fld (S.proj s KS y)) (c.strand F b.p (i,n) (J.act r.val (c.zero y))) := by
  let v := c.C F b.p.1 b.p.2 (c.zero y)
  have d : c.basisVec F (c.zero y) v := ⟨c.C_mem ..,b.pin _ h⟩
  have e := (c.tidy F b.marks d rfl (r,i)).alg n
  have g := c.gauge_act F b.p (c.wr_moves r)
    (by rw [r.property.2]; exact (J.Gamma KJ).one_mem) (c.zero y)
  rw [c.gauge_zero] at g
  rw [c.strand_coeff F b.p (c.gauge_ok_ne F b.p (g.trans_ne (c.A_ne F _ d.2))),g]
  exact e

lemma frames : c.Frames KJ b.O (c.strand F b.p) where
  nonempty := b.ne
  opens := b.opens
  defined := b.defined
  hol i _ h := c.strand_hol F b.p i (b.basis h)
  invariant i x h g hg :=
    (c.strand_transform F b.p i (b.basis h) (J.Gamma_moves KJ hg) (c.level.lev_mem hg)
      ((c.C_gamma F _ _ hg x).trans (one_smul ℂ _).symm)).trans (one_mul _)
  homogeneous i := ⟨i.2,fun x h z => c.strand_transform F b.p i (b.basis h)
    (c.dom.n_moves z) (by rw [c.grp.lev_n]; exact (J.Gamma KJ).one_mem) (c.C_n F _ _ x z)⟩
  algebraic i _ h g hg l := b.alg i.1 i.2 h ⟨g,hg,l⟩
  sep {x y} hx e t := by
    have u := b.basis hx
    have v := b.basis (show S.proj s KS (c.r y) ∈ b.O from e ▸ hx)
    apply basisVec.sep u v (fun i => PowerSeries.ext fun n => ?_)
    rw [← c.strand_coeff F b.p u,← c.strand_coeff F b.p v,t]

end FourierExpansion

/-- Model over qbar with algebraic Fourier-Jacobi coefficients. -/
structure FourierModel extends c.FourierExpansion F where
  V : Set (J.Base s KJ)
  [fact : Fact (ZLC V)]
  [form : QForm V]
  vne : V.Nonempty
  vopen : ZO V
  sub : V ⊆ c.R ⁻¹' O
  cm (x : V) : J.CM x.val → QPt x
  proj : QMorph (fun x : V => c.R x.val)
  coeff (i : F.ι) (n : ℕ) : V → ℂ
  qm (i n) : QMorph (coeff i n)
  read (i n x h) : coeff i n ⟨J.proj s KJ x,h⟩ = c.strand F p (i,n) x

attribute [instance] FourierModel.fact FourierModel.form

lemma fourierModel (m : c.Marks) : Nonempty (c.FourierModel F) := by
  obtain ⟨b⟩ := c.beam F m
  obtain ⟨V,vne,vopen,sub,_,_,cm,proj,f⟩ := c.descends m.small b.frames
  choose a qm e using f
  exact ⟨{b with
    V, vne, vopen, sub, cm, proj
    coeff := fun i n => a (i,n)
    qm := fun _ _ => qm _
    read := fun _ _ => e _ }⟩

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
