module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.Mixed
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.ProjectiveMap
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.Rates

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Boundary.Table s J S B KJ KS KB)
variable [DomainLaws] [PureDomainLaws] (s₀ : Dress s S KS) (b : Dress s B KB) (h : KS = blue S)

lemma mixed_passage : ∃ k, Nonempty (Passage (mixedSong c s₀ b h) k) := by
  let := s₀.q
  let := b.q
  obtain ⟨F⟩ := b.flank.forms
  obtain ⟨A⟩ := b.flank.atlas
  obtain ⟨a⟩ := c.fourierModel F ⟨s₀.flank.cm,b.flank.cm⟩
  obtain ⟨d,z,p⟩ := a.pool A.C A.rational.u
  have := a.fact
  let := a.form
  obtain ⟨v,qv,eq,t⟩ := p.center a.surj
  let P := A.page z
  have zU : z ∈ P.U := A.through _
  choose rate w bound qw read using
    p.read P zU (A.zeros _) (fun _ => ⟨_,rfl⟩) qv eq
  let k : GeometricPeriods b.flank := ⟨A.C,A.rational,P,rate,bound⟩
  refine ⟨k,passage _ _ a.vopen.openImm_val a.cm a.proj
    (fun x y e => (c.level.proj y).symm.trans (congrArg c.R e)) (a.u d) qv (QMorphAt.pi qw) ?_⟩
  filter_upwards [eventually_comap.mp (t.and (eventually_all.mpr read)),
    qv.tendsto.eventually (P.zo.mem_qnhds P.defined (by rw [eq]; exact zU))]
    with x hx xu y e
  let d' : a.H := ⟨y,show J.proj s KJ y ∈ a.V from
    (show J.proj s KJ y = x.val from e) ▸ x.property⟩
  have ey : a.u d' = x := Subtype.ext e
  obtain ⟨cen,r⟩ := hx d' ey
  rw [ey] at cen r
  apply k.awaits _ y _ xu _ _ (fun i => (r i).1) (fun i m => ((r i).2 m).1)
  · intro i hi N hN
    exact a.convert_high A.C d' (p:=fun x => P.z x.1 i / x.2 ^ rate i ∈ N)
      (((r i).2 hi).2 hN)
  · intro N hN
    exact a.convert_high A.C d' (p:=fun x => x.1 ∈ N) (cen hN)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
