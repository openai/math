module

public import OAI.NumberTheory.BSD.C07.Spin.Spec
public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.Central.Arith.Pull
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.Poly.LinkAPI
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C12.Test.Subst
public import OAI.NumberTheory.BSD.C12.Test.Limit
public import OAI.NumberTheory.BSD.C12.Test.Short
import OAI.NumberTheory.BSD.C07.Spin.Twirl
import OAI.NumberTheory.BSD.C07.Spin.Sound
import OAI.NumberTheory.BSD.Central.Arith.Diag

/-!
# Twirl theorem

Finalize Spin (single quaternion): assemble the finite
measurements and orbit. We get a standard motion, with
single-quaternion update.

Then use sector induction to twirl.
-/

open Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable [ArithSys.Build]

private theorem exists_drift {ι : Type} (u : Ultrafilter ι) [UFree u]
    {S : ArithSys} {T : ι → ArithSys}
    (V : ∀ i, Load S (T i))
    (rank : Tendsto (fun i => (V i).J.vol) u (𝓝 1)) :
    ∃ (U : ArithSys) (P : ArithSys.Transport u T U) (W : Load S U),
      Nonempty (Drift P V W) := by
  obtain ⟨U,P,_⟩ := ArithSys.exists_limit u T
  have a := P.F.admN rank.isBoundedUnder_le
  let e i := (V i).ext
  let W : Load S U := ⟨P.diag e, P.F.N.obj a⟩
  exact ⟨U,P,W,⟨P.diagAccompanies e, P.F.nbLink (P.F.N.root a)⟩⟩

private theorem has_orbit [EP.EulerAPI] {E : Geo} {S : ArithSys}
    (s : Spindle E S) : Nonempty (Orbit s) := by
  obtain ⟨_,_,_,⟨d⟩⟩ := exists_drift Window.U s.load s.tendsto_load
  exact ⟨_,_,_,d⟩

variable [MarkAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI]
  [VoiceBuildAPI] [Probes.API] [Probes.LimitAPI] [Probes.ShortAPI]

private theorem dance (spin : CanSpin) : CanDance (fun _ => id) := by
  apply sector_induction CanDance (CanDance.sector spin) CanDance.mul
  intro f h meas conv E S P hP
  choose T V m d using fun i => h i hP
  obtain ⟨_,_,_,⟨D⟩⟩ := exists_drift (hyperfilter ℕ) V
    (tendsto_const_nhds.congr (fun i => (d i).rank.symm))
  exact ⟨_,_,_,D.dance hP.gen d meas conv⟩

variable [LexMod.XPAPI] [LexMod.XPStageAPI] [AG.stage.PDDAPI]
  [LexSiteAPI] [Probes.SubstAPI] [EP.EulerAPI]
  [LexCogenAPI] [AG.EncodeAPI] [EP.LinkAPI] [EP.TestAPI]

private theorem spin : CanSpin := by
  intro E S P hP q
  let s : Spindle E S := ⟨P,hP,q⟩
  obtain ⟨o⟩ := has_orbit s
  refine ⟨_,o.V,o.spin,o.rank,o.standard s.tuned,?_⟩
  intro p r X u hu
  obtain ⟨J⟩ := s.has_joint hu.duet
  exact o.update s.tuned hu J.chime

public theorem twirlAPI [ArithSys.Pull] : TwirlAPI :=
  CanDance.twirl (dance spin)

end OAI.NumberTheory.BSD.Spin
