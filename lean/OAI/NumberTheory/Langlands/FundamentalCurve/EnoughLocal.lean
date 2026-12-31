module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughParam
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
public import OAI.NumberTheory.Langlands.FiniteContactTail.FiniteTail
public import OAI.NumberTheory.Langlands.ArchNoZero
public import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveContact.FieldWave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.ArtinBound
public import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteReg
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Consequences

/-!
# Local-parameter spine (full, including contacts)
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve

class EnoughLocal : Prop extends EnoughParam where
  [haveWave : HaveWave]
  [haveDiff : HaveNoDiffusion]
  [haveContact : HaveContact]
  [havePicardTrace : HavePicardTrace]
  [havePicardWave : HavePicardWave]
  [haveField : Wave.FieldAPI]
  finiteContact {B : Base} [B.Valid] (T : Tower B) [T.Valid] : FullFiniteContact T.K
  archContact {B : Base} [B.Valid] (T : Tower B) [T.Valid] : FullArchContact T.K
  fieldWave {B : Base} [B.Valid] (T : Tower B) [T.Valid] : FieldWaveContact T.K
  finiteTail {B : Base} [B.Valid] (T : Tower B) [T.Valid] : FiniteContactTail T.K
  archNoZero {B : Base} [B.Valid] (T : Tower B) [T.Valid] : ArchNoZero T.K
  artinBound {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Wave.ArtinBound T.K
  moment {B : Base} [B.Valid] (T : Tower B) [T.Valid] : FiniteMoment T.K
  outside {B : Base} [B.Valid] (T : Tower B) [T.Valid] : FiniteOutside T.K
  reg {B : Base} [B.Valid] (T : Tower B) [T.Valid] [Reg.Cutoff T.K] : FiniteReg T.K

attribute [instance] EnoughLocal.haveWave EnoughLocal.haveDiff EnoughLocal.haveContact
  EnoughLocal.havePicardTrace EnoughLocal.havePicardWave EnoughLocal.haveField
  EnoughLocal.finiteContact EnoughLocal.archContact EnoughLocal.fieldWave EnoughLocal.finiteTail
  EnoughLocal.archNoZero EnoughLocal.artinBound EnoughLocal.moment EnoughLocal.outside EnoughLocal.reg

end OAI.NumberTheory.Langlands.FundamentalCurve
