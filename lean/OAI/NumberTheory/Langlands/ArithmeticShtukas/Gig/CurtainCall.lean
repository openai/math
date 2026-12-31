module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Curtain
public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SectionGeneration
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelStableAPI.StableAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.HasAttain
import OAI.NumberTheory.Langlands.Finale
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Partial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.FarPP
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.GigSpin
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed

/-! # CurtainCall -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

section

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}
variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] {X : B.R.N}

open Tower Cyc
local notation "L" => Level.full (T := T)

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LengthComplete B.R.G] [SectionGeneration]
open WireSys

section
omit [GenericKit.{0}] [LMS.CompletionTheory.{0}] [Rack.NatTransferWorks.{0,0}] [B.Valid] [T.Valid]
  [SecondCountableTopology T.K] [LengthComplete B.R.G] [SectionGeneration]

private lemma transfer {U : (Choir d).Sub} (closed : U.AttainClosed) :
    ((floor d).image U).AttainClosed := by
  apply Emb.attainClosed_image _ closed
  rw [Emb.range_incl]
  exact RightAct.attainClosed_fix _ _

end

variable [LevelSourceAPI] [HaveUnaryTape] [HaveAtlas]

omit [GenericKit.{0}] [LMS.CompletionTheory.{0}] [Rack.NatTransferWorks.{0,0}] [LengthComplete B.R.G] in
private lemma unramified {U : (Choir d).Sub} (closed : U.AttainClosed)
    (const : ∀ {X} {x : (Choir d).pred X}, Fixed x → U.mem x)
    (tones : ∀ {A : T.Atlas} [A.Valid] [A.Unit] {s : Shade d} {i : Note} {u : NNReal},
      i.mass < u → U.mem (chord A s i u)) :
    T.atLevel d.good ≤ (floor d).image U := by
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  refine SectionGeneration.generate A _ (transfer closed) ?_ _ d.good_closed ?_
  · intro X x m
    exact ⟨⟨x,T.mem_atLevel.mpr fun _ _ => (L).mem_constants.mp m _⟩,const m,rfl⟩
  intro s ms steady i u p
  exact ⟨chord A ⟨s,ms,steady⟩ i u, tones p,rfl⟩

variable [HaveMask]

private lemma access [LevelStableAPI] (b : w.Setlist) (sep : w.Separates)
    (x : (Choir d).pred X) : w.check.Has x := by
  refine (Emb.app_mem_image (U := b.valid.access) (f := floor d)).mp ?_
  refine LevelStableAPI.descend T _ d.joined _ d.good_closed (transfer b.closed) ?_
    (unramified b.closed b.const_has b.chord_has) ?_ x.property
  · rintro g hg X _ ⟨x,hx,rfl⟩
    exact ⟨_,stable hx hg,rfl⟩
  · intro g hg k
    rw [d.joined_eq,Subgroup.mem_iInf]
    exact fun n => sep n g hg (fun x hx _ => k ⟨x,hx,rfl⟩)

private lemma encores [LevelStableAPI] [Rack.DeleteAPI.{0,0}] [(F.seq (genT C)).wireSys.Attained]
    (h : w.Parade) : ∃ a, w.Encores a := by
  have b : w.Setlist := { h with closed := h.valid.access_attain h.buffer }
  obtain ⟨a,k⟩ := h.valid.showtime (access b h.separates)
  refine ⟨a,k,chorus b.valid k (fun x hx => ?_),fun A _ _ => b.rhythm k,k.refrain b.valid⟩
  refine b.jump k ((Emb.app_mem_image (U := Film.lates b.valid k) (f := floor d)).mp ?_)
  exact unramified (Film.lates_attain b.valid k h.buffer)
    (fun fix => Film.Late.static (fun _ _ => b.const_gen k fix))
    (fun p => (b.chord_jump k p).late) hx

end

open FundamentalCurve in
public theorem curtainAPI [Rack.NatTransferWorks.{0,0}] [Rack.DeleteAPI.{0,0}] [HaveMask]
    [LevelSourceAPI] [HaveUnaryTape] [SectionGeneration] [LevelStableAPI] [HaveAtlas] :
    CurtainAPI where
  encores := encores

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
