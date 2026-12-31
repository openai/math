module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sky
public import OAI.NumberTheory.Langlands.Cloud.EmbOver
public import OAI.NumberTheory.Langlands.UFrame.SpoolMap

/-!
# Reading a vertical sky

A `Ray` gives a proposed reading of active horizontal cuts at a
single point (e.g., a remote lag and a point near a vertex on the disk).
It need *not* be a specialization. Instead, in a family of rays,
the readings should give actual specializations **in the brew**.

Compatibility field `read` lets us prove commutation of FFV with
the expansion: every cut in D is a projected specialized cut `Script`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  (σ : SpoolData K) (G : Stock K S)

/-- Point in a pitch for reading a vertical sky. -/
structure Ray where
  B : Cloud
  F : TFun K B.N
  rank (X) : B.W.rank (F X) = σ.mass X
  region : S.Region → B.S.Region
  move : S.Move → B.S.Move
  live (d : ℝ) {X} : Sb (G.F X) → Sb (B.W.eval d (F X))

variable {σ} (s : Stage σ S) {I : Type} (U : UFrame I)

/-- Family of rays, carrying angle addresses. -/
structure Light (s : Stage σ S) (G : Stock K S) (U : UFrame I) where
  here : I → s.I
  tends : Tendsto here U.f s.U.f
  ray : I → Ray σ G

variable {s G U} (b : Light s G U)

namespace Light

/-- Target clouds. -/
abbrev air (i) := (b.ray i).B

def page (d : ℝ) (X : s.D.N) (code : Script s G X) (i : I) :
    Sb ((b.air i).W.eval d ((b.ray i).F (s.atAngle (b.here i) X))) :=
  (((b.air i).W.eval d).map ((b.ray i).F.map bip.snd)).push
    ((b.ray i).live d (code (b.here i)))

variable [Serre.Available.{0}] [Brew]

abbrev field := U.brew b.air

/-- Expand wires literally at the requested angle addresses. -/
@[instance_reducible] def send : TFun s.D.N b.field.N :=
  U.toSpool (fun i => (b.air i).wireMass)
    (fun i => s.U.afterEval (fun _ => σ) (b.here i) (b.ray i).F) fun X =>
    let ⟨c,hc⟩ := X.2
    ⟨c,(b.tends.eventually hc).mono fun i hi => ((b.ray i).rank _).trans_le hi⟩

abbrev Emb := s.D.EmbOver b.field b.send

end Light

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {H : Stock K S}

structure Sky.Read (g : Sky s G H) (b : Light s G U) (e : b.Emb) : Prop where
  move (m : s.I → S.Move) :
    e.emb.Move (s.U.cls m) (U.cls fun i => (b.ray i).move (m (b.here i)))
  carries (a : s.I → S.Region) :
    e.emb.Carries (s.U.cls a) (U.cls fun i => (b.ray i).region (a (b.here i)))
  cut (d : ℝ) {X} (p : Sb (G.F X)) :
    e.emb.sub (g.w.cut d p) =
      U.bsub b.air d (b.send (s.root X)) (fun i => (b.ray i).live d p)
  read {d X a code} (h : g.Desc d X a code) :
    e.emb.sub a = U.bsub b.air d (b.send X) (b.page d X code)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
