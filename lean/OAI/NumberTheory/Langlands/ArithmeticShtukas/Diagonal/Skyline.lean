module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Ray

/-!
# Building the sky

Protocol for obtaining a Sky with tested expansions from an Orchestra and a
stage Score. The Orchestra is the active library from Atmosphere, the Score
comes from the Compiler. Thus Skyline gives us the vertical data save JP.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S} {σ : SpoolData K}
  {s : Stage σ S} {O : Orchestra σ G H}

namespace Stage.Score

section
variable {B : s.I → Cloud} {F : ∀ i, TFun K (B i).N}
    (p : s.Score O.motif) (w : ∀ i, Weather G H (B i) (F i))
    (v : ∀ i, O.motif.Voice (B i) (F i))

@[instance_reducible]
def far : TFun s.D.N (s.U.brew B).N :=
  s.U.toSpool (fun i => (B i).wireMass)
    (fun i => s.U.afterEval (fun _ => σ) i (F i)) fun X =>
    let ⟨c,hc⟩ := X.2
    ⟨c,hc.mono fun i hi => ((v i).mass _).trans_le hi⟩

structure Sees (k : Sky s G H) (e : s.D.EmbOver (s.U.brew B) (far v)) : Prop where
  mat (X Y : s.D.N) (f : s.Line O.motif X Y) :
    e.mat (p.play X Y f) = s.U.bmat B (far v X) (far v Y) fun i => (v i).play (f i)
  move (m : s.I → S.Move) (n : ∀ i, (B i).S.Move) (h : ∀ i, (w i).Move (m i) (n i)) :
    e.emb.Move (s.U.cls m) (s.U.cls n)
  cut (d : ℝ) {X} (a : Sb (G.F X)) :
    e.emb.sub (k.w.cut d a) =
      s.U.bsub B d (far v (s.root X)) (fun i => (w i).cut d a)
  read {d X a code} (h : k.Desc d X a code) :
    e.emb.sub a =
      s.U.bsub B d (far v X) (fun i =>
        (((B i).W.eval d).map ((F i).map bip.snd)).push ((w i).cut d (code i)))

end

structure Covered (t : Tie G H) (p : s.Score O.motif) (k : Sky s G H) : Prop where
  laws : k.Laws t
  rays {B : s.I → Cloud} {F : ∀ i, TFun K (B i).N}
      (w : ∀ i, Weather G H (B i) (F i))
      (v : ∀ i, O.motif.Voice (B i) (F i))
      (h : ∀ i, O.Sings (w i) (v i)) :
    ∃ e, p.Sees w v k e
  fixed (X Y : s.D.N) (f : s.Row H.F X Y) :
    k.floor.hmat X Y f = p.play X Y (fun i => O.ho (f i))
  repeat_mat (X Y : s.D.N) (f : s.Line O.motif X Y) :
    k.exp.ex.mat (p.play X Y f) =
      s.U.bmat (fun _ => s.D) (s.spread X) (s.spread Y) (fun i => p.fixed (f i))

end Stage.Score

class SkylineKit : Prop where
  cover [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
      {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S} [G.Sound] [H.Sound]
      {σ : SpoolData K} {O : Orchestra σ G H} {t : Tie G H} {s : Stage σ S}
      {B : Cloud} {F : TFun K B.N} {w : Weather G H B F}
      {v : O.motif.Voice B F}
      (tie : t.Laws) (clear : w.Clear t) (long : w.Long)
      (laws : O.Laws t) (sings : O.Sings w v)
      (p : s.Score O.motif) :
    ∃ k : Sky s G H, p.Covered t k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
