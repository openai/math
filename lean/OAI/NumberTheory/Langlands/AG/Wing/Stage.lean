module

public import OAI.NumberTheory.Langlands.AG.Gr.Stage
public import OAI.NumberTheory.Langlands.AG.GD.Approximate
public import OAI.NumberTheory.Langlands.AG.Wing.Fire.Torch.Show
public import OAI.NumberTheory.Langlands.AG.Wing.Clean
public import OAI.NumberTheory.Langlands.AG.Wing.Fire.Ramp

/-! # API: approximation for clean wings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

variable {k : Type} [Field k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

section
variable {p}
variable {X T : Space k} {ι : Type} {u : Stem X ι} {F : Fire p u T}
variable {G : GD T} {L : F.Torch G}
variable {H : GD (X.perfection p)} {m : GD.Map H G F.sp}

structure Fire.Torch.Show.Approximable (D : L.Show m) : Prop where
  C : GD.Approximable p D.C.gd
  S : GD.Approximable p D.S.gd
  Q : GD.Approximable p D.Q.gd
  joint : GD.Approximable p D.D.gd

end

variable (k) in
class TorchAPI : Prop where
  stage {X T : Space k} {ι : Type} {u : Stem X ι} {F : Fire p u T} {G : GD T}
      (L : F.Torch G) {d} (clean : u.Clean d) (aff : IsAffine X)
      {B} [Gr B] (actor : Gr.Actor B) (a : Gr.Ac B X) (airy : (a.perfection p).gd.Airy)
      (m : GD.Map (a.perfection p).gd G F.sp)
      (ideal : a.gd.KeepsIdeal u.ideal) (ramp : F.Ramp G) (foot : F.Foot) :
    ∃ D : L.Show m, D.Approximable

end OAI.NumberTheory.Langlands.AG.Wing
