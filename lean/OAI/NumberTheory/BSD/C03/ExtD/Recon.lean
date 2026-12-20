module

public import OAI.NumberTheory.BSD.C03.ExtD.CostTens
public import OAI.NumberTheory.BSD.C03.ExtD.ReconHyp
public import OAI.NumberTheory.BSD.Cat.Gen.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Cyl.Retain
public import OAI.NumberTheory.BSD.C03.ExtD.Pull
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Basic

/-!
# Costs after reconstruction

Simply restrict to retained cuts. If enough optimizers are retained,
the slopes are unchanged. Under the hypotheses for the reverse criterion,
the reconstructed costs obey the exact degree grid and tilted convolution.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C03.ExtD
open ShaFiniteness Stage Cat
open scoped ShaFiniteness.AddSeed

namespace Costs

variable {S : AddSeed} [S.Tensor] {G : Stage} [G.Tensor] {m : S.Model G} [m.Monoidal]
         {A : Ambient m} {ret : ∀ x, (A.obj x).Cut → Prop}
         (c : Costs A.model) (B : A.Reconstruction ret)

@[expose] def reconstruct : Costs (m.post B.J) :=
  c.pull B.link (fun f => (B.rel f).eq)

theorem reconstruct_reg (x : S.Obj) (U) :
    ((c.reconstruct B).d x).reg U ↔ (c.d x).reg ((B.link x).cut U) :=
  Iff.rfl

theorem reconstruct_d (x : S.Obj) (U) :
    ((c.reconstruct B).d x).d U = (c.d x).d ((B.link x).cut U) :=
  rfl

theorem reconstruct_dense (rd : c.RetDense ret) (x : S.Obj) :
    Dense {U | ((c.reconstruct B).d x).reg U} :=
  (B.link x).dense_backDegree (c.d x) (ret x) (B.ret_iff x) (rd x)

theorem retained_push (x : S.Obj) (p : Penalty ((m.post B.J).obj x).Cut) :
    ∀ U ∈ p.push (B.link x).cut, ret x U := by
  intro U h
  obtain ⟨V,_,rfl⟩ := (p.mem_push _ _).mp h
  exact B.retained V

theorem reconstruct_call (mx : c.MaxKept ret) (x : S.Obj) (p) :
    (((c.reconstruct B).d x).penalize p).call =
      ((c.d x).penalize (p.push (B.link x).cut)).call := by
  funext t
  change ((((B.link x).backDegree (c.d x)).penalize p).call t) = _
  rw [(B.link x).penalize_backDegree]
  apply (B.link x).call_backDegree
  obtain ⟨U,hr,h⟩ := mx x _ (retained_push B x p) t
  obtain ⟨V,rfl⟩ := (B.ret_iff x U).mp hr
  exact ⟨V,h⟩

theorem reconstruct_law (mx : c.MaxKept ret) (x : S.Obj) (p) :
    (((c.reconstruct B).d x).penalize p).law =
      ((c.d x).penalize (p.push (B.link x).cut)).law := by
  apply Law.ext_call
  intro t
  rw [(((c.reconstruct B).closed x).penalize p).call_law,
      ((c.closed x).penalize _).call_law,
      c.reconstruct_call B mx]

theorem reconstruct_var {x y} (e : m.obj x ≅ₒ m.obj y) {L}
    (h : c.Var x y (A.act.mapIso e) L) :
    (c.reconstruct B).Var x y (B.J.mapIso e) L :=
  c.pull_var (x := x) (y := y) B.link (fun f => (B.rel f).eq)
    (B.J.mapIso e) (A.act.mapIso e) (B.natural e.hom).eq h

end Costs

class ReconstructionTheorem : Prop where
  reconstruct_grid_tilted {S : AddSeed.{2,1}} [S.Tensor] {G : Stage} [G.Tensor]
    {m : S.Model G} [m.Monoidal] {A : Ambient m} {ret : ∀ x, (A.obj x).Cut → Prop}
    (c : Costs A.model) (B : A.Reconstruction ret)
    (mx : c.MaxKept ret) (lower : c.RightLower ret) (upper : c.CallUpper ret) :
    (c.reconstruct B).Grid ∧ (c.reconstruct B).Tilted

namespace Costs

export ReconstructionTheorem (reconstruct_grid_tilted)

end Costs
end OAI.NumberTheory.BSD.C03.ExtD
