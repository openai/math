module
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Freeze
public import OAI.NumberTheory.BSD.C05.Grid.Sect.DTest
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Diag
import OAI.NumberTheory.BSD.Cat.Ultra.Matrix
public import OAI.NumberTheory.BSD.Cat.Ultra.Single
public import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
# Transfer of finite tests
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Filter Topology
namespace OAI.NumberTheory.BSD.C05
namespace DTest

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable (t : DTest ι)

section Transport

variable {I : Type*} {C : I → Stage} {D : Stage} {P : Transport C D}
variable {X : ∀ i, GDiag M ι (C i)} {x : GDiag M ι D}
variable (l : Rep.Link P X x) (W : DWidth ι)

def linkDom : P.Link (fun i => t.dom (X i) W) (t.dom x W) :=
  .pi (fun c => l.cell (t.src c) W)

def linkCod : P.Link (fun i => t.cod (X i) W) (t.cod x W) :=
  .pi (fun r => l.cell (t.tgt r) W)

theorem rel_entry (r c) :
    (l.cell (t.src c) W).relHom (l.cell (t.tgt r) W)
      (fun i => t.entry (X i) W r c) (t.entry x W r c) := by
  by_cases h : t.mat r c = 0
  · simp only [entry_of_zero _ _ _ h]
    exact Transport.Link.rel_zero ..
  · simp only [entry_of_le _ _ _ (t.incidence h)]
    exact (map_zsmul ((l.cell (t.src c) W).mapAdd (l.cell (t.tgt r) W)) _ _).trans
      (congrArg (_ • ·) (l.rel_res (t.incidence h) W))

theorem rel_eqn :
    (t.linkDom l W).relHom (t.linkCod l W) (fun i => t.eqn (X i) W) (t.eqn x W) :=
  Transport.Link.rel_matrix (t.rel_entry l W)

variable [P.Exact]

/-- Transport solutions of a test. -/
def link : P.Link (fun i => t.obj (X i) W) (t.obj x W) :=
  (t.linkDom l W).sub (t.rel_eqn l W).ker

theorem rel_incl :
    (t.link l W).relHom (t.linkDom l W) (fun i => t.incl (X i) W) (t.incl x W) :=
  (t.linkDom l W).rel_incl _

theorem rel_proj (c) :
    (t.link l W).relHom (l.cell (t.src c) W)
      (fun i => t.proj (X i) W c) (t.proj x W c) :=
  (Transport.Link.rel_eval (fun c => l.cell (t.src c) W) c).comp (t.rel_incl l W)

include l in
theorem tendsto_vol {u : Ultrafilter I} {s : I → ℝ} (h : P.Limit u s) :
    Tendsto (fun i => s i * t.vol (X i) W) u (𝓝 (t.vol x W)) :=
  h.tendsto_vol (t.link l W)

end Transport

section Post

variable {C D : Stage} (d : GDiag M ι C) (W : DWidth ι) (F : AddFun C D)

def postRoot : Rep.Link F.transport (fun _ => d) (d.post F) where
  app j := (F.root (d.obj j)).transport
  rel_map a h := F.root_rel_map (d.map a h)

variable [F.Exact]

def postLink : F.Link (t.obj d W) (t.obj (d.post F) W) :=
  (t.link (postRoot d F) W).desingle

theorem post_rel_proj (c) :
    (t.postLink d W F).relHom (F.root (d.cell (t.src c) W)) (t.proj d W c) (t.proj (d.post F) W c) :=
  t.rel_proj (postRoot d F) W c

theorem vol_post [F.Vol] : t.vol (d.post F) W = t.vol d W :=
  (t.postLink d W F).vol

theorem vol_post_of_scales {s : ℝ} (h : F.Scales s) :
    t.vol (d.post F) W = s * t.vol d W :=
  (t.postLink d W F).vol_of_scales h

end Post

section Reframe

variable {κ σ : Bool → Type} [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
variable {C : Stage}
variable (r : Reframe (DFace.Tiny (ι := ι)) (DFace.Tiny (ι := σ)))
variable (d : GDiag M σ C) (W : DWidth ι)

theorem entry_reframe (i j) :
    t.entry (d.reframe r) W i j = (t.push r.face r.mono).entry d (r.width W) i j := by
  by_cases h : t.mat i j = 0
  · rw [t.entry_of_zero _ _ h, (t.push r.face r.mono).entry_of_zero _ _ h]
  · rw [t.entry_of_le _ _ (t.incidence h),
      (t.push r.face r.mono).entry_of_le _ _ (r.mono (t.incidence h)), d.res_reframe]
    rfl

theorem eqn_reframe :
    t.eqn (d.reframe r) W = (t.push r.face r.mono).eqn d (r.width W) :=
  congrArg Obj.Hom.matrix (funext fun i => funext fun j => t.entry_reframe r d W i j)

theorem vol_reframe :
    t.vol (d.reframe r) W = (t.push r.face r.mono).vol d (r.width W) :=
  congrArg (fun f : t.dom (d.reframe r) W ⟶ₒ t.cod (d.reframe r) W => f.ker.sub.vol)
    (t.eqn_reframe r d W)

variable (s : DSplit ι κ σ) {p : DFace κ} (hp : p.Point)

/-- Push the test by freezing the point p. -/
@[implicit_reducible] def freeze : DTest σ :=
  t.push (s.freeze hp 0).face (s.freeze hp 0).mono

theorem src_freeze (c) :
    (t.freeze s hp).src c = ⟨_, s.joinFace_tiny (t.src c).2 hp⟩ := rfl

theorem tgt_freeze (i) :
    (t.freeze s hp).tgt i = ⟨_, s.joinFace_tiny (t.tgt i).2 hp⟩ := rfl

theorem vol_freeze (V : DWidth κ) :
    t.vol (d.freeze s hp V) W = (t.freeze s hp).vol d (s.joinWidth W V) :=
  t.vol_reframe (s.freeze hp V) d W

end Reframe

end DTest
end OAI.NumberTheory.BSD.C05
