module

public import OAI.NumberTheory.BSD.C05.Action.Spec
public import OAI.NumberTheory.BSD.C05.Env.Exist
public import OAI.NumberTheory.BSD.C05.TensorWall.Extend
public import OAI.NumberTheory.BSD.C05.Sep.Rich
public import OAI.NumberTheory.BSD.C05.Grid.Vol.API
public import OAI.NumberTheory.BSD.C05.Grid.Select.API
public import OAI.NumberTheory.BSD.C05.Grid.Raise.API
public import OAI.NumberTheory.BSD.C05.DSys.Gap
import OAI.NumberTheory.BSD.C05.Action.Conic
import OAI.NumberTheory.BSD.C05.Grid.Ultra.OK
import OAI.NumberTheory.BSD.C05.Env.Comp
import OAI.NumberTheory.BSD.C05.Sep.Transfer
import OAI.NumberTheory.BSD.MRP.Catalyst.Ultra
import OAI.NumberTheory.BSD.C04.Herm.Det

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Action

open ShaFiniteness Stage Doubling Filter

/-! ### Extension book-keeping -/

def Goal (b : Type) [Finite b] (M : MarkAlg) {A : Env} (W : TensorWall ℚ A.C) : Prop :=
  ∃ (B : Env) (I : Type) (u : Ultrafilter I) (e : A.Ext B u)
    (W' : TensorWall ℚ B.C),
    B.C.Full ∧ Nonempty (W.Link e.F W') ∧ Nonempty (Trio b M B.scalars W')

variable {b : Type} [Finite b] {M : MarkAlg} {A B : Env} {ι : Type} {u : Ultrafilter ι}
variable {Y : TensorWall ℝ A.C} {P : Pad b A.C}

lemma goal_link {W : TensorWall ℚ A.C} {W' : TensorWall ℚ B.C}
    (e : A.Ext B u) (l : W.Link e.F W') (h : Goal b M W') :
    Goal b M W := by
  obtain ⟨_, _, _, f, _, full, ⟨m⟩, t⟩ := h
  exact ⟨_, _, _, e.trans f, _, full, ⟨l.trans m⟩, t⟩

lemma goal_proj (e : A.Ext B u) (h : Goal b M (Y.proj e.F).rat) :
    Goal b M Y.rat :=
  goal_link e (Y.linkProj e.F).rat h

def free : Ultrafilter ℕ := Ultrafilter.of atTop

lemma free_le : (free : Filter ℕ) ≤ atTop :=
  Ultrafilter.of_le _

local instance : UFree free :=
  ⟨id, tendsto_id.mono_left free_le⟩

lemma volumes (Y : TensorWall ℝ A.C) (r : ℝ) (hr : 0 < r) :
    ∃ X : A.C.Obj, X.vol = r := by
  refine ⟨Y.obj (r • (1 : Herm Unit ℝ)), ?_⟩
  rw [Y.vol, Herm.delta_smul hr.le, Herm.delta_one]
  simp

variable [Env.ExtensionAPI]

lemma goal_clones (p : P.FromWall Y) (clones : HasClones (slots b) M (.id _) P) :
    Goal b M Y.rat := by
  obtain ⟨B, ⟨e⟩⟩ := A.extend free
  refine ⟨_, _, _, e, _, e.full UFree.exists_tendsto, ⟨(Y.linkProj e.F).rat⟩, ?_⟩
  have clones' := clones.roll (volumes Y) free_le e
  exact clones'.extract (p.post e.F)

lemma goal_terminal
    (p : P.FromWall Y) (t : Nonempty (Terminal M A.scalars P)) :
    Goal b M Y.rat := by
  obtain ⟨_, _, _, e, clones⟩ := Conic.conic t.some (volumes Y)
  exact goal_proj e (goal_clones (p.post e.F) clones)

variable [CanOptimize] [SelectionAPI]

lemma goal_diagrams (p : P.FromWall Y) (ok : P.OK) (rich : M.Rich)
    {β c : ℝ} (hb : 0 < β) (hc : 0 < c)
    (hd : ∀ (ι : Type) [Fintype ι] [Nonempty ι], HasDiagrams M A P β c ι) :
    Goal b M Y.rat := by
  obtain ⟨B, ⟨e⟩⟩ := A.extend Loeb.ultra
  have : B.C.Full := by
    refine e.full ⟨fun x => x free, ?_⟩
    rw [Tendsto, ← Ultrafilter.coe_map, Loeb.map_ultra_eval]
    exact free_le
  have seeds := SelectionAPI.select e (volumes Y) hb hc hd
  have terminal := CanOptimize.optimize rich (ok.post e) seeds
  exact goal_proj e (goal_terminal (p.post e.F) terminal)

variable [RaiseAPI] [DSysGap]

lemma goal_pair [A.C.Full] [MRP.Catalyst A.C] (sep : Sep.Rich A.C)
    (Y Z : TensorWall ℝ A.C) (hy : Y.Triangle) (hz : Z.Triangle)
    (rich : M.Rich) (mark : Z.Mark M A.scalars) :
    Goal b M Y.rat := by
  obtain ⟨W, tri, pads⟩ := DSysGap.exists_sys A.k Y Z hy hz mark
  obtain ⟨P, ok, ⟨p⟩, pad⟩ := pads b
  obtain ⟨B, ⟨e⟩⟩ := A.extend Calls.u
  obtain ⟨β, c, hb, hc, hd⟩ := RaiseAPI.output sep W tri
  exact goal_proj e (goal_diagrams (p.post e.F) (ok.post e) rich hb hc (hd P pad e))

/-! ### Obtain the pair of real tensor walls -/

variable [TensorWall.ExtendGap] [Sep.Separation]

public theorem assemble : EllipticAction where
  trio {M} hM hm A hs Y hy {n} _ := by
    change Goal (Fin n) M Y
    obtain ⟨B, _, _, e, Z, hz, ⟨mark⟩⟩ := hm A Y
    refine goal_link e (Y.linkProj e.F) ?_
    obtain ⟨C, ⟨f⟩⟩ := B.extend free
    obtain ⟨Y', ⟨l⟩, y, _⟩ := TensorWall.ExtendGap.extend free_le f (Y.proj e.F)
    obtain ⟨Z', _, z, marked⟩ := TensorWall.ExtendGap.extend free_le f Z
    refine goal_link f l ?_
    have := f.full UFree.exists_tendsto
    have : MRP.Catalyst C.C := by
      obtain ⟨X, hx⟩ := volumes Y' _ (half_pos zero_lt_one)
      exact MRP.Catalyst.of_ultra f.ultra ⟨X, by rw [hx]; norm_num⟩
    have sep := ((hs.map e.F e.vol).map f.F f.vol).rich
    exact goal_pair sep Y' Z' (y (hy.proj e.F)) (z hz) hM (marked mark).some

end OAI.NumberTheory.BSD.C05.Action
