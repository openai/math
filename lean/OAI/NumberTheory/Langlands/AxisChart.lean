module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Grid
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.LabClock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.PostClock
public import OAI.NumberTheory.Langlands.EN.Patchbay.Deliver
public import OAI.NumberTheory.Langlands.BiproData.On.BiproActor
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.EN.Socket.View

/-!
# A biproduct chart per page

Coordinates in a (dual) page object at the microscopic and PC levels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

section
variable {C D : Ac} [Abel D] (F : AF C D) (l : Length D ℝ) {X Y : C}

private theorem rk_insert {i : Mor X Y} {p : Mor Y X} (h : i ≫ₐ p = aid _)
    (f : Mor X X) : l.rk (F.map (p ≫ₐ f ≫ₐ i)) = l.rk (F.map f) := by
  apply le_antisymm
  · rw [F.map_seq, F.map_seq]
    exact (l.rk_seq_le_right ..).trans (l.rk_seq_le_left ..)
  · have : i ≫ₐ (p ≫ₐ f ≫ₐ i) ≫ₐ p = f := by
      rw [Mor.seq_assoc, ← Mor.seq_assoc i, h, Mor.aid_seq, Mor.seq_assoc, h, Mor.seq_aid]
    conv_lhs => rw [← this, F.map_seq, F.map_seq]
    exact (l.rk_seq_le_right ..).trans (l.rk_seq_le_left ..)

private theorem rk_tail {i : Mor X Y} {p : Mor Y X} (h : i ≫ₐ p = aid _)
    (f : Mor Y Y) (hf : aid Y - f = p ≫ₐ i) :
    l.rk (F.map f) = l (F Y) - l (F X) := by
  have f_eq : f = aid Y - (p ≫ₐ i) := by rw [← hf, sub_sub_cancel]
  have z : F.map f ≫ₐ F.map (p ≫ₐ i) = 0 := by
    rw [← F.map_seq, f_eq, Mor.sub_seq, Mor.aid_seq, Mor.seq_assoc,
      ← Mor.seq_assoc i, h, Mor.aid_seq, sub_self, F.map_zero]
  have k : l.rk (F.map (p ≫ₐ i)) = l (F X) := by
    simpa only [Mor.aid_seq, F.map_aid, l.rk_aid] using rk_insert F l h (aid X)
  rw [eq_sub_iff_add_eq, ← k]
  refine le_antisymm (l.rk_add_le_of_seq_zero z) ?_
  have r := l.rk_add_le (F.map f) (F.map (p ≫ₐ i))
  have s : f + (p ≫ₐ i) = aid _ := by rw [f_eq, sub_add_cancel]
  rwa [← F.map_add, s, F.map_aid, l.rk_aid] at r

end

namespace EN
open scoped Ac
open BiproData Arrows.Scene.Windows

namespace Socket

variable [Env] {G : Geo finiteKit} [Control G] [Split G] (S : Socket G)
  {J : Type} [DecidableEq J] [Fintype J] (A : J → Type)
  [∀ j, AddCommGroup (A j)] [∀ j, Finite (A j)]

def axes : On (fun j => S.cell (A j)) (S.cell (∀ j, A j)) :=
  On.ofSplitSum
    (fun j => S.castMap (Pi.evalAddMonoidHom A j))
    (fun j => S.castMap (AddMonoidHom.single A j))
    (fun j => by
      rw [← castMap_comp, ← castMap_id]
      exact congrArg _ (AddMonoidHom.ext fun x => Pi.single_eq_same _ _))
    (fun {j k} h => by
      rw [← castMap_comp, ← map_zero S.castMap]
      exact congrArg _ (AddMonoidHom.ext fun x => Pi.single_eq_of_ne h _))
    (by
      simp only [← castMap_comp]
      rw [← map_sum, ← castMap_id]
      congr 1
      apply AddMonoidHom.ext
      intro x
      rw [AddMonoidHom.finsetSum_apply]
      exact Finset.univ_sum_single x)

theorem axes_incl (j) : (S.axes A).incl j = S.castMap (Pi.evalAddMonoidHom A j) := rfl

theorem axes_proj (j) : (S.axes A).proj j = S.castMap (AddMonoidHom.single A j) := rfl

end Socket

namespace Patchbay

variable {I : Type} {F : LabelFamily I} {s : ULScale I} (B : Patchbay F s)
  [Env] [SortTheorem] [UltraResults] [PatchTheorem] (M : I → Type)
  {J : Type} [Fintype J] (A : J → B.C) (Y : B.C)

def loadChart (D : ∀ i, On (fun j => B.src (A j) i) (B.src Y i)) :
    On (fun j => B.port M (A j)) (B.port M Y) :=
  On.ofSplitSum
    (fun j => B.load M (A j) Y (fun i _ => (D i).incl j))
    (fun j => B.load M Y (A j) (fun i _ => (D i).proj j))
    (fun j => by simp only [← load_seq, (D _).diag, load_aid])
    (fun {j k} h => by
      rw [← load_seq]
      conv_rhs => rw [← map_zero (B.load M (A j) (A k))]
      exact congrArg _ (funext fun i => funext fun _ => (D i).off h))
    (by
      simp only [← load_seq]
      rw [← map_sum, ← B.load_aid M Y]
      congr 1
      funext i m
      simp only [Finset.sum_apply]
      exact (D i).total_projectors)

end Patchbay

namespace Patchbay
open WeightMonodromy.Period

variable {r : Run} {s : ULScale ℕ} (B : Patchbay r.scale.family s)

abbrev pageCable := B.cable r.pageReplica
abbrev chipCable (b : Bool) := B.cable (r.chipReplica b)
abbrev axisCable (j : r.C.I) := B.chipCable (r.C.side j)

variable [Env]

def pageAxes (i : ℕ) : On (fun j => B.src (B.axisCable j) i) (B.src B.pageCable i) :=
  (B.Ss i).axes (fun j => r.Chip i (r.C.side j))

variable [SortTheorem] [UltraResults] [PatchTheorem] (M : ℕ → Type)

def chart : On (fun j => B.port M (B.axisCable j)) (B.port M B.pageCable) :=
  B.loadChart M B.axisCable B.pageCable B.pageAxes

theorem chart_incl (j) : (B.chart M).incl j =
    B.load M (B.axisCable j) B.pageCable (fun i _ => (B.pageAxes i).incl j) := rfl

theorem chart_proj (j) : (B.chart M).proj j =
    B.load M B.pageCable (B.axisCable j) (fun i _ => (B.pageAxes i).proj j) := rfl

theorem chart_load (f) (k j) :
    (B.chart M).incl j ≫ₐ B.loadEnd M B.pageCable f ≫ₐ (B.chart M).proj k =
    B.load M (B.axisCable j) (B.axisCable k)
      (fun i m => (B.pageAxes i).incl j ≫ₐ f i m ≫ₐ (B.pageAxes i).proj k) := by
  rw [chart_incl, chart_proj, loadEnd_apply, ← load_seq, ← load_seq]

section Mail
variable [B.Mail]

theorem chart_get (j) : B.deliver M (B.axisCable j) B.pageCable (r.kit.get r.C.side j) =
    (B.chart M).incl j := by
  exact B.deliver_typed M (B.axisCable j) B.pageCable (fun i _ =>
    ⟨Pi.evalAddMonoidHom (fun k => r.Chip i (r.C.side k)) j, trivial⟩)

theorem chart_put (j) : B.deliver M B.pageCable (B.axisCable j) (r.kit.put r.C.side j) =
    (B.chart M).proj j := by
  exact B.deliver_typed M B.pageCable (B.axisCable j) (fun i _ =>
    ⟨AddMonoidHom.single (fun k => r.Chip i (r.C.side k)) j, trivial⟩)

end Mail

abbrev PCChip (b : Bool) := B.port M (B.chipCable b)
abbrev PCPage := B.port M B.pageCable
abbrev Scalar := Mor (B.PCChip M false) (B.PCChip M false)
abbrev Tab := Matrix r.C.I r.C.I (B.Scalar M)
abbrev Trade := ∀ b, IsoA (B.PCChip M false) (B.PCChip M b)

variable {M} (e : B.Trade M)

def monoAxes : On (fun _ : r.C.I => B.PCChip M false) (B.PCPage M) :=
  (B.chart M).identify fun j => e (r.C.side j)

/-- Actor on the dual page; rows index output axes. -/
def actor : B.Tab M ≃+* Mor (B.PCPage M) (B.PCPage M) :=
  (B.monoAxes e).actor

def price {b c} (f : Mor (B.PCChip M b) (B.PCChip M c)) : B.Scalar M :=
  (e b).hom ≫ₐ f ≫ₐ (e c).inv

theorem actor_eq {A} {f : Mor (B.PCPage M) (B.PCPage M)}
    (h : ∀ k j, B.price e ((B.chart M).incl j ≫ₐ f ≫ₐ (B.chart M).proj k) = A k j) :
    B.actor e A = f := by
  apply (B.monoAxes e).actor_eq
  intro k j
  rw [← h]
  simp only [price, monoAxes, On.identify_incl, On.identify_proj, Mor.seq_assoc]

theorem actor_square [B.Mail] (p : Postal r.kit M (B.Scalar M))
    (hp : ∀ {b c} (f : r.kit.Stamp M b c),
      p.ev f = B.price e (B.deliver M (B.chipCable b) (B.chipCable c) f))
    (f : r.kit.Square r.C.side M) :
    B.actor e (p.square _ f) = B.deliver M B.pageCable B.pageCable f := by
  apply B.actor_eq e
  intro k j
  rw [← chart_get, ← chart_put, ← Mor.seq_assoc, ← deliver_mul, ← deliver_mul,
    Postal.square_apply, Postal.col_apply, hp]

theorem actor_eq_load {A : B.Tab M} {f : B.MarkMor M B.pageCable B.pageCable}
    (h : ∀ k j,
      B.price e (B.load M (B.axisCable j) (B.axisCable k)
        (fun i m => (B.pageAxes i).incl j ≫ₐ f i m ≫ₐ (B.pageAxes i).proj k)) = A k j) :
    B.actor e A = B.loadEnd M B.pageCable f :=
  B.actor_eq e fun k j => by rw [chart_load]; exact h k j

/-- Entrywise constancy implies total constancy. -/
theorem actor_plain (p q : ∀ i, M i)
    (eh : ∀ b, (B.path M p).map (e b).hom = (B.path M q).map (e b).hom)
    (ei : ∀ b, (B.path M p).map (e b).inv = (B.path M q).map (e b).inv)
    (A : B.Tab M) (h : ∀ k j, (B.path M p).map (A k j) = (B.path M q).map (A k j)) :
    (B.path M p).map (B.actor e A) = (B.path M q).map (B.actor e A) := by
  rw [actor, On.actor_sum]
  simp only [AF.map_sum, AF.map_seq, monoAxes, On.identify_incl, On.identify_proj,
    chart_incl, chart_proj, path_load, eh, ei, h]

variable (p : ∀ i, M i)

abbrev cost {X Y : B.PC M} (f : Mor X Y) :=
  (len _).rk ((B.mac 1).map ((B.path M p).map f))

theorem cost_actor_single (i) (f) :
    B.cost p (B.actor e (Matrix.single i i f)) = B.cost p f := by
  rw [actor, On.actor_single]
  exact rk_insert ((B.path M p).seq (B.mac 1)) (len _) ((B.monoAxes e).diag i) f

variable (hr : ∀ A, rate B.G A = r.scale.rate A)
include hr

omit [PatchTheorem] in
private theorem lengthReplica (X : Replica r.scale.family) :
    len _ ((B.mac 1) ((B.path M p) (B.port M (B.cable X)))) = r.scale.rate X.obj.lab := by
  simpa only [max_eq_right zero_le_one, one_mul, hr] using!
    B.S.len_box 1 (B.S.wire X.obj)

omit [PatchTheorem] in
theorem cost_one :
    B.cost p (1 : B.Scalar M) = 1 := by
  change (len _).rk ((B.mac 1).map ((B.path M p).map (aid _))) = _
  rw [AF.map_aid, AF.map_aid, Length.rk_aid]
  exact (lengthReplica B p hr (r.chipReplica false)).trans (r.rate_chip false)

omit [PatchTheorem] in
theorem cost_tail
    {i : Mor (B.port M (B.cable r.prefixReplica)) (B.PCChip M false)}
    {q : Mor (B.PCChip M false) (B.port M (B.cable r.prefixReplica))}
    (h : i ≫ₐ q = aid _) (f : B.Scalar M) (hf : 1 - f = q ≫ₐ i) :
    B.cost p f = 1 - r.c.ε :=
  (rk_tail ((B.path M p).seq (B.mac 1)) (len _) h f hf).trans <| congrArg₂ (· - ·)
    ((lengthReplica B p hr (r.chipReplica false)).trans (r.rate_chip false))
    ((lengthReplica B p hr r.prefixReplica).trans r.rate_prefix)

end Patchbay
end EN
end OAI.NumberTheory.Langlands
