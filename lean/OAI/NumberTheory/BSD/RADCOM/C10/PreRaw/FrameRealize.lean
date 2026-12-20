module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.FrameExists
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack

/-!
# Reading frames gives word-parallel realizations

Reading out the realizations from any presentation framing a column
returns the bundle, resp. equivalent pack, of the word manufactured
letterwise and then amplified.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]

private structure Match (p : L.P I) : Prop where
  obj (m) : L.realize.wordObj m = E.obj p (L.configs m) (L.shifts m)
  pack (m : I → L.Mode) : (∀ i, (m i).IsH) →
    (L.realize.wordPack m).Same (E.pack p (L.configs m) (L.shifts m))

private theorem move_match {p : L.P I} {A} (h : L.Frame p A)
    {f : E.D.G.Arr} (hf : f.tgt = A.total) (i : f.Iso)
    (a : ∀ m, E.D.Isom (L.realize.wordObj m) (E.obj p (L.configs m) (L.shifts m)) f)
    (b : ∀ m : I → L.Mode, (∀ j, (m j).IsH) →
      (L.realize.wordPack m).Isom (E.pack p (L.configs m) (L.shifts m)) f) :
    Match L (p.move f.inv) := by
  have k := h.live.move (h.move_src hf) i.inv
  have hf' : f.inv.src = A.total := (Arr.src_inv _).trans hf
  have j := h.on.move_isom ⟨hf',rfl⟩ i.inv
  constructor
  · intro m
    have x := (Coh.chart_isom E.D).mpr (a m)
    have y := h.live.isom k (L.at_configs m) j (L.shifts m)
    have t := (Coh.chart_isom E.D).mpr (((Coh.chart_isom E.D).mp y).comp (a m))
    rw [i.inv_comp, x.on.src] at t
    exact Coh.chart_isom_eq E.D t
  · intro m hm
    have x := b m hm
    have y := h.live.pack_isom k (L.at_configs m) (L.isH_configs hm) j (L.shifts m)
    have t := y.comp x
    rw [i.inv_comp, x.graph.on.src] at t
    exact Pack.Same.of_isom t

private theorem post {P Q R : Pack E.F E.L} {f : E.D.G.Arr} (h : P.Isom Q f) (k : Q.Same R) :
    P.Isom R f := by
  have t := k.isom.comp h
  rw [Arr.id_comp h.graph.on.tgt] at t
  exact t

private theorem exists_match :
    ∀ (I : Type) [Fintype I] [Nonempty I], ∃ p, L.Frame p (L.W I).oneCol ∧ Match L p := by
  apply make_one
  · constructor
    · intro m
      rw [L.realize.wordObj_unary m (), L.live.obj_rename _ L.sub_one (L.at_configs m),
        L.shifts_unary]
      exact L.obj (m ())
    · intro m h
      rw [L.realize.wordPack_unary m (), L.pack (h _), L.shifts_unary]
      exact (L.live.pack_rename _ L.sub_one (L.at_configs m) (L.isH_configs h) _).symm
  · intro I J _ _ _ _ p h x e
    refine move_match L (h.rename e) (L.X.wordRename_on e).tgt (L.X.wordRename_iso e) ?_ ?_
    · intro m
      rw [h.live.obj_rename _ (L.sub_rename e) (L.at_configs m), L.shifts_rename e]
      have t := L.valid.wordObj_rename m e
      rw [x.obj (m ∘ e)] at t
      exact t
    · intro m hm
      refine post (L.valid.wordPack_rename m e)
        ((x.pack (m ∘ e) (fun _ => hm _)).trans ?_)
      rw [L.shifts_rename e m]
      exact (h.live.pack_rename _ (L.sub_rename e) (L.at_configs m) (L.isH_configs hm) _).symm
  · intro I J K _ _ _ _ _ _ p q h k x y e
    refine move_match L (h.mix k e) (L.X.wordSplit_on e).tgt (L.X.wordSplit_iso e) ?_ ?_
    · intro m
      rw [L.shifts_split e, h.live.obj_mix k.live _ (L.sub_left e) (L.sub_right e) (L.at_configs m)]
      have t := L.valid.wordObj_split m e
      rw [x.obj, y.obj] at t
      exact t
    · intro m hm
      refine post (L.valid.wordPack_split m e) ?_
      have a := x.pack (m ∘ e ∘ Sum.inl) (fun _ => hm _)
      have b := y.pack (m ∘ e ∘ Sum.inr) (fun _ => hm _)
      rw [L.shifts_split e]
      exact (a.mul b).trans (h.live.pack_mix k.live _ (L.sub_left e) (L.sub_right e)
        (L.at_configs m) (L.isH_configs hm) _ _).symm

namespace Frame
variable {L} {p : L.P I} {A : (L.W I).Col} (h : L.Frame p A)
include h

theorem form {c x} (hx : E.At (L.tile I) c x) (t) :
    E.D.Form (E.obj p c t) A.total :=
  h.on.obj ▸ h.live.form hx t

theorem base {c x} (hx : E.At (L.tile I) c x) (hc : ∀ i, (c i).IsH) (t) :
    (E.pack p c t).base = A.total := by
  rw [Pack.base, h.live.tgt hx hc]
  exact (h.form hx t).eta

theorem obj (m) :
    L.realize.ampObj A m = E.obj p (L.configs m) (L.shifts m) := by
  obtain ⟨q,k,l⟩ := L.exists_match I
  have hx := L.at_configs m
  rw [Realize.ampObj, l.obj]
  refine Coh.Stable.total_eq ⟨h.form hx _, ?_, ?_, ?_⟩
  · intro i; rw [A.part]; exact k.form hx _
  · intro i; exact (Coh.chart_integral _).mp
      (k.live.integral h.live hx (h.table.inc_of k.table i) _)
  · intro i; exact (Coh.chart_integral _).mp
      (h.live.integral k.live hx (h.table.pr_to k.table i) _)

theorem pack {m : I → L.Mode} (hm : ∀ i, (m i).IsH) :
    (L.realize.ampPack A m).Same (E.pack p (L.configs m) (L.shifts m)) := by
  obtain ⟨q,k,l⟩ := L.exists_match I
  have hx := L.at_configs m
  have hc := L.isH_configs hm
  have b : (E.pack q _ _).base = L.W I := k.base hx hc (L.shifts m)
  refine ((l.pack m hm).amp A (L.valid.wordPack_base m)).trans ?_
  exact (Pack.stable_amp _ A b).unique ⟨h.base hx hc _, fun i => b.trans (A.part i).symm,
    fun i => k.live.graph h.live hx hc (h.table.inc_of k.table i) _,
    fun i => h.live.graph k.live hx hc (h.table.pr_to k.table i) _⟩

theorem horizontal (m) :
    L.realize.horizontal A m = E.D.D (E.obj p (L.configs m) (L.shifts m)) :=
  congrArg _ (h.obj m)

end Frame
end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
