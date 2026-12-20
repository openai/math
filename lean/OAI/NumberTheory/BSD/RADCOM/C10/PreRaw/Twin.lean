module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Spectator
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Relating equivalent columns

We use this to put a cylinder map into the one-column joint word
(not just an abstract rank-one copy of it).
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet}

namespace Deg

/-- Transport between degrees along an isomorphism. -/
structure Carry (d e : Deg C.Cut ℝ) (f : C.Arr) : Prop where
  iso : f.Iso
  le_src {x} : d.Reg x → x ≤ f.src.full
  le_tgt {x} : e.Reg x → x ≤ f.tgt.full
  map {x} : d.Reg x → e.Reg (f.map x)
  comap {x} : e.Reg x → d.Reg (f.comap x)
  degree {x} : d.Reg x → e.deg (f.map x) = d.deg x

namespace Carry
variable [C.Length]
variable {d e : Deg C.Cut ℝ} {f} (h : d.Carry e f)
variable {ι : Type*} [Fintype ι] (p : Pens ι C.Cut)
include h

theorem H (t) :
    (e.penalize (p.map f.map)).H t = (d.penalize p).H t := by
  have m := h.iso.mono
  have eq {x} (hx : d.Reg x) :
      (e.penalize (p.map f.map)).score t (f.map x) = (d.penalize p).score t x := by
    have le := h.le_src hx
    have loss : (p.map f.map).loss (f.map x) = p.loss x := by
      apply Finset.sum_congr rfl
      intro i _
      -- As in Coh.Isom.loss_map.
      change p.w i * (len (f.map x) - len (f.map x ⊓ f.map (p.tgt i))) = _
      rw [← m.map_inf, m.len_map le, m.len_map (inf_le_left.trans le)]
    change e.deg _ - (p.map _).loss _ - _ = _
    rw [h.degree hx,loss,m.len_map le]
    rfl
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, h.comap hx, by rw [← eq (h.comap hx), h.iso.epi.map_comap (h.le_tgt hx)]⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, h.map hx, eq hx⟩

theorem P (t) : e.P (p.map f.map) t = d.P p t :=
  h.H p (-t)

theorem slope : (e.penalize (p.map f.map)).slope = (d.penalize p).slope := by
  rw [Deg.slope,Deg.slope,funext (h.H p)]

end Carry
end Deg

theorem Chart.Isom.carry {S : Shell C} {d : Chart S ℝ} {A B f}
    (h : d.Isom A B f) (k : d.Law) : (d.D A).Carry (d.D B) f where
  iso := h.iso
  le_src hx := by rw [h.on.src]; exact k.le hx
  le_tgt hx := by rw [h.on.tgt]; exact k.le hx
  map := h.map k
  comap := h.comap k
  degree := h.deg_map k

end OAI.NumberTheory.BSD.RADCOM

namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

structure Twin (A B : (L.W I).Col) (f : E.D.G.Arr) : Prop where
  on : f :ₒ A.total ⟶ B.total
  vertical (x) : (L.quadD A x).Carry (L.quadD B x) f
  horizontal (x) : (L.hor A x).Carry (L.hor B x) f

namespace Twin
variable {L} {A B : (L.W I).Col} {f} (h : L.Twin A B f)
include h

theorem iso : f.Iso := (h.vertical 0).iso

theorem form {x} (hx : (L.vd A).Reg x) : (L.vd B).deg (f.map x) = (L.vd A).deg x :=
  HMat.eq_of_quad fun y => (h.vertical y).degree hx

theorem test (Y) : (L.testD A Y).Carry (L.testD B Y) f where
  iso := h.iso
  le_src := (h.vertical 0).le_src
  le_tgt := (h.vertical 0).le_tgt
  map := (h.vertical 0).map
  comap := (h.vertical 0).comap
  degree hx := congrArg (fun v => inner ℝ v Y) (h.form hx)

end Twin

theorem twin (A B : (L.W I).Col) (e : A.I ≃ B.I) :
    ∃ f, L.Twin A B f := by
  have v (x : QCol (I × L.σ)) := (L.law.columns (separate x)).isom_compare
    (L.law.law _) A B (.refl _) e
  refine ⟨_, (v 0).on, fun x => (v x).carry (L.law.law _), fun x => ?_⟩
  have g := L.valid.form_word (L.hm x)
  exact (g.ampChart_columns.isom_compare g.ampChart_law A B _ _).carry g.ampChart_law

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
