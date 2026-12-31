module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Stitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Surf
public import OAI.NumberTheory.Langlands.WireSys.Crystal
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-!
# Motions from horizontal stock

Declare raw active vanes for long and thin vertical ingress, on
field cuts and horizontal cuts respectively.
Here `I` is a row of outputs, **not** angles of the stage.

Freshness certifies two things:
* validity: embedding into a ranked step, given as a total closed
  representing relation,
* guarding: a cut supported in a bank can be represented along
  the vane with support in corresponding banks.

Line formulas state the actual effect on the active systems, i.e.,
which representing relation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter WireSys Diagonal
open scoped Ac Topology

variable {K L N : Ac.{0}} [Tensor K] [Tensor L] [Tensor N]
    {I : Type}

namespace Vane

variable {R B : Type} {k : TFun K L} {m : TFun K N}
    {A : Cabin L R} {C : I → Cabin N B}
    (v : Vane k m A C) (U : UFrame I)

structure Fresh (S : Store.{0}) (f : S.Region → R) (g : S.Region → B) : Prop where
  valid : v.gust.Valid U
  guards (r) : S.Bank r → v.gust.Guards U (f r) (fun _ => g r)

end Vane

section root

variable {R B : Type} {m : TFun K L}
  {A : Cabin K R} {C : I → Cabin L B}

@[instance_reducible]
def projection (v : Gust A (fun i => (C i).pull m)) : Vane (TFun.id K) m A C where
  slot _ := ⟨_,TFun.TIso.idSeq m⟩
  gust := v

theorem projection_line {v : Gust A (fun i => (C i).pull m)} {X}
    {p : A.sys.pred X} {q} :
    (projection v).Line (X := X) p q ↔ v.rel p q := by
  exact iff_of_eq (congrArg (v.rel p) (funext fun i => (C i).sys.pre_aid _))

end root

variable {σ : SpoolData K} {S : Store.{0}} {G H : Stock K S} {s : Stage σ S}

def plot (s : Stage σ S) (r : S.Region) : s.D.S.Region := s.U.cls fun _ => r

variable [Wires.ExtensionKit.{0,0}]

abbrev foils (s : Stage σ S) {d : I → ℝ} (hd : ∀ i, 0 < d i) (i : I) := radio s.D (hd i)

section

variable (w : Weather G H s.D s.root) (U : UFrame I) {d : I → ℝ}
    (hd : ∀ i, 0 < d i)

@[instance_reducible]
def long : Vane (TFun.id K) s.root (roof G) (foils s hd) :=
  projection ⟨facet U (fun i => w.sp (hd i))⟩

@[instance_reducible]
def thin : Vane (TFun.id K) s.root (roof H) (foils s hd) :=
  projection ⟨Junction.along U (fun i => w.hor (hd i))⟩

theorem long_line {X} (p : Sb (G.F X)) :
    (long w U hd).Line (X := X) p (fun i => w.cut (d i) p) := by
  simp_rw [w.cut_eq (hd _)]
  exact projection_line.mpr (facet_own U _ _)

theorem thin_line {X} (p : Sb (H.F X)) :
    (thin w U hd).Line (X := X) p (fun i => (w.hor (hd i)).sb p) :=
  projection_line.mpr (Junction.along_rel U _ _)

theorem thin_valid : (thin w U hd).gust.Valid U :=
  Junction.valid_along U _

variable {w U} {t : Tie G H}

theorem thin_res (h : w.Laws t) (lim : Tendsto d U.f (𝓝[>] 0))
    {X} (p : Sb (G.F X)) :
    (thin w U hd).Line (X := X) (t.res.sb p) (fun i => w.cut (d i) p) := by
  apply projection_line.mpr
  apply (thin_valid _ _ _).close (Junction.along_rel U _ _)
  apply ((h.short p).comp lim).congr
  intro i
  rw [Function.comp_apply, dist_comm, ← h.horizontal (hd i)]
  exact ((s.D.R.port (hd i)).dist_tag ..).symm

theorem long_valid [RankQuotients.{0}] [G.Sound] (hl : w.Long) (lim : Tendsto d U.f atTop) :
    (long w U hd).gust.Valid U := by
  apply Crystal.valid
  intro X p q
  change Tendsto _ _ (𝓝 (dist (G.port.tag p) (G.port.tag q)))
  rw [G.port.dist_tag, Stock.Sound.unit, div_one]
  apply ((hl p q).comp lim).congr
  intro i
  rw [Function.comp_apply, w.cut_eq (hd i), w.cut_eq (hd i)]
  exact ((s.D.R.port (hd i)).dist_tag ..).symm

end

variable [Serre.Available.{0}] [Brew] {U : UFrame I}
    {g : Sky s G H} {t : Tie G H} (hg : g.Laws t) {d : I → ℝ} (hd : ∀ i, 0 < d i)
include hg

theorem long_fresh [G.Sound] [RankQuotients.{0}] (lim : Tendsto d U.f atTop) :
    (long g.w U hd).Fresh U S id (plot s) where
  valid := long_valid hd hg.long lim
  guards _ _ _ _ hp :=
    ⟨_,projection_line.mp (long_line _ _ _ _),.of_forall fun _ => hg.support _ _ hp⟩

theorem thin_fresh (ht : t.Laws) :
    (thin g.w U hd).Fresh U S id (plot s) where
  valid := thin_valid _ _ _
  guards r _ _ p hp := by
    refine ⟨_,projection_line.mp (thin_line _ _ _ _),.of_forall fun i => ?_⟩
    rw [hg.weather.horizontal]
    apply hg.support
    intro m n h
    change (G.ctrl.run _).wireSb _ = (G.ctrl.run _).wireSb _
    rw [← ht.move_inc, ← ht.move_inc]
    exact congrArg t.inc.sb (hp h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
