module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.LoomMaps

/-! Restriction to a curtain summand. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric
open scoped Ac

variable {ι : Type}
variable {C : Ac} [Abel C] {X : C}

def tuckIn (a : Shutter X) : Mor X a.lit.obj :=
  a.lit.lift a.iris a.range_iris.le

lemma tuckIn_incl (a : Shutter X) :
    tuckIn a ≫ₐ a.lit.incl = a.iris := by simp [tuckIn]

lemma incl_tuckIn (a : Shutter X) :
    a.lit.incl ≫ₐ tuckIn a = aid _ := by
  apply a.lit.incl_monic.cancel.mp
  rw [Mor.seq_assoc,tuckIn_incl,Mor.aid_seq]
  exact Mor.ext fun x => by
    rw [Mor.seq_apply,a.iris_self]
    exact (Sb.range_incl _).le ⟨_,rfl⟩

namespace Lining
variable {a b : Shutter X} {U : Sb X}

lemma out (h : a.Keeps U) :
    (tuckIn a).push U ≤ a.lit.incl.pull U := by
  rw [←Mor.push_le_iff, ←Mor.seq_push,tuckIn_incl]
  exact h

lemma full (a : Shutter X) :
    ⊤ ≤ (tuckIn a).push ⊤ := by
  refine le_trans ?_ ((tuckIn a).push_mono (show a.lit.incl.push ⊤ ≤ _ from le_top))
  rw [←Mor.seq_push,incl_tuckIn,Mor.aid_push]

def hide (k : a.Compat b) : Shutter a.lit.obj where
  lit := a.lit.incl.pull b.lit
  dim := a.lit.incl.pull b.dim
  split := by
    constructor
    · rw [disjoint_iff,←Mor.pull_inf,b.lit_inf_dim,Mor.pull_bot,a.lit.incl_monic.ker]
    · rw [codisjoint_iff,←top_le_iff]
      refine le_trans ?_ (sup_le_sup (out k.1) (out k.2))
      rw [←Mor.push_sup,b.lit_sup_dim]
      exact full _


lemma back (a : Shutter X) (U) :
    a.lit.incl.push (a.lit.incl.pull U) ≤ U := (Mor.push_le_iff ..).mpr le_rfl

lemma hide_keeps (k : a.Compat b) (h : b.Keeps U) :
    (hide k).Keeps (a.lit.incl.pull U) := by
  have t : Thread a.lit.incl (hide k) b := ⟨back ..,back ..⟩
  rw [Keeps,castOn, ←Mor.push_le_iff,←Mor.seq_push,t.iris,Mor.seq_push]
  exact (b.iris.push_mono (back ..)).trans h

lemma image (a : Shutter X) (U) :
    a.lit.incl.push (a.lit.incl.pull U) = U ⊓ a.lit := by rw [Mor.push_pull,Sb.range_incl]

variable [Measured C] [LengthComplete C]

omit [LengthComplete C] in
lemma rank (a : Shutter X) (U) : rk (a.lit.incl.pull U) = rk (U ⊓ a.lit) := by
  rw [←image]
  exact ((len _).sb_push_monic a.lit.incl_monic _).symm


variable {r : MDS X}

def smaller (k : r.External a) : MDS a.lit.obj where
  w := r.w
  pos := r.pos
  pkt P x := a.lit.incl.pull (r.pkt P x)
  mono P _ _ e := a.lit.incl.pull_mono (r.mono P e)
  mass P x := by
    rw [rank,k.stable.share,Sb.rk_top]
    rfl
  fill s := by
    refine top_unique ((full _).trans ?_)
    rw [←r.fill s,Mor.push_le_iff]
    exact iSup_le fun i => (Mor.push_le_iff ..).mp (le_iSup_of_le i (out (k ..)))

lemma smaller_stable (k : r.External a) (h : r.Stable U) :
    (smaller k).Stable (a.lit.incl.pull U) := by
  refine MDS.stable_of _ _ (fun P x => ?_)
  change rk (a.lit.incl.pull _ ⊓ _) = _
  rw [←Mor.pull_inf,rank,inf_assoc,(h.inf k.stable).share,rank]
  rfl

end Lining

namespace Loom
variable [Measured C] [LengthComplete C]

structure Closed (v : Loom X ι) (a : Shutter X) : Prop where
  age u : a.Keeps (v.base.age u)
  band x : a.Compat (v.base.band.pre x)
  pkt i : (v.ax i).External a

open Lining

namespace Closed
variable {v : Loom X ι} {a : Shutter X} (h : v.Closed a)

def line : Line a.lit.obj v.base.freq where
  pre x := hide (h.band x)
  mono _ _ l := ⟨a.lit.incl.pull_mono (v.base.band.mono l).1,
                 a.lit.incl.pull_mono (v.base.band.mono l).2⟩
  bot := by ext <;> simp [hide,a.lit.incl_monic.ker]
  top := by ext <;> simp [hide,a.lit.incl_monic.ker]


def base : BaseGeo a.lit.obj where
  age u := a.lit.incl.pull (v.base.age u)
  mono _ _ l := a.lit.incl.pull_mono (v.base.mono l)
  freq := v.base.freq
  positive := v.base.positive
  band := h.line
  keeps _ _ := hide_keeps (h.band _) (v.base.keeps ..)

def inside : Loom a.lit.obj ι where
  base := h.base
  ax i := smaller (h.pkt i)
  cross _ _ n _ _ := smaller_stable (h.pkt _) (v.cross n ..)
  fit i :=
    ⟨fun _ => smaller_stable (h.pkt _) ((v.fit i).age _),
     fun x P y => hide_keeps (h.band _) ((v.fit i).band x P y)⟩

lemma peel : v.Peel h.inside (tuckIn a) a.lit.incl where
  out :=
    { width := rfl
      freq := rfl
      band x := ⟨out (h.band x).1,out (h.band x).2⟩
      age _ := out (h.age _)
      pkt _ _ _ := out (h.pkt ..) }
  back :=
    { width := rfl
      freq := rfl
      band _ := ⟨back ..,back ..⟩
      age _ := back ..
      pkt _ _ _ := back .. }
  cancel := incl_tuckIn a

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Loom.Closed
