module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.AlbumDefs
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Panel
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# From album to row

* Total realization (`shutter`), stable along target stack.
* Adjoin program coefficient (`bulb`).
* With collage, this gives the row.
* Prove row letter law.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag
open scoped Quaternion

variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
    {ext : Φ.Link → Pack F L} {N : Rig F L ρ}
    {Ω : Samples} {g : Prog s Ω} {t : Telescope g.geo} {C : Type} [Fintype C]

namespace Album
variable (a : Album G F L Φ g t)

def shutter : Realize G F L ℍ where
  blank := Pack.total a.tgtStack (fun i => (a.r i).blank)
  H x := Pack.total a.tgtStack (fun i => (a.r i).H x)
  V x z := D.total a.tgtStack (fun i => (a.r i).V x z)

def bulb (ext : Φ.Link → Pack F L) (j : Φ.Link) : Realize G F L ℍ where
  blank := a.shutter.blank * ext j
  H x := a.shutter.H x * ext j
  V x z := a.shutter.V x z * (ext j).tgt

def row (ext : Φ.Link → Pack F L) (j : Φ.Link) (col : Collage a.islands) :
    Row G F L Φ g where
  quad := a.q
  M := (a.link*j).tgt
  r := a.bulb ext j
  eval := g.ink t.step.pe col (a.link*j)

omit [Φ.PP] [Φ.Sym] in section

omit [D.Here] in
theorem shutter_pack (c) :
    a.shutter.pack c = Pack.total a.tgtStack (fun i => (a.r i).pack c) := by
  cases c <;> rfl

theorem bulb_obj (ext : Φ.Link → Pack F L) (j : Φ.Link) (c) :
    (a.bulb ext j).obj c = a.shutter.obj c * (ext j).tgt := by
  cases c <;> rfl

theorem bulb_pack (ext : Φ.Link → Pack F L) (j : Φ.Link) (c) :
    (a.bulb ext j).pack c = a.shutter.pack c * ext j := by
  cases c <;> rfl

namespace Good

variable {a} (ha : a.Good ext N)
include ha

omit [D.Here] in
theorem valid (i) : (a.r i).Valid (a.tgtStack.part i) where
  blank := ((ha.ready 0).choose_spec i).nl
  form := ha.form i

variable [FreeUl U] [Pack.Theory.{0}]

theorem packed (c) : Pack.Stable a.tgtStack (fun i => (a.r i).pack c) (a.shutter.pack c) := by
  rw [shutter_pack]
  exact Pack.stable_total _ (fun i => ((ha.valid i).pack c).eta)

theorem stable (c) : D.Stable a.tgtStack (fun i => (a.r i).obj c) (a.shutter.obj c) := by
  cases c with
  | blank => exact (ha.packed .blank).stable
  | H x => exact (ha.packed (.H x)).stable
  | V x z => exact D.stable_total _ (fun i => (ha.valid i).form (.V x z))

private theorem H_zero_shutter :
    (a.shutter.H 0).Same a.shutter.blank :=
  Pack.Same.total _ ha.H_zero (fun i => ((ha.valid i).form (.H 0)).eta)

private theorem V_zero_shutter (z) :
    a.shutter.V 0 z = a.shutter.blank.tgt := by
  have he : (fun i => (a.r i).V 0 z) = (fun i => (a.r i).obj .blank) :=
    funext (fun i => ha.V_zero i z)
  change D.total a.tgtStack (fun i => (a.r i).V 0 z) = _
  rw [he]
  exact (ha.stable .blank).total_eq

private theorem neutral_shutter (c) : D.Neutral (a.shutter.obj c) := by
  let : AdditiveDomain D.Neutral :=
    ⟨D.neutral_zero, Coh.Neutral.plus, fun i h => h.of_iso (by wt) i⟩
  exact AdditiveDomain.total _ (ha.stable c).stack (fun i => ha.neutral i c)

end Good
end

namespace Good
variable {a} (ha : a.Good ext N)
include ha

omit [Φ.PP] in
private theorem bulb_ready [FreeUl U] [BareTheory.{0}] [F.Here] [Shifted L] [ρ.Optimal]
    (he : ExtLaw ext) (j : Φ.Link) : (a.bulb ext j).Ready N where
  ready x := by
    obtain ⟨fee,hfee⟩ := ha.ready x
    have hs : N.Ready fee a.shutter.blank (a.shutter.V x) :=
      Rig.Ready.total hfee _ (fun i => ((ha.valid i).form .blank).eta)
    exact ⟨_, hs.mul (N.blank (he.nl j))⟩

omit [D.Here] in
private theorem rank [Φ.LengthPreserving]
    (j : Φ.Link) (hj : j.src = g.Cf) :
    (a.link*j).tgt.rk = 1 := by
  rw [Map.Link.rk_tgt, Map.Link.src_mul, s.rk_mul, link_src, hj, Stack.rk_total,
    Finset.sum_mul]
  exact (Finset.sum_congr rfl fun i _ => ha.weight i).trans a.q.sum_one

/-- Row letter law. -/
theorem letter [FreeUl U] [BareTheory.{0}] [F.Here] [Shifted L] [ρ.Optimal]
    [Inking] [Φ.Total] [Φ.LengthPreserving]
    (he : ExtLaw ext) (j : Φ.Link) (hj : j.src = g.Cf)
    {col : Collage a.islands} (hc : col.Natural) :
    (a.row ext j col).LetterLaw N where
  valid := by
    change (a.bulb ext j).Valid (a.link.tgt * j.tgt)
    constructor
    · exact ((ha.bulb_ready he j).ready 0).choose_spec.nl
    · intro c
      rw [bulb_obj]
      exact (ha.stable c).toForm.mul ⟨(ext j).bundle, he.base j⟩
  rk := ha.rank j hj
  H_zero := ha.H_zero_shutter.mul (.refl _)
  V_zero z := congrArg (· * (ext j).tgt) (ha.V_zero_shutter z)
  ready := ha.bulb_ready he j
  neutral c := by
    change D.Neutral ((a.bulb ext j).obj c)
    rw [bulb_obj]
    exact (ha.neutral_shutter c).mul (he.nl j).neutral
  natural := Inking.row g t.step.pe hc (a.link*j)
    (by rw [Map.Link.src_mul, hj, link_src]; rfl)

end Good
end Album
end OAI.NumberTheory.BSD.RADCOM.C10
