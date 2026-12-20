module

public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.HatTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Spool
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs

/-!
# The raw renewal diagram (statements)

For one coded slice, `F.raw R s b` is a diagram of the shape of a
restriction family. It uses actual width `w+b`, `w` the requested width.
On tapes take the interval of sections. On slots take the hatted interval.
This is done before taking the ultralimit; widths can be negative.

* `RawLaw`: on box slots the arrows (including crossing data and morphism
  lifts) are induced on slices, in the sense of the `Over` predicate.
* `RawTheory.test`: the raw diagrams for vertical input yield a test
  family in the sense of `OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI`.
* `RawTheory.negative`: the negative slope tail bound needed for spools,
  for more general coded interval sequences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Renew Coh Filter

namespace Renew

def addRad (b : ℝ) (e : RadialE) : RadialE := ⟨e.p, e.src + b, e.tgt + b⟩

def addWidth (b : ℝ) : SlotV → SlotV
  | .tape w => .tape (w+b)
  | .slot B w => .slot B (w+b)

def addEdge (b : ℝ) : SlotE → SlotE
  | .tape e => .tape (addRad b e)
  | .slot B e => .slot B (addRad b e)
  | .eval B w => .eval B (w+b)
  | .res B A w => .res B A (w+b)

def reindex {C : Sheet} (F : C.RF) (b : ℝ) : C.RF where
  obj i := F.obj (addWidth b i)
  arr e := F.arr (addEdge b e)

def hatSlice {W : Coh} (S : W.C.Ob) (hat : Hat W) (s : W.C.Slice) : W.C.Slice :=
  W.slice (S * s.host) (hat s.host (W.η.slice s).lo) (hat s.host (W.η.slice s).hi)

@[simp] theorem host_hatSlice {W : Coh} (S : W.C.Ob) (hat : Hat W) (s : W.C.Slice) :
    (hatSlice S hat s).host = S * s.host := rfl

end Renew

namespace PhaseRF

variable [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : PhaseRF W S G) (R : Rotation (W.evalBase S) G) (s : W.C.Slice)

/-- Hat interval on profile slot. -/
def hatSlice (B : Box) (P : Profile G) (w : ℝ) : W.C.Slice :=
  Renew.hatSlice (F.PS B P w) (F.hat R B P w) s

/-- Hat interval on box slot. -/
def boxSlice (B : Box) (w : ℝ) : W.C.Slice :=
  Renew.hatSlice (F.fam.S B w) (F.boxHat R B w) s

def rawSlice : SlotV → W.C.Slice
  | .slot B w => F.boxSlice R s B w
  | .tape w => Renew.hatSlice (F.fam.T w) (F.Γ R w) s

def unshifted : W.C.RF where
  obj i := (F.rawSlice R s i).obj
  arr e := (F.rawSlice R s e.src).act (F.rawSlice R s e.tgt) ((F.fam.right s.host).arr e)

def boxRed (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ) : W.C.Slice :=
  ((W.place p).tape d).whole * F.boxSlice R s B w

/-- Renewal before taking limit. At width `w`, uses `w+b`. -/
def raw (b : ℝ) : W.C.RF := reindex (F.unshifted R s) b

def rawCross (b : ℝ) (p : Nat.Primes) (d : ℝ) (B A : Box) (w : ℝ) : W.C.Arr :=
  (F.boxRed R s p d B (w+b)).act (F.boxRed R s p d A (w+b))
    ((F.fam.right s.host).cross p d B A (w+b))

def rawHom (b : ℝ) (F' : PhaseRF W S G) (f : SlotV → W.C.Arr) (i : SlotV) : W.C.Arr :=
  (F.rawSlice R s (addWidth b i)).act (F'.rawSlice R s (addWidth b i))
    (f (addWidth b i) * s.host.id)

theorem raw_S (b : ℝ) (B : Box) (w : ℝ) :
    (F.raw R s b).S B w = (F.boxSlice R s B (w+b)).obj := rfl

structure RawLaw : Prop where
  rad (b B p u v) :
    (F.boxSlice R s B (u+b)).Over (F.boxSlice R s B (v+b))
      ((F.fam.slot B).rad p (u+b) (v+b) * s.host.id)
      (((F.raw R s b).slot B).rad p u v)
  res (b B A w) :
    (F.boxSlice R s B (w+b)).Over (F.boxSlice R s A (w+b))
      (F.fam.res B A (w+b) * s.host.id)
      ((F.raw R s b).res B A w)
  cross (b) {p : Nat.Primes} (hp : p ∈ S) {d} (hd : 0 ≤ d)
      {B A} (hA : Box.Cross p d B A) (w) :
    (F.boxRed R s p d B (w+b)).Over (F.boxRed R s p d A (w+b))
      ((F.fam.right s.host).cross p d B A (w+b))
      (F.rawCross R s b p d B A w)
  isCross (b) {p : Nat.Primes} (hp : p ∈ S) {d} (hd : 0 ≤ d)
      {B A} (hA : Box.Cross p d B A) :
    (F.raw R s b).IsCross p d B A (F.rawCross R s b p d B A)
  hom (b) {F' : PhaseRF W S G} (hr' : F'.Ready R) {f} (hf : F.IsHom F' f)
      (B w) :
    (F.boxSlice R s B (w+b)).Over (F'.boxSlice R s B (w+b))
      (f (.slot B (w+b)) * s.host.id)
      (F.rawHom R s b F' f (.slot B w))
  isHom (b) {F' : PhaseRF W S G} (hr' : F'.Ready R) {f} (hf : F.IsHom F' f) :
    (F.raw R s b).IsHom (F'.raw R s b) (F.rawHom R s b F' f)

end PhaseRF

namespace Renew
universe u

class RawTheory : Prop where
  law [EvalTheory] {W : Coh} [W.Here] [W.Scaled] [W.TorComplete] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Ready R) {s} (hs : Coded R.rotor.action s) : F.RawLaw R s
  negative [EvalTheory] {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
      {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Ready R) {B P} (hP : F.Mark B P) (w : ℝ)
      {ι : Type u} {U : Ultrafilter ι} {c : ι → ℝ} (hc : Tendsto c U atTop)
      {s t : ι → W.C.Slice} (boost : Boosted U c s)
      (code : ∀ᶠ i in U, Coded R.rotor.action (s i))
      (adm : Adm U (fun _ => W) (fun i => (W.place none).shift (c i) (s i).obj))
      (hat : ∀ᶠ i in U,
        Hatted (F.PS B P (w+c i)) (F.hat R B P (w+c i)) (s i) (t i)) :
    ∀ ε : ℝ, 0 < ε → ∃ a, ∀ᶠ i in U, (W.slope (t i).obj).put a ≤ ε
  test [EvalTheory] [UPTheory] {W D : Coh}
      [W.Here] [D.Here] [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
      (i : W.Strong D) [i.Here]
      {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Ready R)
      {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
      {c : ι → ℝ} (hc : Tendsto c U atTop)
      {L : Limit U (fun _ => W) D}
      {s n} {j : L.BLink} {t} (line : LineInput R.rotor.action c s n j t) :
    TestRF U S (fun k => F.raw R (s k) (c k - t)) (i.c.table F.fam) 1

end Renew
end OAI.NumberTheory.BSD.RADCOM
