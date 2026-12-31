module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.OldLens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint

/-! # The harp camera and spool

The camera/film apparatus for an actual string of stations.
The bank is supplied for covering digit motions; its law suffices here.
When the literal archive comes from the spool of this harp and
the old samples observe the lens laws, literal motions will produce
camera atoms. Signature: `HarpAtomAPI`. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp

open Arith Measurements Patchwork Reel BLine CameraEye
open Filter
open scoped Ac PF.PrimeCentral Topology

section

variable {rawFog : UFrame ℕ} [RawFree rawFog]

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {p : Nat.Primes} {N D : Type}
variable (h : Harp B p N) (L : LabelCat B.R.Bs (Meters.Shelf D)) [L.Law]

abbrev Bank := ∀ s, Template.Reserve (h.r.c s).frame (h.r.c s).reader

@[instance_reducible]
def camera (cash : h.Bank) : Camera p L where
  s := scale
  proj := (h.stand L).mount
  eye s := {
    N := N
    ok := (h.r.c s).good
    q := (h.r.c s).D
    w := h.r.fence s
    s := (h.r.c s).s
    I := ((h.X s).I p).inc
    f := (h.r.c s).frame
    r := (h.r.c s).reader
    cash := cash s }

lemma good_camera {cash : h.Bank} (law : ∀ s, (cash s).Law) (l : (h.film L).Lawful)
    (r : (h.film L).Results) : (h.camera L cash).Good := by
  refine ⟨l,r,scale_top.mono_left haze_free, ?_⟩
  refine l.tariff.mono fun s k => ⟨k,law s,?_,?_⟩
  · exact ((h.S s).calibration p (h.i s)).compatible ((h.X s).primeAct p)
  · intro _ _ A B T M hp
    have q := (h.S s).bridge p (h.i s)
    exact ⟨q.legal A B hp, q.read_slots A B hp⟩

/-- At any stage, the literal spool. -/
abbrev spool (s : ℕ) : Reel.Shelf p (B.prime p).L :=
  fun a => {
    obj X := ((h.X s).I p).inc.obj (.leaf (X.space (h.X s).s a))
    map M := ((h.X s).I p).inc.map _ _ (M.stretch (h.X s).s a) }

/-- This reel is from the spool (at every stage). -/
def Mounted (d : ReelCase p (B.prime p)) : Prop := ∀ s, d = ⟨h.spool s⟩

end

/-- Lens adapter theorem interface. -/
class HarpAtomAPI : Prop where
  mounted_atom {rawFog : UFrame ℕ} [RawFree rawFog] [PaintAPI] [LMS.RevalueAPI.{0}]
    {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [Full B.R] {p : Nat.Primes} {N D : Type}
    {h : Harp B p N} {L : LabelCat B.R.Bs (Meters.Shelf D)} [L.Law]
    {cash : h.Bank} (c : (h.camera L cash).Good)
    {k : (h.film L).price.Recovery} (l : h.OldLens L k)
    {S : StudyOf p} {V : Region p} (hv : IsOpen V)
    {d : ReelCase p (B.prime p)} (m : h.Mounted d) (hd : d.Valid)
    {A : Row B.R.Bs} {y} (hy : d.Mark S V A.asB y) :
    (h.camera L cash).IsAtom k S V
      (fun z => k.map (h.strum L (A := A) fun _ => Crate.canonical (y z)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp
