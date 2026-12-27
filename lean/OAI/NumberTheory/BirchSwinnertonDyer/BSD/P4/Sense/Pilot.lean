module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AddOnDisplay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EdgeWalk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GridShot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertCanvas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Piloting transport by matrix tests

Following Surf's convention: the x-axis pays the sensor prime, edge x-y, direction
either way. `Pilots` characterizes transport as a Sat of given cost
on the edge slot, by restriction to any sub-edge with constant
matrix. On such a restriction, this gives in particular a square
on effective columns against the given background.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Surf Disk LegTwist
open scoped SharedCat.Cut

structure Crossing (I : Type) where
  A : WW Unit
  x : I
  y : I
  ne : x ≠ y
  o : Dir
  cx : ℝ
  cy : ℝ

variable {I : Type} {p : Nat.Primes}

namespace Crossing
variable (r : Crossing I)

abbrev ι := r.A.coeff.ι
def src := r.o.src r.x r.y
def dest := r.o.dest r.x r.y
def cs := r.o.src r.cx r.cy
def cd := r.o.dest r.cx r.cy
abbrev X : Wrd I := r.A.focus r.src r.cs
abbrev Y : Wrd I := r.A.focus r.dest r.cd

abbrev rep (p : Nat.Primes) := r.A.coeff.matRep p
abbrev job (p : Nat.Primes) := Job.mk (r.A.coeff.localRep p) r.o r.cx r.cy

abbrev Colors (p : Nat.Primes) (n : ℕ) :=
  Matrix r.ι r.ι (Salt p n)

abbrev Solid (E : Cut Seam) {n} (M : r.Colors p n) : Prop :=
  (r.rep p).Solid r.o E.val M

abbrev seam (p : Nat.Primes) (E : Cut Seam) : List (Cut (STw p I)) :=
  [edgeCut r.x r.y E]

end Crossing

variable {R : Realization} [R.World] [Finite I] [LinearOrder I]
variable (S : Sense R p I)

lemma restr_seam (r : Crossing I) {E E'} (he : E' ≤ E) :
    S.Restr (r.seam p E) (r.seam p E') :=
  S.restr_zone (WZone.Under.edge he)

lemma bright_seam (r : Crossing I) {E : Cut Seam} (he : E.val.Compact) :
    S.Bright (r.seam p E) :=
  S.bright_zone (r := .edge r.x r.y E) ⟨r.ne,he⟩

abbrev CrewOn (r : Crossing I) (bg : Option (Wrd I)) (ps : List (Cut (STw p I)))
    (d : Cut (SBase p I)) :=
  Sat (S.slot (r.X.onRight bg) ps) (S.slot (r.Y.onRight bg) ps)
    (STw.plainCut d).val

abbrev Crew (r : Crossing I) (bg : Option (Wrd I)) (E : Cut Seam) :=
  S.CrewOn r bg (r.seam p E)

variable {S} {r : Crossing I} {bg : Option (Wrd I)}
variable {E E' : Cut Seam} {d : Cut (SBase p I)} {ps qs : List (Cut (STw p I))}

def Crew.onSlot (f : S.Crew r bg E d) (h : S.Restr (r.seam p E) ps) :
    S.CrewOn r bg ps d :=
  f.descend (h _) (h _)

def Crew.restrict (f : S.Crew r bg E d) (he : E' ≤ E) : S.Crew r bg E' d :=
  f.onSlot (S.restr_seam r he)

def Pilots (f : S.Crew r bg E d) : Prop :=
  ∀ ⦃D⦄ (he : D ≤ E) ⦃M : r.Colors p S.n⦄, r.Solid D M →
    S.Display (f.restrict he) (WW.rightMat r.X r.Y bg M)

variable {f : S.Crew r bg E d}

lemma Crew.descend_onSlot (h : S.Restr (r.seam p E) ps) (h' : S.Restr ps qs) :
    (f.onSlot h).descend (h' _) (h' _) = f.onSlot (h.trans h') :=
  Sat.descend_descend ..

lemma Crew.onSlot_restrict (he : E' ≤ E) (h : S.Restr (r.seam p E') ps) :
    (f.restrict he).onSlot h = f.onSlot ((S.restr_seam r he).trans h) :=
  Crew.descend_onSlot _ h

lemma Pilots.restrict (hf : Pilots f) (he : E' ≤ E) :
    Pilots (f.restrict he) := by
  intro D hD M hM
  rw [Crew.restrict, Crew.onSlot_restrict]
  exact hf (hD.trans he) hM

lemma Pilots.display (hf : Pilots f) {M : r.Colors p S.n} (hM : r.Solid E M) :
    S.Display f (WW.rightMat r.X r.Y bg M) := by
  simpa [Crew.restrict,Crew.onSlot] using hf le_rfl hM

section
variable (S) (A : WW Unit) (i : I) (c : ℝ) (bg) (ps) (hw : A.Elastic p)

def sailCol (k : A.coeff.ι) :
    S.slot (bg.getD 1) ps ⟶ S.slot ((A.focus i c).onRight bg) ps :=
  QSlot.map ps ((S.addOn _ bg).back0 (S.clears_canvas A i c hw) k)

lemma display_sail (k) :
    S.Display (Sat.ofNat (S.sailCol bg ps A i c hw k))
      ((A.focus i c).put bg _ k) := by
  rw [sailCol,Patch.Splice.back0,← Sat.nat_qslot,Sat.ofNat_nat,Sat.relax_qslot]
  exact ((S.displayX_addOn_back ..).qslot).relax _

lemma descend_sail (k) (h : S.Restr ps qs) :
    (Sat.ofNat (S.sailCol bg ps A i c hw k)).descend (h _) (h _) =
      Sat.ofNat (S.sailCol bg qs A i c hw k) := by
  simp only [sailCol,Patch.Splice.back0,← Sat.nat_qslot,Sat.ofNat_nat]
  exact Sat.descend_qslot ..

end

lemma Pilots.sailing (hw : r.A.Elastic p) (hf : Pilots f) (hc : E.val.Compact)
    {M : r.Colors p S.n} (hM : r.Solid E M)
    (m : Matrix r.ι r.ι ℤ) (hm : ∀ i j, (m i j : Salt p S.n) = M i j)
    (h : S.Restr (r.seam p E) ps) (k : r.ι) :
    (Sat.ofNat (S.sailCol bg ps r.A r.src r.cs hw k)).comp (f.onSlot h) =
      (∑ i, m i k • Sat.ofNat (S.sailCol bg ps r.A r.dest r.cd hw i)).relax
        (by rw [zero_add]; exact (STw.plainCut d).2) := by
  have hm' : WW.rightMat r.X r.Y bg M * r.X.put bg _ k =
      ∑ i, m i k • r.Y.put bg _ i := by
    ext a b
    obtain ⟨⟨i,j⟩,rfl⟩ := (r.Y.pairRight bg).surjective a
    by_cases h : j = b <;> simp [h, Matrix.sum_apply, zsmul_eq_mul, hm]
  have dl := (S.display_sail _ _ r.A r.src r.cs hw k).comp (hf.display hM)
  rw [hm'] at dl
  have eq := dl.unique ((Display.sum _ (fun i _ =>
    (S.display_sail _ _ r.A r.dest r.cd hw i).zsmul (m i k)) (.of_nonneg le_rfl)).relax (by
      rw [zero_add]; exact (STw.plainCut d).2)) (S.bright_seam r hc)
  have := congrArg (fun z => z.descend (h _) (h _)) eq
  rw [Sat.descend_comp _ _ _ (h _), Sat.descend_relax,Sat.descend_sum] at this
  simpa only [Sat.descend_zsmul, S.descend_sail _ _ _ _ _ _ _ h] using! this

lemma Display.of_refines {x y : Wrd I} {d e : STw p I}
    {a : Sat (S.slot x ps) (S.slot y ps) d}
    {b : Sat (S.slot x ps) (S.slot y ps) e} {M} (hb : S.Display b M)
    {c} (hc : STw.Fog c) (h : a.Refines b c) :
    S.Display a M := by
  obtain ⟨N,hN,t,ht,he,eq⟩ := hb
  refine ⟨N,hN,c+t,(STw.fog p I).add_mem hc ht, he.trans ?_, fun j => ?_⟩
  · rw [show (c+t).val = c.val + t.val from rfl,← add_assoc, add_right_comm d _ c.val]
    gcongr
    exact h.le
  · have hw := h.comp (.refl (S.raysOut y ps j) 0)
    rw [add_zero] at hw
    exact hw.trans (eq j)

lemma Pilots.of_refines (hf : Pilots f)
    {d'} {g : S.Crew r bg E d'} {c} (hc : STw.Fog c) (h : Sat.Refines g f c) :
    Pilots g :=
  fun _ he _ hM => (hf he hM).of_refines hc (h.descend _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
