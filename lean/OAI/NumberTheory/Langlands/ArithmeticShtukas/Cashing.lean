module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.BundleCoupon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chit
public import OAI.NumberTheory.Langlands.Lot

/-! Qualification; effective error receipt for a whole rectangle. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Vesper

abbrev scraps (i : Sigil) := ((⊤ : Reserve).bits i.1).leaves (needle i)

def rind (i : Sigil) := ∑ _ ∈ scraps i, (needle i).M⁻¹
def rindSum (w : Sigils) := ∑ i ∈ w, rind i

variable (v : Vesper l y)

abbrev lot (i : Sigil) := ((⊤ : Reserve).bits i.1).lot (needle i) (v.base.sched.score i.1)
def bill (w : Sigils) := ∏ i ∈ w, v.lot i
lemma bill_pos (w : Sigils) : 0 < v.bill w :=
  Finset.prod_pos (fun _ _ => TrimBits.lot_pos ..)

end Vesper

namespace Timbral

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} (t : Timbral d)

variable (x : Host l y) (c : x.1.Deck) {Z : Finset ℕ}

lemma patch_logged (b : x.Tenant Z) (i : Sigil) :
    t.Logged c.band x.2 (x.1.lot i) ((t.helm x c).patch b i) := by
  unfold Host.Helm.patch
  split
  · exact t.logged_bundle _ _ ((t.helm x c).leaf i _) (x.1.target i)
      (Vesper.scraps i) (fun _ _ => ⟨t.leaf_on x c i _ _, t.leaf_le ..⟩)
  · exact ⟨Low.Door.genOn_bot _ _, by simpa using (show 0 ≤ x.1.lot i from
      (TrimBits.lot_pos ..).le)⟩

lemma logged (w : Sigils) (b : x.Tenant Z) :
    t.Logged c.band x.2 (x.1.bill w) ((t.helm x c).rect w b) :=
  t.logged_bundle _ _ _ (x.1.lot) w (fun _ _ => t.patch_logged ..)

lemma shed_on (w : Sigils) (b : (t.shed x).Pose Z) :
    t.OpenCut x.1.a x.2 ((t.shed x).rect w b) :=
  (t.logged x x.1.inside w b).on

abbrev signal (d : Place.Actual B p) (x : Host l y) (c : x.1.Deck)
    (b : x.Tenant Z) (i : Sigil) :
    Flow d c.band x.2 (Host.Brocade S B.rates i) :=
  fun j z => d.outpost.vox.signalCut Badge.chip needle ⊤ x.1.base.sched
    ((b j).pose (c.out z)) i

abbrev music (d : Place.Actual B p) (x : Host l y) (c : x.1.Deck)
    (w : Sigils) (b : x.Tenant Z) :
    Flow d c.band x.2 (address S B.rates w) :=
  fun j z => d.outpost.vox.rect (x.1.atVenue _) w ((b j).pose (c.out z))

def Ready (i : Sigil) (b : x.Cell i) : Prop :=
  ∀ s, t.Coupon c.band x.2 (clip d x c i b s) (x.1.target i s)
    (needle i).M⁻¹ ((t.helm x c).leaf i b s)

lemma patch_coupon (b : x.Tenant Z) (i : Sigil) (h : {i.1.slot} ⊆ Z)
    (r : t.Ready x c i (Vesper.restrict h b)) :
    t.Coupon c.band x.2 (signal d x c b i) (x.1.lot i)
      (Vesper.rind i) ((t.helm x c).patch b i) := by
  have hi := Finset.singleton_subset_iff.mp h
  rw [Host.Helm.patch,dite_eq_left hi]
  unfold signal
  simp_rw [Vox.signalCut_eq _ _ _ _ _ _ i hi]
  exact t.bundle _ _ (clip d x c i (Vesper.restrict h b)) _ (x.1.target i)
    (fun _ => (needle i).M⁻¹) (Vesper.scraps i) (fun s _ => r s)

/-- Local readiness hypothesis, annulus by annulus at the year. -/
def Bright (i : Sigil) (n : ℕ) : Prop :=
  ∀ (b : x.Cell i), x.1.Allows x.2 {i} n b → ∀ c, t.Ready x c i b

def Issued (w : Sigils) (n : ℕ) : Prop :=
  ∀ i ∈ w, t.Bright x i n

lemma receipt {w : Sigils} {n : ℕ} {b : x.Tenant Z}
    (slots : w.forget.slots ⊆ Z)
    (ok : t.Issued x w n) (al : x.1.Allows x.2 w n b) :
    t.Coupon c.band x.2 (music d x c w b) (x.1.bill w)
      (Vesper.rindSum w) ((t.helm x c).rect w b) := by
  refine t.bundle _ _ (signal d x c b) _ x.1.lot Vesper.rind w ?_
  intro i hi
  have h : {i.1.slot} ⊆ Z := Finset.singleton_subset_iff.mpr
    (slots (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi)))
  exact t.patch_coupon _ _ _ _ h
    (ok i hi _ ((al.mono (Finset.singleton_subset_iff.mpr hi) le_rfl).restrict h) c)

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
