module
public import OAI.NumberTheory.BirchSwinnertonDyer.Hold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Tape

/-!
# Reels of Atlantic data

For any Atlantic, at each finite window, use local Laurent matrices
and Y matrices with their joint projections and splittings. This gives
the reels for inventory pages. Atlantic movements obtained from
literal maps (Smooth) give matrices too; this gives the motions.

Calibration of tape reductions: the local Laurent objects identify
with Laurent streams on the pushed Wide object, with depth
corresponding precisely to depth and the maps and transitions those
on Laurent streams. The meromorphic expansions on that Wide object
present Y via the joint projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Afloat

open _root_.CategoryTheory CategoryTheory Depth SharedCat OpenPort BSDSpec.Ports
open scoped ERankMetric

variable (C : Context) (A B : Ocean C.R.W)
variable (f : A.wide ⟶ B.wide) (hf : A.Lifts B f)
variable (s : Finset (Place ℚ)) (hs : Place.infinite () ∈ s)

def L (v : Place ℚ) : Reel (chamber C) (dock C) :=
  rawReel C (A.LA v)

def Y (s : Finset (Place ℚ)) (hs : Place.infinite () ∈ s) :
    Reel (chamber C) (dock C) :=
  rawReel C (A.Y s 0 hs)

lemma L_nice (v : Place ℚ) : (L C A v).Nice (sandstone C) :=
  rawReel_nice C _

lemma Y_nice : (Y C A s hs).Nice (sandstone C) :=
  rawReel_nice C _

lemma Y_nonneg : (Y C A s hs).Nonneg :=
  litY_nonneg A s 0 hs

def π (v : s) : Roll (L C A v) (Y C A s hs) :=
  rawRoll C (Hold.π (A.model s 0 hs) v)
    (RCat.σι (fun w : s => A.LA w) v ≫ A.proj s 0 hs) rfl

def σ (v : s) : Roll (Y C A s hs) (L C A v) :=
  rawRoll C (Hold.σ (A.model s 0 hs) v)
    (A.sec s 0 hs ≫ RCat.σπ _ v) rfl

def lmove (v : Place ℚ) : Roll (L C A v) (L C B v) :=
  rawRoll C ((f.localMap v).laurent (A.coords.band v) (B.coords.band v))
    ((A.ofSmooth B f hf).localMap v) rfl

def ymove : Roll (Y C A s hs) (Y C B s hs) :=
  rawRoll C ((A.model s 0 hs).actY (B.model s 0 hs) f)
    ((A.ofSmooth B f hf).actY s 0 0 hs) rfl

variable (v : Place ℚ) (p : Nat.Primes) (n : ℕ)

lemma canPush : A.wide.CanPush (tapeEval C p n) :=
  A.wide.canPush_of_split _ A.frame.isSplit

abbrev lake :=
  A.wide.push (tapeEval C p n) (canPush C A p n)

abbrev pond : (lake C A p n).Coords :=
  A.coords.push _ (canPush C A p n)

abbrev send : lake C A p n ⟶ lake C B p n :=
  f.push (tapeEval C p n) (canPush C A p n) (canPush C B p n)

abbrev rule {m n : ℕ} (h : m ≤ n) :
    tapeEval C p n ⟶ tapeEval C p m :=
  C.R.eval.map (P3.CoeffMod.cast (pow_dvd_pow _ h))

abbrev melt {m n : ℕ} (h : m ≤ n) :
    lake C A p n ⟶ lake C A p m :=
  Wide.pushNat (rule C p h) (canPush C A p n) (canPush C A p m)

def gust : ((lake C A p n).band v).L ≅ (L C A v).tape p n :=
  (Sound.la ((pond C A p n).band v)).symm

lemma depth_gust (k : ℤ) :
    Subobject.push (gust C A v p n).hom (((lake C A p n).band v).depth k) =
      (L C A v).depth p n k :=
  Hold.depth ((pond C A p n).band v) k

lemma gust_lmove :
    (gust C A v p n).hom ≫ (lmove C A B f hf v).map p n =
      ((send C A B f p n).localMap v).mapL ≫ (gust C B v p n).hom :=
  Hold.move _ ((canPush C A p n).band v) ((canPush C B p n).band v)
    (A.coords.band v) (B.coords.band v) (f.localMap v)

lemma gust_reduce {m n : ℕ} (h : m ≤ n) :
    (gust C A v p n).hom ≫ (L C A v).reduce p h =
      ((melt C A p h).localMap v).mapL ≫ (gust C A v p m).hom :=
  Hold.melt _ ((canPush C A p n).band v) (A.coords.band v) _
    (rule C p h) ((canPush C A p m).band v)

lemma π_move_square
    (h : (A.ofSmooth B f hf).AllowsOff s 0 0)
    (v : s) (p : Nat.Primes) (n : ℕ) :
    (π C A s hs v).map p n ≫ (ymove C A B f hf s hs).map p n =
      (lmove C A B f hf v).map p n ≫ (π C B s hs v).map p n :=
  Hold.square (A.model s 0 hs) (B.model s 0 hs) (tapeEval C p n)
    f ((A.ofSmooth_allows_iff B f hf hs).mp h) v

lemma split :
    ∑ v : s, (σ C A s hs v).map p n ≫ (π C A s hs v).map p n = 𝟙 _ :=
  Hold.split_map (A.model s 0 hs) (Hold.reduce (tapeEval C p n))

lemma presents :
    Presents (fun v : s => (lake C A p n).loc s v ≫ (gust C A v p n).hom)
      (fun v => (π C A s hs v).map p n) :=
  Hold.presents (A.model s 0 hs) _ (canPush C A p n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Afloat
