module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Casting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PortLane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Motif
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Drift

/-! # Three routes to low outputs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4

namespace Rec

open Shore _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide

/-- Leg reading from a Mer lane at term `i` through a step on:
* tier `m` spots in term `i`;
* fresh lane, in term `i`;
* echo lane (`i-1`), in term `i`.
-/
inductive Ray
| spot
| fresh
| echo
deriving DecidableEq, Repr, Inhabited

instance : Fintype Ray where
  elems := {.spot,.fresh,.echo}
  complete := by rintro (_|_|_) <;> simp

lemma Ray.sum {α : Type*} [AddCommMonoid α] (f : Ray → α) :
    ∑ j, f j = f .spot + f .fresh + f .echo := by
  change ∑ j ∈ ({.spot,.fresh,.echo} : Finset Ray), f j = _
  simp [add_assoc]

@[instance_reducible] def Ray.dst (j : Ray) (i : ℤ) : ℤ :=
  match j with
  | .echo => i-1
  | .fresh | .spot => i

variable {I : Type} {u : I → ℝ} {R : P2.Realization}
variable {X : I → Shore R} {x : Shore R} {p : Nat.Primes} {S : Set Nat.Primes}

lemma Drift.geo (hx : Fleet u X) {f : ∀ i, X i ⟶ X i}
    (h : Drift u f) (k) :
    Drift u (fun i => geo (f i) k) := by
  induction k with
  | zero => exact .zero hx hx
  | succ k ih => exact (.id hx : Drift u _).add (((Drift.id hx).sub h).comp ih)

lemma geo_allows {f : x ⟶ x} {a} (h : f.Allows p a a) (k) :
    (geo f k).Allows p a a := by
  induction k with
  | zero => exact .zero
  | succ k ih => exact .add (.id le_rfl) (.comp (.sub (.id le_rfl) h) ih)

lemma allows_cast {x : ℤ → Shore R} {i i'} (w : ℤ → ℝ) (e : i = i') :
    (eqToHom (congrArg x e)).Allows p (w i) (w i') := by
  cases e
  exact .id le_rfl

abbrev beam : Rect.Slab := ⟨r₀.ν,r₀.ell⟩

/-- Leaf allowance for the zoned short-window reader. -/
abbrev halo (I : Rect.Slab) : Rect.Slab := ⟨I.lo-T₀,I.hi⟩

abbrev sounder : Rect.Slab := halo beam

open P3.Paired

def tipped {C : Type*} [Category C] [Preadditive C] {z : ℤ → C}
    (d : Blocks z) (i : ℤ) (b : Rest) : z (b.idx i) ⟶ z i :=
  match b with
  | .echo => d.a _ ≫ eqToHom (congrArg z (sub_add_cancel i 1))
  | .new => d.p _

lemma drift_tip {z : ℤ → Shore R} (d : Blocks z)
    (h : Fleet intParam z)
    (k : ∀ j, Drift intParam (d.get j))
    (b : Rest) :
    Drift intParam (fun i => tipped d i b) := by
  cases b
  · have hy : Fleet intParam (fun i => z (i-1+1)) := by simpa
    exact ((k .a).reindex _ (poly_minus 1)).comp
      (Drift.cast hy (fun i => congrArg _ (sub_add_cancel i 1)))
  · exact k .p

end Rec

namespace Basin
open Rec Shore P3.Paired _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide

variable (B : Basin) (Y : Primary)

/-- Route via entry onto the pivot-output block. -/
def tip (i : ℤ) (b : Rest) : B.lane Y (b.idx i) ⟶ B.lane Y i :=
  tipped (B.pair Y).blocks i b

def shaft (i : ℤ) := geo ((B.pair Y).blocks.p i) ((tier Y)+1)

/-- Route backward from echo input, staying in that lane. -/
def hook (i : ℤ) (b : Rest) : B.lane Y (b.idx i) ⟶ B.lane Y (i-1) :=
  match b with
  | .echo => B.shaft Y _
  | .new => 0

def beacon (i : ℤ) (b : Rest) : B.lane Y (b.idx i) ⟶ B.pier Y (tier Y) i :=
  match b with
  | .echo => B.spotOld Y (tier Y) i
  | .new => B.spotNew Y (tier Y) i

@[instance_reducible]
def dest (j : Ray) (i : ℤ) : Shore B.R :=
  match j with
  | .spot => B.pier Y (tier Y) i
  | .fresh => B.lane Y i
  | .echo => B.lane Y (i-1)

def destPilot (j : Ray) (i : ℤ) : (B.dest Y j i).QPilot :=
  match j with
  | .spot => B.pierPilot Y (tier Y) i
  | .fresh => B.lanePilot Y i
  | .echo => B.lanePilot Y (i-1)

def aim (j : Ray) (b : Rest) (i : ℤ) :
    B.lane Y (b.idx i) ⟶ B.dest Y j i :=
  match j with
  | .spot => B.beacon Y i b
  | .fresh => B.tip Y i b ≫ B.shaft Y i
  | .echo => B.hook Y i b

lemma aim_allows {p} (w : ℤ → ℝ)
    (h : ∀ j n, ((B.pair Y).blocks.get j n).Allows p (w n) (w (j.dst n)))
    (he : ∀ i, (B.spotOld Y (tier Y) i).Allows p (w (i-1)) (w i))
    (hn : ∀ i, (B.spotNew Y (tier Y) i).Allows p (w i) (w i))
    (j b i) :
    (B.aim Y j b i).Allows p (w (b.idx i)) (w (j.dst i)) := by
  have shaft (i) : (B.shaft Y i).Allows p (w i) (w i) := geo_allows (h .p i) _
  cases j
  · cases b; exact he i; exact hn i
  · refine Shore.Hom.Allows.comp (f := B.tip Y i b) ?_ (shaft _)
    cases b; exact (h .a (i-1)).comp (allows_cast w (sub_add_cancel i 1)); exact h .p i
  · cases b; exact shaft _; exact .zero

variable {Y} {S : Set Nat.Primes}

lemma aim_in (x : Guarded S) (y : Entry S Y) (j b i) :
    (B.aim Y j b i).In S :=
  fun _ hp => B.aim_allows Y (fun _ => 0)
    (fun j n => B.blocks_in x y j n _ hp)
    (fun i => B.spotOld_in x y (tier Y) i _ hp)
    (fun i => B.spotNew_in x y (tier Y) i _ hp) j b i

variable (Y)

/-- Estimates input to the residue correction and low reading. -/
structure Chorus : Prop where
  fair : Fair intParam (B.lanePilot Y)
  pier (k) : Fair intParam (B.pierPilot Y k)
  fee {s t} (l : max s jetty + 7*T₀ ≤ t) :
    Along (B.pair Y).blocks s t
  tempo : Tempo (B.pair Y).blocks
  block (j) : Drift intParam ((B.pair Y).blocks.get j)
  beacon (b) : Drift intParam (fun i => B.beacon Y i b)
  old : Drift intParam (B.readOld Y)
  new : Drift intParam (B.readNew Y)

namespace Chorus

variable {B Y}
variable (h : B.Chorus Y)
include h

lemma dest (j) : Fair intParam (B.destPilot Y j) := by
  cases j
  · exact h.pier (tier Y)
  · exact h.fair
  · exact (h.fair.reindex _).mono (poly_minus 1)

lemma tip (b : Rest) : Drift intParam (fun i => B.tip Y i b) :=
  drift_tip _ h.fair.fleet h.block b

lemma shaft : Drift intParam (B.shaft Y) :=
  (h.block .p).geo h.fair.fleet _

lemma aim (j b) : Drift intParam (B.aim Y j b) := by
  cases j
  · exact h.beacon _
  · exact (h.tip b).comp h.shaft
  · cases b
    · exact h.shaft.reindex _ (poly_minus 1)
    · exact .zero h.fair.fleet (h.dest .echo).fleet

end Chorus

/-- Formula data for the low outputs. -/
structure Chord (D : ℤ → Fog B.R) where
  post (j : Ray) (i : ℤ) :
    (sheet (B.destPilot Y j i)).K sounder ⟶ D i
  cost (j) : ChargedLo 0 (post j)

namespace Chord

variable {B Y} {D : ℤ → Fog B.R} (L : B.Chord Y D)

def line (t : ℝ) (p : Profile) (i : ℤ) :
    (waves (B.lane Y) t p).term i ⟶ D i :=
  (waves _ _ _).input i fun b =>
    ∑ j, shot (B.aim Y j b i) (B.destPilot Y j i) sounder t (p _) ≫ L.post j i

lemma feed_line (t p b i) :
    (waves (B.lane Y) t p).feed b i ≫ L.line t p i =
      ∑ j, shot (B.aim Y j b i) (B.destPilot Y j i) sounder t (p _) ≫ L.post j i :=
  Slots.feed_input ..

lemma price (h : B.Chorus Y) (t) {p} (hp : Profile.Tidy p) :
    ChargedLo 0 (L.line t p) := by
  refine (h.tempo.weather.waves t hp).easy.of_feed (fun b => ?_)
  have hx := ((h.fair.reindex _).mono (poly_rest b)).fleet
  have g (j) := ((h.aim j b).shot hx (h.dest j) sounder t
    (Profile.tidy_rest hp b)).then0 (L.cost j)
  exact (ChargeAt.sum (g .spot).source (g .spot).target g Finset.univ).congr
    fun i => (L.feed_line t p b i).symm

end Chord
end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
