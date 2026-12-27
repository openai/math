module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortWave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Timer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum

/-!
# Logbook: the local Laurent system reads twisted bands

At each sufficiently short finite place the spoke clocks
act on each arithmetic unit-endpoint band separately in
the associated interval sense: every bit preserves each tail,
hence so does the clock.

The steps of the twisted Laurent system at such a place therefore
act on bands, whenever the underlying arithmetic steps can do so,
by explicit formulas from the archival realization at the band
level followed by the band clock exponential at changes of center.
All assertions already hold in the polynomial-moment category over ℝ.

Shortness is only required on the star requested for clock readings
(the output star), not universally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4
open Depth P2 P3.Vol Log Wide Shore

lemma Gallery.Flush.pm {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] {X : PropCat C} {G : Gallery X} (h : G.Flush) :
    G.pm.Flush :=
  fun i => (h i).map (Formal.embed C)

namespace OpenPort

section
variable {R : Realization} {X Y : Shore R} {f : X ⟶ Y}
    {p : Nat.Primes} {i j k l : ℤ}

abbrev archB (X : Shore R) (p : Nat.Primes) (i j : ℤ) :=
  (archGallery X p).B i j

abbrev archBMap (lo : f.Allows p i k) (hi : f.Allows p j l) :
    archB X p i j ⟶ archB Y p k l :=
  R.W.bandArch.map ((f.band p).app lo hi)

lemma bandArch_agree {U V : Raw R.W.A} {g : U ⟶ V}
    {f} (h : f = (rat R).map g) :
    R.W.bandArch.map f = (litCore R.W).map g := by cases h; rfl

lemma archB_eq {m : X.sea 0 ⟶ Y.sea 0} (h : f.Rep m)
    (lo : f.Allows p i k) (hi : f.Allows p j l) :
    archBMap lo hi = (litCore R.W).map
      ((floorMap m p).app (lo.atRep h) (hi.atRep h)) :=
  bandArch_agree (h.band_zero_app lo hi)

lemma archL_reads' (y : Good Y) (lo : f.Allows p i k) (hi : f.Allows p j l) :
    (archGallery X p).Reads (archGallery Y p)
      (archLMap (.finite p) f) (archBMap lo hi) :=
  archL_reads y lo hi

end

namespace Cove
variable {B : Basin} (c : Cove B)

abbrev book (Y : Primary) (p : Nat.Primes) (a : c.Test) :
    Gallery ((c.pondL Y (.finite p)).obj a) :=
  archGallery ((c.bare Y).obj a) p

abbrev logbook (Y : Primary) (p : Nat.Primes) (a : c.Test) :
    Gallery ((c.pmL Y (.finite p)).obj a) :=
  (c.book Y p a).pm

lemma book_flush (Y p a) : (c.book Y p a).Flush :=
  ratGallery_flush _ _ _

lemma logbook_flush (Y p a) : (c.logbook Y p a).Flush :=
  (c.book_flush Y p a).pm

/-- Short enough for clock reading at this finite prime. -/
abbrev ShortAt (p : Nat.Primes) (a : c.Test) :=
  (B.rock (c.bay a)).ShortAt p

lemma shortAt {p : Nat.Primes} (hp : c.h ≤ Real.log p.val) (a : c.Test) :
    c.ShortAt p a :=
  (B.beach_short a).mono hp

lemma shortAt_of_out {p : Nat.Primes} (hp : p ∉ c.S) (a : c.Test) :
    c.ShortAt p a :=
  c.shortAt (c.spaced p hp).le a

section

variable {p : Nat.Primes} {i j k l : ℤ}
  {a b : c.Test} {Y Z : Primary}

lemma book_step {e : c.Step a b}
    (lo : ((c.bare Y).step e).Allows p i k)
    (hi : ((c.bare Y).step e).Allows p j l) :
    (c.book Y p a).Reads (c.book Y p b)
      ((c.pondL Y (.finite p)).step e) (archBMap lo hi) := by
  rw [pondL_step]
  exact archL_reads' (c.good Y b) lo hi

lemma book_cut {s}
    (lo : ((c.bare Y).cut a s).Allows p i k)
    (hi : ((c.bare Y).cut a s).Allows p j l) :
    (c.book Y p a).Reads (c.book Y p a)
      ((c.pondL Y (.finite p)).cut a s) (archBMap lo hi) :=
  archL_reads' (c.good Y a) lo hi

lemma logbook_fixed {e : c.Step a b} (same : a.center = b.center)
    (lo : ((c.bare Y).step e).Allows p i k)
    (hi : ((c.bare Y).step e).Allows p j l) :
    (c.logbook Y p a).Reads (c.logbook Y p b)
      ((c.pmL Y (.finite p)).step e) ((mist B.R).map (archBMap lo hi)) := by
  unfold pmL
  rw [Pond.KeepsTime.twist_step_same _ e same]
  exact (c.book_step lo hi).map (mist B.R)

lemma logbook_cut {s}
    (lo : ((c.bare Y).cut a s).Allows p i k)
    (hi : ((c.bare Y).cut a s).Allows p j l) :
    (c.logbook Y p a).Reads (c.logbook Y p a)
      ((c.pmL Y (.finite p)).cut a s) ((mist B.R).map (archBMap lo hi)) :=
  (c.book_cut lo hi).map (mist B.R)

lemma book_coeff {f : Y ⟶ Z}
    (lo : ((c.bares.map f).app a).Allows p i k)
    (hi : ((c.bares.map f).app a).Allows p j l) :
    (c.book Y p a).Reads (c.book Z p a)
      ((c.pondLCoeff (.finite p) f).app a) (archBMap lo hi) :=
  archL_reads' (c.good Z a) lo hi

lemma logbook_coeff {f : Y ⟶ Z}
    (lo : ((c.bares.map f).app a).Allows p i k)
    (hi : ((c.bares.map f).app a).Allows p j l) :
    (c.logbook Y p a).Reads (c.logbook Z p a)
      ((c.pmLCoeff (.finite p) f).app a) ((mist B.R).map (archBMap lo hi)) :=
  (c.book_coeff lo hi).map (mist B.R)

lemma bareCoeff_allows (f : Y ⟶ Z) (a : c.Test) (p) (i) :
    ((c.bares.map f).app a).Allows p i i :=
  (B.fits_cCoeff f (c.bay a)).carry_allows (by simp)

lemma bareCut_allows (Y) (h : c.ShortAt p a) (s) (i) :
    ((c.bare Y).cut a s).Allows p i i :=
  (B.rock_valid _).allows_cut Y h s i

lemma pmLCoeff_nondec (f : Y ⟶ Z) (p) (a : c.Test) :
    ((c.pmLCoeff (.finite p) f).app a).mat.Nondec :=
  ((c.logbook_flush Y p a).nondec_iff (c.logbook_flush Z p a)).mpr fun i =>
    let h := c.bareCoeff_allows f a p i
    (c.logbook_coeff h h).lower

variable (Y)

lemma pmL_cut_nondec (h : c.ShortAt p a) (s) :
    ((c.pmL Y (.finite p)).cut a s).mat.Nondec :=
  ((c.logbook_flush Y p a).nondec_iff (c.logbook_flush Y p a)).mpr fun i =>
    let t := c.bareCut_allows Y h s i
    (c.logbook_cut t t).lower

lemma watches (h : c.ShortAt p a) (s : a.Socket) (i) :
    (c.book Y p a).Watches (c.clockL Y (.finite p) s).bits i :=
  fun n =>
    let t := c.bareCut_allows Y h (s.stripe n) i
    (c.book_cut t t).lower

@[instance_reducible]
def pageClock (h : c.ShortAt p a) (s : a.Socket) (i j : ℤ) :
    Clock ((c.book Y p a).B i j) :=
  Gallery.bandClock (c.watches Y h s i) (c.watches Y h s j) (fun _ => rfl)

lemma book_clock (h : c.ShortAt p a) (s : a.Socket) (i j) :
    (c.book Y p a).ReadsClock (c.clockL Y (.finite p) s) (c.pageClock Y h s i j) :=
  Gallery.reads_bandClock ..

section
variable (h : c.ShortAt p a) (s : a.Socket) (i j : ℤ)

lemma pageClock_face : (c.pageClock Y h s i j).face = s.frame := rfl

abbrev pageCut (s : Set (ℝ → ℝ)) : (c.book Y p a).B i j ⟶ (c.book Y p a).B i j :=
  archBMap (c.bareCut_allows Y h s i) (c.bareCut_allows Y h s j)

lemma pageClock_bit (n) :
    ((c.pageClock Y h s i j).bits.bit n).asHom =
    c.pageCut Y h i j (s.stripe n) :=
  ((c.book_clock Y h s i j).bits n).unique (c.book_cut _ _)

lemma pageClock_cell {n} (u : Fin n → Bool) :
    (c.pageClock Y h s i j).cell u =
    c.pageCut Y h i j (s.slot u) := by
  refine ((c.book_clock Y h s i j).cell u).unique ?_
  unfold clockL
  rw [Pond.KeepsTime.cell]
  exact c.book_cut _ _

lemma logbook_exp :
    (c.logbook Y p a).Reads (c.logbook Y p a)
      (c.clockL Y (.finite p) s).exp (c.pageClock Y h s i j).exp :=
  (c.book_clock Y h s i j).exp

end

lemma pageClock_touch (h : c.ShortAt p a) (s : a.Socket) (i j) {l r : ℝ}
    (ht : ∀ t ∈ a.times, t s.j - t a.center ∈ Set.Icc l r) :
    (c.pageClock Y h s i j).Touch l r :=
  (c.book_clock Y h s i j).touch ((c.keepL _ _).touch s ht)

lemma pageClock_step (h : c.ShortAt p b) (e : c.Step a b) (i j) :
    (c.pageClock Y h e.socket i j).Touch e.lo e.hi :=
  (c.book_clock Y h _ i j).touch ((c.keepL _ _).touch_step e)

variable {Y} {e : c.Step a b}

theorem logbook_step' (h : c.ShortAt p b)
    (lo : ((c.bare Y).step e).Allows p i k)
    (hi : ((c.bare Y).step e).Allows p j l)
    (s : b.Socket) (hs : s.j = a.center) :
    (c.logbook Y p a).Reads (c.logbook Y p b)
      ((c.pmL Y (.finite p)).step e)
      ((mist B.R).map (archBMap lo hi) ≫ (c.pageClock Y h s k l).exp) := by
  unfold pmL
  rw [Pond.KeepsTime.twist_step' _ e s hs]
  exact ((c.book_step lo hi).map (mist B.R)).comp (c.logbook_exp Y h s k l)

theorem logbook_step (h : c.ShortAt p b)
    (lo : ((c.bare Y).step e).Allows p i k)
    (hi : ((c.bare Y).step e).Allows p j l) :
    (c.logbook Y p a).Reads (c.logbook Y p b)
      ((c.pmL Y (.finite p)).step e)
      ((mist B.R).map (archBMap lo hi) ≫ (c.pageClock Y h e.socket k l).exp) :=
  c.logbook_step' h lo hi e.socket rfl

lemma logbook_sends (h : c.ShortAt p b)
    (lo : ((c.bare Y).step e).Allows p i k) :
    (c.logbook Y p a).Sends (c.logbook Y p b)
      ((c.pmL Y (.finite p)).step e) i k :=
  (c.logbook_step h lo lo).lower

lemma pmL_allows (h : c.ShortAt p b)
    (lo : ((c.bare Y).step e).Allows p i k) :
    ((c.pmL Y (.finite p)).step e).mat.Allows i k :=
  ((c.logbook_flush _ _ _).sends_iff (c.logbook_flush _ _ _)).mp
    (c.logbook_sends h lo)

end

end Cove
end OpenPort
end BSD.P4

/-!
# Local tails in the archive

For a finite prime off the cove, the Laurent tail at depth zero
is invariant. Static system `pondK` by functoriality. Then twist
and use inclusion in Laurent for the band formula along an integer
prefix.
-/

namespace BSD.P4.OpenPort
open Depth P2 P3.Vol Log Wide Shore

section
variable (R : Realization) (S : Finset Nat.Primes) {p : Nat.Primes} (hp : p ∉ S)

include hp in
lemma off_allows {X Y : SoundAt R S} (f : X ⟶ Y) :
    (OnObj.hom f).under.Allows p (0:ℤ) (0:ℤ) := by
  simpa using (OnObj.hom f).mem p hp

@[instance_reducible]
def archKFun (hp : p ∉ S) : SoundAt R S ⥤ StaticCat R where
  obj X := archK X.obj.toShore p 0
  map f := archKMap p 0 0 (OnObj.hom f).under
  map_id X := archKMap_id _ _ X.property
  map_comp {_ Y _} f g :=
    archKMap_comp Y.property (off_allows _ _ hp f) _ (OnObj.hom g).under

instance : (archKFun R S hp).Additive where
  map_add {_ _ f g} := archKMap_add _ _ _ (OnObj.hom f).under (OnObj.hom g).under

@[instance_reducible]
def archKIn : archKFun R S hp ⟶ unrestrict R S ⋙ archLFun R (.finite p) where
  app X := (archRegion X.obj.toShore p 0).incl
  naturality _ _ f := archKMap_incl (off_allows _ _ hp f)

end

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock.Tame.of_level
    {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {X Y : PropCat C} {B : Bit X} {D : Bit Y}
    (h : Clock.Tame B) {w : Y ⟶ X} {r : X ⟶ Y}
    (hw : w.mat.LevelId) (hr : r.mat.LevelId)
    (e : ∀ n, w ≫ (B.bit n).asHom ≫ r = (D.bit n).asHom) :
    Clock.Tame D := by
  obtain ⟨l,hb⟩ := h
  have hp := ((hw.dbound.pconst _).comp (hb.bit.comp (hr.dbound.pconst _))).congr
    (fun p => congrArg MatSystem.Hom.mat (e p.2))
  simp only [add_zero,zero_add] at hp
  refine ⟨_,hb.lt,(fun _ => ?_),(fun _ => ?_),hp⟩
  · simp [hb.a ()]
  · simp [hb.b ()]

namespace Cove

variable {B : Basin} (c : Cove B) {p : Nat.Primes} (hp : p ∉ c.S)

@[instance_reducible]
def pondKs (hp : p ∉ c.S) : Entries c.S ⥤ c.Systems (StaticCat B.R) :=
  c.soundAts ⋙ Pond.post _ _ (archKFun B.R c.S hp)

instance : (c.pondKs hp).Additive := by unfold pondKs; infer_instance

@[instance_reducible]
def pondK (hp : p ∉ c.S) (Y : Entries c.S) := (c.pondKs hp).obj Y

variable (Y : Entries c.S) {a b : c.Test}

lemma pondK_laws : (c.pondK hp Y).Laws := (c.soundAt_laws Y).map _

lemma pondK_step (e : c.Step a b) :
    (c.pondK hp Y).step e = archKMap p 0 0 ((c.bare Y.obj).step e) := by cases e <;> rfl

@[instance_reducible]
def pondKIn : c.pondK hp Y ⟶ c.pondL Y.obj (.finite p) :=
  Pond.Hom.ofNat (c.soundAt Y) (archKIn _ _ hp)

@[reassoc]
lemma pondKIn_natural {Y Z : Entries c.S} (f : Y ⟶ Z) :
    (c.pondKs hp).map f ≫ c.pondKIn hp Z =
    c.pondKIn hp Y ≫ c.pondLCoeff (.finite p) f.hom :=
  (Pond.postNat _ _ (archKIn _ _ hp)).naturality (c.soundAts.map f)

abbrev sectionK (a : c.Test) :
    (c.book Y.obj p a).Region 0 ((c.pondK hp Y).obj a) :=
  archRegion ((c.bare Y.obj).obj a) p 0

lemma keepK : (c.pondK hp Y).KeepsTime where
  laws := c.pondK_laws hp Y
  tame {a} s := ((c.keepL Y.obj (.finite p)).tame s).of_level
    (archRegion_incl ((c.bare Y.obj).obj a) p 0)
    (archRegion_proj ((c.bare Y.obj).obj a) p 0) (fun _ => rfl)

@[instance_reducible]
def pmKs (hp : p ∉ c.S) : Entries c.S ⥤ c.Systems (WetCat B.R) :=
  Pond.twistFunctor (c.pondKs hp) (c.keepK hp)

instance : (c.pmKs hp).Additive := by unfold pmKs; infer_instance

/-- System of local kernels after twisting. -/
@[instance_reducible]
def pmK := (c.keepK hp Y).twist

lemma pmK_laws : (c.pmK hp Y).Laws := (c.keepK hp Y).twist_laws

lemma pmK_nonneg (a : c.Test) :
    ((c.pmK hp Y).obj a).seq.Nonneg :=
  archK_nonneg ((c.bare Y.obj).obj a) p

abbrev pmKCoeff {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pmK hp Y ⟶ c.pmK hp Z :=
  (c.pmKs hp).map f

@[instance_reducible]
def pmKIn : c.pmK hp Y ⟶ c.pmL Y.obj (.finite p) :=
  (c.keepK hp Y).twistMap (c.keepL _ _) (c.pondKIn hp Y)

@[reassoc]
lemma pmKIn_natural {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pmKCoeff hp f ≫ c.pmKIn hp Z =
    c.pmKIn hp Y ≫ c.pmLCoeff (.finite p) f.hom :=
  Pond.KeepsTime.twistMap_square (c.keepK hp Y) (c.keepK hp Z) (c.keepL _ _) (c.keepL _ _)
    (c.pondKIn_natural hp f)

/-- Region of the logbook at zero. -/
abbrev region (a : c.Test) :
    (c.logbook Y.obj p a).Region 0 ((c.pmK hp Y).obj a) :=
  (c.sectionK hp Y a).map (mist B.R)

lemma region_incl (a : c.Test) : (c.region hp Y a).incl.mat.LevelId :=
  (archRegion_incl ((c.bare Y.obj).obj a) p 0).push (Formal.embed _)

lemma region_proj (a : c.Test) : (c.region hp Y a).proj.mat.LevelId :=
  (archRegion_proj ((c.bare Y.obj).obj a) p 0).push (Formal.embed _)

lemma region_prefix (a : c.Test) (n : ℕ) :
    let U := (c.pmK hp Y).obj a
    let R := c.region hp Y a
    (R.read (n+1) ≫ R.write (n+1)).mat =
      Mat.diag (fun i => if (U.d i).natAbs ≤ n then 𝟙 _ else 0) :=
  Gallery.Region.prefix_eq _ (c.logbook_flush _ _ _)
    (c.region_incl hp Y a) (c.pmK_nonneg hp Y a) n

/-! ## Reading prefixes -/

lemma region_step_incl (e : c.Step a b) :
    (c.pmK hp Y).step e ≫ (c.region hp Y b).incl =
    (c.region hp Y a).incl ≫ (c.pmL Y.obj (.finite p)).step e :=
  (c.pmKIn hp Y).naturality e

lemma region_coeff_incl {Y Z : Entries c.S} (f : Y ⟶ Z) (a) :
    (c.pmKCoeff hp f).app a ≫ (c.region hp Z a).incl =
    (c.region hp Y a).incl ≫ (c.pmLCoeff (.finite p) f.hom).app a :=
  congrArg (fun g => g.app a) (c.pmKIn_natural hp f)

include hp

lemma zero_cut (a : c.Test) (s) :
    ((c.bare Y.obj).cut a s).Allows p (0:ℤ) (0:ℤ) :=
  c.bareCut_allows Y.obj (c.shortAt_of_out hp a) s _

lemma region_cut_incl (a : c.Test) (s) :
    (c.pmK hp Y).cut a s ≫ (c.region hp Y a).incl =
    (c.region hp Y a).incl ≫ (c.pmL Y.obj (.finite p)).cut a s :=
  ((mist B.R).map_comp _ _).symm.trans
    ((congrArg (mist B.R).map (archKMap_incl (c.zero_cut hp Y a s))).trans
      ((mist B.R).map_comp _ _))

lemma zero_step (e : c.Step a b) :
    ((c.bare Y.obj).step e).Allows p (0:ℤ) (0:ℤ) := by
  rw [← c.soundAt_step Y e]
  exact off_allows _ _ hp _

variable {i j : ℤ}

lemma region_step {e : c.Step a b} (hi : ((c.bare Y.obj).step e).Allows p i j)
    (s : b.Socket) (hs : s.j = a.center) :
    (c.pmK hp Y).step e ≫ (c.region hp Y b).read j =
    (c.region hp Y a).read i ≫
    (mist B.R).map (archBMap (c.zero_step hp Y e) hi) ≫
    (c.pageClock Y.obj (c.shortAt_of_out hp b) s 0 j).exp :=
  Gallery.Region.square _ _ (c.region_step_incl hp Y e)
    (c.logbook_step' _ _ hi s hs)

lemma region_fixed {e : c.Step a b} (hi : ((c.bare Y.obj).step e).Allows p i j)
    (same : a.center = b.center) :
    (c.pmK hp Y).step e ≫ (c.region hp Y b).read j =
    (c.region hp Y a).read i ≫
    (mist B.R).map (archBMap (c.zero_step hp Y e) hi) :=
  Gallery.Region.square _ _ (c.region_step_incl hp Y e)
    (c.logbook_fixed same _ hi)

lemma region_cut {s} (hi : ((c.bare Y.obj).cut a s).Allows p i j) :
    (c.pmK hp Y).cut a s ≫ (c.region hp Y a).read j =
    (c.region hp Y a).read i ≫
    (mist B.R).map (archBMap (c.zero_cut hp Y a s) hi) :=
  Gallery.Region.square _ _ (c.region_cut_incl hp Y a s)
    (c.logbook_cut _ hi)

lemma region_coeff {Y Z : Entries c.S} (f : Y ⟶ Z)
    (hi : ((c.bares.map f.hom).app a).Allows p i j) :
    (c.pmKCoeff hp f).app a ≫ (c.region hp Z a).read j =
    (c.region hp Y a).read i ≫
    (mist B.R).map (archBMap (c.bareCoeff_allows f.hom a p ↑(0:ℤ)) hi) :=
  Gallery.Region.square _ _ (c.region_coeff_incl hp f a)
    (c.logbook_coeff _ hi)

end Cove
end BSD.P4.OpenPort

/-! ## Literal depth bounds descend to regions -/

namespace BSD.P4.Gallery.Region
open Depth

variable {C O : Type*} [Category* C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)]
    {S : MatSystem C O} [S.Law] {X Y U V : S.Cat} {G : Gallery X} {H : Gallery Y}
    {i k : ℤ} (A : G.Region i U) (B : H.Region k V)
    {u : U ⟶ V} {f : X ⟶ Y}

lemma recover (e : u ≫ B.incl = A.incl ≫ f) :
    u = A.lift B f := by
  rw [lift,← Category.assoc,← e,Category.assoc,B.incl_proj,Category.comp_id]

lemma allows (e : u ≫ B.incl = A.incl ≫ f) {i j}
    (h : f.mat.Allows i j) (a : A.incl.mat.LevelId) (b : B.proj.mat.LevelId) :
    u.mat.Allows i j := by
  rw [A.recover B e]
  exact (a.nondec.drop.allows (by simp)).comp (h.comp (b.nondec.drop.allows (by simp)))

lemma nondec (e : u ≫ B.incl = A.incl ≫ f) (h : f.mat.Nondec)
    (a : A.incl.mat.LevelId) (b : B.proj.mat.LevelId) :
    u.mat.Nondec := by
  rw [A.recover B e]
  exact a.nondec.comp (h.comp b.nondec)

lemma section_nondec (B : H.Region i V) (x : G.Flush) (y : H.Flush)
    (e : u ≫ B.incl = A.incl ≫ f) (h : ∃ g : Y ⟶ X, g.mat.Nondec ∧ g ≫ f = 𝟙 _)
    (a : A.proj.mat.LevelId) (b : B.incl.mat.LevelId) :
    ∃ v : V ⟶ U, v.mat.Nondec ∧ v ≫ u = 𝟙 _ := by
  obtain ⟨g,hg,hf⟩ := h
  refine ⟨B.lift A g,b.nondec.comp (hg.comp a.nondec),?_⟩
  rw [A.recover B e,lift_comp _ _ _ ((y.nondec_iff x).mp hg i),hf,lift_id]

end BSD.P4.Gallery.Region

namespace BSD.P4.OpenPort.Cove

variable {B : Basin} (c : Cove B) {p : Nat.Primes} (hp : p ∉ c.S)
    (Y : Entries c.S) {a b : c.Test}

lemma pmK_allows {e : c.Step a b} {i k : ℤ}
    (h : ((c.bare Y.obj).step e).Allows p i k) :
    ((c.pmK hp Y).step e).mat.Allows i k :=
  Gallery.Region.allows _ _ (c.region_step_incl hp Y e)
    (c.pmL_allows (c.shortAt_of_out hp b) h)
    (c.region_incl hp Y a) (c.region_proj hp Y b)

lemma pmK_cut_nondec (a) (s) :
    ((c.pmK hp Y).cut a s).mat.Nondec :=
  Gallery.Region.nondec _ _ (c.region_cut_incl hp Y a s)
    (c.pmL_cut_nondec Y.obj (c.shortAt_of_out hp a) s)
    (c.region_incl hp Y a) (c.region_proj hp Y a)

lemma pmKCoeff_nondec {Y Z : Entries c.S} (f : Y ⟶ Z) (a) :
    ((c.pmKCoeff hp f).app a).mat.Nondec :=
  Gallery.Region.nondec _ _ (c.region_coeff_incl hp f a)
    (c.pmLCoeff_nondec f.hom p a)
    (c.region_incl hp Y a) (c.region_proj hp Z a)

end BSD.P4.OpenPort.Cove

end OAI.NumberTheory.BirchSwinnertonDyer
