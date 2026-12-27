module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BasinNominal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Blade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RaysPrism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Ctrl.Tame

/-!
# Raw recurrence parameters

And some arithmetic moves on short tests in the context: underlying
smooth operations (slide and pluck); their Atlantic lifts through
which we can compare cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel
open _root_.CategoryTheory CategoryTheory Limits Common P3 Raw Stars

/-- Parameters, including the place to pay for branch removal. -/
structure Voyage (C : Context) where
  P : Rope.Config
  e : ℕ ↪o ℝ
  live : ∀ i, e i ∈ C.model.axes
  toll : Place ℚ
  gap : C.R.b < P.F.mass

namespace Voyage

variable {C : Context} (p : Voyage C)

abbrev ℓ := 5 * p.P.T
abbrev oar : Paddle C.R.b := ⟨p.P.F,p.toll,p.gap⟩
abbrev W : Unit → Window := fun _ => p.P.F

/-- Horizons suffice; allowed to petal at chosen place. -/
structure Room (n : Node) : Prop where
  ready : Spiral.Ready p.P p.e C.model.axes n
  free (d : ℝ) : ¬n.panel.Wants p.toll d

lemma laur (v : Place ℚ) : p.Room (.laur v) :=
  ⟨.laur _ p.live,fun _ h => h⟩

lemma glob {S} (r : p.ℓ ≤ Node.reach S) (k : p.toll ∈ Splaces ℚ S) : p.Room (.glob S) :=
  ⟨.glob p.live r,fun _ h => h.1 k⟩

lemma disc {q : Nat.Primes} (r : p.ℓ ≤ Real.log (q:ℕ)) (k : p.toll ≠ .finite q) : p.Room (.disc q) :=
  ⟨.disc p.live r,fun _ h => k h.1⟩

abbrev tests := C.stars.Short p.ℓ
abbrev Deck := Slice.Test p.tests

abbrev board : Renaming (Rope.short p.P) p.tests :=
  ⟨p.e.toEmbedding,fun _ h => by
    rw [tests,C.stars.short_rename]
    exact ⟨⟨fun i _ => p.live i,h.1.2⟩,h.2⟩⟩

abbrev star (a : p.Deck) : Spokes := a.val.uniform

lemma mono : Monotone p.star := fun _ _ => (Aster.uniform_le ..).mpr

private abbrev bay (a : p.Deck) := C.bay a

lemma short (a : p.Deck) : ((Sheet.base C).ribbon (p.star a)).Short p.ℓ :=
  C.beach_short a

namespace Room

variable {p} {n : Node} (r : p.Room n)
include r

lemma ok (a : p.Deck) : n.Ok C.model.axes (p.star a) :=
  r.ready.le _ ⟨⟨a.property.1.1,fun _ => Node.Hue.const _⟩,
    fun i hi => p.short a i (((Sheet.base C).ribbon _).mem_leaves.mpr hi)⟩

abbrev cell (a : p.Deck) : Raw.Wheel C n := ⟨p.star a,r.ok a⟩

lemma cell_mono : Monotone r.cell := fun _ _ h => p.mono h

end Room

abbrev D (_p : Voyage C) : Sheet C := Sheet.base C

abbrev gem (a : p.Deck) : Pearl C :=
  ⟨p.D,p.star a,((p.laur (.infinite ratInf)).cell a).valid⟩

abbrev rib (a : p.Deck) := (p.gem a).rib

lemma valid (a : p.Deck) : (p.rib a).Valid C := (p.gem a).valid

lemma Room.shortAt {p : Voyage C} {n} (r : p.Room n) (a : p.Deck) {q : Nat.Primes}
    (h : n.panel.Wants (.finite q) 0) : (p.rib a).ShortAt q := by
  have k := r.ok a
  intro i hi
  have u := (p.rib a).mem_leaves.mp hi
  cases n with
  | laur => exact h.elim
  | disc =>
    cases h.1
    exact k.2 i u
  | glob =>
    exact (k.2 i u).mono (Node.reach_le h.1)

variable {a b c d : p.Deck} {s : Set (ℝ → ℝ)}

lemma times (a : p.Deck) : (p.rib a).times = a.times := C.rock_times (p.bay a)

lemma clip (h : a.Clip b s) : (p.rib a).Clip (p.rib b) s :=
  C.rock_clip (h.incl (C.forget_short _))

/-! ## Smooth operations -/

abbrev socket (a : p.Deck) := (p.gem a).src
abbrev branch := p.oar.branch

abbrev slide (_ : a ≤ b) : p.socket a ⟶ p.socket b :=
  p.D.srcShift p.D _ _

lemma link (h : a ≤ b) : Ribbon.Link C (p.rib a) (p.rib b) :=
  Ribbon.scalar_link (p.valid a) (p.valid b) (p.mono h) le_rfl

lemma slide_strict (h : a ≤ b) (e : a.center = b.center) : (p.slide h).Fits 1 :=
  (show Ribbon.Restrict (p.rib a) (p.rib b) from
    ⟨p.mono h, e, rfl, le_rfl⟩).fits (p.valid _) (p.valid _)

@[reassoc]
lemma slide_slide (h : a ≤ b) (k : b ≤ c) :
    p.slide h ≫ p.slide k = p.slide (h.trans k) :=
  (p.link h).comp (p.link k)

variable {j r k l : ℝ}

lemma applies (h : a.Cover b j r p.P.F) :
    (p.branch j r).Applies (p.rib b) (p.rib a) :=
  h.applies (p := p.oar) 1

lemma run (h : a.Cover b j r p.P.F) :
    (p.branch j r).Run C (p.rib b) (p.rib a) :=
  (p.applies h).run (p.valid b) (p.valid a)

/-- The branch pullout. -/
abbrev pluck (_ : a.Cover b j r p.P.F) : p.socket b ⟶ p.socket a :=
  Ribbon.remove C _ _ (p.branch j r)

abbrev fare (j r) (a b : p.Deck) :=
  (p.branch j r).fee (p.rib b) (p.rib a)

lemma pluck_fits (h : a.Cover b j r p.P.F) :
    (p.pluck h).Fits (p.fare j r a b) :=
  (p.applies h).fits.remove (p.valid b) (p.valid a)

lemma fare_at (j r) (a b : p.Deck) {v} (hne : v ≠ p.toll) :
    p.fare j r a b v = 1 :=
  Branch.fee_of_ne _ _ _ hne

lemma pluck_at (h : a.Cover b j r p.P.F) {v} (hne : v ≠ p.toll) :
    ((p.pluck h).localMap v).Fits 1 :=
  (p.fare_at j r a b hne) ▸ p.pluck_fits h v

@[reassoc]
lemma slide_pluck (h : a.Cover b j r p.P.F) :
    p.slide h.le ≫ p.pluck h = 𝟙 _ :=
  (p.applies h).retract (p.valid b) (p.valid a)

@[reassoc]
lemma pluck_slide {a' b' : p.Deck}
    (h : a.Cover b j r p.P.F) (h' : a'.Cover b' j r p.P.F)
    (f : a ≤ a') (g : b ≤ b') :
    p.pluck h ≫ p.slide f = p.slide g ≫ p.pluck h' :=
  (show (p.branch j r).Ride C (p.rib b) (p.rib a) (p.rib b') (p.rib a') from
   ⟨p.run h,p.run h',rfl,rfl⟩).scalar (p.mono g) (p.mono f) le_rfl

@[reassoc]
lemma pluck_pluck
    (h : a.Cover b j r p.P.F) (h' : c.Cover d j r p.P.F)
    (f : a.Cover c k l p.P.F) (f' : b.Cover d k l p.P.F) :
    p.pluck h' ≫ p.pluck f = p.pluck f' ≫ p.pluck h :=
  (Branch.Square.mk (p.applies h').fits (p.applies f').fits
    (p.applies f).fits (p.applies h).fits).comm
    (p.valid d) (p.valid c) (p.valid b) (p.valid a)

/-! ## Through Atlantic -/

abbrev atl (a : p.Deck) := (p.gem a).atl

lemma switch (h : a ≤ b) : (p.rib a).Switch (p.rib b) :=
  Ribbon.Switch.scalar (X := p.rib a) (Y := p.rib b) (p.mono h) le_rfl

lemma slide_lifts (h : a ≤ b) : (p.atl a).Lifts (p.atl b) (p.slide h) :=
  .of_fee ((Ribbon.Ctrl.const _ (p.valid a)).switch_tame
    (.const _ (p.valid b)) (fun _ => p.switch h))
    (Ribbon.scalar_fits (p.valid a) (p.valid b) (p.mono h) le_rfl)
    (fun v => ⟨_,_,_,((p.valid b).arithmetic.connector (p.mono h)).lo_le_hi,
      Spoke.shiftFee_le _ v⟩)

lemma pluck_lifts (h : a.Cover b j r p.P.F) :
    (p.atl b).Lifts (p.atl a) (p.pluck h) := by
  have g := (p.applies h).fits
  refine .of_fee ((Branch.Ctrl.const _ _ g.valid).remove_tame
    (.const _ (p.valid b)) (.const _ (p.valid a)) (fun _ => g)) (p.pluck_fits h)
    (fun v => ⟨0,0,p.fare j r a b v 0,le_rfl,fun _ => ?_⟩)
  simp [fare,Branch.fee]

abbrev prism (a : p.Deck) := (p.valid a).prism

/-- The untwisted star pond on Atlantic objects. -/
@[instance_reducible]
def ether : Pond p.tests p.W (Ribbon.Ocean C) where
  obj := p.atl
  arr h := Atlantic.ofSmooth _ _ _ (p.slide_lifts h)
  cut a := (p.prism a).cut
  inv {a b} _ h := (p.valid a).unclip (p.valid b) (p.clip h)
  remove _ _ _ _ _ h := Atlantic.ofSmooth _ _ _ (p.pluck_lifts h)

lemma ether_laws : p.ether.Laws where
  arr_refl a := by
    simp only [ether]
    rw [← Atlantic.ofSmooth_id]
    congr 1
    exact Ribbon.res_self (p.valid a)
  arr_trans h k := by
    simp only [ether,Atlantic.ofSmooth_comp]
    congr 1
    exact (p.slide_slide h k).symm
  cut_empty a := (p.prism a).empty
  cut_univ a := (p.prism a).univ
  cut_inter {a} _ _ := (p.prism a).inter
  cut_compl {a} _ hs := by
    have k := (p.prism a).compl hs
    rw [(p.prism a).univ] at k
    exact k
  support {a} _ hs d := (p.valid a).prism_supported hs (by rw [p.times]; exact d)
  arr_cut {a b} h _ hs := ((p.valid a).prism_switch (p.valid b)
    (p.switch h) hs (p.slide_lifts h)).symm
  arr_inv {a b} _ h := (p.valid a).trim_unclip (p.valid b) (p.clip h)
  inv_arr {a b} _ h := (p.valid a).unclip_trim (p.valid b) (p.clip h)
  section_remove _ _ _ _ _ h := by
    simp only [ether,Atlantic.ofSmooth_comp]
    rw [← Atlantic.ofSmooth_id]
    congr 1
    exact p.slide_pluck h
  remove_arr _ _ _ _ _ _ _ h k f g := by
    simp only [ether,Atlantic.ofSmooth_comp]
    congr 1
    exact p.pluck_slide h k f g
  remove_cut _ a b _ _ h _ hs := ((p.valid b).prism_remove (p.valid a)
    (p.applies h).fits hs (p.pluck_lifts h)).symm
  remove_comm _ _ _ _ _ _ _ _ _ _ h k f g := by
    simp only [ether,Atlantic.ofSmooth_comp]
    congr 1
    exact p.pluck_pluck h k f g

end Voyage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel
