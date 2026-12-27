module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Six
import Mathlib.Tactic.Ring

/-!
# Shrink parameters and preliminary data

The antenna palette has more colors than neighbors. A greedy proper
vertex coloring gives each position a stamp by inspecting tag-coordinate
at its base color. These samples are independent across any arc (even
with its XOR shift). An additional Z-coordinate will be used to make
the placement noncoincident: moving thin positions with a local tweak
supported on their antenna-coordinate of Z.

Antenna, tag alphabet, Z, degrees and motif are all fixed finite
objects as grid dimensions grow. We don't need efficient algorithms
in their size.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Dim.Compress.Shuffle

open Rows Six

/-- Parameters: log degree m; slack r for larger output degree. -/
structure Shrink where
  m : ℕ
  r : ℕ

namespace Shrink
variable (p : Shrink)

/-! ## Scales and coordinates -/

abbrev d := 2^p.m
def slots := 2 * p.d
abbrev antennas := p.slots + 2

def bits := p.antennas * (p.m+1)
def zBits := p.antennas ^ 3
def cost := p.bits + p.antennas * p.zBits

/-- Output log degree, for r=0 (otherwise add r). -/
def threshold (m : ℕ) : ℕ := m + (Shrink.mk m 0).bits + 8
def d' : ℕ := 2^(threshold p.m + p.r)
instance : NeZero p.d' := by unfold d'; infer_instance

abbrev Color := Fin p.d
abbrev Stamp := Bool × p.Color  -- true = thin
abbrev Sample := Binary (p.m+1)
abbrev Antenna := Fin p.antennas
abbrev Tag := p.Antenna → p.Sample
abbrev Free := Fin p.slots → p.Sample
abbrev Key := Binary p.zBits
abbrev Zed := p.Antenna → p.Key

def stamp : p.Sample ≃ p.Stamp :=
  Fintype.equivOfCardEq (by simp [Sample,Stamp,Color,d,pow_succ,Nat.mul_comm])


lemma card_tag : Fintype.card p.Tag = 2^p.bits := by
  rw [← Binary.card]
  exact (Fintype.card_congr (bitBlock ..).toEquiv).symm

/-! ## The six-point motif and the padding -/

abbrev Index := p.Color × p.Color × p.Free

def six : Six where
  I := p.Index
  n := 2 ^ p.r
  pos := Nat.pow_pos (by decide)

lemma card_label : Fintype.card p.six.Label = Fintype.card p.Tag := by
  change Fintype.card (Six.Flag × p.Index) = _
  simp [Six.Flag,Kind,Index,Color,Free,Tag,Sample,Antenna,antennas,pow_add,d]
  ring

lemma d'_eq : p.d' = p.d * (Fintype.card p.Tag * p.six.ratio) := by
  rw [card_tag]
  change 2 ^ (p.m + p.bits + 8 + p.r) = 2^p.m * (2^p.bits * (256 * 2^p.r))
  simp only [pow_add, mul_assoc]; rfl

lemma padding : Nonempty (Padding (p.Color × p.six.Half) p.d') := by
  apply Padding.exists_of_card
  rw [Fintype.card_prod, p.d'_eq, ← p.card_label, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ p.six.slots

def pad := p.padding.some

/-! ## Filling antenna coordinates -/

def reindex (a b : p.Antenna) : Equiv.Perm p.Antenna :=
  let e := Equiv.swap a 0
  e.trans (Equiv.swap (e b) (Fin.succ 0))

lemma reindex_left {a b : p.Antenna} (h : a ≠ b) :
    p.reindex a b a = 0 := by
  simp only [reindex,Equiv.trans_apply]
  have h' := (Equiv.swap a 0).injective.ne h
  rw [Equiv.swap_apply_left] at h' ⊢
  exact Equiv.swap_apply_of_ne_of_ne h' (Fin.succ_ne_zero _).symm

lemma reindex_right (a b : p.Antenna) :
    p.reindex a b b = Fin.succ 0 := Equiv.swap_apply_left ..

def fill (a b : p.Antenna) : p.Sample × p.Sample × p.Free ≃ p.Tag :=
  let i := (Equiv.refl p.Sample).prodCongr (Fin.consEquiv (fun _ : Fin (p.slots+1) => p.Sample))
  let j := i.trans (Fin.consEquiv (fun _ : Fin (p.slots+2) => p.Sample))
  j.trans ((p.reindex a b).symm.arrowCongr (Equiv.refl _))

lemma fill_left {a b : p.Antenna} (h : a ≠ b) (v : p.Sample × p.Sample × p.Free) :
    p.fill a b v a = v.1 := by
  simp [fill,p.reindex_left h]
lemma fill_right (a b : p.Antenna) (v : p.Sample × p.Sample × p.Free) :
    p.fill a b v b = v.2.1 := by
  simp [fill,p.reindex_right]

/-- Stamp at antenna a. -/
def readAt (a : p.Antenna) (t : p.Tag) : p.Stamp := p.stamp (t a)

/-- Plugging the two required stamps along an arc with offset. -/
def plug (a b : p.Antenna) (δ : p.Tag) (u v : p.Stamp) (w : p.Free) : p.Tag :=
  p.fill a b (p.stamp.symm u,-δ b + p.stamp.symm v,w)

lemma read_plug {a b : p.Antenna} (h : a ≠ b) (δ : p.Tag) (u v : p.Stamp) (w : p.Free) :
    p.readAt a (p.plug a b δ u v w) = u := by
  simp [readAt,plug,p.fill_left h]

lemma read_add_plug (a b : p.Antenna) (δ : p.Tag) (u v : p.Stamp) (w : p.Free) :
    p.readAt b (δ + p.plug a b δ u v w) = v := by
  simp [readAt,plug,p.fill_right]

lemma plug_inj (a b : p.Antenna) (δ : p.Tag) (u v : p.Stamp) :
    Function.Injective (p.plug a b δ u v) := by
  intro w w' h
  exact congrArg (fun y => y.2.2) ((p.fill a b).injective h)

/-! ## One old shape -/

variable {q : ℕ}

structure Build (S : Shape q) where
  color : p.Color ≃ Fin S.d
  plane : Plane S p.Tag p.Zed
  high : S.h = p.cost + plane.t

lemma build_exists (S : Shape q) (hd : S.d = p.d) (hh : p.cost ≤ S.h) :
    Nonempty (p.Build S) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hh
  exact ⟨⟨finCongr hd.symm,newPlane (bitBlock ..) (bitBlock ..)
    (ht.trans (Nat.add_assoc ..)),ht⟩⟩

namespace Build
variable {p} {S : Shape q} (f : p.Build S)

include f in
lemma degree : S.d = p.d := by simpa [Color] using Fintype.card_congr f.color.symm

def dst : Shape q where
  B := S.B × p.Zed
  h := f.plane.t
  d := p.d'
  dpos := Nat.pos_of_neZero _

lemma arcs : f.dst.a = p.six.ratio * S.a := by
  have h : S.n = Fintype.card p.Tag * f.dst.n :=
    (Fintype.card_congr f.plane.cut).trans (Fintype.card_prod ..)
  rw [f.dst.a_eq,S.a_eq,f.degree,h,show f.dst.d = p.d' from rfl,p.d'_eq]
  ring

lemma label_arc_card :
    Fintype.card (p.six.Label × p.Color × f.dst.Cell) = Fintype.card S.Arc := by
  rw [Fintype.card_prod,Fintype.card_prod p.Color,p.card_label,Fintype.card_fin,
    Fintype.card_prod (Fin S.d),Fintype.card_fin, Fintype.card_congr f.plane.cut,
    Fintype.card_prod p.Tag, f.degree]
  exact Nat.mul_left_comm ..

def frame : Frame p.six.motif S := p.six.frame S f.dst p.d

lemma factor :
    (f.frame.dst.a:ℝ) * price.mult p.six.motif = Six.factor * S.a := by
  rw [← p.six.mult,show f.frame.dst.a = _ from f.arcs,Nat.cast_mul]
  ring

include f in
lemma card_slot : Fintype.card S.Slot = p.slots := by
  simp [Shape.Slot,slots,f.degree]

/-! ## Greedy antennas -/

variable (g : Grid S)

section
variable {α β : Type} [Fintype α] [Fintype β]

lemma exists_outside (h : Fintype.card α < Fintype.card β) (table : α → β) :
    ∃ b, ∀ i, b ≠ table i := by
  by_contra! h'
  exact h.not_ge (Fintype.card_le_of_surjective table
    (fun y => (h' y).imp fun _ e => e.symm))
end

def chooseAntenna (table : S.Slot → p.Antenna) : p.Antenna :=
  (exists_outside (by simp [f.card_slot,Antenna,antennas]) table).choose

lemma chosen_ne (table : S.Slot → p.Antenna) (s : S.Slot) :
    f.chooseAntenna table ≠ table s :=
  (exists_outside (by simp [f.card_slot,Antenna,antennas]) table).choose_spec s

def order (S : Shape q) (x : S.B) : ℕ := Fintype.equivFin S.B x

def antenna (x : S.B) : p.Antenna :=
  f.chooseAntenna fun s =>
    if _ : order S (nbr g s x) < order S x then antenna (nbr g s x) else 0
termination_by order S x

def greedy (colors : S.B → p.Antenna) (x : S.B) : p.Antenna :=
  f.chooseAntenna fun s =>
    if order S (nbr g s x) < order S x then colors (nbr g s x) else 0

lemma antenna_eq (x : S.B) :
    f.antenna g x = f.greedy g (f.antenna g) x := by
  rw [antenna,greedy]
  simp

lemma antenna_unique (colors : S.B → p.Antenna)
    (h : ∀ x, colors x = f.greedy g colors x) (x : S.B) :
    colors x = f.antenna g x := by
  induction x using (measure (order S)).wf.induction with
  | h x ih =>
    rw [h x, antenna_eq, greedy, greedy]
    congr 1
    funext s
    split
    · exact ih _ ‹order S (nbr g s x) < order S x›
    · rfl

private lemma antenna_diff_of_lt (s : S.Slot) (x : S.B)
    (h : order S (nbr g s x) < order S x) :
    f.antenna g x ≠ f.antenna g (nbr g s x) := by
  rw [antenna_eq,greedy]
  let table := fun s =>
    if order S (nbr g s x) < order S x then f.antenna g (nbr g s x) else 0
  exact (f.chosen_ne table s).trans_eq (_root_.ite_eq_left h)

lemma antenna_diff (s : S.Slot) (x : S.B) :
    f.antenna g x ≠ f.antenna g (nbr g s x) := by
  rcases lt_trichotomy (order S (nbr g s x)) (order S x) with h|h|h
  · exact f.antenna_diff_of_lt _ _ _ h
  · exact (nbr_ne g s x ((Fintype.equivFin _).injective (Fin.ext h))).elim
  · simpa using (f.antenna_diff_of_lt g (rev s) (nbr g s x) (by simpa)).symm

/-! ## Tweak

We will place C cells by a tweak at the occurrence source site.
For each antenna a, tweaks in Z at bases of color a are supported
on coordinate a. Hence across a CD arc, the C tweak's contribution
to Z is on a coordinate undisturbed by any D tweak.
We choose this contribution to avoid certain offsets, ensuring D's
final base cannot be A or B.
-/

abbrev Site := f.plane.Site

def out (j : p.Color) : S.Slot := (false, f.color j)

/-- Images A and B for motif color j. -/
def anchor (j : p.Color) (b : Bool) : Equiv.Perm f.Site :=
  if b then f.plane.hop g (f.out j) else Equiv.refl _

def aOff (j : p.Color) (b : Bool) (x : S.B) : p.Zed :=
  if b then f.plane.zOff g (f.out j) x else 0

lemma anchor_z (j : p.Color) (b : Bool) (x : f.Site) :
    (f.anchor g j b x).1.2 = f.aOff g j b x.1.1 + x.1.2 := by
  cases b
  · exact (zero_add _).symm
  · rfl

lemma anchor_diff (j : p.Color) (a b : Bool) (h : a ≠ b) (x : f.Site) :
    (f.anchor g j a x).1 ≠ (f.anchor g j b x).1 := by
  cases a <;> cases b
  · contradiction
  · exact (f.plane.diff g (f.out j) x).symm
  · exact f.plane.diff g (f.out j) x
  · contradiction

lemma anchor_respects (j : p.Color) (b : Bool) :
    ShiftEq f.plane.Lane (f.anchor g j b) := by
  cases b
  · intros x u; rfl
  · exact f.plane.hop_respects g _

abbrev Query (p : Shrink) (S : Shape q) := S.Slot × p.Stamp × p.Stamp

include f in
lemma query_lt : Fintype.card (Query p S) < Fintype.card p.Key := by
  rw [Fintype.card_prod S.Slot, f.card_slot, Fintype.card_prod]
  have h : Fintype.card p.Stamp = p.slots := by simp [Stamp, Color, slots]
  rw [h,Binary.card]
  refine lt_of_le_of_lt ?_ Nat.lt_two_pow_self
  have : p.slots ≤ p.antennas := Nat.le_add_right ..
  rw [zBits, pow_succ', pow_two]
  exact Nat.mul_le_mul this (Nat.mul_le_mul this this)

def chooseKey (table : Query p S → p.Key) : p.Key :=
  (exists_outside f.query_lt table).choose

def forbidden (x : S.B) (q : Query p S) : p.Key :=
  let a := f.antenna g x
  f.aOff g q.2.1.2 q.2.1.1 x a -
    (f.aOff g q.2.2.2 q.2.2.1 (nbr g q.1 x) a + f.plane.zOff g q.1 x a)

def tweakKey (x : S.B) : p.Key := f.chooseKey (f.forbidden g x)

lemma key_good (x : S.B) (q : Query p S) :
    f.tweakKey g x ≠ f.forbidden g x q :=
  (exists_outside f.query_lt _).choose_spec q

/-- Tweak displacement (if flag set). -/
def delta (x : S.B) (thin : Bool) : p.Zed :=
  fun a => if thin ∧ a = f.antenna g x then f.tweakKey g x else 0

lemma delta_here (x : S.B) : f.delta g x true (f.antenna g x) = f.tweakKey g x := by
  simp [delta]

lemma delta_there (s : S.Slot) (x : S.B) (t : Bool) :
    f.delta g (nbr g s x) t (f.antenna g x) = 0 := by
  simp [delta,f.antenna_diff]

def tweak (thin : Bool) : Equiv.Perm f.Site where
  toFun x := ((x.1.1, f.delta g x.1.1 thin + x.1.2),x.2)
  invFun x := ((x.1.1, -(f.delta g x.1.1 thin) + x.1.2),x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma tweak_false : f.tweak g false = Equiv.refl _ := by
  have h (x : S.B) : f.delta g x false = 0 := by ext; simp [delta]
  apply Equiv.ext; intro x
  simp [tweak,h]

lemma tweak_respects (thin : Bool) : ShiftEq f.plane.Lane (f.tweak g thin) :=
  fun _ _ => rfl

/-- Old site with stamp u moves under this permutation. -/
def drift (b : Bool) (u : p.Stamp) : Equiv.Perm f.Site :=
  (f.tweak g u.1).symm.trans (f.anchor g u.2 (b && u.1))

lemma drift_respects (b : Bool) (u : p.Stamp) :
    ShiftEq f.plane.Lane (f.drift g b u) :=
  (f.anchor_respects g _ _).comp (f.tweak_respects g _).symm

@[simp] lemma drift_thick (b : Bool) (j : p.Color) :
    f.drift g b (false,j) = Equiv.refl _ := by
  simp [drift,anchor]

@[simp] lemma drift_thin (b : Bool) (j : p.Color) (x : f.Site) :
    f.drift g b (true,j) (f.tweak g true x) = f.anchor g j b x := by
  simp [drift]

lemma drift_diff (b : Bool) (v : p.Stamp) (s : S.Slot) (j : p.Color) (t : Bool)
    (x : f.Site) :
    (f.drift g b v (f.plane.hop g s (f.tweak g true x))).1 ≠
      (f.anchor g j t x).1 := by
  intro e
  have hz := congrArg Prod.snd e
  simp only [drift, Equiv.trans_apply, anchor_z] at hz
  let a := f.antenna g x.1.1
  have ha := congrFun hz a
  simp only [a,tweak,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,Plane.base_hop,Plane.z_hop,
    Pi.add_apply,Pi.neg_apply,delta_here,delta_there,neg_zero,zero_add] at ha
  rw [← add_assoc _ _ (x.1.2 _), ← add_assoc _ _ (x.1.2 _)] at ha
  apply f.key_good g x.1.1 (s,(t,j),(b && v.1,v.2))
  apply (eq_sub_iff_add_eq).mpr
  rw [add_comm, add_assoc]
  exact add_right_cancel ha

end Build
end Shrink
end BSD.Flat.Dim.Compress.Shuffle

/-!
# Shrinking: arc slotting

Occurrence indexed by color j and site x. AB slots are thick-thick
arcs of color j projecting to x and its j-neighbor. CD slots collect
arcs (either orientation) with C thin, preferring C as actual source
unless thick → thin. Within a CD slot the cell at C has
stamp (true, j) and site tweak(x). Thus on moving to any placement b
this cell lands at the required image (A or B) for every CD slot it
participates in at C, and also moves coherently in slots where it
participates at D.

We assign a slot its arc and prove this injective. Total cardinality
then gives bijectivity. Injectivity just uses the endpoint stamps
and projections in turn; there is a spare-antenna index which is
distinguished last.
-/

namespace BSD.Flat.Dim.Compress.Shuffle

open Rows Six

namespace Shrink

variable (p : Shrink)

abbrev Label := Six.Flag × p.Index
abbrev CD := Kind × p.Index

/-! ## Fixed slot data

Given j and a label (flag, i,k,w):
* Arc color = j on AB, i otherwise.
* Start role (A or C): stamp thick i on AB, thin j otherwise.
* Stop role (B or D): color k; thin iff CC.
* w selects remaining antenna coordinates.
-/

def thin (l : p.Label) := l.1.isSome
def both (l : p.Label) := l.1 == some cc

def color (l : p.Label) (j : p.Color) : p.Color :=
  if p.thin l then l.2.1 else j

def left (l : p.Label) (j : p.Color) : p.Stamp :=
  (p.thin l, if p.thin l then j else l.2.1)

def right (l : p.Label) : p.Stamp := (p.both l,l.2.2.1)
def free (l : p.Label) : p.Free := l.2.2.2


def cd (j : p.CD) : p.Label := (some j.1,j.2)

def readFlag : Bool → Bool → Six.Flag
  | false,false => ab
  | true,false => some ct
  | false,true => some tc
  | true,true => some cc

lemma readFlag_eq (l : p.Label) :
    (if flip l.1 then readFlag (p.both l) (p.thin l)
     else readFlag (p.thin l) (p.both l)) = l.1 := by
  rcases l with ⟨_|(_|(_|_)),_⟩ <;> rfl

lemma label_inj {l l' : p.Label} {j j' : p.Color} (h : l.1 = l'.1)
    (c : p.color l j = p.color l' j') (a : p.left l j = p.left l' j')
    (b : p.right l = p.right l') (w : p.free l = p.free l') :
    l = l' ∧ j = j' := by
  have ha := congrArg Prod.snd a
  have hb := congrArg Prod.snd b
  have ht : p.thin l = p.thin l' := congrArg Option.isSome h
  cases t : p.thin l' <;> simp [color,left,ht,t] at ha c
  · exact ⟨Prod.ext h (Prod.ext ha (Prod.ext hb w)), c⟩
  · exact ⟨Prod.ext h (Prod.ext c (Prod.ext hb w)), ha⟩

namespace Build

variable {p} {q : ℕ} {S : Shape q} (f : p.Build S) (g : Grid S)

def sample (v : S.Cell) : p.Stamp := p.readAt (f.antenna g v.1) (f.plane.tag v)

def slot (l : p.Label) (j : p.Color) : S.Slot := (flip l.1,f.color (p.color l j))

/-! ## Both ends -/

def encode (z : S.B) (s : S.Slot) (u v : p.Stamp) (w : p.Free) : p.Tag :=
  p.plug (f.antenna g z) (f.antenna g (nbr g s z)) (f.plane.tOff g s z) u v w

section
variable (l : p.Label) (j : p.Color) (x : f.Site)

/-- Start role cell. -/
def start : S.Cell :=
  f.plane.cell
    (f.encode g x.1.1 (f.slot l j) (p.left l j) (p.right l) (p.free l))
    (f.tweak g (p.thin l) x)

def stop : S.Cell := walk g (f.slot l j) (f.start g l j x)

def chosen : S.Arc := dart g (f.slot l j) (f.start g l j x)

lemma place_start : g.place (flip l.1,f.chosen g l j x) = f.start g l j x :=
  place_dart g (f.slot l j) _
lemma place_stop : g.place (!flip l.1,f.chosen g l j x) = f.stop g l j x :=
  place_dart_far g (f.slot l j) _

lemma chosen_shift (u : Binary q) :
    f.chosen g l j (shift x u) = shift (f.chosen g l j x) u :=
  dart_shift g (f.slot l j) (f.start g l j x) u

lemma base_start : (f.start g l j x).1 = x.1.1 := rfl

lemma tag_start : f.plane.tag (f.start g l j x) =
    f.encode g x.1.1 (f.slot l j) (p.left l j) (p.right l) (p.free l) :=
  f.plane.tag_cell ..

lemma site_start :
    f.plane.site (f.start g l j x) = f.tweak g (p.thin l) x :=
  f.plane.site_cell ..

lemma site_stop :
    f.plane.site (f.stop g l j x) = f.plane.hop g (f.slot l j) (f.tweak g (p.thin l) x) := by
  rw [stop,Plane.site_walk,site_start]

lemma sample_start : f.sample g (f.start g l j x) = p.left l j := by
  rw [sample,base_start,tag_start,encode,read_plug p (f.antenna_diff g _ _)]

lemma sample_stop : f.sample g (f.stop g l j x) = p.right l := by
  rw [sample,stop,base_walk,Plane.tag_walk,base_start,tag_start,encode,read_add_plug]

def flag (z : S.Arc) : Six.Flag :=
  readFlag (f.sample g (g.place (false,z))).1 (f.sample g (g.place (true,z))).1

lemma flag_chosen : f.flag g (f.chosen g l j x) = l.1 := by
  have ha := f.place_start g l j x
  have hb := f.place_stop g l j x
  have he := p.readFlag_eq l
  cases t : flip l.1 <;> simp only [t, Bool.not_false, Bool.not_true] at ha hb he <;>
    rw [flag,ha,hb,sample_start,sample_stop] <;> exact he

end

/-! ## Bijection -/

def chosenMap (a : p.Label × p.Color × f.Site) : S.Arc := f.chosen g a.1 a.2.1 a.2.2

lemma chosen_injective : Function.Injective (f.chosenMap g) := by
  rintro ⟨l,j,x⟩ ⟨l',j',x'⟩ h
  change f.chosen g l j x = f.chosen g l' j' x' at h
  have hf : l.1 = l'.1 := by rw [← f.flag_chosen g l j x,h,flag_chosen]
  have hc : f.color (p.color l j) = f.color (p.color l' j') := congrArg Prod.fst h
  have hs : f.slot l j = f.slot l' j' := Prod.ext (congrArg Six.flip hf) hc
  have h₁ : f.start g l j x = f.start g l' j' x' := by
    rw [← place_start,h,hf,place_start]
  have h₂ : f.stop g l j x = f.stop g l' j' x' := by
    rw [← place_stop,h,hf,place_stop]
  have hl := congrArg (f.sample g) h₁
  have hr := congrArg (f.sample g) h₂
  rw [sample_start,sample_start] at hl
  rw [sample_stop,sample_stop] at hr
  have hx := congrArg f.plane.site h₁
  rw [site_start, site_start, show p.thin l = p.thin l' from congrArg Option.isSome hf] at hx
  have ex := (f.tweak g _).injective hx
  have ht := congrArg f.plane.tag h₁
  rw [tag_start,tag_start,ex,hs,hl,hr] at ht
  have hw : p.free l = p.free l' := p.plug_inj _ _ _ _ _ ht
  have hh := p.label_inj hf (f.color.injective hc) hl hr hw
  exact Prod.ext hh.1 (Prod.ext hh.2 ex)

def arc := Equiv.ofBijective (f.chosenMap g)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨f.chosen_injective g,f.label_arc_card⟩)

/-! ## Placement -/

variable (b : Bool)

def move (v : S.Cell) : f.Site :=
  f.drift g b (f.sample g v) (f.plane.site v)

lemma move_shift : ShiftEq (Binary q) (f.move g b) := by
  intro v u
  let x := f.plane.site v
  let e := f.drift g b (f.sample g v)
  change e (shift x u) = shift (e x) u
  have h (y : f.Site) : shift y u = shift y ((0,u) : f.plane.Lane) :=
    Prod.ext rfl (Prod.ext (add_zero _).symm rfl)
  rw [h,h]
  exact f.drift_respects ..

variable (j : p.Color)

/-- D location after placement. -/
def endD (l : p.Label) : Equiv.Perm f.Site :=
  ((f.tweak g true).trans (f.plane.hop g (f.slot l j))).trans
    (f.drift g b (p.right l))

def img : p.six.Loc → Equiv.Perm f.Site
  | .inl t => f.anchor g j t
  | .inr i => f.endD g b j (p.cd i)

lemma respects (r : p.six.Loc) :
    ShiftEq f.plane.Lane (f.img g b j r) := by
  rcases r with t|i
  · exact f.anchor_respects g j t
  · exact (f.drift_respects g b (p.right (p.cd i))).comp
      ((f.plane.hop_respects g _).comp (f.tweak_respects g true))

lemma sep (r r' : p.six.Loc) (x : f.Site) (h : p.six.Apart r r') :
    (f.img g b j r x).1 ≠ (f.img g b j r' x).1 := by
  rcases r with t|i <;> rcases r' with t'|i'
  · exact f.anchor_diff g j t t' h x
  · exact (f.drift_diff g b (p.right (p.cd i')) (f.slot (p.cd i') j) j t x).symm
  · exact f.drift_diff g b (p.right (p.cd i)) (f.slot (p.cd i) j) j t' x
  · exact False.elim h

lemma move_start (l : p.Label) (x : f.Site) :
    f.move g b (f.start g l j x) =
      f.img g b j (p.six.assign b (p.six.start l)) x := by
  rw [move,sample_start,site_start]
  rcases l with ⟨_|k,i⟩
  · change f.drift g b (false,i.1) (f.tweak g false x) = x
    rw [drift_thick,tweak_false]; rfl
  · exact f.drift_thin g b j x

lemma move_stop (l : p.Label) (x : f.Site) :
    f.move g b (f.stop g l j x) =
      f.img g b j (p.six.assign b (p.six.stop l)) x := by
  rw [move,sample_stop,site_stop]
  rcases l with ⟨_|k,i⟩
  · change f.drift g b (false,i.2.1) (f.plane.hop g (f.out j) (f.tweak g false x)) =
      f.plane.hop g (f.out j) x
    rw [drift_thick,tweak_false]; rfl
  · rfl

lemma both_ends (l : p.Label) (x : f.Site) :
    (f.move g b (g.place (false,f.chosen g l j x)) =
      f.img g b j (p.six.assign b (p.six.src l)) x) ∧
    (f.move g b (g.place (true,f.chosen g l j x)) =
      f.img g b j (p.six.assign b (p.six.tgt l)) x) := by
  have ha := f.move_start g b j l x
  have hb := f.move_stop g b j l x
  rw [← place_start] at ha
  rw [← place_stop] at hb
  unfold src tgt
  cases h : flip l.1
  · rw [h] at ha hb
    exact ⟨ha,hb⟩
  · rw [h] at ha hb
    exact ⟨hb,ha⟩

def atlas : p.six.Atlas g f.dst p.d where
  arc := f.arc g
  move := f.move g
  img := f.img g
  arc_shift z u := f.chosen_shift g z.1 z.2.1 z.2.2 u
  move_shift := f.move_shift g
  respects := f.respects g
  sep := f.sep g
  source b j l x := (f.both_ends g b j l x).1
  target b j l x := (f.both_ends g b j l x).2

def layout : Layout f.frame g :=
  (f.atlas g).layout p.pad

lemma pays : (f.layout g).Pays Six.price :=
  (f.atlas g).pays p.pad

end Build
end Shrink
end BSD.Flat.Dim.Compress.Shuffle

end OAI.NumberTheory.BirchSwinnertonDyer
