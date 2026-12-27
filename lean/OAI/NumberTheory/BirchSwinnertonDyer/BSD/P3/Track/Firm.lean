module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Booth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Spark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Location
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullBase

/-! Green window and operator geometry. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
open P2 Refinement

variable {I J K : Type}

section Geometry

variable {P : Type} [AddCommGroup P] [PartialOrder P] [Mass P ℝ]

def outline (x : Twist I P Seam) : Shape I := (x.width,x.seam)

@[simp] theorem outline_eq [Finite I] (x : Twist I P Seam) : outline x = shape x := rfl

theorem fits_iff_green (x : Twist I P Seam) : Fits (outline x) ↔ x.Green :=
  ⟨fun h => ⟨h.null,h.nn⟩, fun h => ⟨h.null,h.nn⟩⟩

/-- Green global twist. -/
structure Firm (r : P) (x : Twist I P Seam) : Prop where
  green : x.Green
  finite : (x.live r).Finite

namespace Firm

variable {r : P} {x y : Twist I P Seam}

theorem localize (h : Firm r x) {j : J ↪ I} {d : Twist J P Seam} (e : d.inflate r j = x) :
    d.Green := by
  subst x
  exact ⟨by simpa using h.green.null, fun i => by simpa using h.green.nn (j i)⟩

theorem inflate (h : Firm r x) (j : I ↪ J) (hr : 0 ≤ mass r) : Firm r (x.inflate r j) where
  green := h.green.inflate j hr
  finite := by rw [Twist.live_inflate]; exact h.finite.image _

theorem of_green [Finite I] (r : P) (g : x.Green) : Firm r x := ⟨g,Set.toFinite _⟩

theorem fits (h : Firm r x) : Fits (outline x) := (fits_iff_green _).mpr h.green

theorem wide (h : Firm r x) : x.Wide := h.green.wide

theorem box (h : Firm r x) (g : Firm r y) (hd : Disjoint (x.live r) (y.live r)) :
    Firm r (x.boxplus r y) := by
  have n := h.green.null.boxplus (r := r) g.green.null
  exact ⟨⟨n, n.wide_iff.mp (h.wide.join g.wide hd)⟩,
    by rw [Twist.live_boxplus hd]; exact h.finite.union g.finite⟩

theorem good [Controls P] (h : Firm r x) (hr : 0 ≤ mass r) :
    (WideLayout I Seam hr).Good x :=
  ⟨h.finite,h.wide⟩

theorem null_iff [Controls P] (hr : 0 ≤ mass r) :
    (WideNullLayout I Seam hr).Good x ↔ Firm r x := by
  exact ⟨fun h => ⟨⟨h.2.1,h.2.2⟩,h.1⟩,fun h => ⟨h.finite,h.green.null,h.green.nn⟩⟩

end Firm

end Geometry

variable {c p : Nat.Primes}

namespace Lamp

def focus : Lamp c p I → Set I
  | .unary _ i _ _ => {i}
  | .witt .. => ∅

theorem finite (k : Lamp c p I) : k.focus.Finite := by
  cases k <;> simp [focus]

theorem map_injective (a : I ↪ J) : Function.Injective (map (c := c) (p := p) a) := by
  intro k l
  cases k <;> cases l <;> simp [map]

theorem map_map (a : I ↪ J) (b : J ↪ K) (k : Lamp c p I) :
    (k.map a).map b = k.map (a.trans b) := by
  cases k <;> rfl

theorem inRange {k : Lamp c p J} {a : I ↪ J}
    (h : k.focus ⊆ Set.range a) : ∃ l, map a l = k := by
  cases k with
  | unary m j f r =>
    obtain ⟨i,rfl⟩ := h (show j ∈ ({j} : Set J) from rfl)
    exact ⟨.unary m i f r,rfl⟩
  | witt e x => exact ⟨.witt e x,rfl⟩

theorem apart {k l : Lamp c p I} : ApartLamp k l ↔ Disjoint k.focus l.focus := by
  cases k <;> cases l <;> simp [ApartLamp,focus]

end Lamp

variable {r : Pole} {d e : Plain I} {k : Lamp c p I}

structure Ready (r : Pole) (d : Plain I) (k : Lamp c p I) : Prop where
  firm : Firm r d
  lit : Lit (outline d) k

theorem Firm.ready (h : Firm r d) (e : c = p) (x) : Ready r d (.witt e x) :=
  ⟨h,h.fits⟩

def needs (r : Pole) (d : Plain I) (k : Lamp c p I) := d.live r ∪ k.focus

theorem needs_fst : d.live r ⊆ needs r d k := Set.subset_union_left
theorem needs_snd : k.focus ⊆ needs r d k := Set.subset_union_right

namespace Ready

theorem needs_finite (h : Ready r d k) : (needs r d k).Finite :=
  h.firm.finite.union k.finite

theorem inflate (h : Ready r d k) (a : I ↪ J) (hr : 0 ≤ mass r) :
    Ready r (d.inflate r a) (k.map a) := by
  have g := h.firm.inflate a hr
  exact ⟨g,h.lit.map a g.fits (fun i => Twist.width_inflate ..)⟩

theorem localLit (h : Ready r d k) {a : J ↪ I} {x : Plain J} {l : Lamp c p J}
    (e : x.inflate r a = d) (m : l.map a = k) : Lit (outline x) l := by
  have g := (fits_iff_green _).2 (h.firm.localize e)
  subst d k
  cases l with
  | witt => exact g
  | unary m i f t =>
    have u : Ticket (outline _) (a i) f t := h.lit
    exact ⟨g,u.eq.trans (Twist.width_inflate ..),u.nn⟩

theorem box_right (h : Ready r d k) (g : Firm r e)
    (hd : Disjoint (needs r d k) (e.live r)) :
    Ready r (d.boxplus r e) k := by
  have a := h.firm.box g (hd.mono_left needs_fst)
  refine ⟨a,?_⟩
  cases k with
  | witt => exact a.fits
  | unary m i f t =>
    have u : Ticket (outline d) i f t := h.lit
    exact ⟨a.fits,u.eq.trans (Twist.boxplus_width_of_notMem_right
      (Set.disjoint_left.mp hd (needs_snd rfl))).symm,u.nn⟩

theorem box_left (h : Ready r d k) (g : Firm r e)
    (hd : Disjoint (e.live r) (needs r d k)) :
    Ready r (e.boxplus r d) k := by
  rw [Twist.boxplus_comm]; exact h.box_right g hd.symm

end Ready

abbrev big {z : ℝ} (r : Pole) (d : Plain (Axis z)) : Plain ℝ :=
  d.inflate r (incl z)

theorem big_box {z : ℝ} (r : Pole) (d e : Plain (Axis z)) :
    big r (d.boxplus r e) = (big r d).boxplus r (big r e) :=
  Twist.inflate_boxplus ..

theorem apart_local {a : I ↪ J} {k l : Lamp c p I}
    (h : ApartLamp (k.map a) (l.map a)) : ApartLamp k l := by
  cases k <;> cases l <;> simp_all [ApartLamp,Lamp.map]

section Windows
variable {z : ℝ} {B : AxBlock (Axis z) I} {C : AxBlock (Axis z) J}
  {g : Plain (Axis z)} {x : Root I} {l : Lamp c p (Axis z)}

theorem big_ord (B : AxBlock (Axis z) I) (h : d.inflate r B.k = g) :
    d.inflate r B.ord.k = big r g :=
  h ▸ (Twist.inflate_inflate ..).symm

theorem Firm.at_ord (hg : Firm r g) (B : AxBlock (Axis z) I) (h : d.inflate r B.k = g) :
    Located r B.ord d (big r g) :=
  ⟨(hg.localize h).wide,big_ord B h⟩

theorem big_booth (B : AxBlock (Axis z) I) (h : d.inflate r B.k = g) :
    (hang r d).inflate r B.booth.k = big r g :=
  (B.sub_booth.inflate r _).trans (big_ord B h)

theorem hang_of_big (e : x.inflate r B.booth.k = big r g) :
    ∃ d : Plain I, d.inflate r B.k = g ∧ x = hang r d := by
  have hc : g.live r ⊆ Set.range B.k := by
    intro i hi
    have u : incl z i ∈ (x.inflate r B.booth.k).live r := by
      rw [e,big,Twist.live_inflate]
      exact Set.mem_image_of_mem _ hi
    obtain ⟨j,hj⟩ := Twist.live_inflate_subset r B.booth.k x u
    cases j with
    | none => exact (i.property hj.symm).elim
    | some j => exact ⟨j,Subtype.ext hj⟩
  have eq := Twist.inflate_restrict r B.k hc
  exact ⟨_,eq,Twist.inflate_injective r B.booth.k (e.trans (big_booth B eq).symm)⟩

structure Sees (r : Pole) (B : AxBlock (Axis z) I) (g : Plain (Axis z))
    (l : Lamp c p (Axis z)) (x : Root I) (k : Lamp c p I) : Prop where
  eq : x.inflate r B.booth.k = big r g
  map : k.map B.k = l

theorem sees (B : AxBlock (Axis z) I) (hc : needs r g l ⊆ Set.range B.k) :
    ∃ x k, Sees r B g l x k := by
  obtain ⟨k,e⟩ := Lamp.inRange (needs_snd.trans hc)
  exact ⟨_,k,big_booth B (Twist.inflate_restrict _ _ (needs_fst.trans hc)),e⟩

variable (s : Sees r B g l x k)
include s

theorem Sees.on [Finite I] (h : Ready r g l) : On r x k := by
  obtain ⟨_,e,rfl⟩ := hang_of_big s.eq
  exact (show Lit (shape _) k from h.localLit e s.map).on r

theorem Sees.loc (h : Ready r g l) (hr : 0 ≤ mass r) :
    Located r B.booth x (big r g) :=
  ⟨((h.firm.inflate _ hr).localize s.eq).wide,s.eq⟩

theorem Sees.grow {a : I ↪ J} (b : B.Sub a C) :
    Sees r C g l (x.inflate r a.optionMap) (k.map a) := by
  refine ⟨(b.booth.inflate r x).trans s.eq, ?_⟩
  rw [Lamp.map_map, show a.trans C.k = B.k by ext i; exact congrArg Subtype.val (b.eq i), s.map]

end Windows

theorem find_block {A : Type} [LinearOrder A] (s : Set A) (hs : s.Finite) :
    ∃ (I : Type), ∃ (_ : Finite I) (_ : LinearOrder I),
      ∃ B : AxBlock A I, B.s = s ∧ s ⊆ Set.range B.k :=
  ⟨s, hs, inferInstance,
    ⟨Function.Embedding.subtype s,s,fun i => i.property⟩, rfl, fun i hi => ⟨⟨i,hi⟩,rfl⟩⟩

theorem joint_block {A : Type} [LinearOrder A] [Finite I] [Finite J]
    (B : AxBlock A I) (C : AxBlock A J) :
    ∃ (K : Type), ∃ (_ : Finite K) (_ : LinearOrder K),
      ∃ (D : AxBlock A K) (a : I ↪ K) (b : J ↪ K), B.Sub a D ∧ C.Sub b D := by
  let s := Set.range B.k ∪ Set.range C.k
  have : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  exact ⟨s, this, inferInstance, ⟨Function.Embedding.subtype s, Set.univ, fun _ => trivial⟩,
    ⟨fun i => ⟨B.k i,.inl ⟨i,rfl⟩⟩, fun _ _ e => B.k.injective (congrArg Subtype.val e)⟩,
    ⟨fun i => ⟨C.k i,.inr ⟨i,rfl⟩⟩, fun _ _ e => C.k.injective (congrArg Subtype.val e)⟩,
    ⟨Set.subset_univ _,fun _ => rfl⟩, ⟨Set.subset_univ _, fun _ => rfl⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
