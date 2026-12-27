module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Submodular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Finite
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Analysis.Complex.Exponential

/-!
# Simple score law definitions

Discrete pair law and related quantities, all linear in the chosen
function `b`. We also give some elementary API here.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat

instance instModularIcc {L : Type*} [Lattice L] [IsModularLattice L] (a b : L) :
    IsModularLattice (Set.Icc a b) where
  sup_inf_le_assoc_of_le {x} y {z} h :=
    _root_.sup_inf_le_assoc_of_le (y : L) (show (x:L) ≤ z from h)

instance instModularPi {ι : Type*} {A : ι → Type*} [∀ i, Lattice (A i)]
    [∀ i, IsModularLattice (A i)] : IsModularLattice (∀ i, A i) where
  sup_inf_le_assoc_of_le {_x} y {_z} h i := _root_.sup_inf_le_assoc_of_le (y i) (h i)

variable {L K M : Type*} [Lattice L] [BoundedOrder L]
  [Lattice K] [BoundedOrder K] [Lattice M] [BoundedOrder M]

section
variable (f g : SimpleScore L) (b : L → ℝ)

/-- Signed law. -/
def law : FiniteLaw ℝ :=
  ∑ a ∈ f.grid, f.jump b a • FiniteLaw.atom a

lemma law_def :
    f.law b = ∑ a ∈ f.grid, f.jump b a • FiniteLaw.atom a := by rfl

/-- Signed pair law. -/
def pair : FiniteLaw (ℝ × ℝ) :=
  ∑ a ∈ f.grid, (g.law (f.slab b a)).map (a, ·)

lemma pair_def :
    f.pair g b = ∑ a ∈ f.grid, (g.law (f.slab b a)).map (a, ·) := by rfl

@[expose] section

def IsSub : Prop :=
  ∀ x y, b (x ⊓ y) + b (x ⊔ y) ≤ b x + b y

def IsSuper : Prop :=
  ∀ x y, b x + b y ≤ b (x ⊓ y) + b (x ⊔ y)

def IsMod : Prop :=
  ∀ x y, b (x ⊓ y) + b (x ⊔ y) = b x + b y

structure IsVol : Prop where
  bot : b ⊥ = 0
  mono : Monotone b
  modular : IsMod b

structure IsFull : Prop where
  isSize : IsSize b
  complete : letI := isSize.metricSpace; CompleteSpace L

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IsSize.vol {b : L → ℝ} (h : IsSize b) : IsVol b :=
  ⟨h.bot,h.strictMono.monotone,h.modular⟩

lemma IsFull.vol {b : L → ℝ} (h : IsFull b) : IsVol b := h.isSize.vol

def localLaw (u : L) := f.law (fun x => b (x ⊓ u))

protected def deg (u : L) := f.lovasz (fun x => b (x ⊓ u))

protected def sq := f.law b (fun x => x^2)
protected def inner := f.pair g b (fun z => z.1*z.2)
def gap := f.pair g b (fun z => |z.1-z.2|)
def dsq := f.pair g b (fun z => (z.1-z.2)^2)
def call (a : ℝ) := f.pair g b (fun z => max (z.1-z.2-a) 0)
def mgf := f.pair g b (fun z => Real.exp (z.1-z.2))

section Push
variable (i : BoundedLatticeHom L K)

lemma IsMap.of_hom : IsMap i := ⟨OrderHomClass.monotone i,map_bot _,map_top _⟩

def pushL := f.map i (.of_hom i)

@[simp] lemma level_pushL (a) : (f.pushL i).level a = i (f.level a) := rfl
@[simp] lemma strict_pushL (a) : (f.pushL i).strict a = i (f.strict a) := strict_map ..

@[simp] lemma pushL_const (c) : (const c).pushL i = const c := map_const ..
@[simp] lemma pushL_zero : pushL 0 i = 0 := pushL_const ..
@[simp] lemma pushL_add : (f+g).pushL i = f.pushL i + g.pushL i :=
  map_add_of _ _ _ _ (map_inf i) (map_sup i)
@[simp] lemma pushL_sup : (f ⊔ g).pushL i = f.pushL i ⊔ g.pushL i :=
  map_sup_of _ _ _ _ (map_sup i)
@[simp] lemma pushL_inf : (f ⊓ g).pushL i = f.pushL i ⊓ g.pushL i :=
  map_inf_of _ _ _ _ (map_inf i)
@[simp] lemma pushL_shift (c) : (f.shift c).pushL i = (f.pushL i).shift c := rfl
@[simp] lemma pushL_scale (c) : (f.scale c).pushL i = (f.pushL i).scale c := map_scale ..

@[gcongr] lemma pushL_mono {f g : SimpleScore L} (h : f ≤ g) : f.pushL i ≤ g.pushL i :=
  map_mono _ _ h

end Push
end
end

@[expose] section

section Pi

variable {ι : Type*} {A : ι → Type*}
  [∀ i, Lattice (A i)] [∀ i, BoundedOrder (A i)]

def evalHom (i : ι) : BoundedLatticeHom ((j : ι) → A j) (A i) where
  toFun x := x i
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] lemma evalHom_apply (i : ι) (x : ∀ j, A j) :
    evalHom i x = x i := rfl

variable [Fintype ι] (u : ∀ i, SimpleScore (A i))

open Filter in
def pi : SimpleScore (∀ i, A i) where
  level a i := (u i).level a
  antitone _ _ h i := (u i).antitone h
  exhaustive :=
    (((eventually_all).mpr fun i => (u i).eventually_level_top).mono
      (fun _ h => funext h)).exists
  separates :=
    (((eventually_all).mpr fun i => (u i).eventually_level_bot).mono
      (fun _ h => funext h)).exists
  exists_fit := by
    refine ⟨Finset.univ.biUnion fun i => (u i).grid, ?_⟩
    intro a b h hb
    exact funext fun i => (u i).grid_grid h fun c hc =>
      hb _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩)

@[simp] lemma level_pi (a i) : (pi u).level a i = (u i).level a := rfl

@[simp] lemma pushL_eval_pi (i) : (pi u).pushL (evalHom i) = u i := ext fun _ => rfl

@[simp] lemma strict_pi (a i) : (pi u).strict a i = (u i).strict a := by
  simpa using (strict_pushL (pi u) (evalHom i) a).symm

@[simp] lemma pi_le_pi {u v : ∀ i, SimpleScore (A i)} :
    pi u ≤ pi v ↔ ∀ i, u i ≤ v i :=
  ⟨fun h i a => h a i,fun h a i => h i a⟩

omit [∀ i, Lattice (A i)] [∀ i, BoundedOrder (A i)] in
def piFn (d : ∀ i, A i → ℝ) (x : ∀ i, A i) := ∑ i, d i (x i)

end Pi

/-- Closed interval. -/
structure Band (L : Type*) [Lattice L] where
  lo : L
  hi : L
  le : lo ≤ hi

namespace Band
variable (B : Band L) (f : SimpleScore L) (b : L → ℝ)

/-- The Icc lattice. Type synonym to make typeclass inference work also
with concrete bands (without needing `Fact` instances in use sites).
Use `x.val` (or coercion), `x.lo_le`, `x.le_hi` rather than `x.1`, `x.2`,
to avoid rewriting mismatches. Construct with anonymous syntax. -/
def lat : Type _ := Set.Icc B.lo B.hi
local instance : Fact (B.lo ≤ B.hi) := ⟨B.le⟩

instance : Lattice B.lat := inferInstanceAs (Lattice (Set.Icc B.lo B.hi))
instance : BoundedOrder B.lat := inferInstanceAs (BoundedOrder (Set.Icc B.lo B.hi))
instance [IsModularLattice L] : IsModularLattice B.lat :=
  inferInstanceAs (IsModularLattice (Set.Icc B.lo B.hi))

def lat.val {B : Band L} (x : B.lat) : L := x.1
instance : CoeOut B.lat L := ⟨lat.val⟩

namespace lat
omit [BoundedOrder L]
variable {B}

@[ext] lemma ext {x y : B.lat} (h : (x : L) = y) : x = y := Subtype.ext h

lemma lo_le (x : B.lat) : B.lo ≤ ↑x := x.2.1
lemma le_hi (x : B.lat) : ↑x ≤ B.hi := x.2.2

@[simp] lemma val_mk (u : L) (h) : (⟨u,h⟩ : B.lat).val = u := rfl
@[simp] lemma coe_bot : ((⊥ : B.lat) : L) = B.lo := rfl
@[simp] lemma coe_top : ((⊤ : B.lat) : L) = B.hi := rfl
@[simp] lemma coe_inf (x y : B.lat) : ((x ⊓ y : B.lat) : L) = (x : L) ⊓ y := rfl
@[simp] lemma coe_sup (x y : B.lat) : ((x ⊔ y : B.lat) : L) = (x : L) ⊔ y := rfl
@[simp] lemma coe_le (x y : B.lat) : (x : L) ≤ y ↔ x ≤ y := Iff.rfl

end lat

def diff := b B.hi - b B.lo

def grFn (x : B.lat) := b x - b B.lo

def proj : L → B.lat := gradeMap B.lo B.hi

def gr : SimpleScore B.lat := f.grade B.lo B.hi

omit [BoundedOrder L] in
@[simp] lemma coe_proj (u) : (B.proj u : L) = (u ⊓ B.hi) ⊔ B.lo := rfl

@[simp] lemma level_gr (a) : (B.gr f).level a = B.proj (f.level a) := rfl
@[simp] lemma strict_gr (a) : (B.gr f).strict a = B.proj (f.strict a) := strict_grade ..

lemma isMap_proj : IsMap B.proj := isMap_grade ..

@[simp] lemma gr_const (x) : B.gr (const x) = const x := map_const _ B.isMap_proj x
@[simp] lemma gr_zero : B.gr 0 = 0 := B.gr_const _
@[simp] lemma gr_shift (c) : B.gr (f.shift c) = (B.gr f).shift c := rfl
@[simp] lemma gr_scale (c) : B.gr (f.scale c) = (B.gr f).scale c := map_scale _ _ B.isMap_proj c

@[gcongr] lemma gr_mono {f g : SimpleScore L} (h : f ≤ g) : B.gr f ≤ B.gr g :=
  map_mono _ B.isMap_proj h

def map (i : BoundedLatticeHom L K) : Band K :=
  ⟨i B.lo, i B.hi, OrderHomClass.monotone i B.le⟩

@[simp] lemma map_lo (i : BoundedLatticeHom L K) : (B.map i).lo = i B.lo := rfl
@[simp] lemma map_hi (i : BoundedLatticeHom L K) : (B.map i).hi = i B.hi := rfl

end Band

/-- A family of intervals which telescopes against all cut functions.
Think of the successive bands of an exhaustive chain; order of enumeration
doesn't matter and degenerate intervals are also allowed. -/
structure Series (L : Type*) (ι : Type*) [Lattice L] [BoundedOrder L] [Fintype ι] where
  band : ι → Band L
  tel (b : L → ℝ) : ∑ i, (band i).diff b = b ⊤ - b ⊥

namespace Series
variable {ι : Type*} [Fintype ι] (s : Series L ι)

abbrev lat := (i : ι) → (s.band i).lat

def grFn (b : L → ℝ) : s.lat → ℝ := piFn fun i => (s.band i).grFn b
def gr (f : SimpleScore L) : SimpleScore s.lat := pi fun i => (s.band i).gr f
def grShift (z : ι → ℝ) (f : SimpleScore L) : SimpleScore s.lat :=
  pi fun i => ((s.band i).gr f).shift (z i)

def proj (u : L) : s.lat := fun i => (s.band i).proj u

lemma isMap_proj : IsMap s.proj where
  mono _ _ h i := (s.band i).isMap_proj.mono h
  bot := funext fun i => (s.band i).isMap_proj.bot
  top := funext fun i => (s.band i).isMap_proj.top

variable (z : ι → ℝ) (f : SimpleScore L)

@[simp] lemma level_gr (a) : (s.gr f).level a = s.proj (f.level a) := rfl
@[simp] lemma strict_gr (a) : (s.gr f).strict a = s.proj (f.strict a) :=
  strict_map _ _ s.isMap_proj ..

@[simp] lemma eval_gr (i) :
    (s.gr f).pushL (evalHom i) = (s.band i).gr f := pushL_eval_pi ..

@[simp] lemma eval_grShift (i) :
    (s.grShift z f).pushL (evalHom i) = ((s.band i).gr f).shift (z i) := pushL_eval_pi ..

lemma grShift_zero : s.grShift (fun _ => 0) f = s.gr f := by simp [grShift,gr]

@[gcongr] lemma gr_mono {f g : SimpleScore L} (h : f ≤ g) :
    s.gr f ≤ s.gr g := map_mono _ s.isMap_proj h

@[gcongr] lemma grShift_mono {f g : SimpleScore L} (h : f ≤ g) :
    s.grShift z f ≤ s.grShift z g :=
  pi_le_pi.mpr fun i => shift_mono ((s.band i).gr_mono h) le_rfl

def map (j : BoundedLatticeHom L K) : Series K ι where
  band i := (s.band i).map j
  tel b := by
    change ∑ i, (s.band i).diff (fun x => b (j x)) = _
    rw [s.tel,map_top,map_bot]

@[simp] lemma band_map (j : BoundedLatticeHom L K) (i) :
    (s.map j).band i = (s.band i).map j := rfl

end Series

/-- Rectangle homomorphisms with product rule on meets; injectivity not required. -/
structure Rect (b : L → ℝ) (c : K → ℝ) (d : M → ℝ) where
  left : BoundedLatticeHom L M
  right : BoundedLatticeHom K M
  volume (x : L) (y : K) : d (left x ⊓ right y) = b x * c y

namespace Rect
variable {b : L → ℝ} {c : K → ℝ} {d : M → ℝ} (r : Rect b c d)

def sum (f : SimpleScore L) (g : SimpleScore K) : SimpleScore M :=
  f.pushL r.left + g.pushL r.right

@[gcongr] lemma sum_mono {f f' : SimpleScore L} {g g' : SimpleScore K}
    (hf : f ≤ f') (hg : g ≤ g') : r.sum f g ≤ r.sum f' g' :=
  add_mono (pushL_mono _ hf) (pushL_mono _ hg)

@[simp] lemma sum_zero (f) : r.sum f 0 = f.pushL r.left := by simp [sum]
@[simp] lemma zero_sum (g) : r.sum 0 g = g.pushL r.right := by simp [sum]

lemma left_volume (x) : d (r.left x) = b x * c ⊤ := by simpa using r.volume x ⊤
lemma right_volume (y) : d (r.right y) = b ⊤ * c y := by simpa using r.volume ⊤ y
include r in
lemma top_volume : d ⊤ = b ⊤ * c ⊤ := by simpa using r.volume ⊤ ⊤

def swap : Rect c b d :=
  ⟨r.right,r.left,fun x y => by rw [inf_comm,r.volume,mul_comm]⟩

@[simp] lemma swap_left : r.swap.left = r.right := rfl
@[simp] lemma swap_right : r.swap.right = r.left := rfl
lemma swap_sum (g f) : r.swap.sum g f = r.sum f g := add_comm ..

end Rect
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
