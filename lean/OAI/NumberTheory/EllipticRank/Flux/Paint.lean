module
public import OAI.NumberTheory.EllipticRank.FQ.IndexLaw
public import OAI.NumberTheory.EllipticRank.Flux.OrePi
public import OAI.NumberTheory.EllipticRank.HX.ZoneImage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Flux
open scoped OAI.NumberTheory.EllipticRank.FQ

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

namespace Pool.Paint

open Knobs Blend

variable {r : Pool z} {a b c : z.Reg}

theorem admits (d : r.Paint a) : Admits r d.batch := d.allowed

/-- Image. -/
def map (d : r.Paint a) (f : z.knobs.Arr a b) : r.Paint b :=
  ⟨d.src,d.batch,d.trap, f.comp d.out, d.lock,d.fine,d.allowed⟩

@[legal] theorem legal_map : Legal (@map z r) := by unfold map; legal

@[simp] theorem read_map (d : r.Paint a) (f : z.knobs.Arr a b) (m : Mill z) :
    (d.map f).read m = (d.read m).image f :=
  Zone.image_comp ..

/-- Add an equation to output pins. -/
def constrain (d : r.Paint a) (f : z.knobs.Arr a b) : r.Paint a :=
  ⟨d.src,d.batch,Knobs.prod (K := z.knobs) d.trap b,d.out,
    Arr.pair (K := z.knobs) d.lock (f.comp d.out),d.fine,d.allowed⟩

@[legal] theorem legal_constrain : Legal (@constrain z r) := by unfold constrain; legal

@[simp] theorem read_constrain (d : r.Paint a) (f : z.knobs.Arr a b) (m : Mill z) :
    (d.constrain f).read m = (d.read m).ker f := by
  ext x
  simp [read,constrain,hx_mem]
  constructor
  · rintro ⟨p,⟨hp,h,g⟩,rfl⟩
    exact ⟨⟨p,⟨hp,h⟩,rfl⟩,g⟩
  · rintro ⟨⟨p,⟨hp,h⟩,rfl⟩,g⟩
    exact ⟨p,⟨hp,h,g⟩,rfl⟩

set_option allowUnsafeReducibility true in
attribute [local reducible] Input.pair Input.pairShape Input.reg in
theorem admits_prod {x : z.Ore a} {y : z.Ore b} (hx : Admits r x) (hy : Admits r y) :
    Admits r (z.prodOre x y) := by
  standardize with hx hy
  rintro (i | j)
  · exact hx i
  · exact hy j

local notation:80 a:81 " ⊗ " b:81 => Knobs.prod (K := z.knobs) a b

def prod (d : r.Paint a) (e : r.Paint b) : r.Paint (a ⊗ b) :=
  ⟨d.src ⊗ e.src,z.prodOre d.batch e.batch,d.trap ⊗ e.trap,
   Arr.prod (K := z.knobs) d.out e.out,Arr.prod (K := z.knobs) d.lock e.lock,
   z.fine_prodOre d.fine e.fine,admits_prod d.admits e.admits⟩

@[legal] theorem legal_prod : Legal (@prod z r) := by unfold prod; legal

@[simp] theorem read_prod (d : r.Paint a) (e : r.Paint b) (m : Mill z) :
    (d.prod e).read m = (d.read m).prod (e.read m) := by
  simp only [prod,read,Mill.useOre,m.prod_ingot d.fine e.fine]
  rw [←Zone.image_prod]
  congr 1
  ext x; simp; tauto

def join (d e : r.Paint a) : r.Paint a :=
  (d.prod e).map (Knobs.add _)

@[legal] theorem legal_join : Legal (@join z r) := by unfold join; legal

@[simp] theorem read_join (d e : r.Paint a) (m : Mill z) :
    (d.join e).read m = d.read m ⊔ e.read m := by
  rw [join,read_map,read_prod]
  rfl

/-- Require output to land in another painted zone after applying a map. -/
def requireIn (d : r.Paint a) (f : z.knobs.Arr a b) (e : r.Paint b) : r.Paint a :=
  ((d.prod e).constrain (f.comp (fst ..) - snd ..)).map (fst ..)

@[legal] theorem legal_requireIn : Legal (@requireIn z r) := by unfold requireIn; legal

@[simp] theorem read_requireIn (d : r.Paint a) (f : z.knobs.Arr a b) (e : r.Paint b)
    (m : Mill z) :
    (d.requireIn f e).read m = (d.read m).whereIn f (e.read m) := by
  ext
  have act (x : m.C.Pin ⊤ (a ⊗ b)) :
      m.C.act (f.comp (fst ..) - snd ..) x =
      m.C.act (f.comp (fst ..)) x - m.C.act (snd ..) x :=
    HX.act_sub_map ..
  simp [act,requireIn,hx_mem,Pin.exists_pair,sub_eq_zero,and_assoc]

def meet (d e : r.Paint a) : r.Paint a :=
  d.requireIn (Knobs.id _) e

@[legal] theorem legal_meet : Legal (@meet z r) := by unfold meet; legal

@[simp] theorem read_meet (d e : r.Paint a) (m : Mill z) :
    (d.meet e).read m = d.read m ⊓ e.read m := by
  ext; simp [meet]

/-- Recipe for the ingot of an admissible fine ore. -/
def fresh (r : Pool z) (x : z.Ore a) (hx : z.Fine x) (ha : Admits r x) : r.Paint a :=
  ⟨a,x,a,Knobs.id (K := z.knobs) a,0,hx,ha⟩

@[legal] theorem legal_fresh (r : Pool z) :
    Legal (fun a => fresh (a := a) r) := by unfold fresh; legal

@[simp] theorem read_fresh (x : z.Ore a) (hx : z.Fine x) (ha : Admits r x) (m : Mill z) :
    (fresh r x hx ha).read m = m.ingot x := by
  ext; simp [fresh, read,Mill.useOre]

set_option allowUnsafeReducibility true
attribute [local reducible] Input.empty

@[internal] def nilOre (z : Input) : z.Ore z.empty := ★(Bundle.nil _)

theorem fine_nilOre : z.Fine (nilOre z) := by
  have : z.countOre (nilOre z) = 0 := by
    standardize
    change (Fintype.card Empty : ℝ) = 0
    simp
  trop

theorem admits_nilOre : Admits r (nilOre z) := by
  standardize; intro i; exact Empty.elim i

/-- Recipe for bottom. -/
def blank (r : Pool z) (a : z.Reg) : r.Paint a :=
  (fresh r (nilOre z) fine_nilOre admits_nilOre).map 0

@[legal] theorem legal_blank (r : Pool z) : Legal (blank r) := by unfold blank; legal

@[simp] theorem read_blank (r : Pool z) (a : z.Reg) (m : Mill z) :
    (blank r a).read m = ⊥ := by
  rw [blank,read_map]
  apply le_antisymm _ bot_le
  rw [Zone.image_le_iff]; simp

variable {I : NSA.Obj.{0}} [z.G.Small I] {W : I → z.Reg}

/-- Direct sum. -/
def pi (d : ∀ i, r.Paint (W i))
    (_hW : Legal W := by legal) (hd : Legal d := by legal) :
    r.Paint (Knobs.pi (K := z.knobs) W) :=
  ⟨z.many (fun i => (d i).src),
    orePi (fun i => (d i).batch), z.many (fun i => (d i).trap),
    block (K := z.knobs) (fun i => (d i).out),
    block (K := z.knobs) (fun i => (d i).lock),
    Blend.fine _ (fun i => (d i).fine),
    Blend.admits _ r (fun i => (d i).admits)⟩

@[legal] theorem legal_pi : Legal (@pi z r) := by
  unfold pi
  legal

@[simp] theorem read_pi (d : ∀ i, r.Paint (W i)) (hW : Legal W) (hd : Legal d) (m : Mill z) :
    (pi d hW hd).read m = Zone.pi (fun i => (d i).read m) := by
  simp only [pi,read]
  rw [Mill.useOre,Blend.ingot (fun i => (d i).batch) m (fun i => (d i).fine)]
  simp (disch := licit) only [Zone.ker_block,Zone.image_block]
