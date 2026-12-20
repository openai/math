module
public import OAI.NumberTheory.EllipticRank.FQ.IndexLaw
public import OAI.NumberTheory.EllipticRank.FQ.Mill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi Input.pair Input.pairShape Input.reg

/-- Same system at higher precision (through a larger scale). -/
structure Zoom (z : Input) where
  scale : Scale
  le : z.G ≤ scale
  big : 1 ≺ₐ[scale.v] z.Gbig

namespace Zoom
variable {z : Input} (r : Zoom z)

@[implicit_reducible] def high : Input :=
  { z with G := r.scale
           L_mod := by trop [r.le,z.L_mod]
           g_large := r.big
           marks_light := ⟨by trop [r.le,z.marks_light.1]⟩ }

attribute [local reducible] high

abbrev up (a : z.Reg) : r.high.Reg :=
  ⟨a.val, by
    change r.scale.Mod (z.vol a)
    trop [r.le,a.property]⟩

@[legal] theorem legal_up : Legal r.up := by
  legal_intro J a ha
  exact ha

theorem fine_up {a} {x : z.Ore a} (h : z.Fine x) : r.high.Fine (a := r.up a) x := by
  change r.scale.Mod (z.countOre x)
  trop [r.le]

variable {I : NSA.Obj.{0}}

abbrev upFamily (a : I → z.Reg) := fun i => r.up (a i)

/-- Collapse upstairs wire pi onto the downstairs shape. -/
@[internal] def fold (a : I → z.Reg) :
    r.high.Map (r.high.many (r.upFamily a)) (r.up (z.many a)) :=
  ★[p := (z.many a).val, q := (r.high.many (r.upFamily a)).val](
    Input.want (q.Hom p) (LinearMap.id : p.Hom p))

@[internal] def spread (a : I → z.Reg) :
    r.high.Map (r.up (z.many a)) (r.high.many (r.upFamily a)) :=
  ★[p := (z.many a).val, q := (r.high.many (r.upFamily a)).val](
    Input.want (p.Hom q) (LinearMap.id : p.Hom p))

instance [h : z.G.Small I] : r.high.G.Small I := h.mono r.le

@[legal] theorem legal_fold :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @fold _ r I) := by legal
@[legal] theorem legal_spread :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @spread _ r I) := by legal

variable [z.G.Small I]

theorem many_val {a : I → z.Reg} (ha : Legal a) :
    (r.high.many (r.upFamily a)).val = (z.many a).val := by
  rw [r.high.many_base _ (by unfold upFamily; legal), z.many_base _ ha]
  rfl

abbrev upMap {a b : z.Reg} (f : z.Map a b) : r.high.Map (r.up a) (r.up b) := f

@[legal] theorem legal_upMap : Legal (@upMap z r) := by legal

theorem fold_spread {a : I → z.Reg} (ha : Legal a := by legal) :
    @Knobs.Arr.comp r.high.knobs _ _ _ (r.fold a) (r.spread a) = Knobs.id _ := by
  std_named [e := r.many_val ha]
  cases e; simp

theorem spread_fold {a : I → z.Reg} (ha : Legal a := by legal) :
    @Knobs.Arr.comp r.high.knobs _ _ _ (r.spread a) (r.fold a) = Knobs.id _ := by
  std_named [e := r.many_val ha]
  cases e; simp

theorem eval_fold {a : I → z.Reg} (i : I) (ha : Legal a := by legal) :
    @Knobs.Arr.comp r.high.knobs _ _ _ (r.upMap (z.eval a i)) (r.fold a) =
    @Knobs.eval r.high.knobs I (r.upFamily a) i := by
  obtain ⟨a,h,rfl⟩ := z.unpack ha
  std_named [e := r.many_val ha]
  cases e; simp

end Zoom

/-- Cold zone quotient. -/
structure Chute {z : Input} (r : Zoom z) (m : Mill z) (m' : Mill r.high) where
  drop {a : z.Reg} : m'.C.Zone (r.up a) → m.C.Zone a
  legal_drop : Legal (@drop)
  dim_drop {a} (U : m'.C.Zone (r.up a)) :
    U.dim.val =ₐ[z.G.v] (drop U).dim.val
  ht_drop {a} (U : m'.C.Zone (r.up a)) :
    (m'.ht U).val =ₐ[z.G.v] (m.ht (drop U)).val
  onto {P : Probe} {a : P → z.Reg} (ha : Legal a)
    {V : ∀ i, m.C.Zone (a i)} (h : Legal V) :
    ∃ U : ∀ i, m'.C.Zone (r.up (a i)), Legal U ∧ ∀ i, drop (U i) = V i
  drop_image {a b} (U : m'.C.Zone (r.up a)) (f : z.Map a b) :
    drop (U.image (r.upMap f)) = (drop U).image f
  drop_ker {a b} (U : m'.C.Zone (r.up a)) (f : z.Map a b) :
    drop (U.ker (r.upMap f)) = (drop U).ker f
  drop_prod {a b} (U : m'.C.Zone (r.up a)) (V : m'.C.Zone (r.up b)) :
    @drop (z.pair a b) (U.prod V) = (drop U).prod (drop V)
  drop_ingot {a} {x : z.Ore a} (hx : z.Fine x) :
    drop (m'.ingot (a := r.up a) x) = m.ingot x
  drop_bot {a} : @drop a ⊥ = ⊥
  drop_sup {a} (U V : m'.C.Zone (r.up a)) :
    drop (U ⊔ V) = drop U ⊔ drop V
  drop_inf {a} (U V : m'.C.Zone (r.up a)) :
    drop (U ⊓ V) = drop U ⊓ drop V
  drop_pi {I : NSA.Obj.{0}} [z.G.Small I] {a : I → z.Reg} (ha : Legal a)
    {U : ∀ i, m'.C.Zone (r.up (a i))} (hU : Legal U) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    drop ((Zone.pi U).image (r.fold a)) = Zone.pi (fun i => drop (U i))

attribute [legal] Chute.legal_drop
