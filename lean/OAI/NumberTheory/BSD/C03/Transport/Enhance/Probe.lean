module
public import OAI.NumberTheory.BSD.C03.Transport.Proto
public import OAI.NumberTheory.BSD.C03.Transport.Resolution
public import OAI.NumberTheory.BSD.Cat.ExactCriteria
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
import OAI.NumberTheory.BSD.C03.Interval
import OAI.NumberTheory.BSD.Cat.Form.PoleDefs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC.Transport.Proto

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
  [∀ i, (A i).Tensor] [B.Tensor] (P : Proto u A B)

/-- Passing pair. -/
structure Plate where
  fin : ∀ i, (A i).Bundle
  lim : B.Bundle
  fiber : P.G.Link (fun i => (fin i).fiber) lim.fiber
  pass : P.pass fin lim fiber

@[implicit_reducible]
def plate {X : ∀ i, (A i).Bundle} (h : UI u X) : P.Plate :=
  ⟨X, (P.has h).choose, (P.has h).choose_spec.choose, (P.has h).choose_spec.choose_spec⟩

/-- Consequences of penalized law convergence (inputs centralized here). -/
class Priced : Prop where
  prices (a : P.Plate) : Prices u a.fin a.lim a.fiber.cut
  mass (a : P.Plate) : Tendsto (fun i => (a.fin i).mass) u (𝓝 a.lim.mass)

namespace Plate

variable {P} (a b c : P.Plate)

abbrev src : ∀ i, (A i).C.Obj := fun i => (a.fin i).obj
abbrev dst : B.C.Obj := a.lim.obj

theorem ui : UI u a.fin := P.ui a.pass

@[implicit_reducible]
def prod : P.Plate :=
  ⟨_, _, _, P.prod a.pass b.pass⟩

@[implicit_reducible]
def tens : P.Plate :=
  ⟨_, _, _, P.tens a.pass b.pass⟩

variable [P.Priced]

theorem mass : Tendsto (fun i => (a.fin i).mass) u (𝓝 a.lim.mass) :=
  Priced.mass a

/-- Integral transport on passed pairs by degree of graph. -/
theorem integral (f : ∀ i, a.src i ⟶ₒ b.src i) :
    a.lim.Integral b.lim (a.fiber.map b.fiber (fun i => (a.fin i).gen (b.fin i) (f i))) := by
  let g := fun i => (a.fin i).gen (b.fin i) (f i)
  change a.lim.Integral b.lim (a.fiber.map b.fiber g)
  rw [Bundle.integral_iff_le_deg, Bundle.coe_le_deg,
    ← (a.fiber.rel_map b.fiber g).graph.eq]
  refine (Priced.prices (a.prod b)).upper _ _ fun _ hs =>
    (a.mass.eventually (le_mem_nhds hs)).mono fun i hi => ?_
  have h : (a.fin i).Integral (b.fin i) (g i) := ⟨_, rfl⟩
  rw [Bundle.integral_iff_le_deg, Bundle.coe_le_deg] at h
  exact ⟨h.1, hi.trans h.2⟩

def map (f : ∀ i, a.src i ⟶ₒ b.src i) : a.dst ⟶ₒ b.dst :=
  (a.integral b f).choose

theorem rel_map (f : ∀ i, a.src i ⟶ₒ b.src i) :
    a.fiber.relHom b.fiber (fun i => (a.fin i).gen (b.fin i) (f i))
      (a.lim.gen b.lim (a.map b f)) :=
  (a.integral b f).choose_spec.symm

theorem map_id : a.map a (fun i => (a.src i).id) = a.dst.id := by
  apply a.lim.gen_injective
  rw [Bundle.gen_id]
  exact (a.rel_map _ _).congr_eq a.fiber.rel_id (fun i => (a.fin i).gen_id)

theorem map_comp (g : ∀ i, b.src i ⟶ₒ c.src i) (f : ∀ i, a.src i ⟶ₒ b.src i) :
    a.map c (fun i => g i ∘ₒ f i) = b.map c g ∘ₒ a.map b f := by
  apply a.lim.gen_injective
  rw [Bundle.gen_comp _ b.lim]
  exact (a.rel_map _ _).congr_eq ((b.rel_map c g).comp (a.rel_map b f)) fun i =>
    (a.fin i).gen_comp _ _ _ _

theorem map_add (f g : ∀ i, a.src i ⟶ₒ b.src i) :
    a.map b (fun i => f i + g i) = a.map b f + a.map b g := by
  apply a.lim.gen_injective
  rw [Bundle.gen_add]
  exact (a.rel_map _ _).congr_eq ((a.rel_map b f).add (a.rel_map b g))
    fun i => (a.fin i).gen_add _ _ _

theorem map_zero : a.map b (fun _ => 0) = 0 := by
  apply a.lim.gen_injective
  rw [Bundle.gen_zero]
  exact (a.rel_map _ _).congr_eq (a.fiber.rel_zero b.fiber)
    fun i => (a.fin i).gen_zero _

theorem map_injective {f : ∀ i, a.src i ⟶ₒ b.src i} (h : ∀ i, Injective (f i)) :
    Injective (a.map b f) :=
  (a.lim.ofObj b.lim (a.map b f)).injective_iff.mp <|
    (a.rel_map b f).injective fun i =>
      ((a.fin i).ofObj (b.fin i) (f i)).injective_iff.mpr (h i)

private theorem pass_short {f : ∀ i, a.fin i ⟶ᵦ b.fin i} {g : ∀ i, b.fin i ⟶ᵦ c.fin i}
    (h : ∀ i, (f i).obj.Short (g i).obj)
    {p : a.lim ⟶ᵦ b.lim} {q : b.lim ⟶ᵦ c.lim}
    (hp : a.fiber.relHom b.fiber (fun i => (f i).fiber) p.fiber)
    (hq : b.fiber.relHom c.fiber (fun i => (g i).fiber) q.fiber) :
    p.obj.Short q.obj := by
  have hf i := ((f i).short_iff (g i)).mp (h i)
  have hs := hp.short hq fun i => (hf i).2.2
  -- recovery of range cut
  have ht : Tendsto (fun i => (b.fin i).price (f i).fiber.range)
      u (𝓝 (b.lim.price p.fiber.range)) := by
    rw [← hp.range.eq]
    refine (((Priced.prices b).criterion _ (fun i => (f i).good_range)).mpr ⟨?_, ?_⟩).2
    · exact P.stable.iso a.ui fun i =>
        (f i).subIso _ (h i).injective (hf i).1 rfl
    · exact P.stable.iso c.ui fun i =>
        ((g i).quotIso _ (h i).surjective (hf i).2.2.exact.range.symm).symm
  -- strictness criteria thus pass for both maps
  refine (p.short_iff q).mpr ⟨p.isStrict_iff.mpr ?_, q.isStrict_iff.mpr ?_, hs⟩
  · rw [Hom.ker_eq_bot.mpr hs.injective, Bundle.price_bot, zero_add]
    refine tendsto_nhds_unique_of_eventuallyEq a.mass ht (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [(hf i).1.mass_eq, Hom.ker_eq_bot.mpr (hf i).2.2.injective, Bundle.price_bot, zero_add]
  · rw [← hs.exact.range, Hom.range_eq_top.mpr hs.surjective, Bundle.price_top]
    refine tendsto_nhds_unique_of_eventuallyEq b.mass (ht.add c.mass)
      (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [(hf i).2.1.mass_eq, Hom.range_eq_top.mpr (hf i).2.2.surjective,
      Bundle.price_top, (hf i).2.2.exact.range]

theorem map_short {f : ∀ i, a.src i ⟶ₒ b.src i} {g : ∀ i, b.src i ⟶ₒ c.src i}
    (h : ∀ i, (f i).Short (g i)) : (a.map b f).Short (b.map c g) :=
  pass_short a b c (f := fun i => (a.fin i).ofObj (b.fin i) (f i))
    (g := fun i => (b.fin i).ofObj (c.fin i) (g i))
    (p := a.lim.ofObj b.lim (a.map b f)) (q := b.lim.ofObj c.lim (b.map c g))
    h (a.rel_map b f) (b.rel_map c g)

end Plate

@[implicit_reducible]
def onePlate : P.Plate :=
  ⟨_, _, _, P.unit⟩

variable {X Y Z : ∀ i, (A i).C.Obj} {x y z : B.C.Obj}

/-- Resolution decorated with passing data. -/
structure Pres (X : ∀ i, (A i).C.Obj) where
  k : P.Plate
  d : P.Plate
  inc : ∀ i, k.src i ⟶ₒ d.src i
  proj : ∀ i, d.src i ⟶ₒ X i
  short : ∀ i, (inc i).Short (proj i)

@[implicit_reducible]
def pres (s : Resolution u X) : P.Pres X where
  k := P.plate s.ui_kernel
  d := P.plate s.ui_cover
  inc i := (s.inc i).obj
  proj := s.proj
  short := s.short

theorem has_pres (h : Controlled u X) : Nonempty (P.Pres X) :=
  h.elim fun s => ⟨P.pres s⟩

namespace Pres

variable {P} (s : P.Pres X)

@[implicit_reducible]
def res : Resolution u X where
  kernel := s.k.fin
  cover := s.d.fin
  ui_kernel := s.k.ui
  ui_cover := s.d.ui
  inc i := (s.k.fin i).ofObj (s.d.fin i) (s.inc i)
  proj := s.proj
  short := s.short

/-! Refinement: pull back a presentation along an arrow from a Plate.
The projection of this pullback onto the Plate will stay epic. -/

variable (a : P.Plate) (f : ∀ i, a.src i ⟶ₒ X i)

@[implicit_reducible]
def pull : P.Plate := P.plate (s.res.ui_pull a.fin f P.stable a.ui)

def fst : ∀ i, (s.pull a f).src i ⟶ₒ a.src i :=
  fun i => (s.res.pullFst a.fin f i).obj

def snd : ∀ i, (s.pull a f).src i ⟶ₒ s.d.src i :=
  fun i => (s.res.pullSnd a.fin f i).obj

def incl : ∀ i, s.k.src i ⟶ₒ (s.pull a f).src i :=
  fun i => (s.res.pullInc a.fin f i).obj

theorem comm (i : ι) : f i ∘ₒ s.fst a f i = s.proj i ∘ₒ s.snd a f i :=
  s.res.pull_comm a.fin f i

variable [P.Priced]

theorem pull_short :
    (s.k.map _ (s.incl a f)).Short ((s.pull a f).map a (s.fst a f)) :=
  s.k.map_short _ a (s.res.pull_short a.fin f)

theorem refine_plate :
    ∃ (b : P.Plate) (p : ∀ i, b.src i ⟶ₒ a.src i) (g : ∀ i, b.src i ⟶ₒ s.d.src i),
      Surjective (b.map a p) ∧ ∀ i, f i ∘ₒ p i = s.proj i ∘ₒ g i :=
  ⟨_, s.fst a f, s.snd a f, (s.pull_short a f).surjective, s.comm a f⟩

theorem map_injective : Injective (s.k.map s.d s.inc) :=
  s.k.map_injective s.d fun i => (s.short i).injective

end Pres

variable [P.Priced]

/-- Effective target specified by maps out of Plates. -/
structure Shadow (X : ∀ i, (A i).C.Obj) (x : B.C.Obj) where
  probe (a : P.Plate) : (∀ i, a.src i ⟶ₒ X i) → (a.dst ⟶ₒ x)
  natural (a b : P.Plate) (g : ∀ i, b.src i ⟶ₒ X i) (f : ∀ i, a.src i ⟶ₒ b.src i) :
    probe b g ∘ₒ a.map b f = probe a (fun i => g i ∘ₒ f i)
  effective : ∃ s : P.Pres X, (s.k.map s.d s.inc).RExact (probe s.d s.proj)

variable {P}

@[implicit_reducible]
def Plate.shadow (a : P.Plate) : P.Shadow a.src a.dst where
  probe b f := b.map a f
  natural b c g f := (b.map_comp c a g f).symm
  effective := by
    let s := P.pres (Resolution.ofUI P.stable a.ui)
    exact ⟨s, (s.k.map_short s.d a s.short).rexact⟩

namespace Pres

/-! Construct a Shadow for the transported cokernel.

For the probe f, pull back s, pass the two arrows of this pullback and
obtain the value by descending across the epimorphism. It satisfies a
commutative square for any lifting to s of the composite of f with any
arrow between Plates; in particular this implies naturality. -/

variable (s : P.Pres X) {q : s.d.dst ⟶ₒ x}
  (h : (s.k.map s.d s.inc).RExact q)
variable (a : P.Plate) (f : ∀ i, a.src i ⟶ₒ X i)

def eval (h : (s.k.map s.d s.inc).RExact q) (a : P.Plate)
    (f : ∀ i, a.src i ⟶ₒ X i) : a.dst ⟶ₒ x :=
  (s.pull_short a f).rexact.desc (q ∘ₒ (s.pull a f).map s.d (s.snd a f)) <| by
    rw [Hom.assoc, ← Plate.map_comp]
    exact h.exact.comp_zero

theorem eval_fst :
    s.eval h a f ∘ₒ (s.pull a f).map a (s.fst a f) =
      q ∘ₒ (s.pull a f).map s.d (s.snd a f) :=
  (s.pull_short a f).rexact.desc_comp _ _

theorem eval_lift (b : P.Plate)
    (p : ∀ i, b.src i ⟶ₒ a.src i) (g : ∀ i, b.src i ⟶ₒ s.d.src i)
    (e : ∀ i, f i ∘ₒ p i = s.proj i ∘ₒ g i) :
    s.eval h a f ∘ₒ b.map a p = q ∘ₒ b.map s.d g := by
  let t : ∀ i, b.src i ⟶ₒ (s.pull a f).src i :=
    fun i => (s.res.liftPull a.fin f i
      ((b.fin i).ofObj _ (p i)) ((b.fin i).ofObj _ (g i)) (e i)).obj
  have m := congrArg (fun u => u ∘ₒ b.map (s.pull a f) t) (s.eval_fst h a f)
  rw [Hom.assoc, Hom.assoc, ← Plate.map_comp, ← Plate.map_comp] at m
  exact m

theorem eval_proj : s.eval h s.d s.proj = q := by
  have m := s.eval_lift h s.d s.proj s.d
    (fun i => (s.d.src i).id) (fun i => (s.d.src i).id) (fun i => rfl)
  rwa [Plate.map_id, Hom.comp_id, Hom.comp_id] at m

def shadow (h : (s.k.map s.d s.inc).RExact q) : P.Shadow X x where
  probe := s.eval h
  natural a b g f := by
    obtain ⟨c,p,r,hp,hr⟩ := s.refine_plate a (fun i => g i ∘ₒ f i)
    apply (Hom.cancel_right hp).mp
    rw [Hom.assoc, ← Plate.map_comp, s.eval_lift h _ _ c p r hr]
    exact s.eval_lift h _ _ c _ r hr
  effective := ⟨s, by rwa [s.eval_proj h]⟩

theorem has_shadow :
    ∃ x, ∃ l : P.Shadow X x, (s.k.map s.d s.inc).RExact (l.probe s.d s.proj) := by
  have h := (s.k.map s.d s.inc).rexact_range
  refine ⟨_, s.shadow h, ?_⟩
  change Hom.RExact _ (s.eval h _ _)
  rwa [s.eval_proj]

end Pres

namespace Shadow

variable (l : P.Shadow X x) (m : P.Shadow Y y) (n : P.Shadow Z z)

include l in
theorem controlled : Controlled u X := l.effective.choose.res.controlled

theorem probe_zero (a : P.Plate) : l.probe a (fun _ => 0) = 0 := by
  have e := l.natural a a (fun _ => 0) (fun _ => 0)
  rw [Plate.map_zero, Hom.comp_zero] at e
  exact e.symm

theorem probe_add (a : P.Plate) (f g : ∀ i, a.src i ⟶ₒ X i) :
    l.probe a (fun i => f i + g i) = l.probe a f + l.probe a g := by
  let b := a.prod a
  let j : ∀ i, a.src i ⟶ₒ b.src i := fun i => (a.src i).inl _
  let k : ∀ i, a.src i ⟶ₒ b.src i := fun i => (a.src i).inr _
  let r : ∀ i, b.src i ⟶ₒ X i := fun i =>
    f i ∘ₒ (a.src i).fst _ + g i ∘ₒ (a.src i).snd _
  have hf (i : ι) : r i ∘ₒ j i = f i := Hom.ext fun x => by
    change f i x + g i 0 = _
    rw [map_zero, add_zero]
  have hg (i : ι) : r i ∘ₒ k i = g i := Hom.ext fun x => by
    change f i 0 + g i x = _
    rw [map_zero, zero_add]
  rw [← funext hf, ← funext hg]
  dsimp only
  simp only [← Hom.comp_add]
  rw [← l.natural a b r, Plate.map_add, Hom.comp_add, l.natural, l.natural]

theorem hom_ext {r s : x ⟶ₒ y}
    (h : ∀ a f, r ∘ₒ l.probe a f = s ∘ₒ l.probe a f) : r = s := by
  obtain ⟨_,h'⟩ := l.effective
  exact (Hom.cancel_right h'.surjective).mp (h _ _)

/-- Descent of maps, characterized by naturality with respect to probes. -/
theorem descent (f : ∀ i, X i ⟶ₒ Y i) :
    ∃ r : x ⟶ₒ y, ∀ a g, r ∘ₒ l.probe a g = m.probe a (fun i => f i ∘ₒ g i) := by
  obtain ⟨s,h⟩ := l.effective
  have e0 : m.probe s.d (fun i => f i ∘ₒ s.proj i) ∘ₒ s.k.map s.d s.inc = 0 := by
    rw [m.natural]
    simp only [Hom.assoc, fun i => (s.short i).exact.comp_zero, Hom.comp_zero, probe_zero]
  refine ⟨h.desc _ e0, fun a g => ?_⟩
  obtain ⟨b,p,k,hp,hk⟩ := s.refine_plate a g
  apply (Hom.cancel_right hp).mp
  rw [Hom.assoc, l.natural, funext hk, ← l.natural b s.d, ← Hom.assoc, h.desc_comp,
    m.natural, m.natural]
  simp only [Hom.assoc, hk]

def map (f : ∀ i, X i ⟶ₒ Y i) : x ⟶ₒ y := (l.descent m f).choose

theorem map_probe (f : ∀ i, X i ⟶ₒ Y i) (a : P.Plate) (g : ∀ i, a.src i ⟶ₒ X i) :
    l.map m f ∘ₒ l.probe a g = m.probe a (fun i => f i ∘ₒ g i) :=
  (l.descent m f).choose_spec a g

theorem map_id : l.map l (fun i => (X i).id) = x.id := by
  apply l.hom_ext
  intro a f
  rw [map_probe]
  rfl

theorem map_comp (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    l.map n (fun i => g i ∘ₒ f i) = m.map n g ∘ₒ l.map m f := by
  apply l.hom_ext
  intro a k
  rw [Hom.assoc, map_probe, map_probe, map_probe]
  rfl

theorem map_add (f g : ∀ i, X i ⟶ₒ Y i) :
    l.map m (fun i => f i + g i) = l.map m f + l.map m g := by
  apply l.hom_ext
  intro a k
  rw [Hom.add_comp, map_probe, map_probe, map_probe]
  simp only [Hom.add_comp, probe_add]

def compare (l' : P.Shadow X y) : x ≅ₒ y :=
  ⟨l.map l' (fun i => (X i).id), by
    have s : l'.map l (fun i => (X i).id) ∘ₒ l.map l' (fun i => (X i).id) = x.id := by
      rw [← map_comp]
      exact l.map_id
    have t : l.map l' (fun i => (X i).id) ∘ₒ l'.map l (fun i => (X i).id) = y.id := by
      rw [← map_comp]
      exact l'.map_id
    have h : Function.LeftInverse (l'.map l (fun i => (X i).id)) (l.map l' (fun i => (X i).id)) :=
      DFunLike.congr_fun s
    exact ⟨h.injective, fun a => ⟨_, DFunLike.congr_fun t a⟩⟩⟩

theorem probe_eq_map (a : P.Plate) (f : ∀ i, a.src i ⟶ₒ X i) :
    l.probe a f = a.shadow.map l f := by
  have h := a.shadow.map_probe l f a (fun i => (a.src i).id)
  change _ ∘ₒ a.map a _ = _ at h
  rw [Plate.map_id, Hom.comp_id] at h
  exact h.symm

/-- Every presentation serves. -/
theorem rexact (s : P.Pres X) : (s.k.map s.d s.inc).RExact (l.probe s.d s.proj) := by
  obtain ⟨_, l', h⟩ := s.has_shadow
  have e : (l'.compare l).hom ∘ₒ l'.probe s.d s.proj = l.probe s.d s.proj :=
    l'.map_probe l (fun i => (X i).id) _ _
  rw [← e]
  exact h.postcomp (l'.compare l).bijective

end Shadow

variable (P)

/-- Interface: additive transport with links for passing pairs, respecting
presentation cokernels. -/
structure Frame where
  C : Stage.Transport (fun i => (A i).C) B.C
  adm {X : _} : C.adm X ↔ Controlled u X
  link (a : P.Plate) : C.Link a.src a.dst
  rel (a b : P.Plate) (f : ∀ i, a.src i ⟶ₒ b.src i) :
    (link a).relHom (link b) f (a.map b f)
  pres_rexact {X : _} {x : _} (l : C.Link X x) (s : P.Pres X) :
    (s.k.map s.d s.inc).RExact ((link s.d).map l s.proj)

theorem has_shadow (h : Controlled u X) : ∃ x, Nonempty (P.Shadow X x) := by
  obtain ⟨s⟩ := P.has_pres h
  obtain ⟨x,l,_⟩ := s.has_shadow
  exact ⟨x,⟨l⟩⟩

private def standard (h : Controlled u X) : P.Shadow X (P.has_shadow h).choose :=
  (P.has_shadow h).choose_spec.some

@[implicit_reducible]
private def stage : Stage.Transport (fun i => (A i).C) B.C where
  adm := Controlled u
  adm_prod := P.stable.controlled_prod
  adm_zero {X} h := by
    let a : ∀ i, (A i).Bundle :=
      fun i => .mkObj _ (X i) (TF.of_subsingleton (h i))
    exact P.stable.controlled (X := a) (P.stable.zero h)
  adm_iso := Controlled.iso
  obj h := (P.has_shadow h).choose
  map h k := (standard P h).map (standard P k)
  map_id h := (standard P h).map_id
  map_add h k := (standard P h).map_add (standard P k)
  map_comp h k d := (standard P h).map_comp (standard P k) (standard P d)

namespace Shadow
variable {P} (l : P.Shadow X x) (m : P.Shadow Y y)

private def link : (stage P).Link X x :=
  ⟨l.controlled, (standard P l.controlled).compare l⟩

private theorem rel_map (f : ∀ i, X i ⟶ₒ Y i) :
    l.link.relHom m.link f (l.map m f) := by
  let l₀ := standard P l.controlled
  let m₀ := standard P m.controlled
  rw [Stage.Transport.Link.relHom_iff]
  change m₀.map m (fun i => (Y i).id) ∘ₒ l₀.map m₀ f =
    l.map m f ∘ₒ l₀.map l (fun i => (X i).id)
  rw [← map_comp, ← map_comp]
  rfl

private theorem rel_probe (a : P.Plate) (f : ∀ i, a.src i ⟶ₒ X i) :
    a.shadow.link.relHom l.link f (l.probe a f) := by
  rw [probe_eq_map]
  exact a.shadow.rel_map l f

end Shadow

theorem has_frame : Nonempty P.Frame := by
  refine ⟨⟨stage P, .rfl, fun a => a.shadow.link, fun a b f => b.shadow.rel_probe a f,
    fun {X x} l s => ?_⟩⟩
  obtain ⟨y,⟨m⟩⟩ := P.has_shadow s.res.controlled
  have e := (m.link.rel_change l).hom.comp (m.rel_probe _ s.proj)
  have e' : _ = s.d.shadow.link.map l s.proj := e.eq.symm
  rw [← e']
  exact (m.rexact s).postcomp (m.link.change l).bijective

end OAI.NumberTheory.BSD.AC.Transport.Proto
