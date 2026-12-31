module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Solvent
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Push
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Platform

/-!
# Frame geometry for D eras
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}


namespace Rise.RawD

variable (rd : x.RawD s r) (v : t.Valid)

omit [VelocityKit] in
lemma row {J : Type} (π : J → I) (rd : x.RawD s r) :
    (x.pre π).RawD s (fun j => r (π j)) :=
  fun j => rd (π j)

omit [VelocityKit] in
lemma rerun (U : UFrame I) (f : Face) (H : I → ℝ)
    {J : Type} (π : J → I) (V : UFrame J) :
    (rd.hedge v U f H).Retake π ((rd.row π).hedge v V f (H ∘ π)) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

omit [VelocityKit] in
lemma reprise {J : Type} (f : Face) (H : I → ℝ)
    {V : UFrame J} (π : V.Reindex U) :
    (rd.hedge v U f H).Reprise π ((rd.row π).hedge v V f (H ∘ π)) :=
  ⟨rd.rerun v U f H π V,π.tendsto'⟩

omit [VelocityKit] in
lemma sheds (U : UFrame I) {H K : I → ℝ}
    (lo : ∀ i, Cloud.normalize (K i) ≤ Cloud.normalize (H i)) :
    (rd.guard v H).Narrower (rd.guard v K) U where
  accepts := .of_forall fun i _ _ _ _ => t.ink_res _ _ _ (lo i) _

end Rise.RawD

namespace Rise
variable {d d' : Deck U} {r' : x.Forms t}

omit [QLinear B.N] in
lemma Status.rawRoster (h : x.Status t f d r) :
    Roster.Decks r.tray d f :=
  ⟨h.valid,h.nonempty,h.covers,.of_forall h.tray⟩

namespace RawD
variable (rd : x.RawD s r) (rd' : x.RawD s r') (v : t.Valid)

abbrev climbs (U : UFrame I) (f : Face) (H : I → ℝ) :=
  (rd.hedge v U f H).Includes (M := x.engine s r)
    (R := (x.engine s r').R) (rd'.hedge v U f H)
abbrev likes (U : UFrame I) (f : Face) (H : I → ℝ) :=
  (rd.hedge v U f H).Like (M := x.engine s r)
    (R := (x.engine s r').R) (rd'.hedge v U f H)
abbrev retains (U : UFrame I) (f : Face) (H : I → ℝ) :=
  (rd.hedge v U f H).Retains (M := x.engine s r)
    (R := (x.engine s r').R) (rd'.hedge v U f H)

lemma retains_of_cofinal {H}
    (h : x.Status t f d r) (h' : x.Status t f d' r')
    (sub : d ⊆ d')
    (co : ∃ a ∈ d, ∀ b ∈ d', b.tempo ≤ a.tempo)
    (like : rd.likes rd' v U f H) :
    rd.retains rd' v U f H where
  toLike := like
  lane := ⟨_,h.rawRoster.leading_sub h'.rawRoster sub co,
    h.rawRoster.leading.2.mono fun _ hi => hi.has.1⟩

end RawD
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

end
end

/-!
# Arrow selected by seed motion

When a map of seed graphs can be given conditionally, pick the
corresponding direct scene arrow if possible, with irrelevant
fallback. Ray says the condition holds and the arrow really is Direct.

The syntactic arrow and condition together should be independent
of any eligibility witnesses — in particular which decks or
schedules were used.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications Lab _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}

structure Pointer (A B : Scene L) where
  cond : Prop
  seed : cond → A.seed.Map B.seed

variable {A B : Scene L}

namespace Pointer
variable (u : Pointer A B)

def ray : Away A B :=
  Classical.epsilon fun f => ∃ h, Direct A B (u.seed h) f

structure Ray : Prop where
  ok : u.cond
  direct : Direct A B (u.seed ok) u.ray

lemma Ray.of {f} (h : u.cond) (p : Direct A B (u.seed h) f) :
    u.Ray :=
  let ⟨i,q⟩ := Classical.epsilon_spec
    (p := fun f => ∃ h, Direct A B (u.seed h) f) ⟨_,_,p⟩
  ⟨i,q⟩

lemma Ray.fare {u : Pointer A B} (r : u.Ray) :
    Fare (center A) (center B) u.ray :=
  r.direct.toPassport

end Pointer

lemma Direct.congr_pre {g k f} (p : Direct A B g f)
    (h : (gens B).pre g = (gens B).pre k) :
    Direct A B k f :=
  p.of_iso (eqToIso h)

variable [SealLaw]

lemma Direct.ext_arrow {g f f'} (p : Direct A B g f)
    (q : Direct A B g f') (a : Trim A) (b : Trim B) : f = f' :=
  (strict_iff.mpr p).unique (strict_iff.mpr q) a b (Scene.dense_id a.ready _)


lemma Pointer.ray_eq (u : Pointer A B) {f} (h : u.cond)
    (p : Direct A B (u.seed h) f) (a : Trim A) (b : Trim B) :
    u.ray = f :=
  (Ray.of u h p).direct.ext_arrow p a b

namespace Pointer.Ray

variable {C D : Scene L} {p : Pointer A B} {q : Pointer B C}
variable {p' : Pointer A D} {q' : Pointer D C}

lemma chain_pre (a : p.Ray) (b : q.Ray) (src : Trim A) (tgt : Trim C)
    (r : Pointer A C) (h : r.cond)
    (e : (gens C).pre ((p.seed a.ok).comp (q.seed b.ok)) = (gens C).pre (r.seed h)) :
    p.ray ≫ q.ray = r.ray :=
  (r.ray_eq h ((a.direct.trans b.direct).congr_pre e) src tgt).symm

lemma chain (a : p.Ray) (b : q.Ray) (src : Trim A) (tgt : Trim C)
    (r : Pointer A C) (h : r.cond)
    (e : (p.seed a.ok).comp (q.seed b.ok) = r.seed h) :
    p.ray ≫ q.ray = r.ray :=
  a.chain_pre b src tgt r h (congrArg _ e)

lemma square_pre (a : p.Ray) (b : q.Ray) (c : p'.Ray) (d : q'.Ray)
    (src : Trim A) (tgt : Trim C)
    (e : (gens C).pre ((p.seed a.ok).comp (q.seed b.ok)) =
      (gens C).pre ((p'.seed c.ok).comp (q'.seed d.ok))) :
    p.ray ≫ q.ray = p'.ray ≫ q'.ray :=
  ((a.direct.trans b.direct).congr_pre e).ext_arrow (c.direct.trans d.direct) src tgt

lemma square (a : p.Ray) (b : q.Ray) (c : p'.Ray) (d : q'.Ray)
    (src : Trim A) (tgt : Trim C)
    (e : (p.seed a.ok).comp (q.seed b.ok) = (p'.seed c.ok).comp (q'.seed d.ok)) :
    p.ray ≫ q.ray = p'.ray ≫ q'.ray :=
  a.square_pre b c d src tgt (congrArg _ e)

end Pointer.Ray

lemma Pointer.ray_id (p : Pointer A A) (a : Trim A) (h : p.cond)
    (e : p.seed h = .id _) : p.ray = 𝟙 _ :=
  p.ray_eq h (e.symm ▸ Direct.refl _) a a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

end
end

/-!
# D platform incursions: bare
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}


namespace Rise.RawD

variable {r' : x.Forms t}
variable (rd : x.RawD s r) (rd' : x.RawD s r') (v : t.Valid)
variable (U : UFrame I) (f : Face) (H K : I → ℝ)

/-- The bare D scene, at arbitrary guard height. -/
abbrev station (p : x.Reads) :=
  (rd.platform v U f H p).full.scene f.cone

/-- Deck change. -/
@[instance_reducible]
def climbPtr (p : x.Reads) : Pointer
    (rd.station v U f H p) (rd'.station v U f H p) where
  cond := rd.climbs rd' v U f H
  seed h := h.seeds _

/-- Deck change arrow. -/
abbrev climb (p : x.Reads) :=
  (rd.climbPtr rd' v U f H p).ray

/-- Guard width reduction. -/
@[instance_reducible]
def drainPtr (p : x.Reads) : Pointer
    (rd.station v U f H p) (rd.station v U f K p) where
  cond := (rd.guard v H).Narrower (rd.guard v K) U
  seed h := (Hedge.widen (H := rd.hedge v U f K) h).box (.id _)

/-- Guard width reduction arrow. -/
abbrev drain (p : x.Reads) :=
  (rd.drainPtr v U f H K p).ray

variable {U}
variable {J : Type} {V : UFrame J}

/-- Rerun. The target literally reuses the indicated year and read. The
read policy needn't be syntactically repeated, e.g. a slot policy with
a different ordering. -/
@[instance_reducible]
def retracePtr (π : V.Reindex U) (p : x.Reads) (q : (x.pre π).Reads) :
    Pointer (rd.station v U f H p)
      ((rd.row π).station v V f (H ∘ π) q) where
  cond := True
  seed _ := (rd.reprise v f H π).seeds _

/-- Rerun arrow. -/
abbrev retrace (π : V.Reindex U) (p : x.Reads) (q : (x.pre π).Reads) :=
  (rd.retracePtr v f H π p q).ray

end Rise.RawD
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
