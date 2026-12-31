module

public import OAI.NumberTheory.Langlands.Junction
public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.WireSys.Continuity

/-!
# Cabin bookkeeping

Often an active junction between two stations is given on slightly
different wire systems: e.g., viewing a cloud on a fixed aperture,
or making width or angle adjustments off an eventual set. Here we
lift such junctions, and their control of storage regions, back along
eventual isomorphisms.

`Cabin` summarizes a laboratory at a single view; `Gust` is a
junction. The forward map into an alternate laboratory on the same
wires is called a `Gauge`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
open Filter WireSys
open scoped Ac

structure Cabin (K : Ac.{0}) [Tensor K] (R : Type) where
  sys : WireSys K
  Holds {X} : R → sys.pred X → Prop

variable {K L : Ac.{0}} [Tensor K] [Tensor L] {R I : Type}

@[instance_reducible]
def Cabin.pull (A : Cabin K R) (F : TFun L K) : Cabin L R :=
  ⟨A.sys.pull F, A.Holds⟩

/-- Comparison map; useful over a filter with laws merely eventual. -/
structure Gauge (A B : Cabin K R) where
  send {X} : A.sys.pred X → B.sys.pred X

namespace Gauge

variable {A B C : Cabin K R}

def id (A : Cabin K R) : Gauge A A := ⟨fun x => x⟩

def thenMap (e : Gauge A B) (f : Gauge B C) : Gauge A C :=
  ⟨fun x => f.send (e.send x)⟩

def pull (e : Gauge A B) (F : TFun L K) :
    Gauge (A.pull F) (B.pull F) := ⟨e.send⟩

structure Good (g : Gauge A B) : Prop where
  embeddable : ∃ e : A.sys.Emb B.sys, ∀ {X} (p : A.sys.pred X), g.send p = e p
  surj {X} : Function.Surjective (@g.send X)
  holds {X} (r) (p : A.sys.pred X) : B.Holds r (g.send p) ↔ A.Holds r p

def ofEmb (g : A.sys.Emb B.sys) : Gauge A B := ⟨g.app⟩

theorem good_ofEmb (g : A.sys.Emb B.sys)
    (s : ∀ X, Function.Surjective (g.app (X := X)))
    (h : ∀ {X} (r) (p : A.sys.pred X), B.Holds r (g p) ↔ A.Holds r p) :
    (ofEmb g).Good := ⟨⟨g, fun _ => rfl⟩, s _, h⟩

theorem good_id (A : Cabin K R) : (id A).Good :=
  good_ofEmb (A := A) (B := A) (.id _) (fun _ => Function.surjective_id) fun _ _ => .rfl

variable {g : Gauge A B}

namespace Good

theorem thenMap {f : Gauge B C} (hg : g.Good) (hf : f.Good) : (g.thenMap f).Good where
  embeddable := by
    obtain ⟨e,he⟩ := hg.embeddable
    obtain ⟨d,hd⟩ := hf.embeddable
    exact ⟨d.comp e, fun p => (hd _).trans (congrArg d.app (he p))⟩
  surj := hf.surj.comp hg.surj
  holds _ _ := (hf.holds ..).trans (hg.holds ..)

theorem pull (hg : g.Good) (F : TFun L K) : (g.pull F).Good where
  embeddable := by
    obtain ⟨e,he⟩ := hg.embeddable
    exact ⟨e.pull F,fun p => he p⟩
  surj := hg.surj
  holds r p := hg.holds r p

def emb (hg : g.Good) : A.sys.Emb B.sys where
  app := g.send
  app_top := by obtain ⟨_,h⟩ := hg.embeddable; simp [h]
  app_bot := by obtain ⟨_,h⟩ := hg.embeddable; simp [h]
  app_sup p q := by obtain ⟨_,h⟩ := hg.embeddable; simp [h]
  app_inf p q := by obtain ⟨_,h⟩ := hg.embeddable; simp [h]
  app_map f p := by obtain ⟨_,h⟩ := hg.embeddable; simp [h]
  app_pre f p := by obtain ⟨_,h⟩ := hg.embeddable; simp [h]
  app_cyl y _ p := by obtain ⟨_,h⟩ := hg.embeddable; simp [h]
  rk_app p := by obtain ⟨_,h⟩ := hg.embeddable; simp [h]

theorem complete (hg : g.Good) [A.sys.Complete] : B.sys.Complete := by
  constructor
  intro X
  have hi := hg.emb.isometry (X := X)
  let e : A.sys.pred X ≃ᵢ B.sys.pred X :=
    ⟨Equiv.ofBijective _ ⟨hi.injective,hg.surj⟩,hi⟩
  exact e.completeSpace_iff.mp inferInstance

end Good

variable {M : Ac.{0}} [Tensor M]
variable (A) (F : TFun M L) (G : TFun L K)

/-- Reassociate pullback. -/
def unpack : Gauge (A.pull (F.seq G)) ((A.pull G).pull F) :=
  ⟨fun p => p⟩

theorem good_unpack : (unpack A F G).Good where
  surj := Function.surjective_id
  holds _ _ := .rfl
  embeddable := by
    refine ⟨⟨RawPP.Hom.id _, ?_,fun _ => rfl⟩,fun _ => rfl⟩
    intro Y X p
    change A.sys.map ((G.mul _ _).hom ≫ₐ G.map (F.mul _ _).hom) (A.sys.ten.cyl _ p) =
      A.sys.map _ (A.sys.map _ _)
    exact A.sys.map_seq _ _ _

end Gauge

/-- Junction with Cabin types attached. -/
structure Gust (A : Cabin K R) {S : I → Type} (D : ∀ i, Cabin K (S i)) where
  j : A.sys.Junction (fun i => (D i).sys)

namespace Gust

variable {A B : Cabin K R} {S : I → Type}
  {D E : ∀ i, Cabin K (S i)}

abbrev rel (v : Gust A D) {X} := @v.j.rel X
abbrev Valid (v : Gust A D) (U : UFrame I) := v.j.Valid U

def Guards (v : Gust A D) (U : UFrame I) (r : R) (s : ∀ i, S i) : Prop :=
  ∀ {X} (p : A.sys.pred X), A.Holds r p →
    ∃ q, v.rel p q ∧ ∀ᶠ i in U.f, (D i).Holds (s i) (q i)

@[instance_reducible]
def castWith (v : Gust B E) (a : Gauge A B) (d : ∀ i, Gauge (D i) (E i)) : Gust A D :=
  ⟨⟨fun p q => v.rel (a.send p) (fun i => (d i).send (q i))⟩⟩

variable {U : UFrame I} {v : Gust B E} {a : Gauge A B} {d : ∀ i, Gauge (D i) (E i)}
  (h : v.Valid U) (ha : a.Good) (hd : ∀ᶠ i in U.f, (d i).Good)

include hd in
theorem lifts_eventually {X} (q : ∀ i, (E i).sys.pred X) :
    ∃ p : ∀ i, (D i).sys.pred X, ∀ᶠ i in U.f, q i = (d i).send (p i) := by
  classical
  exact ⟨fun i => Classical.epsilon (q i = (d i).send ·), hd.mono fun i hi =>
    Classical.epsilon_spec (by obtain ⟨p,e⟩ := hi.surj (q i); exact ⟨p,e.symm⟩)⟩

include h ha hd

omit ha in
private theorem castWith_rel {X} {p : A.sys.pred X} {q} {p' q'}
    (hh : v.rel p' q') (hp : a.send p = p')
    (hq : ∀ i, (d i).Good → (d i).send (q i) = q' i) :
    (v.castWith a d).rel p q := by
  subst p'; exact h.congr hh (hd.mono fun i hi => (hq i hi).symm)

theorem valid_castWith : (v.castWith a d).Valid U where
  lifts p := by
    obtain ⟨q,hq⟩ := h.lifts (a.send p)
    obtain ⟨p',he⟩ := lifts_eventually hd q
    exact ⟨p',h.congr hq he⟩
  top :=
    castWith_rel h hd (h.top) (ha.emb.app_top) (fun _ g => g.emb.app_top)
  bot :=
    castWith_rel h hd (h.bot) (ha.emb.app_bot) (fun _ g => g.emb.app_bot)
  sup h₁ h₂ :=
    castWith_rel h hd (h.sup h₁ h₂) (ha.emb.app_sup _ _) (fun _ g => g.emb.app_sup _ _)
  inf h₁ h₂ :=
    castWith_rel h hd (h.inf h₁ h₂) (ha.emb.app_inf _ _) (fun _ g => g.emb.app_inf _ _)
  map Y _ _ hp :=
    castWith_rel h hd (h.map Y hp) (ha.emb.app_map _ _) (fun _ g => g.emb.app_map _ _)
  pre Y _ _ hp :=
    castWith_rel h hd (h.pre Y hp) (ha.emb.app_pre _ _) (fun _ g => g.emb.app_pre _ _)
  cyl Y _ _ _ hp :=
    castWith_rel h hd (h.cyl Y hp) (ha.emb.app_cyl _ _) (fun _ g => g.emb.app_cyl _ _)
  rank {X p q} hh := by
    rw [← ha.emb.rk_app p]
    exact (h.rank hh).congr' (hd.mono fun i hi => hi.emb.rk_app (q i))
  close {X p x y} hh e :=
    h.close hh (e.congr' (hd.mono fun i hi => (hi.emb.isometry.dist_eq _ _).symm))

theorem guards_castWith {r s} (g : v.Guards U r s) :
    (v.castWith a d).Guards U r s := by
  intro X p hp
  obtain ⟨q,hq,hs⟩ := g _ ((ha.holds _ _).mpr hp)
  obtain ⟨p',he⟩ := lifts_eventually hd q
  refine ⟨p',h.congr hq he,?_⟩
  filter_upwards [hs,he,hd] with i hi ei gi
  exact (gi.holds _ _).mp (ei ▸ hi)

end Gust

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
