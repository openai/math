module

public import OAI.NumberTheory.BSD.C12.Diag.Sum
public import OAI.NumberTheory.BSD.C12.Diag.Laws
public import OAI.NumberTheory.BSD.C12.Diag.ZRow
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.C12.Diag.Tensor
import OAI.NumberTheory.BSD.Prob.Law.Weak
import OAI.NumberTheory.BSD.C08.Recover.Graph

/-!
# Flattening diagrams

Given a `Screen.Sum`, a limit of representatives at every
rotation (the data of a `Link`) yields a representative on
the composite screen. Compatibility includes witnesses and arrows.

Namespace `OAI.NumberTheory.BSD.Deck.Screen.Sum`. For `S : Sum u s`,
`r : ∀ i, (s i).Rep f (X i)`, `x : S.B.G.Obj`, `l : S.Link r x`:

* `l.fiber : S.outer.G.Link X x`
* `l.rep : S.screen.Rep f x`
* `l.link z : S.outer.Link (fun i => (r i).bundle (z.row i)) (l.rep.bundle z)`,
  fiber link definitionally `l.fiber`.
* `l.valid`: shifts pointwise.
* `l.witness`: witness from Valid rows witnessing, outer recovery at one.
* `l.good`: Good from related family Good.
* `l.prod`, `l.tens`, `pi`, `l.rebase`, `l.relink`, `l.rotate`.
* `S.imageLink r h g` constructs Link over prescribed fiber link.
  Needs UI at all rotations. `S.ui` reduces this to UI at one (if Valid);
  `S.adm_fiber` gives admissibility.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} {D : Deck G} {f : Facet}
variable {I : Type} {J : I → Type} {u : Ultrafilter I}

section
variable [UFree u] {v : ∀ i, Ultrafilter (J i)}
variable {r : ∀ i, BareRate (v i)} {B : Sigma J → D.A.Bundle}

theorem Sync.of_rows {U : ∀ k, f.Param G → (B k).Cut}
    (h : ∀ i, D.Sync (r i) f (fun j => B ⟨i,j⟩) (fun j => U ⟨i,j⟩)) :
    D.Sync (BareRate.sum u r) f B U where
  code k z := (h k.1).code k.2 z
  tr k z y := (h k.1).tr k.2 z y
  clear hf k z := (h k.1).clear hf k.2 z
  bound hf := Eventually.of_forall fun i => (h i).bound hf
  bare := by
    choose V e hc ht hd using fun i => (h i).bare
    exact ⟨fun k => V k.1 k.2, fun k => e k.1 k.2, fun k => hc ..,
      Eventually.of_forall ht, fun k z => hd ..⟩

theorem SyncPose.of_rows {X : Sigma J → f.Param G → D.A.Bundle}
    {P : ∀ k z, (B k).Pose (X k z)}
    (h : ∀ i, D.SyncPose (r i) f (fun j => P ⟨i,j⟩)) :
    D.SyncPose (BareRate.sum u r) f P :=
  ⟨.of_rows fun i => (h i).lo, .of_rows fun i => (h i).hi⟩

end

namespace Screen

/-- Equality when everything but the links matches definitionally. -/
theorem Rep.congr_link {s : D.Screen I} {x : s.B.G.Obj} (r : s.Rep f x)
    {l : ∀ z : f.Zs I G, s.tr.Link (fun i => r.val i (z i)) (r.bundle z)}
    (h : ∀ z, (l z).fiber = (r.link z).fiber) :
    { r with link := l } = r := by
  have : l = r.link := funext fun z => AC.Transport.Link.ext_fiber (h z)
  cases this
  rfl

namespace Sum

variable {s : ∀ i, D.Screen (J i)}
variable {X Y : ∀ i, (s i).B.G.Obj}

/-- A limit of representatives at all rotations. -/
structure Link (S : Sum u s) (r : ∀ i, (s i).Rep f (X i)) (x : S.B.G.Obj) where
  fiber : S.outer.G.Link X x
  out : f.Zs (Sigma J) G → S.B.RawForm x
  has (z : f.Zs (Sigma J) G) :
    ∃ k : S.outer.Link (fun i => (r i).bundle (z.row i)) (out z).bundle,
      k.fiber = fiber

variable {S : Sum u s}
variable {r : ∀ i, (s i).Rep f (X i)} {t : ∀ i, (s i).Rep f (Y i)}
variable {x y : S.B.G.Obj}

namespace Link

variable (l : S.Link r x) (m : S.Link t y)
variable (z : f.Zs (Sigma J) G)

@[implicit_reducible]
def link : S.outer.Link (fun i => (r i).bundle (z.row i)) (l.out z).bundle :=
  (l.has z).choose.copy l.fiber (l.has z).choose_spec

@[simp] theorem link_fiber : (l.link z).fiber = l.fiber := rfl

/-- The corresponding representative in the flattened screen. -/
@[implicit_reducible] def rep : S.screen.Rep f x where
  amb k := (r k.1).amb k.2
  val k := (r k.1).val k.2
  base k := (r k.1).base k.2
  pose k := (r k.1).pose k.2
  out := l.out
  link z := S.flatten.link (fun i => (r i).link (z.row i)) (l.link z)
  sync :=
    letI := S.ufree
    .of_rows fun i => (r i).sync

theorem rep_out : l.rep.out z = l.out z := rfl

theorem rep_link_fiber : (l.rep.link z).fiber =
    S.flatten.G.link (fun i => ((r i).link (z.row i)).fiber) l.fiber := rfl

theorem valid {b : ∀ i, J i → ℝ} (h : ∀ i, (r i).Valid (b i)) :
    l.rep.Valid (fun k => b k.1 k.2) where
  shift hf k w := (h k.1).shift hf k.2 w

@[implicit_reducible]
def prod : S.Link (fun i => (r i).prod (t i)) (x ×ₒ y) where
  fiber := l.fiber.prod m.fiber
  out z := ((l.out z).bundle.prod (m.out z).bundle).raw
  has z := ⟨(l.link z).prod (m.link z), rfl⟩

theorem prod_fiber : (l.prod m).fiber = l.fiber.prod m.fiber := rfl

theorem prod_link : (l.prod m).link z = (l.link z).prod (m.link z) :=
  AC.Transport.Link.ext_fiber rfl

include l in
/-- Source generic family at rotation `z`. -/
abbrev family (k : Sigma J) : D.A.G.Obj :=
  (l.rep.val k (z k)).fiber

abbrev rowFiber (i : I) : (s i).tr.G.Link (fun j => l.family z ⟨i,j⟩) (X i) :=
  ((r i).link (z.row i)).fiber

theorem prod_rep : (l.prod m).rep = l.rep.prod m.rep :=
  (l.rep.prod m.rep).congr_link (l := (l.prod m).rep.link) fun z =>
    S.flatten.G.link_prod (X := l.family z) (X' := m.family z)
      (l.rowFiber z) l.fiber (m.rowFiber z) m.fiber

section
variable {α : Type} [Finite α] {X : α → ∀ i, (s i).B.G.Obj}
variable {r : ∀ a i, (s i).Rep f (X a i)} {x : α → S.B.G.Obj}
variable (l : ∀ a, S.Link (r a) (x a))

@[implicit_reducible]
def pi : S.Link (fun i => Rep.pi (fun a => r a i)) (S.B.G.pi x) where
  fiber := .pi fun a => (l a).fiber
  out z := (AC.Bundle.pi fun a => ((l a).out z).bundle).raw
  has z := ⟨.pi (fun a => (l a).link z), rfl⟩

theorem pi_fiber : (pi l).fiber = .pi (fun a => (l a).fiber) := rfl

theorem pi_link (z : f.Zs (Sigma J) G) : (pi l).link z = .pi (fun a => (l a).link z) :=
  AC.Transport.Link.ext_fiber rfl

theorem pi_rep : (pi l).rep = Rep.pi (fun a => (l a).rep) :=
  (Rep.pi fun a => (l a).rep).congr_link (l := (pi l).rep.link) fun z =>
    S.flatten.G.link_pi (X := fun a => (l a).family z)
      (fun a => (l a).rowFiber z) (fun a => (l a).fiber)

end

section
variable {e : ∀ i, X i ≅ₒ Y i} {b : x ≅ₒ y} {g : S.outer.G.Link Y y}
variable (h : l.fiber.relIso g e b)

/-- Simultaneous rebase. -/
@[implicit_reducible]
def rebase (h : l.fiber.relIso g e b) : S.Link (fun i => (r i).rebase (e i)) y where
  fiber := g
  out z := ((l.out z).bundle.transport b).raw
  has z := ⟨(l.link z).moveTo
    (fun i => ((r i).bundle (z.row i)).transportIso (e i))
    ((l.out z).bundle.transportIso b) g h, rfl⟩

theorem rebase_fiber : (l.rebase h).fiber = g := rfl

theorem rebase_rep : (l.rebase h).rep = l.rep.rebase b :=
  (l.rep.rebase b).congr_link (l := (l.rebase h).rep.link) fun z =>
    Transport.Link.eq_of_epi
      (S.flatten.G.relHom (f := fun k => (l.family z k).id)
        (fun i => ((l.rowFiber z i).rel_relink (e i)).hom) h.hom)
      ((l.rep.link z).fiber.rel_relink b).hom b.surjective

end

@[implicit_reducible]
def rotate : S.Link (fun i => (r i).rotate (z.row i)) x where
  fiber := l.fiber
  out w := l.out (z * w)
  has w := l.has (z * w)

theorem rotate_fiber : (l.rotate z).fiber = l.fiber := rfl

theorem rotate_link (w : f.Zs (Sigma J) G) :
    (l.rotate z).link w = l.link (z * w) := rfl

theorem rotate_rep : (l.rotate z).rep = l.rep.rotate z := rfl

@[implicit_reducible]
def relink (b : x ≅ₒ y) : S.Link r y where
  fiber := l.fiber.relink b
  out z := ((l.out z).bundle.transport b).raw
  has z := ⟨(l.link z).relink ((l.out z).bundle.transportIso b), rfl⟩

theorem relink_fiber (b : x ≅ₒ y) : (l.relink b).fiber = l.fiber.relink b := rfl

theorem relink_rep (b : x ≅ₒ y) : (l.relink b).rep = l.rep.rebase b :=
  (l.rep.rebase b).congr_link (l := (l.relink b).rep.link) fun z =>
    S.flatten.G.link_relink (X := l.family z) (l.rowFiber z) l.fiber b

@[implicit_reducible]
def tens : S.Link (fun i => (r i).tens (t i)) (x ⊗ₒ y) where
  fiber := l.fiber.tens m.fiber
  out z := ((l.out z).bundle.tens (m.out z).bundle).raw
  has z := ⟨(l.link z).tens (m.link z), rfl⟩

theorem tens_fiber : (l.tens m).fiber = l.fiber.tens m.fiber := rfl

theorem tens_link : (l.tens m).link z = (l.link z).tens (m.link z) :=
  AC.Transport.Link.ext_fiber rfl

theorem tens_rep : (l.tens m).rep = l.rep.tens m.rep :=
  (l.rep.tens m.rep).congr_link (l := (l.tens m).rep.link) fun z =>
    S.flatten.monoidal.link_tens (X := l.family z) (X' := m.family z)
      (l.rowFiber z) l.fiber (m.rowFiber z) m.fiber

section Witness
variable {U : ∀ i, (X i).Cut} {a : x.Cut} {c : ∀ i, (r i).Cuts}
variable (hw : ∀ i, (r i).Witnesses (U i) (c i))

include hw in
theorem witnesses_iff :
    l.rep.Witnesses a (fun k => c k.1 k.2) ↔ ∀ z, (l.link z).Recover U a := by
  let := S.ufree
  constructor
  · intro h z
    exact (S.flatten.recover_iff (fun i => (hw i).recovers (z.row i))).mp (h.recovers z)
  · intro h
    exact ⟨Sync.of_rows (fun i => (hw i).sync), fun z =>
      S.flatten.recover (fun i => (hw i).recovers (z.row i)) (h z)⟩

theorem witness_all (h : ∀ i, (r i).Witness (U i)) (hr : ∀ z, (l.link z).Recover U a) :
    l.rep.Witness a := by
  choose c hc using h
  exact ((l.witnesses_iff hc).mpr hr).witness

variable [S.screen.Rules f] {b : ∀ i, J i → ℝ}

include hw in
theorem witnesses (hv : ∀ i, (r i).Valid (b i)) (hr : (l.link 1).Recover U a) :
    l.rep.Witnesses a (fun k => c k.1 k.2) :=
  letI := S.ufree
  Rules.witnesses_of_one (l.valid hv) (Sync.of_rows fun i => (hw i).sync)
    (fun z => S.flatten.G.relCut (fun i => (hw i).rel (z.row i)) hr.rel)
    (S.flatten.recover (fun i => (hw i).recovers 1) hr)

theorem witness (hv : ∀ i, (r i).Valid (b i))
    (h : ∀ i, (r i).Witness (U i)) (hr : (l.link 1).Recover U a) :
    l.rep.Witness a := by
  choose c hc using h
  exact (l.witnesses hc hv hr).witness

theorem recover (hv : ∀ i, (r i).Valid (b i))
    (h : ∀ i, (r i).Witness (U i)) (hr : (l.link 1).Recover U a) :
    ∀ z, (l.link z).Recover U a := by
  choose c hc using h
  exact (l.witnesses_iff hc).mp (l.witnesses hc hv hr)

end Witness

section Good
variable {g : ∀ i, X i ⟶ₒ Y i} {a : x ⟶ₒ y}

theorem good (h : ∀ i, (r i).Good (t i) (g i))
    (hg : l.fiber.relHom m.fiber g a) :
    l.rep.Good m.rep a := by
  rw [← hg.eq]
  constructor
  · intro z
    exact (AC.Bundle.form_integral ..).mpr
      ((l.link z).map_integral (m.link z) g (fun i => (h i).integral_bundle _))
  · rw [← prod_rep]
    apply witness_all _ (fun i => (h i).witness)
    intro z
    rw [prod_link]
    let L := l.link z
    let M := m.link z
    exact (L.recGraph_of_rel M
      (L.rel_map M (fun i => ((h i).integral_bundle (z.row i)).lift))).rec

theorem goodIso {e : ∀ i, X i ≅ₒ Y i} {b : x ≅ₒ y}
    (h : ∀ i, (r i).GoodIso (t i) (e i))
    (he : l.fiber.relIso m.fiber e b) :
    l.rep.GoodIso m.rep b where
  hom := l.good m (fun i => (h i).hom) he.hom
  inv := m.good l (fun i => (h i).inv) he.symm.hom

variable [∀ i, (s i).Rules f]

theorem good_eventually (h : ∀ᶠ i in (u : Filter I), (r i).Good (t i) (g i))
    (hg : l.fiber.relHom m.fiber g a) :
    l.rep.Good m.rep a := by
  classical
  let k (i) := if (r i).Good (t i) (g i) then g i else 0
  have eq := S.outer.limit.hom_eq hg (l.fiber.rel_map m.fiber k)
    (h.mono fun i hi => (ite_eq_left hi).symm)
  rw [eq]
  exact l.good m (fun i => by dsimp only [k]; split; exact ‹_›; exact .zero ..)
    (l.fiber.rel_map m.fiber k)

theorem goodIso_eventually {e : ∀ i, X i ≅ₒ Y i} {b : x ≅ₒ y}
    (h : ∀ᶠ i in (u : Filter I), (r i).GoodIso (t i) (e i))
    (he : l.fiber.relIso m.fiber e b) :
    l.rep.GoodIso m.rep b where
  hom := l.good_eventually m (h.mono fun _ hi => hi.hom) he.hom
  inv := m.good_eventually l (h.mono fun _ hi => hi.inv) he.symm.hom

theorem goodIso_change (k : S.Link r y) :
    l.rep.GoodIso k.rep (l.fiber.change k.fiber) :=
  l.goodIso k (fun _ => .refl _) (l.fiber.rel_change k.fiber)

end Good

end Link

variable (S r)

/-- Prescribe a generic link. -/
@[implicit_reducible]
def imageLink (h : ∀ z : f.Zs (Sigma J) G, AC.UI u (fun i => (r i).bundle (z.row i)))
    (g : S.outer.G.Link X x) : S.Link r x where
  fiber := g
  out z := (S.outer.image (h z) (S.outer.C.root (S.outer.adm_ui (h z))) g).raw
  has z := ⟨S.outer.imageLink (h z) _ g, rfl⟩

theorem adm_fiber (h : AC.UI u (fun i => (r i).bundle 1)) :
    S.outer.G.adm X :=
  S.outer.adm_fiber h

include S in
theorem ui [∀ i, (s i).Rules f] {b : ∀ i, J i → ℝ}
    (hv : ∀ i, (r i).Valid (b i)) (h : AC.UI u (fun i => (r i).bundle 1))
    (z : f.Zs (Sigma J) G) :
    AC.UI u (fun i => (r i).bundle (z.row i)) := by
  unfold AC.UI at h ⊢
  rw [funext fun i => (hv i).law (z.row i)]
  exact h.scale ((Z.continuous_freq.tendsto (z.lim S.screen.u)).comp
    (z.tendsto_row_lim u (fun i => (s i).u)))

section Plain
variable {C : ∀ i : I, J i → D.A.Bundle} {B : ∀ i, (s i).B.Bundle}
variable (l : ∀ i, (s i).tr.Link (C i) (B i)) (h : ∀ i j, (C i j).Neutral)
variable {b : S.B.Bundle} (m : S.outer.Link B b)

/-- Flatten a family of plain representatives. -/
@[implicit_reducible]
def plainLink (f : Facet) (l : ∀ i, (s i).tr.Link (C i) (B i)) (h : ∀ i j, (C i j).Neutral)
    (m : S.outer.Link B b) :
    S.Link (fun i => (s i).plain f (l i) (h i)) b.fiber where
  fiber := m.fiber
  out _ := b.raw
  has _ := ⟨m, rfl⟩

theorem plainLink_rep :
    (S.plainLink f l h m).rep = S.screen.plain f
      (S.flatten.link (X := fun k => C k.1 k.2) l m) (fun k => h k.1 k.2) :=
  (S.screen.plain f (S.flatten.link (X := fun k => C k.1 k.2) l m)
    (fun k => h k.1 k.2)).congr_link (l := (S.plainLink f l h m).rep.link) (fun _ => rfl)

end Plain

@[implicit_reducible]
def unitLink (f : Facet) : S.Link (fun i => (s i).unit f) S.B.G.unit :=
  S.plainLink f (fun i => (s i).tr.unit) (fun _ _ => D.A.neutral_unit) S.outer.unit

theorem unitLink_rep : (S.unitLink f).rep = S.screen.unit f :=
  (S.screen.unit f).congr_link (l := (S.unitLink f).rep.link) fun _ =>
    S.flatten.monoidal.link_unit

end Sum
end Screen
end OAI.NumberTheory.BSD.Deck
