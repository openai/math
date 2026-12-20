module

public import OAI.NumberTheory.BSD.C12.Diag.Screen
public import OAI.NumberTheory.BSD.C08.Ext.SyncProd
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.C06.Decor.Core
public import OAI.NumberTheory.BSD.C03.Form.Prod
import OAI.NumberTheory.BSD.C03.Form.LatProd

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD
namespace AC

/-- A bundle with prescribed generic fiber. As opposed to `Form`,
no quotient; in fact the passage to and from bundles is *definitional*. -/
structure RawForm (A : AC) (X : A.G.Obj) where
  obj : A.C.Obj
  link : A.η.Link obj X
  free : A.Free obj

variable {A : AC} {X : A.G.Obj}

@[implicit_reducible] def RawForm.bundle (L : A.RawForm X) : A.Bundle :=
  ⟨L.obj, X, L.link, L.free⟩

@[implicit_reducible] def Bundle.raw (B : A.Bundle) : A.RawForm B.fiber :=
  ⟨B.obj, B.link, B.free⟩

@[simp] theorem RawForm.bundle_raw (L : A.RawForm X) : L.bundle.raw = L := rfl
@[simp] theorem Bundle.raw_bundle (B : A.Bundle) : B.raw.bundle = B := rfl

end AC

namespace Deck.Screen

open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y : s.B.G.Obj}

/-- Diagram data for facet `f`.

`amb` is a neutral ambient bundle, `pose` a quotient-then-subobject presentation
of a `base` bundle there at every rotation, with synchronized (bare) endpoint
sequences. `val` is the **actual** bundle in each view, not to be confused
with `base` (same fiber). Build in presentations of the limit bundle at
every compact rotation sequence separately.
-/
structure Rep (s : D.Screen I) (f : Facet) (X : s.B.G.Obj) where
  amb : I → D.A.Bundle
  val : I → f.Param G → D.A.Bundle
  base (i : I) (z : f.Param G) : D.A.RawForm (val i z).fiber
  pose (i : I) (z : f.Param G) : (amb i).Pose (base i z).bundle
  out : f.Zs I G → s.B.RawForm X
  link (z : f.Zs I G) : s.tr.Link (fun i => val i (z i)) (out z).bundle
  sync : D.SyncPose s.rate f pose

namespace Rep
variable (r : s.Rep f X) (t : s.Rep f Y)

/-- The limit bundle in the diagram, at a compact sequence of parameters. -/
@[implicit_reducible] def bundle (z : f.Zs I G) : s.B.Bundle := (r.out z).bundle

def form (z : f.Zs I G) : s.B.Form X := (r.bundle z).form

/-- Vertical coherence between the two bundles: the actual bundle is the posed
interval with a shift applied. Horizontal: no constraint. -/
structure Valid (b : I → ℝ) : Prop where
  shift (h : f = .ver) (i : I) (z : f.Param G) :
    (r.val i z).form =
      D.v.shift (b i * (f.label z).freq) (r.base i z).bundle.form

theorem valid_hor (p : s.Rep .hor X) (b : I → ℝ) : p.Valid b :=
  ⟨by simp⟩

/-- Component cuts, including all parameters. -/
abbrev Cuts := ∀ (i : I) (z : f.Param G), (r.val i z).Cut

/-- A family of cuts witnesses a limit cut if synchronized and recovering
at every compact sequence. Crucially all these limit cuts are **the same**
in the presentations carried by `r`. -/
structure Witnesses (U : X.Cut) (c : r.Cuts) : Prop where
  sync : D.SyncPre s.rate f r.pose c
  recovers (z : f.Zs I G) : (r.link z).Recover (fun i => c i (z i)) U

def Witness (U : X.Cut) : Prop :=
  ∃ c, r.Witnesses U c

/-- Direct sum, with limit links given by direct sums. -/
@[implicit_reducible] def prod : s.Rep f (X ×ₒ Y) where
  amb i := r.amb i ×ᵦ t.amb i
  val i z := r.val i z ×ᵦ t.val i z
  base i z := ((r.base i z).bundle ×ᵦ (t.base i z).bundle).raw
  pose i z := (r.pose i z).prod (t.pose i z)
  out z := (r.bundle z ×ᵦ t.bundle z).raw
  link z := (r.link z).prod (t.link z)
  sync := r.sync.prod t.sync

theorem prod_bundle (z) : (r.prod t).bundle z = (r.bundle z ×ᵦ t.bundle z) := rfl

@[simp] theorem prod_form (z) : (r.prod t).form z = (r.form z).prod (t.form z) :=
  Bundle.prod_form ..

/-- Diagram map. -/
structure Good (g : X ⟶ₒ Y) : Prop where
  integral (z : f.Zs I G) : (r.form z).Integral (t.form z) g
  witness : (r.prod t).Witness g.graph

structure GoodIso (e : X ≅ₒ Y) : Prop where
  hom : r.Good t e.hom
  inv : t.Good r e.symm.hom

/-- Strict embedding. -/
structure Embeds (g : X ⟶ₒ Y) : Prop where
  good : r.Good t g
  form (z : f.Zs I G) : (r.form z).Embeds (t.form z) g

/-- Strict projection. -/
structure Projects (g : X ⟶ₒ Y) : Prop where
  good : r.Good t g
  form (z : f.Zs I G) : (r.form z).Projects (t.form z) g

/-- Transport along a change of generic fiber. -/
@[implicit_reducible] def rebase (e : X ≅ₒ Y) : s.Rep f Y where
  amb := r.amb
  val := r.val
  base := r.base
  pose := r.pose
  out z := ((r.bundle z).transport e).raw
  link z := (r.link z).relink ((r.bundle z).transportIso e)
  sync := r.sync

theorem rebase_bundle (e : X ≅ₒ Y) (z) :
    (r.rebase e).bundle z = (r.bundle z).transport e := rfl

@[simp] theorem rebase_form (e : X ≅ₒ Y) (z) :
    (r.rebase e).form z = (r.form z).transport e :=
  Bundle.transport_form (r.bundle z) e

section
variable {r t} {b : I → ℝ} {U : X.Cut}

theorem Valid.prod (hr : r.Valid b) (ht : t.Valid b) : (r.prod t).Valid b where
  shift h i z := by
    change (r.val i z ×ᵦ t.val i z).form =
      D.v.shift _ ((r.base i z).bundle ×ᵦ (t.base i z).bundle).form
    rw [Bundle.prod_form, Bundle.prod_form, D.v.shift_prod, hr.shift h, ht.shift h]

theorem Valid.rebase (hr : r.Valid b) (e : X ≅ₒ Y) :
    (r.rebase e).Valid b := ⟨hr.shift⟩

namespace Witnesses
variable {c : r.Cuts}

theorem witness (h : r.Witnesses U c) : r.Witness U := ⟨_, h⟩

theorem good (h : r.Witnesses U c) (i : I) (z : f.Param G) :
    (r.val i z).Good (c i z) :=
  (h.recovers (.const z)).all i

theorem rel (h : r.Witnesses U c) (z : f.Zs I G) :
    (r.link z).fiber.relCut (fun i => c i (z i)) U :=
  (h.recovers z).rel

theorem bundle_good (h : r.Witnesses U c) (z : f.Zs I G) :
    (r.bundle z).Good U :=
  (h.recovers z).good

end Witnesses

theorem Witness.bundle_good (h : r.Witness U) (z : f.Zs I G) :
    (r.bundle z).Good U := by
  obtain ⟨_, h⟩ := h
  exact h.bundle_good z

theorem Good.integral_bundle {g : X ⟶ₒ Y} (h : r.Good t g) (z : f.Zs I G) :
    (r.bundle z).Integral (t.bundle z) g :=
  (Bundle.form_integral ..).mp (h.integral z)

end

/-! ### Rotation -/

/-- Rotate by translating parameters. -/
@[implicit_reducible] def rotate (z : f.Zs I G) : s.Rep f X where
  amb := r.amb
  val i w := r.val i (z i * w)
  base i w := r.base i (z i * w)
  pose i w := r.pose i (z i * w)
  out w := r.out (z * w)
  link w := r.link (z * w)
  sync := r.sync.rot z

variable (z w : f.Zs I G)

theorem rotate_bundle : (r.rotate z).bundle w = r.bundle (z * w) := rfl

@[simp] theorem rotate_form : (r.rotate z).form w = r.form (z * w) := rfl

theorem rotate_prod : (r.prod t).rotate z = (r.rotate z).prod (t.rotate z) := rfl
theorem rotate_rebase (e : X ≅ₒ Y) : (r.rebase e).rotate z = (r.rotate z).rebase e := rfl

-- For the coherence identities, isolate dependence on the parameter map.
private def relabel (p : I → f.Param G → f.Param G)
    (hp : ∀ w : f.Zs I G, ∃ K, IsCompact K ∧ ∀ i, f.label (p i (w i)) ∈ K)
    (hs : D.SyncPose s.rate f (fun i a => r.pose i (p i a))) : s.Rep f X where
  amb := r.amb
  val i a := r.val i (p i a)
  base i a := r.base i (p i a)
  pose i a := r.pose i (p i a)
  out w := r.out ⟨_, hp w⟩
  link w := r.link ⟨_, hp w⟩
  sync := hs

private theorem relabel_congr (p : I → f.Param G → f.Param G) (hp hs)
    (q : I → f.Param G → f.Param G) (hq ht) (e : ∀ i a, p i a = q i a) :
    r.relabel p hp hs = r.relabel q hq ht := by
  cases show p = q from funext fun i => funext (e i)
  rfl

@[simp] theorem rotate_one : r.rotate 1 = r :=
  r.relabel_congr (fun _ a => 1 * a)
    (fun w => (1 * w).compact) (r.rotate 1).sync
    (fun _ a => a) (fun w => w.compact) r.sync (fun _ _ => one_mul _)

theorem rotate_mul : r.rotate (z * w) = (r.rotate z).rotate w :=
  r.relabel_congr (fun i a => (z i * w i) * a)
    (fun y => (z * w * y).compact) (r.rotate (z * w)).sync
    (fun i a => z i * (w i * a))
    (fun y => (z * (w * y)).compact) ((r.rotate z).rotate w).sync
    (fun _ _ => mul_assoc ..)

@[simp] theorem rotate_rotate_inv : (r.rotate z).rotate z⁻¹ = r := by
  rw [← rotate_mul, mul_inv_cancel, rotate_one]

@[simp] theorem rotate_inv_rotate : (r.rotate z⁻¹).rotate z = r := by
  rw [← rotate_mul, inv_mul_cancel, rotate_one]

variable {r t z}

theorem Valid.rotate {b} (h : r.Valid b) (z : f.Zs I G) :
    (r.rotate z).Valid (z.scale b) where
  shift hf i y := by
    change (r.val i (z i * y)).form = _
    rw [h.shift hf, f.label_mul, Z.freq_mul, ← mul_assoc]
    rfl

theorem valid_rotate_iff {b} :
    (r.rotate z).Valid (z.scale b) ↔ r.Valid b :=
  ⟨fun h => by
    have := h.rotate z⁻¹
    rwa [rotate_rotate_inv, ← Facet.Zs.scale_mul, mul_inv_cancel, Facet.Zs.scale_one] at this,
    fun h => h.rotate z⟩

theorem Witnesses.rotate {U c} (h : r.Witnesses U c) (z : f.Zs I G) :
    (r.rotate z).Witnesses U (fun i a => c i (z i * a)) where
  sync := h.sync.sync.rot z
  recovers w := h.recovers (z * w)

theorem Witness.rotate {U} (h : r.Witness U) (z : f.Zs I G) :
    (r.rotate z).Witness U := by
  obtain ⟨_, h⟩ := h
  exact (h.rotate z).witness

@[simp] theorem witness_rotate_iff {U} :
    (r.rotate z).Witness U ↔ r.Witness U :=
  ⟨fun h => by simpa only [rotate_rotate_inv] using h.rotate z⁻¹, fun h => h.rotate z⟩

theorem Good.rotate {g} (h : r.Good t g) (z : f.Zs I G) :
    (r.rotate z).Good (t.rotate z) g where
  integral w := h.integral (z * w)
  witness := h.witness.rotate z

@[simp] theorem good_rotate_iff {g} :
    (r.rotate z).Good (t.rotate z) g ↔ r.Good t g :=
  ⟨fun h => by simpa only [rotate_rotate_inv] using h.rotate z⁻¹, fun h => h.rotate z⟩

theorem GoodIso.rotate {e} (h : r.GoodIso t e) (z : f.Zs I G) :
    (r.rotate z).GoodIso (t.rotate z) e :=
  ⟨h.hom.rotate z, h.inv.rotate z⟩

theorem Embeds.rotate {g} (h : r.Embeds t g) (z : f.Zs I G) :
    (r.rotate z).Embeds (t.rotate z) g :=
  ⟨h.good.rotate z, fun w => h.form (z * w)⟩

theorem Projects.rotate {g} (h : r.Projects t g) (z : f.Zs I G) :
    (r.rotate z).Projects (t.rotate z) g :=
  ⟨h.good.rotate z, fun w => h.form (z * w)⟩

end Rep

namespace Rep

theorem goodIso_refl_iff (r t : s.Rep f X) :
    r.GoodIso t (.refl X) ↔ r.Good t X.id ∧ t.Good r X.id :=
  ⟨fun h => ⟨h.hom, by have := h.inv; rw [Iso.symm_refl] at this; exact this⟩,
   fun h => ⟨h.1, by rw [Iso.symm_refl]; exact h.2⟩⟩

end Rep

/-! ### Finite products -/

namespace Rep
variable {α : Type} [Finite α] {X : α → s.B.G.Obj} (r : ∀ j, s.Rep f (X j))

@[implicit_reducible] def pi : s.Rep f (s.B.G.pi X) where
  amb i := Bundle.pi fun j => (r j).amb i
  val i z := Bundle.pi fun j => (r j).val i z
  base i z := (Bundle.pi fun j => ((r j).base i z).bundle).raw
  pose i z := Bundle.Pose.pi fun j => (r j).pose i z
  out z := (Bundle.pi fun j => (r j).bundle z).raw
  link z := AC.Transport.Link.pi fun j => (r j).link z
  sync := .pi fun j => (r j).sync

theorem pi_bundle (z) : (pi r).bundle z = Bundle.pi fun j => (r j).bundle z := rfl

@[simp] theorem pi_form (z) : (pi r).form z = Form.pi fun j => (r j).form z :=
  Bundle.pi_form ..

theorem rotate_pi (z) : (pi r).rotate z = pi fun j => (r j).rotate z := rfl

theorem Valid.pi {r : ∀ j, s.Rep f (X j)} {b}
    (h : ∀ j, (r j).Valid b) : (Rep.pi r).Valid b where
  shift hf i z := by
    change (Bundle.pi fun j => (r j).val i z).form =
      D.v.shift _ (Bundle.pi fun j => ((r j).base i z).bundle).form
    rw [Bundle.pi_form, Bundle.pi_form, D.v.shift_pi]
    exact congrArg Form.pi (funext fun j => (h j).shift hf i z)

end Rep

/-! ### Plain diagrams from neutral families -/

section
variable (s f)
variable {C : I → D.A.Bundle} {x : s.B.Bundle}
variable (l : s.tr.Link C x) (h : ∀ i, (C i).Neutral)

/-- Neutral family viewed as a diagram (trivial rotations). -/
@[implicit_reducible] def plain : s.Rep f x.fiber where
  amb := C
  val i _ := C i
  base i _ := (C i).raw
  pose i _ := .full (C i)
  out _ := x.raw
  link _ := l
  sync := SyncBase.full ⟨h, fun _ => s.rate.of_tendsto l.tendsto_rank⟩

theorem plain_bundle (z) : (s.plain f l h).bundle z = x := rfl

@[simp] theorem plain_form (z) : (s.plain f l h).form z = x.form := rfl

@[simp] theorem rotate_plain (z) : (s.plain f l h).rotate z = s.plain f l h := rfl

theorem valid_plain : (s.plain f l h).Valid 0 where
  shift _ i z := by
    rw [Pi.zero_apply, zero_mul, D.v.shift_zero]
    rfl

end

/-! ### Decor -/

/-- Diagram decorations. At fixed facet and shift, the valid reps decorate,
with form given by the identity view. -/
def decor (s : D.Screen I) (f : Facet) (b : I → ℝ) : s.B.Decor where
  Raw X := {r : s.Rep f X // r.Valid b}
  form r := r.val.form 1
  Good r t := r.val.Good t.val

variable {b c : I → ℝ} {r : s.Rep f X}

namespace Rep.Valid

def raw (h : r.Valid b) : (s.decor f b).Raw X := ⟨r, h⟩

/-- The decoration of a valid rep. -/
def mark (h : r.Valid b) : (s.decor f b).Mark X :=
  (s.decor f b).mark h.raw

end Rep.Valid

variable {z : f.Zs I G}

theorem Rep.Valid.rotateAs (h : r.Valid b) (e : z.scale b = c) : (r.rotate z).Valid c :=
  e ▸ h.rotate z

def pushRaw (e : z.scale b = c) (x : (s.decor f b).Raw X) : (s.decor f c).Raw X :=
  (Rep.Valid.rotateAs x.property e).raw

variable (s) in
/-- Rotation action on decorations, with explicit target shift. -/
def pushAs (e : z.scale b = c) : (s.decor f b).Push (s.decor f c) :=
  .ofRaw (pushRaw e)

abbrev push (s : D.Screen I) (f : Facet) (b : I → ℝ) (z : f.Zs I G) :
    (s.decor f b).Push (s.decor f (z.scale b)) :=
  s.pushAs (z := z) rfl

end Deck.Screen

namespace AC.Decor.Mark

open Deck Screen
variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y : s.B.G.Obj}
variable {b : I → ℝ}

/-- Chosen rep of a diagram decoration. -/
def rep (x : (s.decor f b).Mark X) : s.Rep f X := x.raw.val

theorem rep_valid (x : (s.decor f b).Mark X) : x.rep.Valid b := x.raw.property

@[simp] theorem rep_form_one (x : (s.decor f b).Mark X) :
    x.rep.form 1 = x.form := rfl

@[simp] theorem mark_rep (x : (s.decor f b).Mark X) : x.rep_valid.mark = x :=
  mark_raw x

theorem Allows.rep_good {x : (s.decor f b).Mark X} {y : (s.decor f b).Mark Y} {g}
    (h : x.Allows y g) : x.rep.Good y.rep g := h

end AC.Decor.Mark

namespace Deck.Screen
open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y : s.B.G.Obj}
variable {b c : I → ℝ} {r : s.Rep f X} {t : s.Rep f Y}

namespace Rep.Valid
variable (h : r.Valid b)

theorem mark_congr {r' : s.Rep f X} (h' : r'.Valid b) (e : r = r') :
    h.mark = h'.mark := by cases e; rfl

variable [(s.decor f b).Lawful]

@[simp] theorem allows_mark (ht : t.Valid b) (g) :
    h.mark.Allows ht.mark g ↔ r.Good t g :=
  Decor.allows_mark ..

@[simp] theorem form_mark : h.mark.form = r.form 1 :=
  Decor.form_mark ..

theorem mark_eq_iff {r' : s.Rep f X} (h' : r'.Valid b) :
    h.mark = h'.mark ↔ r.GoodIso r' (.refl X) :=
  (Decor.mark_eq_iff _ h.raw h'.raw).trans (Rep.goodIso_refl_iff ..).symm

theorem goodIso_rep : r.GoodIso h.mark.rep (.refl X) :=
  (h.mark_eq_iff _).mp h.mark.mark_rep.symm

@[simp] theorem form_rep_mark (z : f.Zs I G) : h.mark.rep.form z = r.form z :=
  Form.eq_of_integral (((Rep.goodIso_refl_iff ..).mp h.goodIso_rep).2.integral z)
    (h.goodIso_rep.hom.integral z)

end Rep.Valid

variable {z w : f.Zs I G}

theorem pushAs_eq (e : z.scale b = c) (x : (s.decor f b).Mark X) :
    (s.pushAs e).map x = (x.rep_valid.rotateAs e).mark := rfl

theorem pushAs_one (x : (s.decor f b).Mark X) :
    (s.pushAs (z := 1) (Facet.Zs.scale_one b)).map x = x :=
  (Rep.Valid.mark_congr _ x.rep_valid x.rep.rotate_one).trans x.mark_rep

@[simp] theorem pushAs_form [(s.decor f c).Lawful] (e : z.scale b = c)
    (x : (s.decor f b).Mark X) :
    ((s.pushAs e).map x).form = x.rep.form z := by
  rw [pushAs_eq, Rep.Valid.form_mark, Rep.rotate_form, mul_one]

theorem pushRaw_good (e : z.scale b = c)
    {x : (s.decor f b).Raw X} {y : (s.decor f b).Raw Y} {g}
    (h : (s.decor f b).Good x y g) :
    (s.decor f c).Good (pushRaw e x) (pushRaw e y) g :=
  (show x.val.Good y.val g from h).rotate z

@[simp] theorem pushAs_mark [(s.decor f b).Lawful] (e : z.scale b = c) (h : r.Valid b) :
    (s.pushAs e).map h.mark = (h.rotateAs e).mark :=
  Decor.Push.ofRaw_mark _ (pushRaw_good e) h.raw

theorem pushAs_pushAs {d} [(s.decor f c).Lawful]
    (e : z.scale b = c) (g : w.scale c = d) (k : (z * w).scale b = d)
    (x : (s.decor f b).Mark X) :
    (s.pushAs g).map ((s.pushAs e).map x) = (s.pushAs k).map x := by
  rw [pushAs_eq e, pushAs_mark, pushAs_eq]
  exact Rep.Valid.mark_congr _ _ (x.rep.rotate_mul ..).symm

/-- Bundle together the lawfulness of diagram decorations and rotations.
Users with this instance have all the Decor.Push behavior. -/
class Orbits (s : D.Screen I) (f : Facet) : Prop where
  lawful (b : I → ℝ) : (s.decor f b).Lawful
  push_lawful {b c : I → ℝ} {z : f.Zs I G} (e : z.scale b = c) : (s.pushAs e).Lawful

attribute [instance] Orbits.lawful Orbits.push_lawful

theorem push_form [s.Orbits f] (z) (x : (s.decor f b).Mark X) :
    ((s.push f b z).map x).form = x.rep.form z :=
  s.pushAs_form rfl x

end Deck.Screen
end OAI.NumberTheory.BSD
