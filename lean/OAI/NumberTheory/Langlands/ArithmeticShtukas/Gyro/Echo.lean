module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Charge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Twist
import OAI.NumberTheory.Langlands.DoorCenter
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.SpreeWhisk

/-!
# Specialization at epic eyes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open scoped Ac
open LatticeModifications Place Supply PIT Timbral Yard

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}

namespace Desk

variable {d : Desk m} {w : Height} {z : d.End} {X Y Z E : d.N}

abbrev west (d : Desk m) := (d.t.actor d.band d.cabin).op
abbrev east (d : Desk m) := (epLens m d.cabin).A

abbrev left (d : Desk m) (X : d.N) : d.D.B.N := X
abbrev right (d : Desk m) (X : d.N) := d.lastWire X

def enter (f : Mor X Y) : Mor (d.left X) (d.left Y) :=
  d.west.R.stored.into.map f

def enterEp (f : Mor X Y) : Mor (d.right X) (d.right Y) :=
  d.east.R.stored.into.map f

abbrev Act (d : Desk m) (X Y : d.N) := d.D.B.Arr X Y

abbrev ee (d : Desk m) (w : Height) := d.Ep.eye w

abbrev Tip (d : Desk m) (w : Height) (X Y : d.N) :=
  Mor ((d.ee w).eval X) ((d.ee w).eval Y)

abbrev live (f : Mor (d.left X) (d.left Y)) : d.Act X Y :=
  d.D.B.F.map f

abbrev see (w : Height) (f : Mor (d.right X) (d.right Y)) : d.Tip w X Y :=
  (d.ee w).eval.map f

abbrev sp (w : Height) (z : d.End) (f : d.Act X Y) : d.Tip w X Y :=
  (d.film w z).sp f

abbrev probe (d : Desk m) (z : d.End) := d.t.epProbe d.v d.band d.cabin z

abbrev spree (d : Desk m) (z : d.End) : d.west.Spree d.east (.id _) :=
  (d.probe z).readout

lemma ok_enter (w : Height) (f : Mor X Y) :
    (d.medium w).ok (live (enter f)) :=
  d.t.inner d.v d.band d.cabin w f

structure Arc (w : Height) (z : d.End) {X Y : d.N} (f : d.Act X Y) (g : d.Tip w X Y) :
    Prop where
  ok : (d.medium w).ok f
  sp_eq : sp w z f = g

variable {f : d.Act X Y} {g : d.Tip w X Y}

lemma Arc.of_ok (h : (d.medium w).ok f) (z : d.End) : Arc w z f (sp w z f) :=
  ⟨h,rfl⟩

lemma Arc.seq (h : Arc w z f g) {f' : d.Act Y Z} {g'} (h' : Arc w z f' g') :
    Arc w z (X := X) (Y := Z) (f ≫ₐ f') (g ≫ₐ g') := by
  refine ⟨(d.medium w).seq h.ok h'.ok, ?_⟩
  rw [← h.sp_eq, ← h'.sp_eq]
  exact (d.film w z).seq h.ok h'.ok

def high (w : Height) (f : d.Act X Y) := d.west.W.coeff f w

def tall (g : d.Tip w X Y) : Mor (d.east.W.eval w X) (d.east.W.eval w Y) := g

abbrev Ray (w : Height) (z : d.End) {X Y : d.N} (f : d.Act X Y) (g : d.Tip w X Y) :=
  (d.spree z).Rel w (high w f) (tall g)

lemma Arc.ray (h : Arc w z f g) : Ray w z f g := by
  rw [← h.sp_eq]
  exact (d.probe z).rel h.ok

lemma Arc.of_ray (ho : (d.medium w).ok f) (h : Ray w z f g) : Arc w z f g :=
  ⟨ho, (Arc.of_ok ho z).ray.unique h⟩

lemma Arc.entered (w : Height) (z : d.End) (f : Mor X Y) :
    Arc w z (live (enter f)) (see w (enterEp f)) :=
  Arc.of_ray (ok_enter w f) ((d.spree z).rel_map w f)

lemma spree_whisk (z : d.End) (Z : d.N) :
    (d.spree z).Whisk Z Z (AI.refl (tRight Z)).app :=
  (((d.v.valid d.band).holds d.cabin.V).ep_whisk z (Ac.Obj.unop Z)).op
    (((d.v.valid d.band).holds d.cabin.V).ep_scalar z)

lemma spree_move (z : d.End) (u : d.west.S.Move) :
    (d.spree z).Move u u :=
  (((d.v.valid d.band).holds d.cabin.V).ep_move z u).op
    (((d.v.valid d.band).holds d.cabin.V).ep_scalar z)

lemma high_wr (w : Height) (f : d.Act X Y) (Z : d.N) :
    high w (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (d.D.B.A.wr f Z) =
      (d.west.R.activeAt w).wr (high w f) Z :=
  d.west.R.coeff_wr f Z w

lemma Arc.wr (h : Arc w z f g) (Z : d.N) :
    Arc w z (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (d.D.B.A.wr f Z) ((d.ee w).active.wr g Z) := by
  refine Arc.of_ray ((d.medium w).wr h.ok _) ?_
  erw [Ray,high_wr]
  let e : AI (((AF.id d.west.N).seq (tRight Z))) ((tRight Z).seq (.id _)) :=
    AI.refl (tRight Z)
  refine h.ray.wr_of_sq (A := d.west) (B := d.east) (e := e) (spree_whisk z Z) ?_
  let F := d.east.W.eval w
  let k := tall (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) ((d.ee w).active.wr g Z)
  change F.map (aid _) ≫ₐ k = k ≫ₐ F.map (aid _)
  erw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.seq_aid]

lemma Arc.wl (h : Arc w z f g) (Z : d.N) :
    Arc w z (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y) (d.D.B.A.wl Z f) ((d.ee w).active.wl Z g) :=
  (Arc.entered w z (tBraid Z X).hom).seq
    ((h.wr Z).seq (Arc.entered w z (tBraid Z Y).inv))

lemma Arc.eq {g'} (h : Arc w z f g) (h' : Arc w z f g') : g = g' :=
  h.sp_eq.symm.trans h'.sp_eq

lemma Arc.congr (h : Arc w z f g) {f' : d.Act X Y} {g'} (hf : f = f') (hg : g = g') :
    Arc w z f' g' :=
  hf ▸ hg ▸ h

lemma Arc.id (w : Height) (z : d.End) (X : d.N) :
    Arc w z (X := X) (Y := X) (aid _) (aid _) :=
  ⟨(d.medium w).id _, (d.film w z).id X⟩

lemma Arc.inv (h : Arc w z f g) {f' : d.Act Y X} {g'} (h' : Arc w z f' g')
    (i : f ≫ₐ f' = aid _) : g ≫ₐ g' = aid _ :=
  (h.seq h').eq (i ▸ Arc.id w z X)

section
variable {f : Mor (d.left X) (d.left Y)} {g : Mor (d.right X) (d.right Y)}

lemma Paired.arc (h : d.Paired w z X Y f g) :
    Arc w z (live f) (see w g) :=
  ⟨h.ok,h.eq⟩

lemma Arc.paired (h : Arc w z (live f) (see w g)) :
    d.Paired w z X Y f g :=
  ⟨h.ok,h.sp_eq⟩

lemma Paired.seq (h : d.Paired w z X Y f g) {f' g'} (h' : d.Paired w z Y Z f' g') :
    d.Paired w z X Z (f ≫ₐ f') (g ≫ₐ g') := by
  apply Arc.paired
  erw [live, see, AF.map_seq, AF.map_seq]
  exact h.arc.seq h'.arc

lemma Paired.wr (h : d.Paired w z X Y f g) (Z : d.N) :
    d.Paired w z (X ⊗ₒ Z) (Y ⊗ₒ Z) (f ▷ₐ d.left Z) (g ▷ₐ d.right Z) := by
  apply Arc.paired
  exact (h.arc.wr Z).congr (d.D.B.A.wr_passive f _) ((d.ee w).active.wr_passive g _)

end

end Desk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

/-!
## Specializing a released panel
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open scoped Ac
open LatticeModifications Place Supply PIT Timbral Yard

private lemma spread_run [Wires.ExtensionKit.{0,0}] (A : Cloud) [QLinear A.C]
    (w : Height) {X : A.N} (J : Sb ((A.armor.eye w).eval X)) (u : A.S.Move) :
    A.spread w X (((A.armor.ctrl w).run u).wireSb J) =
      A.R.moveSb u (A.spread w X J) := by
  have h := A.widen_run w u J
  erw [A.widen_sb,A.widen_sb] at h
  exact h.trans (A.center_move (X := X) _ u)

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}

namespace Desk

variable {d : Desk m} {w : Height} {z : d.End} {X Y Z E : d.N}

def out (d : Desk m) (w : Height) (X : d.N) :
    d.Cut w X ≃o Sb (d.west.W.eval w X) :=
  d.west.spread w X

def far (d : Desk m) (w : Height) (X : d.N) :
    d.Target w X ≃o Sb (d.east.W.eval w X) :=
  d.east.spread w X

lemma far_washed (z : d.End) (J : d.Cut w X) :
    d.far w X (d.washed w z J) = (d.spree z).sp (d.out w X J) :=
  (d.spree z).spread_tintWash (w := w) J

lemma out_run (J : d.Cut w X) (u : d.west.S.Move) :
    d.out w X (((d.D.ctrl w).run u).wireSb J) = d.west.R.moveSb u (d.out w X J) :=
  letI := (d.t.root d.band d.cabin).minusQ
  spread_run d.west w J u

lemma far_run (J : d.Target w X) (u : d.east.S.Move) :
    d.far w X (((d.Ep.ctrl w).run u).wireSb J) = d.east.R.moveSb u (d.far w X J) :=
  letI := (epLens m d.cabin).qLinear
  spread_run d.east w J u

set_option backward.isDefEq.respectTransparency.types false in
lemma wash_run (z : d.End) (J : d.Cut w X) (u : d.west.S.Move) :
    d.washed w z (((d.D.ctrl w).run u).wireSb J) =
      ((d.Ep.ctrl w).run u).wireSb (d.washed w z J) := by
  apply (d.far w X).injective
  rw [far_washed, out_run, far_run, far_washed]
  exact spree_move z u _

set_option backward.isDefEq.respectTransparency.types false in
lemma supports_washed (z : d.End) {J : d.Cut w X} {r : d.west.S.Region}
    (h : (d.D.ctrl w).Supports r J) :
    (d.Ep.ctrl w).Supports r (d.washed w z J) := by
  intro m n e
  change ((d.Ep.ctrl w).run _).wireSb _ = ((d.Ep.ctrl w).run _).wireSb _
  rw [← wash_run, ← wash_run]
  exact congrArg (d.washed w z) (h e)

lemma Arc.twisted {s : d.Act E E} {u} (h : Arc w z s u)
    {f : d.Act X Y} {g} (j : Arc w z f g) :
    Arc w z (X := X ⊗ₒ E) (Y := Y ⊗ₒ E)
      (twist d.D.B.A s f) (twist (d.ee w).active u g) :=
  (h.wl X).seq ((j.wr E).seq (h.wl Y))

lemma ep_rank (X : d.N) : d.Ep.B.rank X = d.D.B.rank X :=
  rfl

theorem cover_ep
    {f : d.Act X Y} (hf : (d.medium w).ok f) {p q}
    (h : d.Paired w z (X ⊗ₒ E) (Y ⊗ₒ E) p q)
    (hp : Wrapped (X := d.left X) (Y := d.left Y) (E := d.left E) (d.medium w) f p)
    (he : d.D.B.rank E = 1)
    {J : d.Cut w Y} (hj : Free J)
    {δ : ℝ} (hq : Quota (d.washed w z J) (sp w z f).range δ) :
    Cover (X := d.right Y) (E := d.right E)
      (d.Ep.socket w) (d.washed w z J) q δ := by
  obtain ⟨s,ho,hs,hp⟩ := hp
  have a := Arc.of_ok (X := E) (Y := E) ho z
  have t := a.twisted (Arc.of_ok hf z)
  refine Cover.twisted (X := d.right X) (a.inv a hs) ?_ he (supports_washed z hj) hq
  exact (h.arc.congr hp rfl).eq t

abbrev Echo (w : Height) (z : d.End) (X Y : d.N) (f : d.Act X Y)
    (g : d.Ep.B.Arr X Y) :=
  Arc w z (X := X) (Y := Y) f ((d.ee w).map g)

lemma echo_iso (z : d.End) {s : IsoA (d.D.B.F X) (d.D.B.F Y)}
    (hs : (d.medium w).admits s) :
    ∃ g, Echo w z X Y s.hom g ∧ g.IsIso := by
  obtain ⟨g,hg⟩ := (d.Ep.rich w).onto (sp w z (X := X) (Y := Y) s.hom)
  have a : Echo w z X Y s.hom g := ⟨hs.1,hg.symm⟩
  have b := Arc.of_ok (X := Y) (Y := X) hs.2 z
  refine ⟨g,a,?_⟩
  have hi : ((d.ee w).map g).IsIso := ⟨_,a.inv b s.hom_inv,b.inv a s.inv_hom⟩
  apply d.east.W.isIso_of_coeff (X := X) (Y := Y) g w.property
  obtain ⟨v,h,h'⟩ := hi
  exact ⟨v,h,h'⟩

lemma Echo.chain {f g f' g'} (h : Echo w z X Y f g) (h' : Echo w z Y Z f' g') :
    Echo w z X Z (f ≫ₐ f') (g ≫ₐ g') :=
  (h.seq h').congr rfl ((d.ee w).map_seq g g').symm

lemma Echo.left {f g} (h : Echo w z X Y f g) (Z : d.N) :
    Echo w z (Z ⊗ₒ X) (Z ⊗ₒ Y) (d.D.B.A.wl Z f) (d.Ep.B.A.wl Z g) :=
  (h.wl Z).congr rfl ((d.ee w).map_wl Z g).symm

lemma Paired.echo {f g} (h : d.Paired w z X Y f g) :
    Echo w z X Y (live f) (d.Ep.B.F.map g) :=
  h.arc

theorem spark_ep {n j} (h : d.Paired w z X (Y ⊗ₒ E) n j)
    {v : Coin d.D.B Y}
    (hv : Spark (E := d.left E) (d.medium w) v n) :
    ∃ g : Coin d.Ep.B Y, Exposes (E := d.right E) g j ∧
      (d.ee w).map g = sp w z (X := tUnit _) (Y := Y) v := by
  obtain ⟨i,o,hi,ho,rfl⟩ := hv
  obtain ⟨k,hk,ik⟩ := echo_iso (X := tUnit _) (Y := X) z hi
  obtain ⟨l,hl,il⟩ := echo_iso (X := E) (Y := tUnit _) z ho
  refine ⟨cash (E := d.right E) j k l,⟨k,l,rfl,ik,il⟩,?_⟩
  have u := (Arc.entered w z (tRUnit Y).hom).paired.echo
  exact (hk.chain (h.echo.chain ((hl.left Y).chain u))).sp_eq.symm

theorem Panel.Sound.charge {b : d.Panel X} {J loss epi} (h : b.Sound w J loss epi)
    {v : Coin d.D.B X} (hv : Spark (d.medium w) v b.cell.nozzle)
    (z : d.End) : d.Charge w z J v (epi z) :=
  ⟨_,_,_,_,h.annual z,spark_ep (X := b.R) (Y := X) (E := b.E ⊗ₒ b.R) (h.nozzle z) hv⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro
