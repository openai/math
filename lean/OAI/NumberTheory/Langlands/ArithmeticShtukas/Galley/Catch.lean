module

import OAI.NumberTheory.Langlands.Stern

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cruise

/-!
# Core sales and catches
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}

variable {F : Face} {L : Layout S} {A : Dock z F L} {B : Dock w F L}
    {η : Enh A.D B.D} (W : Wake H A B η)

abbrev Parcel.blank (L : Layout S) (X : x.Spool) : Parcel L X X :=
  ⟨fun _ => aid _, .of_forall fun i => (x.B i).s.supports_aid ..⟩

theorem Parcel.blank_arr (X : x.Spool) : (Parcel.blank L X).arr = aid _ :=
  x.deck.map_aid _

namespace Dock.Open
variable [Db.Law] [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools] [S.Pulls] [U.CI] (h : A.Open)
include h

theorem blank (v) (X : x.Spool) :
    A.send ((Parcel.blank L X).arrow v) = 𝟙 _ := by
  rw [h.realized, Parcel.blank_arr, h.parcel_id]

theorem send_seq {u v w X Y Z}
    (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩) (g : z.Arrow F L ⟨v, Y⟩ ⟨w, Z⟩) :
    A.send (f.seq g) = A.send f ≫ A.send g := by
  obtain ⟨_, _, d, a, o⟩ := h.watch
  have s := o.inked h.ready (bay_one L)
  apply s.shines.detect x.good o.cover (s.lit u X) (s.lit w Z)
  have k : ∀ᶠ i in atTop, a.Sees u (bundle d i) ∧
      a.Sees v (bundle d i) ∧ a.Sees w (bundle d i) :=
    (o.high u).and ((o.high v).and (o.high w))
  refine k.mono ?_
  rintro i ⟨j, l, m⟩
  let t := bundle d i
  have := s.iso u X t j
  apply (cancel_epi (a.ink A 1 u X t)).mp
  change _ ≫ (a.snapshot A 1 t).map _ = _ ≫ (a.snapshot A 1 t).map (_ ≫ _)
  rw [← s.send _ t j m, Functor.map_comp, ← Category.assoc, ← s.send f t j l,
    Category.assoc, ← s.send g t l m, ← Category.assoc, ← dye_seq,
    a.stroke_seq (bay_one L) f g (Aperture.fits_live o j)
      (Aperture.fits_live o l) (Aperture.fits_live o m)]
end Dock.Open

namespace Wake

private theorem sail {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U}
    (H : Helm x y b) (c d : Grain (fun _ : I => K))
    {f g} (e : (H.seed c).Trades (H.seed d) f g) :
    H.scope.Sail c.atom d.atom f.val (fun _ => aid _) g.val := by
  filter_upwards [e, H.fair] with i t fair
  intro good
  obtain ⟨f₀, g₀, m, l, r⟩ := t fair
  obtain u : f₀ = f.val i := eq_of_heq l
  subst f₀
  have v : (H.scope.foot i good).Sail (c.atom i) (d.atom i) (f.val i)
      (fun _ => aid _) g₀ :=
    m.car.arr.sail
  apply v.congr
  · filter_upwards [b.back i] with j s
    subst i; rw [b.slice_base]
  · filter_upwards [r, b.back i] with j rj s
    subst i; erw [b.slice_base]
    exact eq_of_heq rj

section
variable [Db.Law] [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools] [S.Pulls] [V.CI]

theorem shove_arrow {u v : z.Y F L} (X Y : x.Bark)
    {f : z.Arrow F L ⟨u, X.left⟩ ⟨v, Y.left⟩}
    {k : w.Arrow F L ⟨W.echo u, (H.k.reach X).left⟩ ⟨W.echo v, (H.k.reach Y).left⟩}
    (t : W.Trades (H.helm.std X.1) (H.helm.std Y.1) f k) :
    η.h.map (A.send f) ≫ (W.shove v Y).hom =
      (W.shove u X).hom ≫ B.send k := by
  let den := (Parcel.blank L (H.k.reach X).left).arrow (W.echo u)
  let c := z.core u X
  let d := z.core v Y
  let s : (H.projector F L).Sale (c := c.1) (d := d.1) f :=
    ⟨fun _ => aid _, den.legal, k, sail (f := f.shoot) (g := k.shoot) H.helm c.1 d.1 t⟩
  let e : ((z.lot F L).core.seeds (fun _ : Idle => True)).edge (c, 0) (d, 0) :=
    .horizontal (G := (z.lot F L).core.graph)
      (H := relief (fun _ : Idle => True)) (x := c) (y := d) f (0 : Idle)
  have m : B.send den ≫ (W.shove u X).inv ≫ η.h.map (A.send f) ≫ (W.shove v Y).hom =
      B.send k :=
    W.carry.commute e s
  rw [← m, W.right.blank, Category.id_comp, Iso.hom_inv_id_assoc]
end

variable {X Y : x.Spool} {X' Y' : y.Spool}
    {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {c : Cover g X X'} {d : Cover g Y Y'}

include W in
theorem clear :
    H.helm.Clears (fun _ => L.regionSeed) (fun _ => L.regionSeed) :=
  W.coast.mono fun _ i z => Lens.Issues₂.clears (i z.good)
    (.of_forall fun j => (y.salt j).split)
    (.of_forall fun _ => W.left.valid.regionSeed)

theorem catches (p : Palm H.helm X.1 X'.1) (q : Palm H.helm Y.1 Y'.1)
    {u v : z.Y F L} (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩) :
    ∃ h : w.Arrow F L ⟨W.echo u, X'⟩ ⟨W.echo v, Y'⟩, W.Trades p q f h := by
  obtain ⟨k, s, t⟩ := (W.bud u X X' p).clears (W.bud v Y Y' q) W.clear f.shoot
    (f.legal.supports.mono fun _ h _ _ => h)
  exact ⟨⟨k, b.tendsto.eventually f.legal.width, Eventually.mono t (fun _ h => h () ()),
    .of_forall fun _ => trivial⟩, s⟩

variable [CertLaw]

theorem postbox (pc : H.Cert p c) (qd : H.Cert q d)
    (f : Parcel L X Y) :
    ∃ k : Parcel L X' Y', c.pass d f.arr = k.arr ∧
      ∀ u : z.Y F L, W.Trades p q (f.arrow u) (k.arrow (W.echo u)) := by
  obtain ⟨v, h, s⟩ := p.clears q W.clear f.val f.supports
  refine ⟨⟨v, s⟩, pc.pass qd h ((shows_iff ..).mpr rfl) ((shows_iff ..).mpr rfl), ?_⟩
  exact fun u => (W.bud u X X' p).fromWire (W.bud u Y Y' q) rfl rfl h

include W in
theorem cert_supports (pc : H.Cert p c) (qd : H.Cert q d)
    {f : x.Ws.arr X Y} (h : StoredHere L f) :
    StoredHere L (c.pass d f) := by
  obtain ⟨_, rfl⟩ := represented W.left.valid h
  rename_i f
  obtain ⟨k, e, -⟩ := W.postbox pc qd f
  rw [e]
  exact k.supports_arr

variable [Db.Law] [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools] [S.Pulls] [U.CI] [V.CI]

theorem shove_parcel (u) (X Y : x.Bark) {f : x.Ws.arr X.left Y.left}
    (h : StoredHere L f) :
    η.h.map (A.parcel u f) ≫ (W.shove u Y).hom =
      (W.shove u X).hom ≫ B.parcel (W.echo u) ((H.k.cover X).pass (H.k.cover Y) f) := by
  obtain ⟨k, rfl⟩ := represented W.left.valid h
  obtain ⟨t, e, n⟩ := W.postbox (H.cert_std X) (H.cert_std Y) k
  rw [← W.left.realized, e, ← W.right.realized]
  exact W.shove_arrow X Y (n u)

end Wake
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
