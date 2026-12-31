module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Yard

/-!
Boxed output of one sleeve of a kernel comparison. Positive wires only;
records the horizontal gluing edge at the same time as the slot value.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac} [Tensor K] {S : Store} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V}
variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
  {H : Flight z w b g}

omit [Serre.Available] in
private theorem turn {C : Type*} [Category* C] {X Y P Q : C}
    {u : X ≅ P} {v : Y ≅ Q} {f : X ⟶ Y} {g : P ⟶ Q}
    (e : u.inv ≫ f = g ≫ v.inv) : f ≫ v.hom = u.hom ≫ g := by
  rw [← cancel_epi u.inv, u.inv_hom_id_assoc, ← Category.assoc, e,
    Category.assoc, v.inv_hom_id, Category.comp_id]

section Spots

variable {A B : x.Bundle} {A' : y.Bundle} {X Y : x.Spool} {X' : y.Spool}
  {L M : x.C.Obj} {L' : y.C.Obj} {t : Spot A L} {s : Spot B M} {t' : Spot A' L'}

namespace Brine.Spot

/-- The inverse mark, focused at any presentation of this spot's annual cable. -/
def Clear.aim (h : t.Clear) (e : X.1 = A) : L ≅ wearing X :=
  have := h.iso
  (asIso t.mark).symm ≪≫ eqToIso (congrArg wearing (Subtype.ext (h.ok.trans e.symm)))

/-- The inverse mark, focused at the literal annual cable. -/
def Clear.focus (h : t.Clear) : L ≅ wearing (x := x) ⟨A, h.short⟩ :=
  h.aim rfl

theorem Clear.aim_inv (h : t.Clear) : (h.aim h.ok).inv = t.mark := by
  exact Category.id_comp _


theorem Seen.aim {f : L ⟶ M} {p q}
    (seen : t.Seen s f p) (h : t.Clear) (k : s.Clear)
    (shows : Shows (X := X) (Y := Y) q p) :
    f ≫ (k.aim shows.2.1).hom = (h.aim shows.1).hom ≫ dye q := by
  have hx : X = t.wire := Subtype.ext (shows.1.trans h.ok.symm)
  have hy : Y = s.wire := Subtype.ext (shows.2.1.trans k.ok.symm)
  subst X Y
  apply turn
  rw [h.aim_inv, k.aim_inv, seen.square shows]

end Brine.Spot

theorem Flight.Glints.aim [CertLaw] [Db.Law]
    {p : Palm H.helm A A'} {c : Cover g X X'} {f : g.pour.ob L ⟶ L'}
    (e : H.Glints t t' p f) (h : t.Clear) (k : t'.Clear)
    (hc : H.Cert p c) :
    f ≫ (k.aim hc.right).hom = g.pour.h.map (h.aim hc.left).hom ≫ c.step.hom := by
  have hx : X = t.wire := Subtype.ext (hc.left.trans h.ok.symm)
  have hx' : X' = t'.wire := Subtype.ext (hc.right.trans k.ok.symm)
  subst X X'
  change _ = (g.pour.h.mapIso _).hom ≫ c.step.hom
  apply turn
  change g.pour.h.map (h.aim _).inv ≫ _ = _
  rw [h.aim_inv, k.aim_inv, e.eq hc]

end Spots

variable {G : Face} {N : Layout S}
  {D : Dock z G N} {D' : Dock w G N} {η : Enh D.D D'.D}
  {W : Wake H D D' η} {l : Luff z G N}

namespace Luff

variable {A B : x.Bundle} {L M : x.C.Obj}
  {t : Spot A L} {s : Spot B M}

/-- Sleeve value from a clear pupil. -/
def Tight.cuff (k : l.Tight D) (h : t.Clear) :
    (l.send D).ob L ≅ l.load D ⟨A, h.short⟩ :=
  (l.send D).h.mapIso h.focus ≪≫ k.grip _

theorem Tight.cuff_hom (k : l.Tight D) (h : t.Clear) :
    (k.cuff h).hom = (l.send D).h.map h.focus.hom ≫ l.line D _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem Tight.cuff_seen (k : l.Tight D) {f : L ⟶ M} {p}
    (h : t.Clear) (d : s.Clear)
    {q : x.Ws.arr ⟨A, h.short⟩ ⟨B, d.short⟩}
    (seen : t.Seen s f p) (shows : Shows q p) :
    (l.send D).h.map f ≫ (k.cuff d).hom =
      (k.cuff h).hom ≫ D.parcel l.v (l.take q) := by
  have e : f ≫ d.focus.hom = h.focus.hom ≫ dye q := seen.aim h d shows
  rw [k.cuff_hom, k.cuff_hom, ← Category.assoc, ← Functor.map_comp, e, Functor.map_comp,
    Category.assoc, Category.assoc, k.takes]

omit [Serre.Available] in
private theorem drag {C C' D D' : DGCat.{0}}
    {g : Enh C C'} {j : Enh D D'} {F : Enh C D} {G : Enh C' D'}
    (n : j.comp F ⟶ G.comp g)
    {A B : C.Obj} {A' B' : C'.Obj} {Y : D.Obj} {Y' : D'.Obj}
    {a : A ⟶ B} {a' : A' ⟶ B'}
    {f : g.ob A ⟶ A'} {s : g.ob B ⟶ B'}
    {l : F.ob B ⟶ Y} {r : G.ob B' ⟶ Y'} {z : j.ob Y ⟶ Y'}
    (e : f ≫ a' = g.h.map a ≫ s)
    (k : atV n B ≫ G.h.map s ≫ r = j.h.map l ≫ z) :
    atV n A ≫ G.h.map f ≫ G.h.map a' ≫ r = j.h.map (F.h.map a ≫ l) ≫ z := by
  have u := atV_nat n a
  rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map] at u
  rw [← Category.assoc (G.h.map f), ← Functor.map_comp, e, Functor.map_comp, Functor.map_comp]
  rw [← Category.assoc, ← Category.assoc, ← u]
  simp only [Category.assoc, k]

theorem Ready.cuff_glints [Db.Law] [CertLaw]
    {R : y.Spool} {c : Cover g l.V R} (k : l.Ready W c)
    {A' : y.Bundle} {L' : y.C.Obj} {t' : Spot A' L'}
    (h : t.Clear) (h' : t'.Clear) {p f}
    (e : H.Glints t t' p f)
    {r : Cover g ⟨A, h.short⟩ ⟨A', h'.short⟩}
    (hc : H.Cert p r) :
    atV k.fits.iso.hom L ≫
        ((l.shadow W R).send D').h.map f ≫ (k.right.cuff h').hom =
      η.h.map (k.left.cuff h).hom ≫ W.start l.v (c.zip r) := by
  have i : f ≫ h'.focus.hom = g.pour.h.map h.focus.hom ≫ r.step.hom :=
    e.aim h h' hc
  rw [k.left.cuff_hom, k.right.cuff_hom]
  exact drag k.fits.iso.hom i (k.step r)

end Luff

/-! Vertical fee movement. -/

/-- Equality after a storage move, almost everywhere. -/
def Landed (μ : S.Move) {A B : x.Bundle} (p q : Thick A B) : Prop :=
  ∀ᶠ i in U.f, (x.B i).s.move μ (p i) = q i

def LimitAt (r : S.Region) {A B : x.Bundle} (q : Thick A B) : Prop :=
  ∀ᶠ i in U.f, (x.B i).s.Supports r (q i)

theorem Landed.limit {μ : S.Move} {r : S.Region} {A B : x.Bundle} {p q : Thick A B}
    (h : Landed μ p q) (l : S.act μ ⊤ ≤ r) :
    LimitAt r q :=
  h.mono fun i e => e ▸ ((x.B i).s.supports_move μ (p i)).mono l

variable {A B : x.Bundle}

/-- Payload-cell after adding an already short spectator. -/
@[instance_reducible] def ballast (v : z.Cell G N) (h : x.Short A) : z.Cell G N :=
  ⟨v.y, v.X ⊗ₒ (⟨A, h⟩ : x.Spool)⟩

@[instance_reducible]
def manifest (v : z.Cell G N) (h : x.Short A) (d : x.Short B)
    {q : Thick A B} (lim : LimitAt N.regionSeed q) :
    Parcel N (ballast v h).X (ballast v d).X where
  val i := (x.B i).A.wl _ (q i)
  supports := lim.mono fun _ h => h.wl _

@[instance_reducible]
def fare (v : z.Cell G N) (h : x.Short A) (d : x.Short B)
    {q : Thick A B} (lim : LimitAt N.regionSeed q) :
    z.Arrow G N (ballast v h) (ballast v d) :=
  (manifest v h d lim).arrow _


@[instance_reducible] def Luff.fromCell (v : z.Cell G N) (μ : S.Move) : Luff z G N :=
  ⟨v.y, v.X, μ⟩
@[instance_reducible] def Luff.toCell (l : Luff z G N) : z.Cell G N :=
  ⟨l.v, l.V⟩

theorem Luff.Tight.cuff_fare [Db.Law] [PrismLaw] [PricingAPI] [InkLaw] [U.CI]
    [S.Pulls] [Rollout.Tools]
    (k : l.Tight D)
    {L M : x.C.Obj} {t : Spot A L} {s : Spot B M}
    (h : t.Clear) (d : s.Clear)
    {f : L ⟶ M} {p q} (seen : t.Seen s f p) (rise : Landed l.μ p q) :
    (l.send D).h.map f ≫ (k.cuff d).hom =
      (k.cuff h).hom ≫
        D.send (fare l.toCell h.short d.short (rise.limit k.small)) := by
  let g := loop ⟨A, h.short⟩ ⟨B, d.short⟩ p
  let mf := manifest l.toCell h.short d.short (rise.limit k.small)
  have shows : Shows g p := ⟨rfl, rfl, rfl⟩
  have bill : Shows (l.take g) (fun i => (x.B i).A.wl _ (q i)) :=
    ((shows.move (fun _ => l.μ)).congr rise).wl rfl
  have e : mf.arr = l.take g := (shows_iff _ _).mp bill
  have a : D.send (mf.arrow _) = D.parcel l.v (l.take g) := by
    rw [k.port.realized, e]
  exact (k.cuff_seen h d seen shows).trans (congrArg (_ ≫ ·) a.symm)


namespace Aperture

variable {F : Face} {L : Layout S}
  {σ : Type} {d : σ → ℕ} (a : Aperture z F d) {m : S.Move}
  {u v : z.Cell F L}

@[instance_reducible]
def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bow.Arrow.drift (f : z.Arrow F L u v) (k : S.Move) :
    Shoot z.M (z.grain u.y u.X) (z.grain v.y v.X) :=
  fun i => (x.B i).blowCar k (f.atYear i)

/-- Fee-changing tape for an input arrow. -/
@[instance_reducible]
def trawl (k : S.Move) (f : z.Arrow F L u v) (t) :
    Tape z.M (a.box u.y u.X t) (a.box v.y v.X t) :=
  ((f.drift k).tape.wl a.stamp).wr (a.reel.packet t)

/-- Fee-changing tape for a tester tick. -/
@[instance_reducible]
def bob (u : z.Cell F L) {t t' : Line ℚ d} (e : t ⟶ t') :
    Tape z.M (a.box u.y u.X t) (a.box u.y u.X t') :=
  ((a.reel.map e).tape (fun _ => ())).wl _

/-- Moving the entire positive ink calculation recovers the trawl. -/
theorem trawls [S.Pulls] (hm : Bay L m) (k : S.Move) (f : z.Arrow F L u v) (t) :
    Landed (k * m) (a.feed m f t) (a.trawl k f t).fire := by
  refine f.legal.supports.mono fun i h => ?_
  let R := Bench.Zone.sent (x.B i) (k * m)
  refine Bench.Zone.Has.fire (M := z.M) (i := i) (z := R) ?_
  refine Bench.Zone.Has.wr (.wl (fun _ _ => ?_) _) _
  change (x.B i).s.move (k * m) (free (x.B i).s m (f.atYear i).arr) = _
  rw [Stored.move_mul, move_free]
  · rfl
  exact h.mono hm

theorem bobs (h : a.Passive) (μ : S.Move) (u : z.Cell F L)
    {t t' : Line ℚ d} (e : t ⟶ t') :
    Landed μ (a.pulse u e) (a.bob u e).fire := by
  refine (h e).mono fun i r => ?_
  refine Bench.Zone.Has.fire (M := z.M) (i := i) (z := Bench.Zone.sent (x.B i) μ) ?_
  refine Bench.Zone.Has.wl (fun j k => ?_) _
  obtain ⟨f, e⟩ := r j k
  exact show (x.B i).s.move μ _ = _ from
    (congrArg ((x.B i).s.move μ) e.symm).trans (((x.B i).s.move_passive μ f).trans e)

end Aperture

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
