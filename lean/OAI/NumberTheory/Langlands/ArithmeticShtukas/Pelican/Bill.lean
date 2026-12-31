module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Booking
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Goods
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Dock

/-!
# Prices spelled on cells after cache boosters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG LatticeModifications Supply PIT Cuisine Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Link a o} {M : Type}


namespace Bill

open Cache DG.Brand

set_option backward.isDefEq.lazyProjDelta false

omit [Serre.Available] in
lemma space (r : S.Routes) : (cache r).regionSeed ≤ (big r).regionSeed := by
  rw [← boost_seed]
  exact le_trans (S.act_mono (boost r) le_top)
    ((boost_top r).le.trans (hold_seed r))

abbrev down (r : S.Routes) : Wind (big r) (cache r) :=
  .byMove (boost r) .rfl (boost_seed r).le

abbrev up (r : S.Routes) : Wind (cache r) (big r) :=
  .byLe .rfl (space r)

variable (a) (F : Face)

abbrev shrink :=
  (Winch.boost (down r)).send (a.dock F (big r)) (a.dock F (cache r))

abbrev grow :=
  (Winch.boost (up r)).send (a.dock F (cache r)) (a.dock F (big r))

variable {a F} (G : Face) [GeneralizedBooleanAlgebra M]

abbrev Cell (a : Room K r) (F : Face) := a.bow.Cell F (big r)
abbrev carrier (v : Cell a F) := (a.dock F (big r)).cell v.y v.X

abbrev seed (v : Cell a F) : (a.perch F G).seed :=
  ⟨a.bow.grain v.y v.X, (a.bow.name F (cache r) v).1.2⟩

variable {G} (t : Trolley (a.perch F G) M)

abbrev skuS (p) := (t.rack.SAt p).pre (shrink a F)
abbrev skuT (q) := ((t.rack.T q).pre (shrink a F)).post (grow a F)



abbrev rentS (v : Cell a F) (p) :=
  t.LeaseY (seed G v) p ((skuS t p).eval (carrier v))
abbrev rentT (v : Cell a F) (q) :=
  t.LeaseX (seed G v) q (((t.rack.T q).pre (shrink a F)).eval (carrier v))

abbrev Takes (a : Room K r) (F : Face) :=
  (Winch.boost (up r)).Tight (a.dock F (cache r)) (a.dock F (big r))

section
variable {t} {v : Cell a F} {p : (a.perch F G).tX.Packet} {q : (a.perch F G).tY.Packet}

abbrev outS (l : rentS t v p) : Cell a G :=
  a.bow.decode G (big r) (t.inY _ _ l.here)

abbrev outT (l : rentT t v q) : Cell a F :=
  a.bow.decode F (cache r) (t.inX _ _ l.here)

abbrev badgeS (l : rentS t v p) :
    (skuS t p).src.ob (carrier v) ≅ carrier (outS l) :=
  l.iso

abbrev badgeT (l : rentT t v q) (b : Takes a F) :
    (skuT t q).src.ob (carrier v) ≅ carrier (outT l) :=
  (grow a F).h.mapIso l.iso ≪≫ b.grip (outT l).y (outT l).X

end


abbrev move {v w : Cell a F} (e : a.bow.Arrow F (big r) v w) :=
  ((down r).drift e).shoot

abbrev route {v w : Cell a F} (e : a.bow.Arrow F (big r) v w) (p) :=
  let h := a.perch F G
  Freight.toll (((move e).tape.wl h.billX.stamp.batch).wr
    (p : h.tX.Packet).val.box) t.sat

/-- Rents after the cache boosters. We state the T rents before the
final enlargement from cache back to main, computing source arrows
with the composite tag. -/
structure Seat where
  rentS (v p) : t.HotX (seed G v) p → rentS t v p
  rentT (v q) : t.HotY q → rentT t v q
  acrossS {v w} (e : a.bow.Arrow F (big r) v w) (p hv hw) :
    ∃ f : a.bow.Arrow G (big r) (outS (rentS v p hv)) (outS (rentS w p hw)),
      f.shoot = route t e p ∧
      (skuS t p).src.h.map ((a.dock F (big r)).send e) ≫ (badgeS (rentS w p hw)).hom =
        (badgeS (rentS v p hv)).hom ≫ (a.dock G (big r)).send f
  acrossT {v w} (e : a.bow.Arrow F (big r) v w) (b q h) :
    ∃ f : a.bow.Arrow F (big r) (outT (rentT v q h)) (outT (rentT w q h)),
      f.shoot = Freight.haul (t.wy q) (move e) ∧
      (skuT t q).src.h.map ((a.dock F (big r)).send e) ≫ (badgeT (rentT w q h) b).hom =
        (badgeT (rentT v q h) b).hom ≫ (a.dock F (big r)).send f


structure Issued : Prop where
  voucher : Nonempty (t.Voucher t.hull)
  realizes : t.Realizes t.rack

end Bill
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

