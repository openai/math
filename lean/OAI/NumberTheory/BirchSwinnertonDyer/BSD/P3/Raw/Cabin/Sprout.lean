module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dissolve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Stem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Elements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.GlobalPush

/-!
# Growing from the spark

The initial arrow from the seed object to the depth-zero scalar jet,
at finite precision. Presented by the step on tapes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory Opposite P4 Pin Wide

variable {C : Context} (D : Sheet C) (a : Spokes)
variable (p : Nat.Primes) (n : ℕ)

abbrev bud := (channel C p n).obj D.lamp

def sprout : bud D p n ⟶ (cord D a 1 p n).J 0 :=
  let v := Place.finite p
  let z := (D.spark (D.ribbon a)).view v
  (z.push _ (((D.tune a 1).canFreeze C p n).band v)).toJet
    ((D.spark_depth _ v).push _ _)

lemma sprout_π (ha : Valid C a) (l) :
    sprout D a p n ≫ (cord D a 1 p n).jetπ 0 l =
      (channel C p n).map
        (D.lampDress.res (((D.ribbon a).wire C).dressB (.finite p) 0 l)) := by
  erw [sprout, Band.Local.toJet_π, Band.Local.push_app _ _ (D.spark_depth ..),
    Sheet.spark_prefix (D.grants ha)]

variable {n} in
lemma sprout_drip (ha : Valid C a) {m} (u : op n ⟶ op m) :
    sprout D a p n ≫ (drip D a 1 p u).mapJ ((drip_fits D a 1 p u).refl 0) =
      (Album.reduce C p u).app D.lamp ≫ sprout D a p m := by
  apply Band.jet_ext
  intro l
  rw [Category.assoc, Band.Hom.mapJ_π _ _ ((drip_fits D a 1 p u).refl l),
    ← Category.assoc, sprout_π D a p n ha, Category.assoc, sprout_π D a p m ha,
    drip_app]
  exact (Album.reduce C p u).naturality _

lemma dial0 (v l) : Dial v l 0 0 l :=
  ⟨by simp,by simp⟩

namespace Covers

variable {D a} {b : Cabin C} (h : b.Covers D a)

lemma recites_sprout_aux {c t l} (x : Dial (.finite p) t c 0 l) (hc : c = dBase (.finite p) 0) :
    (h.room.tapeW p n).Recites (h.tapeD 1 p n x)
      (sprout D a p n ≫ (cord D a 1 p n).jetπ 0 l) := by
  subst c
  obtain ⟨_, rfl⟩ := x
  rw [sprout_π D a p n h.valid]
  exact h.recites_seed p n (.finite p) l

lemma recites_sprout (l) :
    (h.room.tapeW p n).Recites (h.tapeD 1 p n (dial0 (.finite p) l))
      (sprout D a p n ≫ (cord D a 1 p n).jetπ 0 l) :=
  h.recites_sprout_aux p n _ (by simp [dBase])

abbrev trunk (l) := (h.recites_sprout p n l).step

variable {p n} {w : Wrd Unit}

lemma Tunes.sprout {h : b.Covers D a} {f : b.Tune p n a 1 w} {g} (k : h.Tunes f g)
    (l) :
    (h.room.tapeW p n).Says (h.tapeD w p n (dial0 (.finite p) l))
      ((h.trunk p n l).hom 1 ≫ (f l).app _)
      (sprout D a p n ≫ g.mapJ (k.fits.refl 0) ≫ (cord D a w p n).jetπ 0 l) := by
  rw [Band.Hom.mapJ_π _ _ (k.fits.refl l), ← Category.assoc]
  exact (h.recites_sprout p n l).says_hom.comp (k.played _)

end Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
