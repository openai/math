module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Capstan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TintsAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Red

/-! # Melting strict arrows on the anchored notes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite

namespace BSD.P4.Pin.Album
open P2 SharedCat Log

variable {C : Context} {W : WX C} {i : W.α}
variable {X Y : Raw C.R.A} {p : Nat.Primes} {m n : ℕ}
variable {a b : Beat W.I p}
variable (r : Album W i p a X) (q : Album W i p b Y)

include r in
lemma tie (n m) : (mic W i p n).Tie m a.word a.cuts := by
  rw [← r.address]
  exact r.solid.tie (probe W i p n) m

lemma says_reduce (u : op n ⟶ op m)
    {f g F G} (hf : (r.tape n).Says (q.tape n) f F)
    (hg : (r.tape m).Says (q.tape m) g G)
    (sq : (r.tie n m).Square (q.tie n m) (leOfHom u.unop)
      ((audio _).map f) ((audio (probe W i p m)).map g)) :
    F ≫ (reduce C p u).app Y =
      (reduce C p u).app X ≫ G := by
  rw [← hf, ← hg]
  exact r.run_reduce q u sq

end BSD.P4.Pin.Album

namespace BSD.P4.Sense.Tie
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {ps : List (Cut (STw p I))} {x y : Wrd I} {i : I}
variable {m : ℕ}

lemma square_tints (u : S.Tie m x ps) (v : S.Tie m y ps) (h : m ≤ S.n)
    (a : S.Moored ps i) (b : (S.withN m).Moored ps i)
    {f g M} (e : S.Tints i (x := x) (y := y) (ps := ps) f M)
    (d : (S.withN m).Tints i (x := x) (y := y) (ps := ps) g M) (t) :
    u.Square v h ((Γmap f).app t) ((Γmap g).app t) :=
  u.square_nat v h (S.tints_red h u.upper (u.descends _) (v.descends _)
    u.lower v.upper v.lower a b e d) t

end BSD.P4.Sense.Tie

namespace BSD.P3.Raw.Cabin
open P4 Pin Wide Band.Hom

variable {C : Context} (D : Sheet C) (a : Spokes)
variable {n m : ℕ}

abbrev drip (w : Wrd Unit) (p : Nat.Primes) (u : op n ⟶ op m) :
    cord D a w p n ⟶ cord D a w p m :=
  ((D.tune a w).melt C p u).localMap (.finite p)

variable (w : Wrd Unit) (p : Nat.Primes) (u : op n ⟶ op m)

lemma drip_fits : (drip D a w p u).Fits 1 :=
  Band.pushNat_fits _ _ _

lemma drip_app (k l) :
    (drip D a w p u).app ((drip_fits D a w p u).refl k) ((drip_fits D a w p u).refl l) =
      (Album.reduce C p u).app (((D.song a w).band (.finite p)).B k l) :=
  Band.pushNat_app ..

namespace Covers
variable {D a w p} {b : Cabin C} {h : b.Covers D a} {z : Wrd Unit}

lemma Tunes.drip_tints {f : b.Tune p n a w z} {g : b.Tune p m a w z}
    {F G M} (hf : h.Tunes f F) (hg : h.Tunes g G)
    (e : ∀ t, (b.radio p n).Tints (b.dock a) (f t) M)
    (d : ∀ t, (b.radio p m).Tints (b.dock a) (g t) M) :
    F ≫ drip D a z p u = drip D a w p u ≫ G := by
  have r := drip_fits D a z p u
  have s := drip_fits D a w p u
  refine ext_strict (hf.fits.trans r) (s.trans hg.fits) fun k l => ?_
  let x := dialB (.finite p) k l
  rw [← app_app (hf.fits.refl k) (hf.fits.refl l) (r.refl k) (r.refl l),
      ← app_app (s.refl k) (s.refl l) (hg.fits.refl k) (hg.fits.refl l),
      drip_app, drip_app]
  refine (h.album w p x).says_reduce (h.album z p x) u (hf.played x) (hg.played x) ?_
  exact ((h.album w p x).tie n m).square_tints ((h.album z p x).tie n m) _
    (b.anchor ..) (b.anchor p m a _) (e _) (d _) _

variable (h w p)

lemma sheen_drip (k) :
    h.sheen p n w k ≫ drip D a w p u =
      drip D a w p u ≫ h.sheen p m w k :=
  (h.sheen_tunes p n w k).drip_tints u (h.sheen_tunes p m w k)
    (fun _ => .brume) (fun _ => .brume)

lemma capstan_drip (k : ℕ) :
    (h.capstan p n w k).hom ≫ drip D a w p u =
      drip D a w p u ≫ (h.capstan p m w k).hom := by
  rw [capstan_hom,capstan_hom,sheen_drip]

end Covers
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
