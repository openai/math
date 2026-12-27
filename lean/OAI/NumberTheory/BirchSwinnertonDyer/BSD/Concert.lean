module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Hall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.Broadcasts.Broadcast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-!
# Interpreting sensor transformations at root degrees

Uses qslot followed by the Hall construction. Relaxing or paying
at a larger price gives the same morphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Sense
open SharedCat P2 LegTwist

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {p : Nat.Primes} {S : Sense R p I}
variable {d : STw p I} {δ a b : SBase p I}
variable {x y : Wrd I}

omit [Finite I] [LinearOrder I] in
lemma plain_pay (h : d ≤ plain δ) (e : a + δ ≤ b) : plain a + d ≤ plain b :=
  (add_le_add le_rfl h).trans (by rw [← map_add]; exact plain.monotone' e)

def intone (f : Sat (S.X x) (S.X y) d) (h : d ≤ plain δ) (ps) :
    S.Aria x y ps δ :=
  (f.qslot ps).reindex _ fun _ => plain_pay h le_rfl

lemma harmonize_intone (f : Sat (S.X x) (S.X y) d) (h : d ≤ plain δ) (ps qs) :
    Harmonize (intone f h ps) (intone f h qs) := by
  intro r _ _ e
  exact f.res_qslot ps qs _ _ _ _ (plain_pay h e)

end BSD.P4.Sense

namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4 Pin LegTwist Wide

variable {C : Context}

def price (b : Cabin C) (p : Nat.Primes) (a : Spokes) : Ceiling →+o STw p b.I :=
  plain.comp (b.toll p a)

abbrev Instrument (b : Cabin C) (p : Nat.Primes) (n : ℕ) (a : Spokes) (w z : Wrd Unit) :=
  Sat ((b.radio p n).X (b.timbre a.root w)) ((b.radio p n).X (b.timbre a.root z))

variable {b : Cabin C} {p : Nat.Primes} {n : ℕ}
variable {D : Sheet C} {a : Spokes} {w z y : Wrd Unit}
variable {d e : STw p b.I} {s r : Ceiling}

def concert (hs : d ≤ b.price p a s) (f : b.Instrument p n a w z d) :
    b.Hall p n a w z (b.toll p a s) s where
  solo := Sense.intone f hs
  coherent := Sense.harmonize_intone f hs
  fee := le_rfl

namespace Covers
variable (h : b.Covers D a)

def music (hs : d ≤ b.price p a s) (f : b.Instrument p n a w z d) :
    D.music a w p n ⟶ D.music a z p n :=
  (concert hs f).map h

lemma broadcasts_music (hs : d ≤ b.price p a s) (f : b.Instrument p n a w z d) (v) :
    h.Broadcasts s (fun t => Sense.intone f hs (b.notes p a v t)) ((h.music hs f).localMap v) :=
  (concert hs f).broadcasts h v

lemma music_fits (hs : d ≤ b.price p a s) (f : b.Instrument p n a w z d) :
    (h.music hs f).Fits (Fee.shift s) :=
  (concert hs f).fits h

lemma music_add (hs : d ≤ b.price p a s) (f g : b.Instrument p n a w z d) :
    h.music hs (f+g) = h.music hs f + h.music hs g := by
  refine Hom.ext_local _ _ (.finite p) ?_
  rw [Hom.localMap_add]
  refine (h.broadcasts_music hs (f+g) _).unique'
    ((h.broadcasts_music hs f _).add (h.broadcasts_music hs g _)) (fun _ => ?_)
  rw [Sense.intone, Sat.add_qslot]
  exact Sat.ext fun _ _ _ => rfl

lemma music_relax (hs : d ≤ b.price p a s) (hr : e ≤ b.price p a r) (i : d ≤ e)
    (f : b.Instrument p n a w z d) :
    h.music hr (f.relax i) = h.music hs f := by
  refine Hom.ext_local _ _ (.finite p) <|
    (h.broadcasts_music hr (f.relax i) _).unique (h.broadcasts_music hs f _) ?_
  intro _ _ _ _ _
  rw [Sense.intone,Sat.relax_qslot]
  rfl

lemma music_id (w) (hs : 0 ≤ b.price p a s) :
    h.music (n := n) (w := w) (z := w) hs (Sat.id _) = 𝟙 _ := by
  refine Hom.ext_local _ _ (.finite p) ?_
  rw [Hom.localMap_id]
  refine (h.broadcasts_music hs (Sat.id _) _).unique Broadcasts.id ?_
  intro _ _ _ _ _
  rw [Sense.intone,Sat.id_qslot]
  rfl

lemma music_comp (hs : d ≤ b.price p a s) (hr : e ≤ b.price p a r)
    {q} (hq : d + e ≤ b.price p a q)
    (f : b.Instrument p n a w z d) (g : b.Instrument p n a z y e) :
    h.music hq (f.comp g) = h.music hs f ≫ h.music hr g := by
  refine Hom.ext_local _ _ (.finite p) ?_
  rw [Hom.localMap_comp]
  refine (h.broadcasts_music hq (f.comp g) _).unique
    ((h.broadcasts_music hs f _).comp (h.broadcasts_music hr g _)) ?_
  intro _ x y h₁ h₂
  rw [Sense.intone,Sat.comp_qslot]
  exact Sat.comp_app _ _ (Sense.plain_pay hs (le_refl (x + b.toll p a s)))
    (Sense.plain_pay hr ((add_assoc ..).le.trans h₂)) (h := Sense.plain_pay hq h₁)

def musicHom (hs : d ≤ b.price p a s) :
    b.Instrument p n a w z d →+ (D.music a w p n ⟶ D.music a z p n) :=
  AddMonoidHom.mk' _ (h.music_add hs)

lemma music_zero (hs : d ≤ b.price p a s) :
    h.music hs (0 : b.Instrument p n a w z d) = 0 :=
  map_zero (h.musicHom hs)

lemma music_sum (hs : d ≤ b.price p a s) {ι : Type*} [Fintype ι]
    (f : ι → b.Instrument p n a w z d) :
    h.music hs (∑ i, f i) = ∑ i, h.music hs (f i) :=
  map_sum (h.musicHom hs) f Finset.univ

end Covers
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
