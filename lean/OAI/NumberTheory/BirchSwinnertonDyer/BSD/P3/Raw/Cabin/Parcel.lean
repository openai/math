module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend

/-!
# Recording effective columns

At any place.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P4 Pin SharedCat

variable {C : Context} (b : Cabin C) (p : Nat.Primes) (n : ℕ)
variable (a : Spokes) (v : Place ℚ) (t : ℝ)

abbrev fullStave (w : Wrd Unit) :=
  (b.radio p n).slot (b.timbre a.root w) (b.notes p a v t)

abbrev Parcel (x y : Wrd Unit) :=
  Sat (b.fullStave p n a v t x) (b.fullStave p n a v t y) 0

variable (A : Primary) (c : ℝ)

abbrev insParcel (j : A.obj.ι) :
    b.Parcel p n a v t 1 (phrase A c) :=
  (b.ins a A c p n j).qslot (b.notes p a v t)

variable {b p n a v t} {x y z : Wrd Unit}

abbrev post (f : b.Parcel p n a v t x y) :
    b.stave p n a v t x ⟶ b.stave p n a v t y :=
  Functor.whiskerLeft _ f.nat

lemma post_id :
    post (Sat.id (b.fullStave p n a v t x)) = 𝟙 _ := by
  ext1; funext d; exact (b.fullStave p n a v t x).map_id (LegTwist.plain d)

lemma post_comp (f : b.Parcel p n a v t x y) (g : b.Parcel p n a v t y z) :
    post ((f.comp g).relax (add_zero _).le) = post f ≫ post g := by
  ext1; funext d
  exact Sat.nat_comp_app f g (add_zero (LegTwist.plain d)).le (add_zero _).le (p := (add_zero _).le)

lemma post_nsmul (f : b.Parcel p n a v t x y) (i : ℕ) :
    post (i • f) = i • post f := by
  ext1; funext d
  exact Sat.nsmul_app i f (LegTwist.plain d) _ (add_zero _).le

lemma post_unison (U : Zones v) {f g : b.Parcel p n a v t x y}
    (e : let r := b.restrict_patch p n a v t U
         f.descend (r _) (r _) = g.descend (r _) (r _)) :
    Unison U (post f) (post g) :=
  NatTrans.ext (funext fun _ => (Sat.descend_eq_descend_iff ..).mp e _ _ (add_zero _).le)

section
variable {D : Sheet C} (h : b.Covers D a)

lemma Covers.recorded_chime (j : A.obj.ι) :
    h.Recorded (fun t => post (b.insParcel p n a v t A c j))
      ((h.chime A c p n j).localMap v) where
  fits := h.chime_fits A c p n j v
  played k l := h.says_chime A c p n j (dialB v k l)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
