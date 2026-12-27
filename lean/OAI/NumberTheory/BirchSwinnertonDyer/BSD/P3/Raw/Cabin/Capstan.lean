module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Winch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Tunes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Concert

/-! # Local fundamental shift -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P4 P2 SharedCat Wide LegTwist

variable {C : Context}

lemma Covers.Broadcasts.retract
    {b : Cabin C} {p : Nat.Primes} {n : ℕ} {D : Sheet C} {a : Spokes}
    {h : b.Covers D a} {v : Place ℚ} {w z : Wrd Unit}
    {δ ε : b.bare p} {s r : Ceiling}
    {f : b.Run p n a w z v δ} {g : b.Run p n a z w v ε} {i j}
    (e : h.Broadcasts s f i) (d : h.Broadcasts r g j)
    (inv : ∀ t, (f t).InvertedBy (g t)) :
    i ≫ j = 𝟙 _ :=
  (e.comp d).unique Covers.Broadcasts.id fun t _ _ _ _ => by rw [(inv t).left]; rfl

variable (b : Cabin C) (p : Nat.Primes) (n : ℕ) (a : Spokes) (w : Wrd Unit) (k : Pin.Drive p)

lemma gain_phys :
    -(STw.dur (b.dock a) k.dur).val ≤ plain (b.toll p a (-lead p k.gain)) := by
  rw [map_neg,map_neg,plain_toll,neg_le_neg_iff]
  exact k.width_le_dur _

lemma loss_phys :
    - -(STw.dur (b.dock a) k.dur).val ≤ plain (b.toll p a (lead p k.loss)) := by
  rw [plain_toll,neg_neg]
  exact k.dur_le_width _

abbrev crank := (b.radio p n).winch (b.timbre a.root w) (b.dock a) k


def Stage.ofFull {b : Cabin C} {p : Nat.Primes} {n : ℕ} {a : Spokes} {w : Wrd Unit}
    {d : STw p b.I} {s}
    (f : ∀ t, Sat (b.string p n a w t) (b.string p n a w t) d)
    (fee : d ≤ plain (b.toll p a s))
    (sq : ∀ t u (r : (b.radio p n).Restr (b.notes p a (.finite p) t) (b.notes p a (.finite p) u)) x y h,
      ((b.radio p n).res _ r).app x ≫ (f u).app x y h =
        (f t).app x y h ≫ ((b.radio p n).res _ r).app y) :
    b.Stage p n a w w (.finite p) (b.toll p a s) s where
  solo t := (f t).reindex _ fun _ => Sense.plain_pay fee le_rfl
  narrows _ r _ _ h := sq _ _ r _ _ (Sense.plain_pay fee h)
  fee := le_rfl

def haul :
    b.Stage p n a w w (.finite p) (b.toll p a (-lead p k.gain)) (-lead p k.gain) :=
  .ofFull (fun t => (b.crank p n a w k).out ((b.anchor p n a t).live _))
    (b.gain_phys p a k)
    (fun t _ r => (b.crank p n a w k).out_res ((b.anchor p n a t).live _) (r _))

def lowerCrank :
    b.Stage p n a w w (.finite p) (b.toll p a (lead p k.loss)) (lead p k.loss) :=
  .ofFull (fun t => (b.crank p n a w k).back ((b.anchor p n a t).live _))
    (b.loss_phys p a k)
    (fun t _ r => (b.crank p n a w k).back_res ((b.anchor p n a t).live _) (r _))

lemma crank_inv (t) :
    ((b.haul p n a w k).solo t).InvertedBy ((b.lowerCrank p n a w k).solo t) := by
  have hw := (b.crank p n a w k).inv ((b.anchor p n a t).live _)
  refine hw.invertedBy.reindex₂ (LegTwist.slice 0).functor (LegTwist.slice 0).functor
    (fun _ => Sense.plain_pay (b.gain_phys p a k) le_rfl)
    (fun _ => Sense.plain_pay (b.loss_phys p a k) le_rfl) ?_
  rw [map_neg, add_comm, ← sub_eq_add_neg, sub_nonneg]
  exact (b.toll p a).monotone' (Finsupp.single_le_single.mpr k.gain_le_loss)

abbrev winchTune (l : ℕ) : b.Tune p n a w w :=
  fun t => (b.radio p n).brume _ (b.anchor p n a t) (Brume.ofMist p (Mist.z p ^ l))

abbrev mistTune (c : Mist p) : b.Tune p n a w w :=
  fun t => (b.radio p n).brume _ (b.anchor p n a t) (Brume.ofMist p c)

lemma haul_diag (t x h) :
    ((b.haul p n a w k).solo t).app x x h =
      (b.mistTune p n a w k.mist t).app (plain x) :=
  NatTrans.congr_app ((b.radio p n).winch_exact _ k (b.anchor p n a t)) _

namespace Covers

variable {b a} {D : Sheet C} (h : b.Covers D a)

def windlass : cord D a w p n ≅ cord D a w p n where
  hom := (b.haul p n a w k).map h
  inv := (b.lowerCrank p n a w k).map h
  hom_inv_id := ((b.haul p n a w k).broadcasts h).retract
    ((b.lowerCrank p n a w k).broadcasts h) (b.crank_inv p n a w k)
  inv_hom_id := ((b.lowerCrank p n a w k).broadcasts h).retract
    ((b.haul p n a w k).broadcasts h) (fun t => (b.crank_inv p n a w k t).symm)

lemma windlass_gain (t) :
    (h.windlass p n w k).hom.Allows t (t + k.gain) :=
  (b.haul p n a w k).allows h (by simp [lead])

lemma windlass_loss (t : ℝ) :
    (h.windlass p n w k).inv.Allows (t + k.loss) t :=
  (b.lowerCrank p n a w k).allows h (by simp [lead])

lemma windlass_tunes :
    h.Tunes (b.mistTune p n a w k.mist) (h.windlass p n w k).hom where
  fits t := (h.windlass_gain p n w k t).mono le_rfl (by simp)
  played x := by
    have e := ((b.haul p n a w k).broadcasts h).says x x
      (add_le_of_nonpos_right (neg_nonpos.mpr (Finsupp.single_nonneg.mpr k.gain.2)))
    rw [haul_diag] at e
    exact e

lemma pluck_mistTune (b : Cabin C) (a) (c) : Pluck (b.mistTune p n a w c) :=
  fun _ r => (b.radio p n).res_brume _ (b.anchor ..) r _

def sheen : Mist p →+ (cord D a w p n ⟶ cord D a w p n) :=
  AddMonoidHom.mk' (fun c => Pluck.cordMap (pluck_mistTune p n w b a c) h) fun x y =>
    let t (c) := Pluck.tunes (pluck_mistTune p n w b a c) h
    (t _).unique ((t x).add (t y)) fun _ => by
      rw [mistTune,map_add,map_add]

lemma sheen_tunes (c : Mist p) :
    h.Tunes (b.mistTune p n a w c) (h.sheen p n w c) :=
  Pluck.tunes (pluck_mistTune p n w b a c) h

lemma sheen_one : h.sheen p n w 1 = 𝟙 _ :=
  (h.sheen_tunes p n w 1).unique Tunes.id fun _ => by
    rw [mistTune,map_one,map_one]
    rfl

lemma sheen_mul (x y : Mist p) :
    h.sheen p n w (x*y) = h.sheen p n w x ≫ h.sheen p n w y :=
  (h.sheen_tunes p n w _).unique
    ((h.sheen_tunes p n w x).comp (h.sheen_tunes p n w y)) fun _ => by
      rw [mistTune,mul_comm,map_mul,map_mul]
      rfl

lemma windlass_hom : (h.windlass p n w k).hom = h.sheen p n w k.mist :=
  (h.windlass_tunes p n w k).unique (h.sheen_tunes p n w _) fun _ => rfl

variable (j : ℕ)

def capstan : cord D a w p n ≅ cord D a w p n :=
  h.windlass p n w (.const p j)

lemma capstan_hom : (h.capstan p n w j).hom = h.sheen p n w (Mist.z p ^ j) := by
  rw [capstan,windlass_hom,Pin.Drive.mist_const_natCast]

lemma capstan_gain (t) :
    (h.capstan p n w j).hom.Allows t (t + (j : ℝ) / p * Phase.period p) := by
  simpa [capstan,Pin.Drive.const] using! h.windlass_gain p n w (.const p j) t

lemma capstan_loss (t : ℝ) :
    (h.capstan p n w j).inv.Allows (t + j * Phase.period p) t := by
  simpa [capstan,Pin.Drive.const] using! h.windlass_loss p n w (.const p j) t

lemma capstan_tunes :
    h.Tunes (b.winchTune p n a w j) (h.capstan p n w j).hom := by
  rw [capstan_hom]
  exact h.sheen_tunes p n w _

lemma capstan_zero : (h.capstan p n w 0).hom = 𝟙 _ := by
  rw [capstan_hom,pow_zero,sheen_one]

lemma capstan_add (l) :
    (h.capstan p n w (j+l)).hom =
      (h.capstan p n w j).hom ≫ (h.capstan p n w l).hom := by
  rw [capstan_hom,pow_add,sheen_mul,capstan_hom,capstan_hom]

end Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
