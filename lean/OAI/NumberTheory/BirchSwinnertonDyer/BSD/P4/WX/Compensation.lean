module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.StepFee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rendering
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High

/-!
# Rollback from compensation

`works_height` proves the rollback rule at the height fee.
We render rollback (charged in legs) using ordinary compensated
cutoff reversal (free, modifies extra Tate letters).
`Rucksack` gives control over the bracketing in these calculations.
The `offset` (compensator) and `extra` letters together make
the Tate pairs in the coat.
-/

@[expose] public section
noncomputable section

/-! ## Packaging compensations -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg
variable {C : Context} {W : WX C}
variable {x y u v : W.α → Wrd W.I}

/-- A right padding realizes the fee. -/
structure Rucksack (W : WX C) (y z : W.α → Wrd W.I) (fee : W.T) extends Coat W.b W.I where
  fval : toCoat.fee = fee
  weave (i) : WW.Weave (y i * z i) (toCoat.satin i).word
  validL : W.Valid y
  validR : W.Valid z

namespace Rucksack

variable {d : W.T} (r : W.Rucksack y v d)

def cover (x : W.α → Wrd W.I) :
    Cover W.b x (fun i => (x i * y i) * v i) where
  toCoat := r.toCoat
  weave i := (WW.Weave.assoc ..).trans (.prod (.refl _) (r.weave i))

@[simp] lemma fee_cover (x : W.α → Wrd W.I) : (r.cover x).fee = d := r.fval

lemma e_apply (i) (k) : (r.cover x).e i k = k.1.1 := rfl

include r in lemma valid (hx : W.Valid x) : W.Valid (fun i => (x i * y i) * v i) :=
  (hx.mul r.validL).mul r.validR

def exchange (r : W.Rucksack y v d) : W.Rucksack v y d where
  toCoat := r.toCoat
  fval := r.fval
  weave i := (WW.Weave.swap ..).trans (r.weave i)
  validL := r.validR
  validR := r.validL

def nil (W : WX C) : W.Rucksack (fun _ => 1) (fun _ => 1) 0 where
  toCoat := .one _ _
  fval := rfl
  weave _ := .rUnit _
  validL := .one _ W.allows
  validR := .one _ W.allows

def join {e} (s : W.Rucksack x u e) (r : W.Rucksack y v d) :
    W.Rucksack (fun i => x i * y i) (fun i => u i * v i) (e + d) where
  toCoat := s.toCoat.mul r.toCoat
  fval := by
    calc _ = s.toCoat.fee + r.toCoat.fee := by simp [Coat.fee, Coat.mul]
         _ = _ := by rw [s.fval, r.fval]
  weave i := (WW.Weave.interchange ..).trans ((s.weave i).prod (r.weave i))
  validL := s.validL.mul r.validL
  validR := s.validR.mul r.validR

def recost {e} (h : d = e) : W.Rucksack y v e :=
  h ▸ r

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

abbrev put (a : Letter) (j : W.I) (c : W.α → ℝ) (i : W.α) := Wrd.ins a j (c i)

variable (hb : W.b.Light) (a : Letter) (j : W.I)
variable {c t : W.α → ℝ} (hc : Lin W.b.u c) (ht : Lin W.b.u t)

include hb hc in
lemma ok : W.Valid (put a j c) :=
  .ins hb W.allows (C.model.mem_alphabet a) _ hc

/-- Signed leg interval at j. Per-unit price. -/
abbrev fare (hc : Lin W.b.u c) (ht : Lin W.b.u t) : W.T :=
  LegTwist.oneLeg j (ClosedLeg.run hb a hc ht)

lemma fare_self : fare hb a j hc hc = 0 := by
  unfold fare
  rw [show ClosedLeg.run hb a hc hc = 0 from ?_, map_zero]
  ext
  simp [Letter.run]

def pair : W.Rucksack (put (.minus Primary.tate) j c) (put (.plus Primary.tate) j t)
    (LegTwist.oneLeg j (ClosedLeg.band hb hc ht)) where
  toCoat := .pair hb j hc ht
  fval := by
    refine congrArg LegTwist.legs (funext fun k => ?_)
    simp only [Coat.pair, Pi.single_apply]
  weave _ := .refl _
  validL := ok hb _ _ hc
  validR := ok hb _ _ ht

abbrev complement (a : Letter) := a.complement
abbrev fellow (a : Letter) : Letter := ⟨Primary.tate, a.neg⟩

def orient : W.Rucksack (put (complement a) j c) (put (fellow a) j t)
    (fare hb a j hc ht) := by
  rcases a with ⟨_, _|_⟩
  · exact pair hb j hc ht
  · exact exchange (pair hb j ht hc)

end Rucksack
end BSD.P4.WX

/-! ## Render compensated cutoff steps as leg-priced Works -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Rucksack

variable {C : Context} {W : WX C}
variable (hb : W.b.Light) (a : Letter) (j : W.I)
variable {c d : W.α → ℝ} (hc : Lin W.b.u c) (hd : Lin W.b.u d)

/-- Rollback price. -/
abbrev price (hc : Lin W.b.u c) (hd : Lin W.b.u d) :=
  a.height • fare hb a j hc hd

abbrev rolled (c d : W.α → ℝ) (i) :
    WOp (put a j d i) (put a j c i) :=
  WOp.rollFee a j (c i) (d i) a.height

lemma permit (h : ∀ i, a.Before (c i) (d i) ∨ a.prim = Primary.tate) :
    W.station.Permit .glob (price hb a j hc hd) (rolled a j c d) where
  wf := trivial
  single i := WOp.single_rollFee _ _ _ _ _ _
  avail i := WOp.rollFee_height_avail j (h i)
  src := gateSlot trivial (ok hb a j hd)
  tgt := gateSlot trivial (ok hb a j hc)
  cost i := by
    simp [rolled, dial, price, fare]

lemma price_tate (ht : a.prim = Primary.tate) :
    price hb a j hc hd = fare hb a j hc hd :=
  by rw [price, Letter.height, ht, Primary.height_tate, one_smul]

private def swap {I : Type} (x y z : Wrd I) : WW.Weave (x * y * z) (z * y * x) :=
  (WW.Weave.swap ..).trans <| ((WW.Weave.refl _).prod (.swap _ _)).trans (.symm (.assoc ..))

/-- For Tate this works both ways (opposite price reversing direction). -/
lemma works_tate (neg : Bool) :
    let t : Letter := ⟨Primary.tate, neg⟩
    W.station.Works .glob (price hb t j hc hd) (rolled t j c d) := by
  intro t
  let x := put t j d
  let y := put t j c
  let u := put (complement t) j c
  let r := orient hb t j hc hc
  let s := orient hb t j hc hd
  refine Render.works (r := r.cover x) (s := s.cover y)
    ⟨permit hb t j hc hd (fun _ => .inr rfl),
     W.old.weave (r.valid (ok hb t j hd)) (s.valid (ok hb t j hc))
      (fun i => swap (x i) (u i) (y i)), ?_, ?_⟩
  · rw [fee_cover, fee_cover, fare_self, map_zero, price_tate hb t j hc hd rfl]
  · intro i p l
    rw [rolled, WOp.mat_rollFee, Cover.mat_weave]
    ext
    rw [Satin.perm_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have : Subsingleton (y i).ι := by
      cases neg <;> exact inferInstanceAs (Subsingleton Unit)
    rw [ite_eq_left ((s.cover y).e i |>.injective (Subsingleton.elim _ _)),
      ite_eq_left (Subsingleton.elim _ _)]

lemma price_self : price hb a j hc hc = 0 := by rw [price, fare_self, smul_zero]

abbrev copies (n : ℕ) (d : W.α → ℝ) (i : W.α) :=
  ((WW.atom a ()).repeated n).focus j (d i)

def tower (n : ℕ) : W.Rucksack (copies a.complement j n c)
    (copies (fellow a) j n d) (n • fare hb a j hc hd) := by
  induction n with
  | zero => exact (nil W).recost (zero_smul ..).symm
  | succ n ih =>
    exact ((orient hb a j hc hd).join ih).recost (succ_nsmul' ..).symm

abbrev offset (d : W.α → ℝ) (i) := a.ballast.focus j (d i)
abbrev extra := copies (fellow a) j a.height

/-- Pay the rollback price by appending these two words. -/
def compensate : W.Rucksack (offset a j c) (extra a j d) (price hb a j hc hd) :=
  tower hb a j hc hd a.height

open scoped Kronecker

/-- Reverse a cutoff change. Render the compensated change. -/
lemma works_before (h : ∀ i, a.Before (c i) (d i)) :
    W.station.Works .glob (price hb a j hc hd) (rolled a j c d) := by
  let r := compensate hb a j hd hd
  let s := compensate hb a j hc hd
  refine Render.works (r := r.cover _) (s := s.cover _)
    ⟨permit hb a j hc hd (fun i => .inl (h i)),
     (Station.Ports.reverse (S := W.old) a j c d h
      ((ok hb a j hc).mul s.validL) ((ok hb a j hd).mul r.validL)).right r.validR, ?_, ?_⟩
  · rw [fee_cover, fee_cover, price_self, map_zero]
  · intro i p l
    rw [rolled, WOp.mat_rollFee, WOp.mat_right, WOp.mat_reverse,
      Matrix.one_kronecker_one]
    ext b k
    rw [Matrix.one_apply, Matrix.submatrix_apply, Matrix.one_apply]
    exact if_congr (((r.cover (put a j d)).e i).injective.eq_iff).symm rfl rfl

lemma works_height (h : (∀ i, a.Before (c i) (d i)) ∨ a.prim = Primary.tate) :
    W.station.Works .glob (price hb a j hc hd) (rolled a j c d) := by
  rcases h with h|h
  · exact works_before hb a j hc hd h
  · rcases a with ⟨a, neg⟩
    cases (show a = Primary.tate from h)
    exact works_tate hb j hc hd neg

end Rucksack
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
