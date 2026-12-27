module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coefficient


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}


namespace Trial

open Common Wide

variable (T : Trial C) (e : T.E)

/-- A leg: one endpoint with its sign on this road. -/
structure Leg where
  i : T.I
  le : vx T.S i ≤ e.a
  switch : (dot i).CanSwitch e.a.val e.t e.c
  s : ℤˣ
  sign : ∀ t g, e.a.val.Positive t g →
    gaussChar (g i.val / g e.a.val.root) = s

abbrev root : T.Leg e where
  i := e.rt
  le := e.le_rt
  switch := e.rt_switch
  s := 1
  sign _ _ _ := by rw [e.root,div_self',map_one]

abbrev leaf (h : e.Good) : T.Leg e where
  i := e.lf
  le := e.le_lf
  switch := e.lf_switch
  s := h.signed.choose
  sign t g p := by
    rw [div_eq_mul_inv]
    exact h.signed.choose_spec _ _ (p e.lf.val ⟨e.lf_mem,e.move⟩)

abbrev start (i : T.I) (c : ℝ) := Betti.star (T.seat i) c

namespace Leg

variable {T e} (l : T.Leg e)

abbrev signed : Betti.band C (T.seat l.i) ⟶ Betti.band C (T.stage e) :=
  (l.s : ℤ) • (Ribbon.res C _ _).localMap arch

lemma fits : l.signed.Fits ((dot l.i).shiftFee e.a.val arch) := by
  have h := Ribbon.scalar_fits (T.seat_valid _) (T.stage_valid e) l.le (T.base_le e) arch
  unfold signed
  rcases Int.units_eq_one_or l.s with r | r
  · rw [r, Units.val_one,one_smul]; exact h
  · rw [r, Units.val_neg, Units.val_one,neg_smul,one_smul]; exact h.neg

lemma link : Ribbon.Link C (T.start l.i e.t) (T.term e) :=
  Ribbon.primary_link (T.seat_valid _) (T.stage_valid e) l.le (T.base_le e) l.switch _

lemma color :
    (Ribbon.res C (T.start l.i e.t) (T.term e)).localMap arch ≫
      (Betti.color (T.stage_valid e) e.c).hom =
    (Betti.color (T.seat_valid _) e.t).hom ≫ l.signed :=
  Betti.sign _ _ l.link
    (Ribbon.betti_link (T.seat_valid _) (T.stage_valid _) l.le (T.base_le e) _)
    (Ribbon.scalar_link (T.seat_valid _) (T.stage_valid _) l.le (T.base_le e))
    l.sign

end Leg

section

variable (p : Nat.Primes) (n : ℕ) {X Y Z : Ribbon}

abbrev bandAt (C : Context) (X : Ribbon) (p : Nat.Primes) (n : ℕ) :=
  (X.freeze C p n).band arch

abbrev modBand (f : X.arch C ⟶ Y.arch C) : bandAt C X p n ⟶ bandAt C Y p n :=
  f.push _ _ _

lemma modBand_comp (f : X.arch C ⟶ Y.arch C) (g : Y.arch C ⟶ Z.arch C) :
    modBand p n (f ≫ g) = modBand p n f ≫ modBand p n g :=
  Band.Hom.push_comp ..

lemma modBand_id : modBand p n (𝟙 (X.arch C)) = 𝟙 _ :=
  Band.Hom.push_id ..

variable (hx : X.Valid C)

/-- After reduction, the color identification is still strict. -/
abbrev palette (c : ℝ) :
    bandAt C (Betti.star X c) p n ≅ bandAt C (X.tag 1) p n where
  hom := modBand p n (Betti.color hx c).hom
  inv := modBand p n (Betti.color hx c).inv
  hom_inv_id := by rw [← modBand_comp,Iso.hom_inv_id,modBand_id]
  inv_hom_id := by rw [← modBand_comp,Iso.inv_hom_id,modBand_id]

lemma palette_fits (c) : (palette p n hx c).hom.Fits 1 :=
  (Betti.color_fits hx c).push _ _ _

lemma palette_inv (c) : (palette p n hx c).inv.Fits 1 :=
  (Betti.inv_fits hx c).push _ _ _

abbrev channel (C : Context) (p : Nat.Primes) (n : ℕ) (X Y : Ribbon) :
    X.freeze C p n ⟶ Y.freeze C p n :=
  Ribbon.freezeMap p n (Ribbon.res C X Y)

lemma color_le {c d : ℝ} (h : c ≤ d) :
    (Ribbon.res C (Betti.star X c) (Betti.star X d)).localMap arch ≫
      (Betti.color hx d).hom = (Betti.color hx c).hom := by
  rw [Betti.sign hx hx (Ribbon.primary_le_link hx h _)
    (Ribbon.betti_link hx hx le_rfl le_rfl _) (Ribbon.scalar_link hx hx le_rfl le_rfl)
    (s := 1) (by intros; rw [div_self',map_one])]
  simp [Ribbon.res_self (hx.tag 1)]

lemma palette_le {c d : ℝ} (h : c ≤ d) :
    (channel C p n (Betti.star X c) (Betti.star X d)).localMap arch ≫
      (palette p n hx d).hom = (palette p n hx c).hom :=
  (modBand_comp p n ((Ribbon.res C (Betti.star X c) (Betti.star X d)).localMap arch)
    (Betti.color hx d).hom).symm.trans <| congrArg (modBand p n) (color_le hx h)

end

section
variable (p : Nat.Primes) (n : ℕ)

abbrev stage_band := bandAt C ((T.stage e).tag 1) p n
abbrev stage_palette := palette p n (T.stage_valid e) e.c
abbrev seat_band (i) := bandAt C ((T.seat i).tag 1) p n
abbrev seat_palette (i) := palette p n (T.seat_valid i)

namespace Leg

variable {T e} (l : T.Leg e)

abbrev arrow : T.seat_band p n l.i ⟶ T.stage_band e p n :=
  modBand p n l.signed

lemma inc :
    (channel C p n (T.start l.i e.t) (T.term e)).localMap arch ≫
      (T.stage_palette e p n).hom =
    (T.seat_palette p n l.i e.t).hom ≫ l.arrow p n := by
  apply (modBand_comp p n ((Ribbon.res C (T.start l.i e.t) (T.term e)).localMap arch)
    (Betti.color (T.stage_valid e) e.c).hom).symm.trans
  rw [l.color]
  exact modBand_comp ..

lemma regular : (l.arrow p n).Allows 0 0 :=
  (l.fits.push _ _ _).allows (by
    unfold Toll.edge Stars.Aster.shiftFee
    simp)

end Leg

/-! ## Piece and reading at reduction modulo a prime power -/

abbrev pane := (T.term e).freeze C p n

/-- Finite arc term $J_E$. -/
abbrev JE := (T.pane e p n).E (T.pole e)

abbrev head := -(T.pole e arch)

lemma stage_fits : (T.stage_palette e p n).hom.Fits 1 := palette_fits _ _ _ _

/-- $J_E$ to the arch band in Betti coordinates. -/
def shine : T.JE e p n ⟶ (T.stage_band e p n).J (T.head e) :=
  (T.pane e p n).jetRead arch (T.budget_high e) le_rfl ≫
    (T.stage_palette e p n).hom.mapJ ((T.stage_fits e p n).refl _)

abbrev read (k : ℝ) :=
  T.shine e p n ≫ (T.stage_band e p n).jetπ _ k

lemma read_eq (k) :
    T.read e p n k = (T.pane e p n).read arch k (T.budget_high e) le_rfl ≫
    (T.stage_palette e p n).hom.app ((T.stage_fits e p n).refl _) ((T.stage_fits e p n).refl _) := by
  rw [read,shine,Category.assoc,Band.Hom.mapJ_π _ _ ((T.stage_fits e p n).refl _),jetRead_π_assoc]

lemma read_tr {k l} (h : k ≤ l) :
    T.read e p n l ≫ (T.stage_band e p n).tr le_rfl h = T.read e p n k := by
  rw [read,Category.assoc,Band.jetπ_tr]

lemma read_mono {k} (h : T.detect e ≤ k) : Mono (T.read e p n k) := by
  let g := palette_inv p n (T.stage_valid e) e.c
  have m : Mono (T.read e p n (T.detect e) ≫ (T.stage_palette e p n).inv.app (g.refl _) (g.refl _)) := by
    rw [read_eq, Category.assoc, Band.Hom.app_cancel (Iso.hom_inv_id _), Category.comp_id]
    exact (T.pane e p n).exact.detect (T.budget e).below (T.budget_high e) (T.budget e).bump
  rw [← T.read_tr e p n h,Category.assoc] at m
  exact @mono_of_mono _ _ _ _ _ _ _ m

abbrev record (k) := Betti.record (T.stage_valid e) (T.budget_high e) k

lemma read_record (k) : (C.R.eye p n).map (T.record e k) = T.read e p n k := by
  rw [record,Betti.record,Functor.map_comp,read_eq]
  refine congrArg ((T.pane e p n).read arch k (T.budget_high e) le_rfl ≫ ·) ?_
  exact (Band.Hom.push_app (Pin.eval C p n) ((T.term e).canFreeze C p n |>.band arch)
    (((T.stage e).tag 1).canFreeze C p n |>.band arch) _
    ((Betti.color_fits (T.stage_valid e) e.c).refl _)
    ((Betti.color_fits (T.stage_valid e) e.c).refl _)).symm

end

lemma root_fits : (T.root e).signed.Fits 1 := by
  have h : (T.root e).signed.Fits ((dot e.rt).shiftFee e.a.val arch) := (T.root e).fits
  rw [Stars.Aster.shiftFee_same e.same] at h
  exact h

lemma leaf_fits (h : e.Good) : (T.leaf e h).signed.Fits (T.toll e) := by
  have k : (T.leaf e h).signed.Fits ((dot e.lf).shiftFee e.a.val arch) := (T.leaf e h).fits
  rw [Stars.Aster.shiftFee_move e.move] at k
  exact k

namespace Round

variable {T} (R : T.Round)

abbrev rt (i : R.Index) := T.root i
abbrev lf (i : R.Index) := T.leaf i (R.good _ i.property)

variable (p : Nat.Primes) (n : ℕ)

abbrev test : Rig R.script C.R.sat.RAb where
  X i := T.seat_band p n i
  Y i := T.stage_band i p n
  rt i := (R.rt i).arrow p n
  lf i := (R.lf i).arrow p n
  rt_fits _ := (T.root_fits _).push _ _ _
  lf_fits _ := (T.leaf_fits _ _).push _ _ _
  Piece i := T.JE i p n
  read i := T.read i p n
  read_tr i := T.read_tr i p n

lemma ray (i : R.Index) : (R.test p n).ray i = T.shine i p n :=
  Band.jet_ext _ (fun k => (R.test p n).ray_π i k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Round
