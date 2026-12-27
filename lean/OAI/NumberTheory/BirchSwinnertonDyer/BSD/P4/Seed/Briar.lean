module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Thorn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Helm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Loom.HelmRed

/-!
# Band of windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open _root_.CategoryTheory CategoryTheory Category Log P2 P3 SharedCat
open Wide (Band Toll)
open Wide.Band

abbrev orchard {C : Type*} [Category* C] [Preadditive C] (X : CropSystem C) : Band C where
  B := X.piece
  tr _ _ := X.crop ..
  tr_refl := X.crop_id
  tr_tr hk _ _ hl := X.crop_comp (fun _ h => ⟨hk.trans h.1.1, h.2.2.trans_le hl⟩)
  empty h := X.isZero h
  concat := by
    intro k l m hk hl
    refine Wide.Splits.ses ⟨⟨X.crop ..,X.crop ..,?_,?_,?_,?_⟩⟩
    · exact (X.crop_comp (Set.inter_subset_left.trans (Set.Ico_subset_Ico hk le_rfl))).trans
        (X.crop_zero (by simp))
    · exact X.crop_comp_id (Set.Ico_subset_Ico hk le_rfl)
    · exact X.crop_comp_id (Set.Ico_subset_Ico le_rfl hl)
    · exact (add_comm ..).trans (X.cut hk hl)

structure Twig (R : Realization) (p : Nat.Primes) where
  x : ℝ

variable {R : Realization} {p : Nat.Primes}

abbrev Loom.twig (w : Loom R p) : Twig R p := ⟨w.x⟩

namespace Twig
variable (T : Twig R p)
variable {k l i j r s d : ℝ}

abbrev dir := realAxis T.x
abbrev w (h : 0 ≤ d) : Loom R p := ⟨T.x,d,h⟩

abbrev pane (p : Nat.Primes) := Pane.band (.finite p)


variable {a : Pole}

/-- Loss covering a p-fee. -/
def Pays (p : Nat.Primes) (a : Pole) (c : ℝ) : Prop :=
  ∀ y : AbsPlace, y.base = Place.finite p → a (.inl y) ≤ c

lemma Pays.allows (h : Pays p a d) (u : d ≤ k - i) : Allows p a k i :=
  fun y hy => (h y hy).trans u

lemma move (u : Allows p a k i) (v : Allows p a l j) :
    (pane p k l).CanMove a (pane p i j) := by
  constructor
  · simp [pane]
  · intro y _
    have : a y.lab ≤ _ := u y.1 y.2
    simp [pane]
    linarith
  · intro y _
    have t : a y.lab ≤ _ := v y.1 y.2
    have : a y.lab ≤ _ := u y.1 y.2
    simp [pane]
    rcases max_choice i j with e|e
    · left; rw [e]; linarith
    · right; rw [e]; linarith

variable [R.World]

abbrev win (k l) := ((pane p k l).obj (R.sWire T.dir)).raw
abbrev crop (k l i j) : T.win k l ⟶ T.win i j :=
  (Pane.crop (.finite p) (R.sWire T.dir) k l i j).raw

abbrev farm : CropSystem (Raw R.A) :=
  { (Pane.bands (.finite p) (R.binary_sWire T.dir)).map (RawOver.forget _) with
    piece := T.win, crop := T.crop }

abbrev branch (n : ℕ) :=
  { T.farm.map (R.eye p n) with
    piece := fun k l => (R.eye p n).obj (T.win k l)
    crop := fun k l i j => (R.eye p n).map (T.crop k l i j) }

abbrev grove (n : ℕ) := orchard (T.branch n)


variable (n : ℕ)
variable (f : R.OSat T.dir a)

abbrev look (k l i j) : (T.grove n).B k l ⟶ (T.grove n).B i j :=
  (R.eye p n).map (f.onPane ..).raw

lemma tr_look (hk : k ≤ r) (hl : l ≤ s) (u : Allows p a k i) (v : Allows p a l j) :
    (T.grove n).tr hk hl ≫ T.look n f k l i j = T.look n f r s i j := by
  let E := RawOver.forget (R.palette {T.dir}) ⋙ R.eye p n
  suffices Pane.crop (.finite p) _ r s k l ≫ f.onPane _ (pane p i j) = f.onPane _ _ from
    (E.map_comp ..).symm.trans (congrArg E.map this)
  rw [Pane.crop_move _ (R.binary_sWire _) hk]
  exact f.move_onPane (R.binary_sWire _) (R.binary_sWire _)
    (Pane.canMove_band _ hk hl) (move u v)

lemma look_tr (hi : r ≤ i) (hj : s ≤ j) (u : Allows p a k i) (v : Allows p a l j) :
    T.look n f k l i j ≫ (T.grove n).tr hi hj = T.look n f k l r s := by
  let E := RawOver.forget (R.palette {T.dir}) ⋙ R.eye p n
  suffices f.onPane (pane p k l) _ ≫ Pane.crop (.finite p) _ i j r s = f.onPane _ _ from
    (E.map_comp ..).symm.trans (congrArg E.map this)

  rw [Pane.crop_move _ (R.binary_sWire _) hi]
  exact f.onPane_move (R.binary_sWire _) (move u v) (Pane.canMove_band _ hi hj)

def sweepRep (pay : Pays p a d) : Rep (T.grove n) (T.grove n) where
  Allows k i := d ≤ k - i
  mono := by intros; linarith
  exists_toll := ⟨Toll.shift d,fun k => by simp⟩
  app _ _ := T.look n f ..
  tr_app hk hl u v := T.tr_look n f hk hl (pay.allows u) (pay.allows v)
  app_tr u v hi hj := T.look_tr n f hi hj (pay.allows u) (pay.allows v)

variable (pay : Pays p a d)

/-- Running the operator at sensor level, as a band morphism. -/
def sweep : End (T.grove n) :=
  (T.sweepRep n f pay).hom

lemma loss_sweep : Loss (T.sweep n f pay) d :=
  fun _ _ u => (T.sweepRep n f pay).allows u

lemma acts_sweep (u : d ≤ k - i) (v : d ≤ l - j) :
    Acts (T.sweep n f pay) (T.look n f k l i j) :=
  ⟨_,_,(T.sweepRep n f pay).hom_app u v⟩


variable {n} {m : ℕ} (le : m ≤ n)

abbrev daub (k l) : (T.grove n).B k l ⟶ (T.grove m).B k l :=
  (R.eval.map (CoeffMod.cast (pow_dvd_pow p.val le))).app _

lemma daub_nat (u : i ≤ k) (v : j ≤ l) :
    (T.grove n).tr u v ≫ T.daub le i j =
      T.daub le k l ≫ (T.grove m).tr u v :=
  (R.eval.map _).naturality (T.crop k l i j)

def shed : T.grove n ⟶ T.grove m :=
  (Rep.strict _ (fun u v => T.daub_nat le u v)).hom

lemma acts_shed (k l) : Acts (T.shed le) (T.daub le k l) :=
  ⟨_,_,Rep.strict_app ..⟩

lemma shed_sweep :
    T.sweep n f pay ≫ T.shed le = T.shed le ≫ T.sweep m f pay := by
  refine Acts.ext fun k j => ?_
  have u : d ≤ k - (k-d) := by linarith
  have v : d ≤ j+d-j := by linarith
  refine ⟨_,_,_,(T.acts_sweep n f pay u v).comp (T.acts_shed le ..),?_⟩
  have eq : T.look n f k (j+d) (k-d) j ≫ T.daub le (k-d) j =
      T.daub le k (j+d) ≫ T.look m f k (j+d) (k-d) j :=
    (R.eval.map _).naturality _
  rw [eq]
  exact (T.acts_shed le ..).comp (T.acts_sweep m f pay u v)


variable (n)
variable {e : ℝ}

lemma shrink_humid (h : 0 ≤ d) (g : 0 ≤ e) (le : (T.w g).peg ≤ (T.w h).peg) (b) :
    (T.w h).humid n b ≫ QSlot.shrink _ le =
      QSlot.shrink _ le ≫ (T.w g).humid n b := by
  exact (TowerEnd.res_slot ..).symm


lemma prefix_helm (h : 0 ≤ d) (g : 0 ≤ e) (k) (le : k+e ≤ k+d) (b) :
    (T.grove n).tr (le_refl k) le ≫ (T.w g).helm n k b =
      (T.w h).helm n k b ≫ (T.grove n).tr le_rfl le := by
  let u := T.w h
  let v := T.w g
  let S := u.table n
  let D := (u.pane k).τ
  have i : u.Fits k D := u.fits k
  have j : v.Fits k D := by
    refine ⟨?_,v.peg_eq k⟩
    intro x _
    simp [D,Loom.pane,Pane.τ_lab]
  have sm : v.peg ≤ u.peg :=
    (STw.width_le ..).mpr (show e ≤ d by linarith)
  let r : u.caseP n k ⟶ v.caseP n k :=
    S.breezeOver.map (Pane.crop (.finite p) (R.sWire T.dir) k (k+d) k (k+e))
  suffices r ≫ v.tap n k b = u.tap n k b ≫ r by
    have t := congrArg S.read.map this
    rw [Functor.map_comp,Functor.map_comp] at t
    exact t
  have m : (u.rep n).map r ≫ v.flash n k D =
      u.flash n k D ≫ (u.pick n D).map (QSlot.shrink _ sm) := by
    unfold r
    rw [Pane.crop_move _ (R.binary_sWire _) le_rfl]
    exact S.breeze.move_flash_shrink i j sm (by simp [Loom.pane])
  apply v.test n j
  rw [Functor.map_comp,Functor.map_comp,assoc,assoc,m,v.tap_flash n j,
    ← assoc,m,assoc,u.tap_flash_assoc n i,
    ← Functor.map_comp,T.shrink_humid n h g sm,Functor.map_comp]
  rfl


lemma shift_helm (h : 0 ≤ d) (u : i ≤ k) (b) :
    (T.grove n).tr u (add_le_add_left u d) ≫ (T.w h).helm n i b =
      (T.w h).helm n k b ≫ (T.grove n).tr u (add_le_add_left u d) := by
  have x := (T.w h).helm_commute n (f := Sat.id _) (Allows.zero u) b
  rw [Loom.scan,Loom.run_id _ u] at x
  exact x.symm

lemma tr_helm (h : 0 ≤ d) (g : 0 ≤ e) (u : i ≤ k) (v : i+e ≤ k+d) (b) :
    (T.grove n).tr u v ≫ (T.w g).helm n i b =
      (T.w h).helm n k b ≫ (T.grove n).tr u v := by
  have h₁ : k+d ≤ k+max d e := by gcongr; exact le_max_left ..
  have h₂ : i+e ≤ i+max d e := by gcongr; exact le_max_right ..
  have hd : 0 ≤ max d e := le_sup_of_le_left h
  refine Rep.via_long (T.grove n) h₁ ?_
  rw [Wide.BandData.tr_tr_assoc,
    ← Wide.BandData.tr_tr_assoc _ u (add_le_add_left u _) le_rfl h₂,
    T.prefix_helm n hd g,← assoc,T.shift_helm n hd,assoc,
    ← assoc _ _ ((T.grove n).tr u v),T.prefix_helm n hd h,
    assoc,Wide.BandData.tr_tr,Wide.BandData.tr_tr]


def bud (k l : ℝ) (b : Mist p) {d : ℝ} (h : 0 ≤ d) (e : k+d = l) :
    End ((T.grove n).B k l) := by
  subst l
  exact (T.w h).helm n k b

/-- All-interval action, default zero on reversed intervals. -/
def foliage (b : Mist p) (k l : ℝ) : End ((T.grove n).B k l) :=
  if h : k ≤ l then T.bud n k l b (sub_nonneg.mpr h) (by linarith) else 0

lemma foliage_w (h : 0 ≤ d) (k b) :
    T.foliage n b k (k+d) = (T.w h).helm n k b := by
  have eq (c : ℝ) (hc : 0 ≤ c) (t : k+c = k+d) :
      T.bud n k (k+d) b hc t = (T.w h).helm n k b := by
    have : c = d := by linarith
    subst c
    rfl
  rw [foliage,dite_eq_left (by linarith),eq]


lemma foliage_nat (b : Mist p) (u : i ≤ k) (v : j ≤ l) :
    (T.grove n).tr u v ≫ T.foliage n b i j =
      T.foliage n b k l ≫ (T.grove n).tr u v := by
  rcases le_total l k with h | h
  · exact ((T.grove n).empty h).eq_of_src ..
  rcases le_total j i with g | g
  · exact ((T.grove n).empty g).eq_of_tgt ..
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le h
  obtain ⟨e,he,rfl⟩ := exists_nonneg_add_of_le g
  rw [T.foliage_w n he,T.foliage_w n hd]
  exact T.tr_helm n hd he u v b

def stem (b : Mist p) : End (T.grove n) :=
  (Rep.strict (T.foliage n b) (fun u v => T.foliage_nat n b u v)).hom

lemma acts_stem (h : 0 ≤ d) (k b) :
    Acts (T.stem n b) (show End ((T.grove n).B k (k+d)) from (T.w h).helm n k b) := by
  rw [← T.foliage_w n h]
  exact ⟨_,_,Rep.strict_app ..⟩

end Twig

lemma by_span {C : Type*} [Category* C] [Preadditive C] {X Y : Band C} {f g : X ⟶ Y}
    (c : ℝ)
    (h : ∀ (d : ℝ), 0 ≤ d → ∀ k i, k-i = c →
      ∃ a : X.B k (k+d) ⟶ Y.B i (i+d), Acts f a ∧ Acts g a) :
    f = g := by
  refine Acts.ext fun k j => ?_

  obtain ⟨_,ha,hb⟩ := h _ (le_max_left 0 (j-(k-c))) k (k-c) (by linarith)
  have u : j ≤ k-c + max 0 (j-(k-c)) := by linarith [le_max_right 0 (j-(k-c))]
  exact ⟨_,_,_,ha.post le_rfl u,hb.post le_rfl u⟩

lemma by_span0 {C : Type*} [Category* C] [Preadditive C] {X Y : Band C} {f g : X ⟶ Y}
    (h : ∀ (d : ℝ), 0 ≤ d → ∀ k,
      ∃ a : X.B k (k+d) ⟶ Y.B k (k+d), Acts f a ∧ Acts g a) :
    f = g := by
  refine by_span 0 fun d hd k i e => ?_
  obtain rfl := sub_eq_zero.mp e
  exact h d hd _

namespace Twig
variable [R.World] (T : Twig R p) (n : ℕ)
variable {a : Pole} {d : ℝ}

/-- The integral multiplier algebra. -/
def sap : Mist p →+* End (T.grove n) where
  toFun := T.stem n
  map_one' := by
    refine by_span0 fun d hd k => ⟨_,T.acts_stem n hd k 1,?_⟩
    rw [map_one]
    exact Acts.id ..
  map_mul' b c := by
    refine by_span0 fun d hd k => ⟨_,T.acts_stem n hd k (b*c),?_⟩
    rw [map_mul]
    exact (T.acts_stem n hd k b).mul (T.acts_stem n hd k c)
  map_zero' := by
    refine by_span0 fun d hd k => ⟨_,T.acts_stem n hd k 0,?_⟩
    rw [map_zero]
    exact Acts.zero
  map_add' b c := by
    refine by_span0 fun d hd k => ⟨_,T.acts_stem n hd k (b+c),?_⟩
    rw [map_add]
    exact (T.acts_stem n hd k b).add (T.acts_stem n hd k c)


lemma fits_sap (b) : Hom.Fits (T.sap n b) 1 := Rep.strict_fits _ _
lemma loss_sap (b) : Loss (T.sap n b) 0 := Loss.strict (T.fits_sap n b)

lemma acts_sap (h : 0 ≤ d) (k b) :
    Acts (T.sap n b) (show End ((T.grove n).B k (k+d)) from (T.w h).helm n k b) :=
  T.acts_stem n h k b

lemma acts_sweep_w (h : 0 ≤ d) {c k i} (f : R.OSat T.dir a)
    (pay : Pays p a c) (u : c ≤ k-i) :
    Acts (T.sweep n f pay)
      (show (T.grove n).B k (k+d) ⟶ (T.grove n).B i (i+d) from
        (T.w h).scan n k i f) :=
  T.acts_sweep n f pay u (show c ≤ k+d - (i+d) by linarith)

lemma comm (pay : Pays p a d) (f : R.OSat T.dir a) (b) :
    Commute (T.sweep n f pay) (T.sap n b) := by
  refine by_span d fun e he k i u => ?_
  have A := T.acts_sweep_w n he f pay u.ge
  refine ⟨_,A.mul (T.acts_sap n he k b),?_⟩
  rw [(T.w he).helm_commute n (pay.allows u.ge) f]
  exact (T.acts_sap n he i b).mul A


lemma sap_congr {b c} (h : Mist.red p n b = Mist.red p n c) : T.sap n b = T.sap n c := by
  refine by_span0 fun d hd k => ⟨_,T.acts_sap n hd k b,?_⟩
  let w := T.w hd
  have eq : w.humid n b = w.humid n c :=
    congrArg (fun x => TowerEnd.slot _ ((w.moored n).live 1)
      (((w.table n).sky 1).op () x)) h
  have et : w.helm n k b = w.helm n k c := by
    change (w.table n).read.map (w.tap _ _ _) = (w.table n).read.map (w.tap _ _ _)
    rw [Loom.tap,Loom.tap,eq]
  rw [et]
  exact T.acts_sap n hd k c

variable {m n}

lemma shed_sap (le : m ≤ n) (b) :
    T.sap n b ≫ T.shed le = T.shed le ≫ T.sap m b := by
  refine by_span0 fun d hd k => ⟨_,(T.acts_sap n hd k b).comp (T.acts_shed le _ _),?_⟩
  have e := (T.w hd).helm_reduce le k b
  change _ ≫ T.daub le k (k+d) = T.daub le k (k+d) ≫ _ at e
  rw [e]
  exact (T.acts_shed le _ _).comp (T.acts_sap m hd k b)

end Twig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
