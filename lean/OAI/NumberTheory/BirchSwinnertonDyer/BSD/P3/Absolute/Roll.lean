module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Offset
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Laurent localization

One ledger, `roll`, with a switch `t` (Laurent, as opposed to
integral/“disc”). On the active axes the chosen cofinal shifts
increase at our prime and also on an away pin (for conveniently
placing all the rectangular constructions). The latter pin is
invisible on the completion. The radial kernel is the union of the
completed ones.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open scoped FastTower
variable {C : Type u} [Category.{v} C] [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
variable [Fintype I]
variable {P Q R : Runs I p} {D E : T I p} {i j k : I} {t : Prop}

-- allowing uniform ambient assumptions

namespace FastRoll
scoped instance (priority := high) : HasColimitsOfShape ℕ C := inferInstance
scoped instance (priority := high) (X : ℕ ⥤ C) : HasColimit X := inferInstance
end FastRoll
open scoped FastRoll

abbrev Day (t : Prop) (P : Runs I p) (D : T I p) := nextDay t P.active D

namespace Ledger
variable (B : Ledger I p (Stop p) C)

def film (t : Prop) (P : Runs I p) (D : T I p) : ℕ ⥤ C where
  obj n := B.finish.obj P (Day t P D n)
  map g := B.finish.up P (next_mono (leOfHom g))
  map_id _ := B.finish.tr_id ..
  map_comp _ _ := (B.finish.tr_comp ..).symm

def pan (t) (h : P ≤ Q) (d : D ≤ E) : B.film t P D ⟶ B.film t Q E where
  app n := B.finish.tr h (next_tr t h d n)
  naturality _ _ g := (B.finish.tr_comp _ (next_mono (leOfHom g)) _ _).trans
    (B.finish.tr_comp ..).symm

def roll (t : Prop) : Ledger I p (Event p) C where
  obj P D := colimit (B.film t P D)
  tr h d := colimMap (B.pan t h d)
  tr_id P D := by
    have e : B.pan t (le_refl P) (le_refl D) = 𝟙 _ := NatTrans.ext
      (funext fun n => B.finish.tr_id _ (Day t P D n))
    rw [e]; exact colim.map_id _
  tr_comp h d k e := by
    have eq : B.pan t h d ≫ B.pan t k e = B.pan t (h.trans k) (d.trans e) := NatTrans.ext
      (funext fun n => B.finish.tr_comp h (next_tr t h d n) k (next_tr t k e n))
    rw [← eq]; exact (colim.map_comp _ _).symm

def ι (t P D n) : B.finish.obj P (Day t P D n) ⟶ (B.roll t).obj P D :=
  colimit.ι (B.film t P D) n

@[reassoc]
lemma ι_tr (h : P ≤ Q) (d : D ≤ E) (n) :
    B.ι t P D n ≫ (B.roll t).tr h d =
    B.finish.tr h (next_tr t h d n) ≫ B.ι t Q E n :=
  ι_colimMap (B.pan t h d) n

@[reassoc]
lemma step_ι (t P D) {n m} (h : n ≤ m) :
    B.finish.up P (next_mono h) ≫ B.ι t P D m = B.ι t P D n :=
  colimit.w (B.film t P D) (homOfLE h)

lemma roll_ext {A : C} {f g : (B.roll t).obj P D ⟶ A}
    (h : ∀ n, B.ι _ _ _ n ≫ f = B.ι _ _ _ n ≫ g) : f = g :=
  colimit.hom_ext (F := B.film t P D) h

def desc {A : C} (f : ∀ n, B.finish.obj P (Day t P D n) ⟶ A)
    (hf : ∀ {n m} (h : n ≤ m), B.finish.up P (next_mono h) ≫ f m = f n) :
    (B.roll t).obj P D ⟶ A :=
  colimit.desc (B.film t P D)
    ⟨A,⟨f,fun _ _ g => (hf (leOfHom g)).trans (Category.comp_id _).symm⟩⟩

@[reassoc]
lemma ι_desc {A : C} (f : ∀ n, B.finish.obj P (Day t P D n) ⟶ A) (hf) (n) :
    B.ι _ _ _ n ≫ B.desc f hf = f n :=
  colimit.ι_desc _ _

def start (t P D) : B.finish.obj P D ⟶ (B.roll t).obj P D :=
  B.finish.up P (le_next t P.active D 0) ≫ B.ι _ _ _ 0

@[reassoc]
lemma start_tr (h : P ≤ Q) (d : D ≤ E) :
    B.start t P D ≫ (B.roll t).tr h d =
    B.finish.tr h d ≫ B.start t Q E := by
  rw [start,start,Category.assoc,ι_tr,tr_comp_assoc,tr_comp_assoc]

lemma step_start (t P D n) :
    B.finish.up P (le_next t P.active D n) ≫ B.ι _ _ _ n =
      B.start t P D := by
  rw [start,← B.step_ι _ _ _ n.zero_le,tr_comp_assoc]

lemma start_iso (hc : ¬ t ∨ P.active = ∅) (D) : IsIso (B.start t P D) := by
  refine ⟨B.desc (fun _ => B.finish.up P (next_constant hc).le)
    (fun _ => B.finish.tr_comp ..), ?_, ?_⟩
  · rw [start,Category.assoc,ι_desc,tr_comp,tr_id]
  · apply B.roll_ext; intro n
    rw [ι_desc_assoc, ← B.step_start _ _ _ n, tr_comp_assoc, tr_id,
      Category.id_comp,Category.comp_id]

variable [Abelian C] [SubobjectComplete C]

lemma image_roll {A : C} (f : (B.roll t).obj P D ⟶ A) :
    imageSubobject f = ⨆ n, imageSubobject (B.ι _ _ _ n ≫ f) :=
  (colimit.isColimit (B.film t P D)).image_eq_iSup f

lemma top_roll (t P D) : ⨆ n, imageSubobject (B.ι t P D n) = ⊤ :=
  (colimit.isColimit (B.film t P D)).iSup_image_eq_top

lemma ideal_roll (t P D e) :
    (B.roll t).ideal P D e =
      ⨆ n, (B.finish.ideal P (Day t P D n) e).push (B.ι _ _ _ n) := by
  rw [ideal,B.image_roll]
  refine iSup_congr fun n => ?_
  rw [ι_tr,Subobject.image_comp]
  congr 1
  exact B.finish.image_up _ (sub_add_eq_add_sub ..)

omit [SubobjectComplete C] in
lemma ι_image_mono [SubobjectComplete C] : Monotone (fun n => imageSubobject (B.ι t P D n)) :=
  fun _ _ h => by
    dsimp only
    rw [← B.step_ι _ _ _ h, Subobject.image_comp]
    exact Subobject.push_le_image ..

lemma roll_le [AB5OfSize.{0,0} C] {S U : Subobject ((B.roll t).obj P D)}
    (h : ∀ n, S.pull (B.ι _ _ _ n) ≤ U.pull (B.ι _ _ _ n)) : S ≤ U := by
  rw [← inf_top_eq S, ← B.top_roll t P D, Subobject.inf_iSup_of_monotone B.ι_image_mono]
  apply iSup_le; intro n
  rw [inf_comm, ← Subobject.push_pull]
  exact Subobject.push_le_iff_le_pull.mpr (h n)

end Ledger

variable [Abelian C] [SubobjectComplete C]
variable {W V : Coloring} {X Y Z : Tile p W} {r a b : ℝ} {F : Cut Seam}

open WeilGroup

namespace Ledger
variable (B : Ledger I p (Stop p) C)

/-- Radial kernel for the roll ledger. -/
def dust (t P D) (i j : I) (X Y : Tile p W) (r : ℝ) :
    Subobject ((B.roll t).obj P D) :=
  ⨆ n, (B.rim P (Day t P D n) i j X Y r).push (B.ι _ _ _ n)

lemma dust_mono (h : a ≤ r) :
    B.dust t P D i j X Y r ≤ B.dust t P D i j X Y a :=
  iSup_mono fun _ => Subobject.push_mono _ (B.rim_mono h)

lemma dust_pull (f : W.Push V) :
    B.dust t P D i j (X.push f) (Y.push f) r ≤ B.dust t P D i j X Y r :=
  iSup_mono fun _ => Subobject.push_mono _ (B.rim_pull f)

lemma dust_swap :
    B.dust t P D i j X Y r = B.dust t P D j i Y X r :=
  iSup_congr fun _ => congrArg _ B.rim_swap

lemma dust_shift (w : WeilGroup p) :
    B.dust t P D i j (X.shift w) (Y.shift w) ((deck w).R * r) = B.dust t P D i j X Y r :=
  iSup_congr fun _ => congrArg _ (B.rim_shift w)

lemma dust_stage (n) :
    (B.rim P (Day t P D n) i j X Y r).push (B.ι _ _ _ n) ≤ B.dust t P D i j X Y r :=
  le_iSup_of_le n le_rfl

lemma dust_forward (h : P ≤ Q) (d : D ≤ E) (hi : i ∈ P.active) (hj : j ∈ P.active) :
    (B.dust t P D i j X Y r).push ((B.roll t).tr h d) ≤ B.dust t Q E i j X Y r := by
  rw [dust, Subobject.push_iSup]
  apply iSup_le; intro n
  rw [← Subobject.push_comp, ι_tr, Subobject.push_comp]
  exact (Subobject.push_mono _ (B.rim_forward _ _ hi hj)).trans (B.dust_stage _)

lemma dust_constant (hc : ¬ t ∨ P.active = ∅) (hi : i ∈ P.active) (hj : j ∈ P.active) :
    (B.rim P D i j X Y r).push (B.start t P D) = B.dust t P D i j X Y r := by
  apply le_antisymm
  · rw [start,Subobject.push_comp]
    exact (Subobject.push_mono _ (B.rim_forward _ _ hi hj)).trans (B.dust_stage _)
  · apply iSup_le; intro n
    have e := le_of_eq (next_constant (D := D) (n := n) hc)
    refine le_trans ?_ (Subobject.push_mono _ (B.rim_forward le_rfl e hi hj))
    rw [← Subobject.push_comp,← B.step_start _ _ _ n,tr_comp_assoc,tr_id,Category.id_comp]

end Ledger

namespace Sound

variable [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]

lemma dust_thick [AB5OfSize.{0,0} C] {B : Ledger I p (Stop p) C} {c} (s : Sound B c)
    (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active)
    (hc : F.1.Compact) (ht : Thick X Y univ univ r F.1) :
    (B.roll t).ideal P D (seamCut i j F) ≤ B.dust t P D i j X Y r := by
  rw [B.ideal_roll]
  exact iSup_mono fun _ => Subobject.push_mono _ (s.rim_thick (hd.day ..) hi hj hc ht)

lemma dust_thin [AB5OfSize.{0,0} C] {B : Ledger I p (Stop p) C} {c} (s : Sound B c)
    (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (nij : i ≠ j)
    (hx : P.d i = X.event) (hy : P.d j = Y.event)
    (hc : F.1.Compact) (ht : Thin X Y univ r F.1) :
    B.dust t P D i j X Y r ≤ (B.roll t).ideal P D (seamCut i j F) := by
  rw [B.ideal_roll]
  exact iSup_mono fun _ => Subobject.push_mono _ (s.rim_thin (hd.day ..) hi hj nij hx hy hc ht)

lemma roll_miss [AB5OfSize.{0,0} C] {B : Ledger I p (Stop p) C} {c} (s : Sound B c)
    (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (nij : i ≠ j)
    (hx : P.d i = X.event) (hy : P.d j = Y.event)
    (hc : F.1.Compact) (ht : Miss X.hull Y.hull F.1) :
    (B.roll t).ideal P D (seamCut i j F) = ⊤ := by
  rw [B.ideal_roll, ← B.top_roll t P D]
  refine iSup_congr fun n => ?_
  rw [s.finish_miss (hd.day t n) hi hj nij hx hy hc ht, Subobject.push_top]

lemma dust_triangle [AB5OfSize.{0,0} C] {B : Ledger I p (Stop p) C} {c} (s : Sound B c)
    (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (hk : k ∈ P.active)
    (nij : i ≠ j) (nik : i ≠ k) (njk : j ≠ k)
    (hz : P.d k = Z.event) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    B.dust t P D i j X Y (a+b) ≤ B.dust t P D i k X Z a ⊔ B.dust t P D j k Y Z b := by
  apply iSup_le; intro n
  refine (Subobject.push_mono _ (s.rim_triangle (hd.day t n)
    hi hj hk nij nik njk hz ha hb)).trans ?_
  rw [Subobject.push_sup]
  exact sup_le_sup (B.dust_stage n) (B.dust_stage n)

lemma roll_blank [AB5OfSize.{0,0} C] {B : Ledger I p (Stop p) C} {c} (s : Sound B c)
    (hd : Good P.active D) (hi : i ∈ P.active) (he : (P.d i).1 = ∅) :
    IsZero ((B.roll t).obj P D) :=
  (IsZero.iff_id_eq_zero _).mpr
    (B.roll_ext fun n => (s.blank (hd.day t n) hi he).eq_of_src ..)

variable [AB5OfSize.{0,0} C]
variable {B : Ledger I p (Stop p) C} {c} (s : Sound B c)
include s

lemma mono_ι (hd : Good P.active D) (t n) : Mono (B.ι t P D n) := by
  have : ∀ n m (g : n ⟶ m), Mono ((B.film t P D).map g) := fun n _ g =>
    (s.solid_offset (Plus.of_sub (delay_le id Subset.rfl (leOfHom g))
      (fun _ hi => by rw [delay_off hi,delay_off hi]))
      (next_mono (leOfHom g)) (hd.day t n)).mono
  exact (colimit.isColimit (B.film t P D)).mono_ι_app_of_isFiltered n

lemma roll_expand_mono (h : Expand P Q) (hd : Good P.active D)
    (x : I → Tile p W) (hx : ∀ i ∈ Q.active, Q.d i = (x i).event) :
    Mono ((B.roll t).res h.le D) := by
  have : ∀ n, Mono ((B.pan t h.le (le_refl D)).app n) := fun n => by
    let d := next_tr t h.le (le_refl D) n
    change Mono (B.finish.tr h.le d)
    rw [show B.finish.tr h.le d = B.finish.res h.le _ ≫ B.finish.up Q d
      by rw [B.finish.tr_comp]]
    have := s.finish_expand_mono h (hd.day t n) x hx
    have : Mono (B.finish.up Q d) := (s.solid_offset (P := Q) (Plus.of_sub (delay_le id h.axes le_rfl)
      (fun _ hi => by rw [delay_off hi,delay_off (mt (@h.axes _) hi)]))
      d ((hd.day t n).move h.le)).mono
    infer_instance
  have := NatTrans.mono_of_mono_app (B.pan t h.le (le_refl D))
  exact inferInstanceAs (Mono (colim.map (B.pan t _ _)))

lemma roll_press_epi (h : Press P Q) (hd : Good P.active D) :
    Epi ((B.roll t).res h.le D) := by
  have : ∀ n, Epi ((B.pan t h.le (le_refl D)).app n) := by
    cases P; cases Q
    cases h.axes
    exact fun n => s.epi_finish h (hd.day t n)
  have := NatTrans.epi_of_epi_app (B.pan t h.le (le_refl D))
  exact inferInstanceAs (Epi (colim.map (B.pan t _ _)))

lemma press_trace (h : Press P Q) (hd : Good P.active D) (t n) :
    (kernelSubobject ((B.roll t).res h.le D)).pull (B.ι _ _ _ n) =
      kernelSubobject (B.finish.res h.le (Day t P D n)) := by
  have := s.mono_ι (hd.move h.le) t n
  rw [← Subobject.kernel_comp, B.ι_tr, Subobject.kernel_comp,
    Subobject.kernel_eq_bot_iff.mpr inferInstance, Subobject.pull_bot]
  cases P; cases Q; cases h.axes; rfl

lemma roll_fork (h : Fork i P Q R) (hd : Good P.active D) :
    IsCompl (kernelSubobject ((B.roll t).res h.l.le D))
      (kernelSubobject ((B.roll t).res h.r.le D)) := by
  constructor
  · rw [disjoint_iff, ← le_bot_iff]
    apply B.roll_le; intro n
    rw [Subobject.pull_inf, s.press_trace h.l.toPress hd, s.press_trace h.r.toPress hd,
      (s.fork h (hd.day t n)).inf_eq_bot]
    exact bot_le
  · rw [codisjoint_iff, ← top_le_iff]
    apply B.roll_le; intro n
    rw [Subobject.pull_top, ← (s.fork h (hd.day t n)).sup_eq_top,
      ← s.press_trace h.l.toPress hd, ← s.press_trace h.r.toPress hd]
    exact sup_le (Subobject.pull_mono _ le_sup_left) (Subobject.pull_mono _ le_sup_right)

end Sound

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
