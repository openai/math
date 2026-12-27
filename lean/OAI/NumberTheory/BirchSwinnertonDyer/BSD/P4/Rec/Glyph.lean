module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Beat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardPrice

/-! # Betti, sections, and compact lanes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec

open P3.Paired Depth Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Shore

variable {R : P2.Realization}

/-! ## Finite-place profiles -/

/-- A profile of pole bounds, lane indexed. Arithmetic sections
are open at infinity, so the infinite-place bound is ignored
by the transition predicate. It is still part of the data and
we include it in the tightness condition on families. -/
abbrev Profile := ℤ → Caps

namespace Profile
variable {p q s : Profile}

def Below (p q : Profile) : Prop := ∀ n, Shore.Below (p n) (q n)

lemma Below.refl (p : Profile) : Below p p := fun _ => .refl _

lemma Below.trans (h : Below p q) (k : Below q s) : Below p s :=
  fun _ => (h _).trans (k _)

lemma Below.of_le (h : p ≤ q) : Below p q := fun _ => .of_le (h _)

lemma Below.sup_left (p q : Profile) : Below p (p ⊔ q) := .of_le le_sup_left
lemma Below.sup_right (p q : Profile) : Below q (p ⊔ q) := .of_le le_sup_right

abbrev Tidy (p : Profile) := TightPole intParam p

lemma tidy_zero : Tidy 0 := TightPole.const _ _

lemma tidy_const (a : Caps) : Tidy (fun _ => a) := TightPole.const _ _

lemma tidy_rest (h : Tidy p) (b : Rest) : Tidy (fun i => p (b.idx i)) :=
  (h.comp _).mono (poly_rest b)

lemma tidy_tag (h : Tidy p) (t : Tag) : Tidy (fun i => p (t.dst i)) :=
  (h.comp _).mono (poly_tag t)

end Profile

/-! ## Slots -/

variable (X : ℤ → Shore R)

abbrev banks : Slots (Fog R) :=
  weave (fun n => (fog R).obj (X n).B)

abbrev waves (t : ℝ) (p : Profile) : Slots (Fog R) :=
  weave (fun n => (fog R).obj ((X n).Γ t (p n)))

abbrev flats (t : ℝ) (p : Profile) : Slots (Fog R) :=
  weave (fun n => (fog R).obj ((X n).pierY t (p n)))

variable {t u v : ℝ} {p q r : Profile}

def bord (t : ℝ) (p : Profile) :
    Layers (waves X t p) (flats X t p) (banks X) where
  lane n := (X n).portFrame t (p n)

section
variable (t : ℝ) (p : Profile)

def inc (i : ℤ) : (waves X t p).term i ⟶ (banks X).term i :=
  (waves X t p).dia (banks X) (fun n => (fog R).map ((X n).β t (p n))) i

lemma bord_lane (n) :
    (bord X t p).lane n = (X n).portFrame t (p n) := rfl

lemma bord_seat_inl (i) : ((bord X t p).seat i).inl = inc X t p i := rfl

instance (i) : Mono (inc X t p i) := by
  rw [← bord_seat_inl]
  infer_instance

@[reassoc] lemma feed_inc (b : Rest) (i) :
    (waves X t p).feed b i ≫ inc X t p i =
      (fog R).map ((X _).β t (p _)) ≫ (banks X).feed b i :=
  Slots.feed_dia ..

@[reassoc] lemma inc_tap (b : Rest) (i) :
    inc X t p i ≫ (banks X).tap b i =
      (waves X t p).tap b i ≫ (fog R).map ((X _).β t (p _)) :=
  Slots.dia_tap ..

@[reassoc] lemma inc_d0 (i) :
    inc X t p i ≫ (banks X).d0 i = (waves X t p).d0 i ≫ inc X t p (i+1) :=
  Slots.d0_dia ..

end

section
variable (h : t ≤ u) (k : Profile.Below p q)

def accrue (i : ℤ) : (waves X t p).term i ⟶ (waves X u q).term i :=
  (waves X t p).dia (waves X u q) (fun n => (fog R).map ((X n).raise h (k n))) i

@[reassoc] lemma feed_accrue (b : Rest) (i) :
    (waves X t p).feed b i ≫ accrue X h k i =
      (fog R).map ((X _).raise h (k _)) ≫ (waves X u q).feed b i :=
  Slots.feed_dia ..

@[reassoc] lemma accrue_tap (b : Rest) (i) :
    accrue X h k i ≫ (waves X u q).tap b i =
      (waves X t p).tap b i ≫ (fog R).map ((X _).raise h (k _)) :=
  Slots.dia_tap ..

@[reassoc] lemma accrue_d0 (i) :
    accrue X h k i ≫ (waves X u q).d0 i = (waves X t p).d0 i ≫ accrue X h k (i+1) :=
  Slots.d0_dia ..

@[reassoc] lemma accrue_inc (i) :
    accrue X h k i ≫ inc X u q i = inc X t p i := by
  unfold accrue inc
  simp only [Slots.dia_dia, ← Functor.map_comp, raise_β]

instance (i) : Mono (accrue X h k i) :=
  mono_of_mono_fac (accrue_inc X h k i)

@[simp] lemma accrue_refl (t : ℝ) (p : Profile) (i) :
    accrue X (le_refl t) (.refl p) i = 𝟙 _ := by
  rw [← cancel_mono (inc X t p i), accrue_inc, id_comp]

@[reassoc] lemma accrue_accrue (hu : u ≤ v) (hq : Profile.Below q r) (i) :
    accrue X h k i ≫ accrue X hu hq i =
      accrue X (h.trans hu) (k.trans hq) i := by
  rw [← cancel_mono (inc X v r i), assoc, accrue_inc, accrue_inc, accrue_inc]

lemma accrue_eq (i) :
    accrue X h k i = inc X t p i ≫ ((bord X u q).seat i).fst := by
  rw [← accrue_inc X h k i, ← bord_seat_inl, assoc, SumFrame.inl_fst, comp_id]

end

section

variable {X} {n : ℤ}

lemma zero_banks (h : IsZero (X n)) : IsZero ((banks X).lane n) :=
  (betti R ⋙ fog R).map_isZero h

lemma zero_waves (h : IsZero (X n)) (t p) : IsZero ((waves X t p).lane n) :=
  (fog R).map_isZero (zeroΓ h ..)

lemma zero_flats (h : IsZero (X n)) (t p) : IsZero ((flats X t p).lane n) :=
  (fog R).map_isZero (zeroY h ..)

end

lemma sunny_flats (t p) : SunnySlots (flats X t p) :=
  .weave fun n => ((X n).sea t |>.model sky (p n) arch_mem).Y_nonneg

/-! ## Integrality -/

lemma int_fogAt {reg} (l : reg ≤ Regime.H) (Y : RCat R.W.tameA reg) :
    ((fogAt R l).obj Y).Integral :=
  fun _ => R.W.intObj_extend _

lemma whole_fogAt {reg} (l : reg ≤ Regime.H) {Y Z : RCat R.W.tameA reg} (f : Y ⟶ Z) :
    Whole ((fogAt R l).map f) :=
  ⟨int_fogAt _ _, int_fogAt _ _, fun _ _ => R.W.intMap_extend _⟩

lemma int_fog (Y : Shore.L R) :
    ((fog R).obj Y).Integral :=
  int_fogAt _ _

lemma whole_fog {Y Z : Shore.L R} (f : Y ⟶ Z) :
    Whole ((fog R).map f) :=
  whole_fogAt ..

lemma int_portFrame (Y : Shore R) (t : ℝ) (a : Caps) :
    IntFrame (Y.portFrame t a) :=
  .mk' (whole_fogAt le_rfl (Y.pierBasis t a).fst)
    (whole_fogAt le_rfl (Y.pierBasis t a).snd)
    (whole_fogAt le_rfl (Y.pierBasis t a).inl)
    (whole_fogAt le_rfl (Y.pierBasis t a).inr)

lemma int_banks : IntSlots (banks X) := .weave fun _ => int_fog _

section
variable (t : ℝ) (p : Profile)

lemma int_waves : IntSlots (waves X t p) := .weave fun _ => int_fog _
lemma int_flats : IntSlots (flats X t p) := .weave fun _ => int_fog _

lemma int_bord (n) : IntFrame ((bord X t p).lane n) := int_portFrame ..

lemma int_bord_seat (i) : IntFrame ((bord X t p).seat i) :=
  (int_waves X t p).seat (int_flats ..) (int_banks X) _ (int_bord X t p) i

lemma whole_inc (i) : Whole (inc X t p i) :=
  (int_bord_seat X t p i).winl
end

lemma whole_accrue (h : t ≤ u) (k : Profile.Below p q) (i) :
    Whole (accrue X h k i) :=
  (int_waves X t p).dia (int_waves X u q) (fun _ => whole_fog _) i

/-! ## Charges -/

section
variable {I : Type} {z : I → ℝ}
variable {Y Z : I → Fog R} {g : ∀ i, Y i ⟶ Z i}

lemma ChargeAt.safe (h : Safe z g) : ChargeAt z 0 g :=
  ⟨.basic, le_rfl, h⟩

lemma ChargeAt.dry (h : Dry z g) : ChargeAt z 0 g :=
  ⟨.basic, le_rfl, h.strong⟩

variable {A B : I → Shore R} {a b : I → Caps} {f : ∀ i, A i ⟶ B i}

lemma easy_portFrame (ha : Fleet z A) (t : ℝ) (p : TightPole z a) :
    EasyFrameAt z (fun i => (A i).portFrame t (a i)) where
  fst := .dry (Fleet.port_fst ha t p)
  snd := .dry (Fleet.port_snd ha t p)
  inl := .dry (Fleet.port_inl ha t p)
  inr := .dry (Fleet.port_inr ha t p)

/-- Estimate a section arrow by passing through Betti. -/
lemma section_eq {Y Z : Shore R} {a b : Caps} {f : Y ⟶ Z}
    (h : f.Pays t a u b) :
    (fog R).map h.sectionMap =
      (Y.portFrame t a).inl ≫ (fog R).map f.betti ≫ (Z.portFrame u b).fst := by
  rw [← assoc, portFrame_inl, ← Functor.map_comp, ← h.sectionMap_β, Functor.map_comp,
    ← portFrame_inl, assoc, SumFrame.inl_fst, comp_id]

lemma charge_section {d} (ha : Fleet z A) (hb : Fleet z B)
    (hf : ChargeAt z d (fun i => (fog R).map (f i).betti))
    (p : TightPole z a) (q : TightPole z b)
    (h : ∀ i, (f i).Pays t (a i) u (b i)) :
    ChargeAt z d (fun i => (fog R).map (h i).sectionMap) :=
  ((easy_portFrame ha _ p).inl.start0 (hf.then0 (easy_portFrame hb _ q).fst)).congr
    fun i => (section_eq (h i)).symm
end

/-- Alias for the standard fleet estimate, over lanes. -/
def Weather : Prop := Fleet intParam X

namespace Weather
variable {X} (hx : Weather X)
include hx

lemma fleet : Fleet intParam X := hx

lemma bord (t : ℝ) (hp : Profile.Tidy p) :
    EasyFrame (bord X t p).lane :=
  easy_portFrame hx t hp

lemma banks : Weft (banks X) :=
  .weave (hx.bord 0 Profile.tidy_zero).pt

lemma flats (t : ℝ) (hp : Profile.Tidy p) :
    Weft (flats X t p) :=
  .weave (hx.bord t hp).right

lemma waves (t : ℝ) (hp : Profile.Tidy p) :
    Weft (waves X t p) :=
  .weave (hx.bord t hp).left

lemma bord_seat (t : ℝ) (hp : Profile.Tidy p) :
    EasyFrame (Rec.bord X t p).seat :=
  (hx.waves t hp).easy.seat (hx.flats t hp).easy hx.banks.easy _ (hx.bord t hp)

lemma inc (t : ℝ) (hp : Profile.Tidy p) :
    ChargedLo 0 (inc X t p) :=
  (hx.bord_seat t hp).inl

lemma accrue (h : t ≤ u) (k : Profile.Below p q)
    (hp : Profile.Tidy p) (hq : Profile.Tidy q) :
    ChargedLo 0 (accrue X h k) :=
  ((hx.inc t hp).then0 (hx.bord_seat u hq).fst).congr fun i => (accrue_eq X h k i).symm

end Weather

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
