module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraphVerse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red

/-! # Stanza I: augmentation of a Verse, at both lengths

Stages of the determinant path. In the even parity roll B = T ⊕ J split the
summand J corresponding to degree zero, replacing J with the mark source U.
In the odd parity roll (also B) change nothing. Thus as lattice objects we
get A = T ⊕ U and B with a cyclic differential. In `close` we relate this
to the corresponding local augmentation of the fold.

Compare with the original complex, similarly replacing degree zero.
We explicitly maintain the projections/injections of slots; here we verify
commutation of injections and differentials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe u

namespace BSD.P4.Graph.Verse
open P3.Vol P3.Paired Probe Fold

variable {P : Probe.{u}} [P.Saturated]
variable {J U : Lat P} (v : Verse J U)

/-! ### The split summand -/

def clip : v.B ⟶ v.B := 𝟙 _ - v.rest ≫ v.jac

@[reassoc] lemma clip_rest : v.clip ≫ v.rest = 0 := by simp [clip, jac_rest]
@[reassoc] lemma jac_clip : v.jac ≫ v.clip = 0 := by simp [clip, jac_rest_assoc]
lemma clip_idem : v.clip ≫ v.clip = v.clip := by
  nth_rw 1 [clip]
  simp [jac_clip]

def T := v.clip.image.lat
def A := Lat.stereo v.T U

def couple : SumFrame v.T J v.B where
  fst := v.clip.image.proj
  snd := v.rest
  inl := v.clip.image.incl
  inr := v.jac
  inl_fst := v.clip.image.incl_proj v.clip_idem
  inl_snd := by
    erw [← cancel_epi v.clip.image.proj, v.clip.image.fac_assoc, clip_rest, comp_zero]
  inr_fst := by
    erw [← cancel_mono v.clip.image.incl, Category.assoc, v.clip.image.fac, jac_clip, zero_comp]
  inr_snd := v.jac_rest
  total := by erw [v.clip.image.fac]; exact sub_add_cancel ..

def couple' : SumFrame v.T U v.A := Lat.soundstage v.T U

def d : v.A ⟶ v.B :=
  v.couple'.bin.desc (v.couple.inl ≫ v.δ 0) v.chord

def mid : v.B ⟶ v.T :=
  v.δ 1 ≫ v.couple.fst

def e : v.B ⟶ v.A :=
  v.mid ≫ v.couple'.inl

@[reassoc] lemma mid_inl : v.mid ≫ v.couple.inl = v.δ 1 :=
  v.couple.hom_ext (by simp [mid]) (by simp; exact v.δ_rest.symm)

@[reassoc] lemma inl_d : v.couple'.inl ≫ v.d = v.couple.inl ≫ v.δ 0 :=
  v.couple'.inl_desc ..

@[reassoc] lemma inr_d : v.couple'.inr ≫ v.d = v.chord :=
  v.couple'.inr_desc ..

lemma enter_d : v.couple.fst ≫ v.couple'.inl ≫ v.d = v.δ 0 :=
  v.couple.hom_ext' (by simp [inl_d]) (by simp; exact v.jac_δ.symm)

section
variable {C : Type*} [Category C] [Abelian C] (F : Lat P ⥤ C) [F.Additive]

/-! ### Closing the ladder -/

variable (f : F.obj U ≅ F.obj J)

def close : F.obj v.A ≅ F.obj v.B :=
  (v.couple'.image F).bin.mapIso (v.couple.image F).bin (.refl _) f

@[reassoc] lemma close_snd :
    (v.close F f).hom ≫ F.map v.couple.snd = F.map v.couple'.snd ≫ f.hom :=
  SumFrame.map_snd (v.couple.image F) (v.couple'.image F).bin _ _

@[reassoc] lemma inl_close :
    F.map v.couple'.inl ≫ (v.close F f).hom = F.map v.couple.inl :=
  (SumFrame.inl_map (v.couple'.image F) (v.couple.image F).bin (𝟙 _) f.hom).trans
    (Category.id_comp _)

@[reassoc] lemma inr_close :
    F.map v.couple'.inr ≫ (v.close F f).hom = f.hom ≫ F.map v.couple.inr :=
  SumFrame.inr_map (v.couple'.image F) (v.couple.image F).bin (𝟙 _) f.hom

lemma close_echo :
    (v.close F f).hom ≫ v.echoBack F f 0 = F.map v.d := by
  apply (v.couple'.image F).hom_ext'
  · rw [SumFrame.image_inl, inl_close_assoc, echo_even, Preadditive.comp_add,
      ← Category.assoc, ← F.map_comp, ← F.map_comp]
    erw [v.couple.inl_snd, F.map_zero, zero_comp, add_zero, ← F.map_comp]
    exact congrArg F.map v.inl_d.symm
  · rw [SumFrame.image_inr, inr_close_assoc, echo_even, Preadditive.comp_add,
      ← Category.assoc (F.map _), ← F.map_comp, ← F.map_comp]
    erw [v.couple.inr_snd, v.jac_δ, F.map_zero, F.map_id, zero_add, Category.id_comp,
      f.hom_inv_id_assoc, ← F.map_comp, inr_d]

lemma e_close : F.map v.e ≫ (v.close F f).hom = v.echoBack F f 1 := by
  rw [e, F.map_comp, Category.assoc, inl_close, ← F.map_comp, mid_inl, echo_odd]

end

section
/-! ### Integrality

The idempotent defining T is integral despite not assuming the seat or slot
coordinates integral. Indeed the idempotent is diagonal in parity coordinates.
-/

open Lat

lemma integral_leg (n : ℤ) (i : ZMod 2) (h : (n : ZMod 2) = i) :
    (v.slim.π n i h).Integral := integral_boxπ ..

lemma integral_feed (n : ℤ) (i : ZMod 2) (h : (n : ZMod 2) = i) :
    (v.slim.ι n i h).Integral := integral_boxι ..

lemma integral_clip : v.clip.Integral := by
  rw [clip, rest, jac, Category.assoc, Iso.inv_hom_id_assoc]
  refine (integral_id _).sub ?_
  rw [π, ι, Shuttle.terms, Feed.terms, Shuttle.bin, Feed.bin, BinSum.map_map]
  exact integral_stereo_map
    ((v.integral_leg ..).comp (v.integral_feed ..))
    ((v.integral_leg ..).comp (v.integral_feed ..))

end

/-! ### The two augmented complexes -/

def line (n : ℤ) := if n = 0 then U else (v.s n).pt

def away {n : ℤ} (h : n ≠ 0) : v.line n ≅ (v.s n).pt := eqToIso (_root_.ite_eq_right h)

lemma line_isZero (n : ℤ) (h : n < 0) : IsZero (v.line n) :=
  (v.padded.nonneg.zero v.s n h).of_iso (v.away h.ne)

def lineD (n : ℤ) : v.line n ⟶ v.line (n+1) :=
  if h : n = 0 then by subst n; exact v.note
  else if h' : n+1 = 0 then 0
  else (v.away h).hom ≫ v.x.blocks.d v.s n ≫ (v.away h').inv

lemma lineD_zero : v.lineD 0 = v.note := rfl

lemma lineD_away (n : ℤ) (h : n ≠ 0) (h' : n+1 ≠ 0) :
    v.lineD n = (v.away h).hom ≫ v.x.blocks.d v.s n ≫ (v.away h').inv := by
  rw [lineD, _root_.dite_eq_right h, _root_.dite_eq_right h']

private lemma lineD_one : v.lineD 1 = v.x.blocks.d v.s 1 := by
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  simp

lemma line_sq (n : ℤ) : v.lineD n ≫ v.lineD (n+1) = 0 := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · exact (v.line_isZero n h).eq_of_src _ _
  · erw [lineD_zero, lineD_one]
    exact v.cycle
  · rw [lineD_away _ _ h.ne' (by omega), lineD_away _ _ (by omega) (by omega)]
    simp [v.x.isDiff.d_sq_assoc]

def lineSC (n : ℤ) : ShortComplex (Lat P) := .mk _ _ (v.line_sq n)

/-- Two slots, dependent choice. -/
def bothSlots {M : ZMod 2 → Sort*} (a : M 0) (b : M 1) : ∀ i, M i :=
  Fin.cases a (Fin.lastCases b (fun i => Fin.elim0 i))

def total : ZMod 2 → Lat P := bothSlots v.A v.B

def totalD : ∀ i, v.total i ⟶ v.total (i+1) := bothSlots v.d v.e

lemma total_sq : ∀ i, v.totalD i ≫ v.totalD (i+1) = 0 := by
  refine bothSlots ?_ ?_
  · change v.d ≫ v.e = 0
    apply v.couple'.hom_ext'
    · simp only [e, mid, inl_d_assoc, Category.assoc, comp_zero]
      erw [v.δ_sq_assoc 0, zero_comp, comp_zero]
    · simp [inr_d_assoc, e, mid, chord_δ_assoc]
  · change v.e ≫ v.d = 0
    rw [e, mid, Category.assoc, Category.assoc, enter_d]
    exact v.δ_sq 1

def totalSC (i : ZMod 2) : ShortComplex (Lat P) := .mk _ _ (v.total_sq i)

/-! ### Inlets and outlets -/

lemma odd_ne {n : ℤ} (h : (n : ZMod 2) = 1) : n ≠ 0 := by
  rintro rfl; simp at h

def inlet : Feed v.line v.total := fun n => bothSlots
  (fun h =>
    if hn : n = 0 then by subst n; exact v.couple'.inr
    else (v.away hn).hom ≫ v.ι n 0 h ≫ v.couple.fst ≫ v.couple'.inl)
  (fun h => (v.away (odd_ne h)).hom ≫ v.ι n 1 h)

def outlet : Shuttle v.line v.total := fun n => bothSlots
  (fun h =>
    if hn : n = 0 then by subst n; exact v.couple'.snd
    else v.couple'.fst ≫ v.couple.inl ≫ v.π n 0 h ≫ (v.away hn).inv)
  (fun h => v.π n 1 h ≫ (v.away (odd_ne h)).inv)

variable {n : ℤ}

lemma inlet_even (h : (n : ZMod 2) = 0) (hn : n ≠ 0) :
    v.inlet n 0 h = (v.away hn).hom ≫ v.ι n 0 h ≫ v.couple.fst ≫ v.couple'.inl :=
  _root_.dite_eq_right hn

private lemma outlet_even (h : (n : ZMod 2) = 0) (hn : n ≠ 0) :
    v.outlet n 0 h = v.couple'.fst ≫ v.couple.inl ≫ v.π n 0 h ≫ (v.away hn).inv :=
  _root_.dite_eq_right hn

lemma inlet_odd (h : (n : ZMod 2) = 1) :
    v.inlet n 1 h = (v.away (odd_ne h)).hom ≫ v.ι n 1 h := rfl

private lemma outlet_odd (h : (n : ZMod 2) = 1) :
    v.outlet n 1 h = v.π n 1 h ≫ (v.away (odd_ne h)).inv := rfl

lemma mute₀ : v.ι 0 0 rfl ≫ v.couple.fst = 0 := by
  rw [← cancel_epi v.seat.hom, comp_zero, ← Category.assoc]
  exact v.couple.inr_fst

lemma muteₙ {n : ℤ} (h : (n : ZMod 2) = 0) (hn : n ≠ 0) :
    v.ι n 0 h ≫ v.couple.snd = 0 := by
  change _ ≫ (_ ≫ _) = _
  rw [← Category.assoc, v.dual.diff _ _ _ _ _ hn, zero_comp]

@[reassoc] private lemma through_t (h : (n : ZMod 2) = 0) (hn : n ≠ 0) :
    v.ι n 0 h ≫ v.couple.fst ≫ v.couple.inl = v.ι n 0 h :=
  v.couple.hom_ext (by simp) (by simp [v.muteₙ h hn])

private lemma io_even {m : ℤ} (h : (n : ZMod 2) = 0) (k : (m : ZMod 2) = 0)
    (hn : n ≠ 0) (hm : m ≠ 0) :
    v.inlet n 0 h ≫ v.outlet m 0 k =
      (v.away hn).hom ≫ (v.ι n 0 h ≫ v.π m 0 k) ≫ (v.away hm).inv := by
  change (show _ ⟶ v.A from _) ≫ _ = _
  erw [v.inlet_even h hn, v.outlet_even k hm]
  simp [v.through_t_assoc h hn]

private lemma io_odd {m : ℤ} (h : (n : ZMod 2) = 1) (k : (m : ZMod 2) = 1) :
    v.inlet n 1 h ≫ v.outlet m 1 k =
      (v.away (odd_ne h)).hom ≫ (v.ι n 1 h ≫ v.π m 1 k) ≫ (v.away (odd_ne k)).inv := by
  change (show _ ⟶ v.B from _) ≫ _ = _
  erw [inlet_odd, outlet_odd]
  simp

lemma ports_dual : Duality v.outlet v.inlet where
  same n := by
    refine bothSlots (fun h => ?_) (fun h => ?_)
    · by_cases hn : n = 0
      · subst n; exact v.couple'.inr_snd
      · rw [v.io_even h h hn hn, v.dual.same, Category.id_comp, Iso.hom_inv_id]
    · rw [io_odd, v.dual.same, Category.id_comp, Iso.hom_inv_id]
  diff n m := by
    refine bothSlots (fun h k ne => ?_) (fun h k ne => ?_)
    · by_cases hn : n = 0
      · subst n
        change v.couple'.inr ≫ _ = 0
        erw [v.outlet_even k ne.symm]
        simp
      by_cases hm : m = 0
      · subst m
        change _ ≫ v.couple'.snd = 0
        erw [v.inlet_even h hn]
        simp
      rw [v.io_even h k hn hm, v.dual.diff _ _ _ h k ne, zero_comp, comp_zero]
    · rw [io_odd, v.dual.diff _ _ _ h k ne, zero_comp, comp_zero]

lemma inlet_totalD (n : ℤ) : ∀ (i : ZMod 2) (h : (n : ZMod 2) = i),
    v.inlet n i h ≫ v.totalD i = v.lineD n ≫ v.inlet _ _ (Offset.suc.follows h) := by
  refine bothSlots (fun h => ?_) (fun h => ?_)
  · have h₁ : ((n+1 : ℤ) : ZMod 2) = 1 := Offset.suc.follows h
    change _ ≫ v.d = v.lineD n ≫ v.inlet _ _ h₁
    by_cases hn : n = 0
    · subst n
      change v.couple'.inr ≫ v.d = v.note ≫ 𝟙 _ ≫ v.ι 1 1 rfl
      rw [inr_d, chord, Category.id_comp]
    erw [v.inlet_even h hn, v.lineD_away _ hn (odd_ne h₁), v.inlet_odd h₁]
    simp only [Category.assoc, enter_d, ι_δ]
    erw [Iso.inv_hom_id_assoc]
    rfl
  · have h₁ : ((n+1 : ℤ) : ZMod 2) = 0 := Offset.suc.follows h
    change _ ≫ v.e = v.lineD n ≫ v.inlet _ _ h₁
    by_cases hn : n + 1 = 0
    · exact (v.line_isZero n (by omega)).eq_of_src _ _
    erw [v.inlet_odd h, v.lineD_away _ (odd_ne h) hn, v.inlet_even h₁ hn]
    simp only [e, mid, Category.assoc, ι_δ_assoc]
    erw [Iso.inv_hom_id_assoc]
    rfl

end BSD.P4.Graph.Verse

end OAI.NumberTheory.BirchSwinnertonDyer
