module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Drama

/-!
# Single-axis rules

Read images using Absolute width calculus. Also, the loose-axis (inactive)
split is an isomorphism by CRT and length.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 Absolute _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped Classical ENNReal Cut

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
variable {I : Type}

/-- Only one axis varies (seams fixed). -/
structure Solo (s t : State p I) (i : I) : Prop where
  seam : s.seam = t.seam
  rim {j} : j ≠ i → s.rim j = t.rim j

namespace Solo

variable {s t : State p I} {i : I}

theorem symm (h : Solo s t i) : Solo t s i :=
  ⟨h.seam.symm, fun e => (h.rim e).symm⟩

theorem tw (h : Solo s t i) :
    t.tw - s.tw = Twist.unary i ((t.rim i).pole - (s.rim i).pole) := by
  refine Twist.ext (funext fun j => ?_) (by simp [h.seam])
  by_cases e : j = i
  · simp [e]
  · simp [h.rim e, e]

theorem tw_eq (h : Solo s t i) (e : (s.rim i).pole = (t.rim i).pole) : s.tw = t.tw :=
  (sub_eq_zero.mp (by simp [h.tw, e])).symm

theorem live (h : Solo s t i) (e : s.Live i ↔ t.Live i) (j) :
    s.Live j ↔ t.Live j := by
  by_cases g : j = i
  · rwa [g]
  · simp [State.Live, h.rim g]

theorem box_le (h : Solo s t i) (e : ¬s.Live i) : s.box ≤ t.box := by
  refine ⟨?_, ?_⟩
  · intro j hj
    have ne : j ≠ i := fun k => e (k ▸ hj)
    simpa [State.Live, h.rim ne] using hj
  · intro j hj
    have ne : j ≠ i := fun k => e (k ▸ hj)
    change (t.rim j).depth ≤ _
    simp [h.rim ne]

end Solo

namespace Drama

variable [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable {s t : State p I} {i : I}

attribute [local instance_reducible] Drama.obj

abbrev ledger := book (A.X B)

theorem image_arr_hom (h : s ≤ t) (live : ∀ i, s.Live i ↔ t.Live i)
    (e : Cut (T I p)) (d : t.tw - s.tw = e.val) :
    imageSubobject (A.arr B h).hom = (A.ledger B).ideal t.box t.tw e := by
  let P : Absolute.Box I p :=
    ⟨s.box.active, fun i => s.box.d i + t.box.d i⟩
  have hs : Press P s.box := ⟨rfl, fun _ => le_self_add⟩
  have ht : Press P t.box := ⟨Set.ext fun i => (live i).symm, fun _ => le_add_self⟩
  have good : Good P.active s.tw := s.tw_good
  let L := A.ledger B
  have : Epi (L.res hs.le s.tw) := (A.sound B).press_epi hs good
  have : Epi (L.res ht.le s.tw) := (A.sound B).press_epi ht good
  have key : L.res hs.le s.tw ≫ (A.arr B h).hom =
      L.res ht.le s.tw ≫ L.up t.box (State.tw_mono h) :=
    (Folio.Sends.res_comp _ _).trans (Folio.Sends.res_comp _ _).symm
  refine (Subobject.image_comp_epi (L.res hs.le s.tw) (A.arr B h).hom).symm.trans ?_
  rw [key, Subobject.image_comp_epi]
  exact L.image_up _ (by rw [← d, sub_sub_cancel])

theorem image_arr (h : s ≤ t) (live : ∀ i, s.Live i ↔ t.Live i)
    (e : Cut (T I p)) (d : t.tw - s.tw = e.val) :
    (imageSubobject (A.arr B h)).ambient = (A.ledger B).ideal t.box t.tw e :=
  (Subobject.ambient_image _).trans (A.image_arr_hom B h live e d)

theorem epi_press (h : s ≤ t) (live : ∀ i, s.Live i ↔ t.Live i)
    (d : s.tw = t.tw) : Epi (A.arr B h) := by
  apply (LengthInf.incl _).epi_of_epi_map
  exact Subobject.image_eq_top_iff.mp ((A.image_arr_hom B h live 0 (by simp [d])).trans
    (Ledger.ideal_zero _))

omit [R.World] [LinearOrder I] in
theorem solo_presize (v : Solo s t i) :
    Sound.factor (price R c n I) s.box s.tw i =
    Sound.factor (price R c n I) t.box t.tw i :=
  Sound.factor_congr _ (fun j hj => show (s.rim j).wd = (t.rim j).wd by rw [v.rim hj])

theorem mono_suffix (h : s ≤ t) (v : Solo s t i) (hs : s.Live i)
    (low : (s.rim i).lower = (t.rim i).lower) : Mono (A.arr B h) := by
  apply (LengthInf.incl _).mono_of_mono_map
  suffices elen (A.obj B s).obj = erk (A.arr B h).hom from
    mono_of_elen_le_erk this.le (LengthInf.elen_ne_top (A.obj B s))
  have e : (t.rim i).pole - (s.rim i).pole =
      RefinedPole.ofDuration ((t.rim i).depth - (s.rim i).depth) := by
    rw [map_sub]
    unfold Rim.lower at low
    rw [sub_eq_iff_eq_add] at low
    rw [low]; abel
  let f : Stop p := ⟨(t.rim i).depth - (s.rim i).depth,
    (RefinedPole.ofDuration_nonneg _).mp (e ▸ sub_nonneg.mpr (h.rim i).pole)⟩
  let g := s.box.d i
  have fg : f + g = t.box.d i := Subtype.ext (sub_add_cancel ..)
  have ht : i ∈ t.box.active := hs.mono h
  have liv := v.live (iff_of_true hs (hs.mono h))
  rw [← esize_imageSubobject, A.image_arr_hom B h liv (pin i f) (by rw [v.tw, e]; rfl),
    (A.sound B).size_pin t.tw_good ht fg, (A.sound B).length_set t.tw_good ht,
    ← solo_presize v]
  refine ((A.sound B).length_one s.tw_good i).trans ?_
  simp [Absolute.Box.rate, hs, g]

theorem miss (h : s ≤ t) (live : ∀ i, s.Live i ↔ t.Live i) (ht : t.Live i)
    (m : (s.rim i).pole ≤ (t.rim i).lower) : A.arr B h = 0 := by
  apply ObjectProperty.hom_ext
  let e : Cut (T I p) := ⟨_, sub_nonneg.mpr (State.tw_mono h)⟩
  change (A.arr B h).hom = 0
  have kp : pin i (t.box.d i) ≤ e := by
    change ↑(pin i (t.box.d i)) ≤ t.tw - s.tw
    rw [coe_pin]
    refine ⟨fun j => ?_, ?_⟩
    · by_cases g : j = i
      · subst j; simpa using le_sub_comm.mp m
      · simpa [g] using (h.rim j).pole
    · simpa using h.seam
  exact Subobject.image_eq_bot_iff.mp ((A.image_arr_hom B h live e rfl).trans
    ((A.sound B).killed t.tw_good ht kp))

theorem jogIso (h : s ≤ t) (v : Solo s t i) (hs : s.Live i)
    (dep : (s.rim i).depth = (t.rim i).depth)
    (apart : apart ((t.rim i).pole - (s.rim i).pole)
      (RefinedPole.ofDuration (t.rim i).depth)) : IsIso (A.arr B h) := by
  have ht := hs.mono h
  let a : Cut (RefinedPole p) := ⟨_, sub_nonneg.mpr (h.rim i).pole⟩
  let e : Cut (T I p) := unaryCut i a
  have eco := A.eco B
  have key : IsIso ((A.ledger B).inc t.box t.tw e) := by
    have fresh := eco.price.frame.cr (p := stamp (t.box.d i)) (q := a) i (Apart.symm apart)
    have := (eco.pins t.box).iso_of_mem eco.sheaf (t.box.pin_mem ht) fresh t.tw
    unfold Ledger.inc ledger
    rw [book.up]
    change IsIso ((sections ..).map (QSlot.inc _ e t.tw))
    infer_instance
  have : Epi (A.arr B h) := by
    apply (LengthInf.incl _).epi_of_epi_map
    exact Subobject.image_eq_top_iff.mp
      ((A.image_arr_hom B h (v.live (iff_of_true hs ht)) e v.tw).trans
      (Subobject.image_eq_top_iff.mpr (show Epi ((A.ledger B).inc t.box t.tw e) by infer_instance)))
  refine isIso_of_epi_of_len_le _ (le_of_eq ?_)
  rw [len_obj, len_obj]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases g : j = i
  · subst j; rw [Rim.wd_live _ hs, Rim.wd_live _ ht, dep]
  · rw [v.rim g]

theorem arr_factor (h : s ≤ t) (g : s.box ≤ t.box) :
    (A.arr B h).hom = (A.ledger B).res g s.tw ≫
      (A.ledger B).up t.box (State.tw_mono h) :=
  ((A.ledger B).tr_comp g le_rfl le_rfl (State.tw_mono h)).symm

theorem wakeIso (h : s ≤ t) (v : Solo s t i) (hs : ¬s.Live i)
    (ht : t.Live i) (ep : (s.rim i).pole = (t.rim i).pole)
    (width : (s.rim i).wd = (t.rim i).wd) :
    IsIso (A.arr B h) := by
  have w : Wake i s.box t.box := by
    refine ⟨hs, ?_, ?_⟩
    · ext j
      by_cases g : j = i
      · simp [g, ht]
      · simp [g, State.Live, v.rim g]
    · intro j hj
      have g : j ≠ i := fun e => hs (e ▸ hj)
      exact Subtype.ext (by simp [v.rim g])
  rw [Rim.wd_dead _ hs, Rim.wd_live _ ht] at width
  have : IsIso ((A.ledger B).res w.le s.tw) :=
    (A.sound B).wake_pin w s.tw_good width
  have : IsIso ((A.ledger B).up t.box (State.tw_mono h)) :=
    Ledger.tr_iso _ _ _ le_rfl (v.tw_eq ep).ge
  have : IsIso ((LengthInf.incl _).map (A.arr B h)) := by
    change IsIso (A.arr B h).hom
    rw [A.arr_factor B h w.le]; infer_instance
  exact isIso_of_reflects_iso _ (LengthInf.incl _)

private def ApartArrows {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  ∀ (U : C) (a : U ⟶ X) (b : U ⟶ Y), a ≫ f = b ≫ g → a = 0 ∧ b = 0

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
  {f : X ⟶ Z} {g : Y ⟶ Z}

private theorem apart_pb {T} {t : T ⟶ X} {l : T ⟶ Y}
    (p : IsPullback t l f g) (z : IsZero T) : ApartArrows f g := by
  intro U a b h
  have h0 := z.eq_of_tgt (p.lift _ _ h) 0
  constructor
  · simpa only [h0, zero_comp] using (p.lift_fst _ _ h).symm
  · simpa only [h0, zero_comp] using (p.lift_snd _ _ h).symm

private theorem ApartArrows.pre (h : ApartArrows f g)
    {U V : C} (i : U ⟶ X) (j : V ⟶ Y) [Mono i] [Mono j] :
    ApartArrows (i ≫ f) (j ≫ g) := by
  intro D a b e
  rw [← Category.assoc, ← Category.assoc] at e
  obtain ⟨h₁, h₂⟩ := h _ _ _ e
  exact ⟨(cancel_mono i).mp (by simp [h₁]), (cancel_mono j).mp (by simp [h₂])⟩

private theorem apart_reflect {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D)
    [F.Faithful] [F.Additive] (h : ApartArrows (F.map f) (F.map g)) :
    ApartArrows f g := by
  intro U a b e
  obtain ⟨h₁, h₂⟩ := h _ (F.map a) (F.map b) (by rw [← F.map_comp, e, F.map_comp])
  exact ⟨F.map_injective (by simp [h₁]), F.map_injective (by simp [h₂])⟩

private theorem ApartArrows.mono (h : ApartArrows f g) :
    Mono (biprod.desc f g) := by
  apply Preadditive.mono_of_cancel_zero
  intro U u e
  obtain ⟨l, r⟩ := h U (u ≫ biprod.fst) (-(u ≫ biprod.snd)) (by
    rw [Preadditive.neg_comp, eq_neg_iff_add_eq_zero, Category.assoc, Category.assoc,
      ← Preadditive.comp_add, ← biprod.desc_eq]
    exact e)
  exact biprod.hom_ext _ _ (by simpa using l) (by simpa using r)

variable {u : State p I}

private theorem ledger_apart (h : s ≤ u) (k : t ≤ u)
    (vs : Solo s u i) (vt : Solo t u i) (dead : ¬u.Live i)
    (width : (s.rim i).wd + (t.rim i).wd = (u.rim i).wd)
    (fresh : apart ((u.rim i).pole - (s.rim i).pole)
      ((u.rim i).pole - (t.rim i).pole)) :
    ApartArrows ((A.ledger B).up u.box (State.tw_mono h))
      ((A.ledger B).up u.box (State.tw_mono k)) := by
  let D := s.tw + t.tw - u.tw
  have hs : D ≤ s.tw := sub_le_iff_le_add.mpr (by gcongr; exact State.tw_mono k)
  have ht : D ≤ t.tw := sub_le_iff_le_add.mpr (by rw [add_comm]; gcongr; exact State.tw_mono h)
  have width0 : wid D i = 0 := by
    rw [Rim.wd_dead _ dead, Rim.wd_dead _ (mt (h.rim i).live dead),
      Rim.wd_dead _ (mt (k.rim i).live dead)] at width
    simp [D, wid, width]
  have good : Good u.box.active D := by
    constructor
    · intro j hj
      by_cases g : j = i
      · simp [g, width0]
      · simpa [D, wid, vs.rim g, vt.rim g] using u.tw_good.nn hj
    · intro j hj
      simpa [D, vs.seam, vt.seam] using u.tw_good.seam hj
  have zero : IsZero ((A.ledger B).obj u.box D) := by
    rw [← elen_eq_zero, (A.sound B).length_one good i]
    simp [Absolute.Box.rate, dead, width0]
  refine apart_pb (t := (A.ledger B).up u.box hs) (l := (A.ledger B).up u.box ht) ?_ zero
  unfold ledger
  rw [book.up, book.up, book.up, book.up]
  let a : Cut (RefinedPole p) := ⟨_, sub_nonneg.mpr (h.rim i).pole⟩
  let b : Cut (RefinedPole p) := ⟨_, sub_nonneg.mpr (k.rim i).pole⟩
  have eco := A.eco B
  have crt := eco.price.frame.cr (p := b) (q := a) i (Apart.symm fresh)
  have sq := ((eco.pins u.box).crt eco.sheaf crt).1.map (sections ..)
  have es : u.tw - s.tw = (unaryCut i a).val := vs.tw
  have et : u.tw - t.tw = (unaryCut i b).val := vt.tw
  exact sq.at' (by rw [← et]; dsimp [D]; abel) (by rw [← es]; dsimp [D]; abel)
    (by rw [← es]; abel) _ _ _ _

private theorem len_one (s : State p I) (i : I) :
    len (A.obj B s) = (s.rim i).wd * Sound.factor (price R c n I) s.box s.tw i := by
  refine (congrArg ENNReal.toReal ((A.sound B).length_one s.tw_good i)).trans
    (ENNReal.toReal_ofReal (mul_nonneg (Rim.wd_nonneg (s.rim i))
      ((A.sound B).factor_nn s.tw_good i)))

theorem biprodIso (h : s ≤ u) (k : t ≤ u)
    (vs : Solo s u i) (vt : Solo t u i) (dead : ¬u.Live i)
    (width : (s.rim i).wd + (t.rim i).wd = (u.rim i).wd)
    (fresh : apart ((u.rim i).pole - (s.rim i).pole)
      ((u.rim i).pole - (t.rim i).pole)) :
    IsIso (biprod.desc (A.arr B h) (A.arr B k)) := by
  have : Mono (biprod.desc (A.arr B h) (A.arr B k)) := by
    apply ApartArrows.mono
    apply apart_reflect (LengthInf.incl _)
    change ApartArrows (A.arr B h).hom (A.arr B k).hom
    have hs := vs.box_le (mt (h.rim i).live dead)
    have ht := vt.box_le (mt (k.rim i).live dead)
    have : IsIso ((A.ledger B).res hs s.tw) :=
      Ledger.tr_iso _ _ _ (vs.symm.box_le dead) le_rfl
    have : IsIso ((A.ledger B).res ht t.tw) :=
      Ledger.tr_iso _ _ _ (vt.symm.box_le dead) le_rfl
    rw [arr_factor _ _ _ hs, arr_factor _ _ _ ht]
    exact (A.ledger_apart B h k vs vt dead width fresh).pre _ _
  refine isIso_of_mono_of_len_le _ ?_
  rw [len_biprod, len_one _ _ _ i, len_one _ _ _ i, len_one _ _ _ i,
    solo_presize vs, solo_presize vt, ← add_mul, width]

end Drama
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
