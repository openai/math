module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Loom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Skin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Plays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PGood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Voice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.OddBreeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring

/-!
# Window action, via the scalar pin

On a loom all windows have a single duration; thus moving and
reading can be expressed on a fixed cut.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Seed

open _root_.CategoryTheory CategoryTheory P2 P3 Common.Hodge SharedCat

variable {R : Realization} {p : Nat.Primes}

def hear (θ : Phase p) : Qbar →+* Cp p :=
  (algebraMap (PadicAlgCl p) (Cp p)).comp
    ((ratPlace p).prolong.toRingHom.comp θ.rep.g⁻¹.toRingHom)

/-- Sector concentrated on phases having the k-th frequency in a given band
(closed left, open right; the plays requirement will be on the closed
interval). -/
structure On (s : Skin p) (k : ℕ) (I : NonemptyInterval ℝ) : Prop where
  pos : 0 < I.fst
  short : I.snd ≤ p.val * I.fst
  span : ∀ θ ∈ s.1, Real.exp (freqVal θ k) ∈ Set.Ico I.fst I.snd

/-- Agreement to precision p in leg coordinates. -/
def Echo (s : Skin p) (k : ℕ) (b : Mist p) (z : Qbar) : Prop :=
  ∀ θ ∈ s.1, dist (AInf.leg k (b θ) : Cp p) (hear θ z) ≤ (p.val : ℝ)⁻¹

namespace Loom

variable (w : Loom R p)

def Large (k : ℕ) : Prop :=
  w.d ≤ Phase.period p * p.val^k / p.val


variable [R.World]

abbrev red {m n : ℕ} (le : m ≤ n) (s) : w.see n s ⟶ w.see m s :=
  (R.eval.map (CoeffMod.cast (pow_dvd_pow p.val le))).app _

abbrev scan (n : ℕ) {a : Pole} (s t) (f : R.OSat w.dir a) :
    w.see n s ⟶ w.see n t :=
  (R.eye p n).map (w.run s t f)

end Loom
end BSD.P4.Seed

namespace BSD.P4.Seed.Loom

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory Category

variable {R : Realization} {p : Nat.Primes} (w : Loom R p)

abbrev len : NNReal := ⟨w.d,w.h⟩
abbrev peg := STw.width p () w.len
abbrev Fits (s D) := (w.pane s).Filed (τ p) D w.peg

lemma peg_eq (s) : w.peg = (τ p).cut (w.pane s).cut := by
  refine Subtype.ext ?_
  rw [peg, STw.coe_width_ofTT, TMap.coe_cut, Pane.coe_cut, pane, Pane.band_depth,
    add_sub_cancel_left,posPart_eq_self.mpr w.h]
  rfl

lemma mark_eq (s) : mark p (w.pane s) = w.peg := by
  rw [w.peg_eq s]
  exact (STw.ofTT_cut_pinCut p () (w.pane s).cut).symm

lemma fits (s) : w.Fits s (w.pane s).τ :=
  ⟨fun x _ => (w.pane s).τ_lab x, w.peg_eq s⟩

variable [R.World]
abbrev table (n : ℕ) := focus R w.x p n

variable (n : ℕ)

lemma moored : (w.table n).Moored [w.peg] () :=
  ((w.table n).killed (q := w.peg) List.mem_cons_self).moored_width

abbrev slot := (w.table n).slot 1 [w.peg]
abbrev humid : Mist p →+* End (w.slot n) :=
  (w.table n).mist 1 () ((w.moored n).live 1)

abbrev caseP (s) := (w.table n).breezeOver.obj (w.pocket s)
abbrev rep := reps (w.table n).P

@[instance_reducible] def pick (D : Pole) :=
  sectionsFunctor Unit (STw p Unit) (Obj (w.table n).P) ⋙ (evaluation _ _).obj (τ p D)

instance pick_additive (D : Pole) : (w.pick n D).Additive := by
  unfold pick
  infer_instance

abbrev flash (s D) : (w.rep n).obj (w.caseP n s) ⟶ (w.pick n D).obj (w.slot n) :=
  (w.table n).breeze.flash (w.pane s) D w.peg

variable {s : ℝ} {D : Pole}

lemma iso_flash (h : w.Fits s D) : IsIso (w.flash n s D) :=
  (w.table n).breeze.isIso_flash h

def tap (s) (b : Mist p) : w.caseP n s ⟶ w.caseP n s :=
  have := w.iso_flash n (w.fits s)
  (w.rep n).preimage (w.flash n s _ ≫ (w.pick n _).map (w.humid n b) ≫
    inv (w.flash n s (w.pane s).τ))

@[reassoc] lemma tap_flash (h : w.Fits s D) (b) :
    (w.rep n).map (w.tap n s b) ≫ w.flash n s D =
      w.flash n s D ≫ (w.pick n D).map (w.humid n b) := by
  let e (X) := ((w.rep n).map (w.tap n s b) ≫ w.flash n s X =
    w.flash n s X ≫ (w.pick n X).map (w.humid n b))
  have step {X Y} (i : w.Fits s X) (j : w.Fits s Y) (le : X ≤ Y) : e X ↔ e Y := by
    let g : (w.pick n X).obj (w.slot n) ⟶ (w.pick n Y).obj (w.slot n) :=
      (Γ (w.slot n)).go ((τ p).monotone le)
    have : IsIso g := (w.table n).breeze.iso_go i j le
    have eq : w.flash n s X ≫ g = w.flash n s Y :=
      (w.table n).breeze.flash_go i j le
    have sq : g ≫ (w.pick n Y).map (w.humid n b) = (w.pick n X).map (w.humid n b) ≫ g :=
      (Γmap (w.humid n b)).naturality (homOfLE ((τ p).monotone le))
    unfold e
    rw [← eq, assoc _ g, sq, ← cancel_mono g, assoc, assoc]
  change e D
  rw [step h (h.sup h.top) le_sup_left, ← step h.top (h.sup h.top) le_sup_right]
  have := w.iso_flash n (w.fits s)
  unfold e
  rw [tap, Functor.map_preimage, assoc, assoc, IsIso.inv_hom_id, comp_id]

lemma test (h : w.Fits s D) {Y} {f g : Y ⟶ w.caseP n s}
    (e : (w.rep n).map f ≫ w.flash n s D = (w.rep n).map g ≫ w.flash n s D) :
    f = g :=
  have := w.iso_flash n h
  (w.rep n).map_injective ((cancel_mono _).mp e)

def taps (s) : Mist p →+* End (w.caseP n s) where
  toFun := w.tap n s
  map_one' := by
    apply w.test n (w.fits s)
    rw [End.one_def, CategoryTheory.Functor.map_id, id_comp, tap_flash _ _ (w.fits s), map_one,
      End.one_def, CategoryTheory.Functor.map_id, comp_id]
  map_mul' _ _ := by
    apply w.test n (w.fits s)
    rw [End.mul_def, Functor.map_comp, assoc, tap_flash _ _ (w.fits s),
      tap_flash _ _ (w.fits s), tap_flash_assoc _ _ (w.fits s),
      map_mul, End.mul_def, Functor.map_comp]
  map_zero' := by
    apply w.test n (w.fits s)
    erw [Functor.map_zero, Limits.zero_comp, tap_flash _ _ (w.fits s),
      map_zero, Functor.map_zero, Limits.comp_zero]
  map_add' _ _ := by
    apply w.test n (w.fits s)
    erw [Functor.map_add, Preadditive.add_comp]
    simp only [tap_flash _ _ (w.fits s)]
    erw [map_add, Functor.map_add, Preadditive.comp_add]

def helm (s) : Mist p →+* End (w.see n s) :=
  ((w.table n).read.mapEndRingHom _).comp (w.taps n s)

section

variable {t : ℝ} {E a : Pole}

omit [R.World] in
/-- Choose aligned twists to pay a fee. -/
lemma wind_fit (h : Allows p a s t) :
    ∃ D E, w.Fits s D ∧ w.Fits t E ∧ D + a ≤ E := by
  refine ⟨_,(w.pane t).τ ⊔ ((w.pane s).τ + a),w.fits s,⟨?_,w.peg_eq t⟩,le_sup_right⟩
  intro x _
  simp [Pane.τ_lab,pane]
  have : a x.lab ≤ _ := h x.1 x.2
  linarith


abbrev scanP (s t) (f : R.OSat w.dir a) : w.caseP n s ⟶ w.caseP n t :=
  (w.table n).breezeOver.map (f.onPane ..)

abbrev pipeP (s t) : w.caseP n s ⟶ w.caseP n t :=
  (w.table n).breezeOver.map (Pane.crop (.finite p) (R.sWire w.dir) s (s+w.d) t (t+w.d))

lemma cast_fee (p) (le : D + a ≤ E) : τ p D + τ p a ≤ τ p E := by
  exact ((τ p).add _ _).ge.trans ((τ p).monotone le)

abbrev current (f : R.OSat w.dir a) :=
  ((w.table n).wind 1 f).qslot [w.peg]

abbrev toward (f : R.OSat w.dir a) (le : D + a ≤ E) :
    (w.pick n D).obj (w.slot n) ⟶ (w.pick n E).obj (w.slot n) :=
  (w.current n f).Γ.app _ _ (cast_fee p le)


@[reassoc] lemma scanP_flash (f : R.OSat w.dir a)
    (i : w.Fits s D) (j : w.Fits t E) (le : D + a ≤ E) :
    (w.rep n).map (w.scanP n s t f) ≫ w.flash n t E =
      w.flash n s D ≫ w.toward n f le :=
  ((w.table n).wind_breeze f).onPane_flash i j (by simp [pane]) le

abbrev litUp (le : D ≤ E) :
    (w.pick n D).obj (w.slot n) ⟶ (w.pick n E).obj (w.slot n) :=
  (Γ (w.slot n)).go ((τ p).monotone le)

@[reassoc] lemma pipeP_flash (ht : t ≤ s)
    (i : w.Fits s D) (j : w.Fits t E) (le : D ≤ E) :
    (w.rep n).map (w.pipeP n s t) ≫ w.flash n t E =
      w.flash n s D ≫ w.litUp n le := by
  rw [pipeP, Pane.crop_move _ (R.binary_sWire _) ht]
  exact (w.table n).breeze.move_flash_go i j (by simp [pane]) le

lemma toward_humid (f : R.OSat w.dir a)
    (le : D + a ≤ E) (b) :
    (w.pick n D).map (w.humid n b) ≫ w.toward n f le =
      w.toward n f le ≫ (w.pick n E).map (w.humid n b) := by
  have eq : (w.current n f).prepend (w.humid n b) =
      (w.current n f).append (w.humid n b) :=
    ((w.table n).wind_sky 1 f).slot () ((w.moored n).live 1) ((w.moored n).live 1) _
  have e := congrArg (fun g => g.Γ.app _ _ (cast_fee p le)) eq
  rw [Sat.Γ_prepend, Sat.Γ_append] at e
  exact e

lemma commuteP (h : Allows p a s t) (f : R.OSat w.dir a) (b) :
    w.tap n s b ≫ w.scanP n s t f = w.scanP n s t f ≫ w.tap n t b := by
  obtain ⟨D,E,i,j,le⟩ := w.wind_fit h
  apply w.test n j
  rw [Functor.map_comp, Functor.map_comp, assoc, assoc, scanP_flash w n f i j le,
    tap_flash_assoc w n i, toward_humid w n f, tap_flash w n j,
    scanP_flash_assoc w n f i j le]

lemma helm_commute (h : Allows p a s t) (f : R.OSat w.dir a) (b) :
    w.helm n s b ≫ w.scan n s t f = w.scan n s t f ≫ w.helm n t b := by
  have e := congrArg (w.table n).read.map (w.commuteP n h f b)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

/-- A leg equation, once detected on the window slot,
transfers into the ambient sensor. -/
lemma helm_resolve (h : Allows p a s t) (ha : 0 ≤ a) (ht : t ≤ s)
    (f : R.OSat w.dir a) (b c)
    (eq : (w.current n f).append (w.humid n b) =
      (Sat.ofNat (w.humid n c)).relax (_root_.map_nonneg (STw.path p) ha)) :
    w.scan n s t f ≫ w.helm n t b =
      (R.eye p n).map (w.pipe s t) ≫ w.helm n t c := by
  obtain ⟨D,E,i,j,le⟩ := w.wind_fit h
  have le' := (le_add_of_nonneg_right ha).trans le
  suffices w.scanP n s t f ≫ w.tap n t b = w.pipeP n s t ≫ w.tap n t c by
    have e := congrArg (w.table n).read.map this
    rw [Functor.map_comp, Functor.map_comp] at e
    exact e
  apply w.test n j
  rw [Functor.map_comp, Functor.map_comp, assoc, assoc, tap_flash w n j, tap_flash w n j,
    scanP_flash_assoc w n f i j le, pipeP_flash_assoc w n ht i j le']
  apply congrArg (w.flash n s D ≫ ·)
  have e := congrArg (fun g => g.Γ.app _ _ (cast_fee p le)) eq
  rw [Sat.Γ_append, Sat.Γ_relax, Sat.relax_app, Sat.Γ_ofNat, Sat.ofNat_app,
    ← NatTrans.naturality] at e
  exact e
end

/-! Compatibility in the ambient category, as needed for
identification of the modified kernel. -/

lemma live : QSlot.Live ((w.table n).X 1) [(w.table n).net.c ()] [mark p (w.pane s)] := by
  rw [mark_eq]
  exact (w.moored n).live _

private lemma lug {z} (a : z = w.peg)
    (l : QSlot.Live ((w.table n).X 1) [(w.table n).net.c ()] [z])
    (h : (w.pane s).Filed (τ p) D z) (b) :
    (w.rep n).map (w.tap n s b) ≫ (w.table n).breeze.flash (w.pane s) D z =
    (w.table n).breeze.flash (w.pane s) D z ≫
      (w.pick n D).map ((w.table n).mist 1 () l b) := by
  subst z
  exact w.tap_flash n h b

lemma helm_glass (h : File p (w.pane s) D) (b) :
    w.helm n s b ≫ glass (w.table n) (w.pane s) D =
      glass (w.table n) (w.pane s) D ≫
        (view (w.table n) D).map ((w.table n).mist 1 () (w.live n) b) := by
  let S := w.table n
  let f := S.applyReps.inv.app (w.caseP n s)
  let g := S.breeze.flash (w.pane s) D (mark p (w.pane s))
  let k := (w.pick n D).map (S.mist 1 () (w.live n (s := s)) b)
  have sq : w.helm n s b ≫ f = f ≫ S.apply.map ((w.rep n).map (w.tap n s b)) :=
    S.applyReps.inv.naturality _
  have sq' : (w.rep n).map (w.tap n s b) ≫ g = g ≫ k :=
    lug w n (w.mark_eq s) (w.live n) h b
  change _ ≫ f ≫ S.apply.map g = (f ≫ S.apply.map g) ≫ S.apply.map k
  erw [← assoc, sq, assoc, ← Functor.map_comp, sq', Functor.map_comp, assoc]

end BSD.P4.Seed.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
