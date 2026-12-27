module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Outlay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank

/-!
# Descending through the band quotient

For coefficient pages, first with a fixed choice of widths,
then independently. Compatible with page-restriction and with
raising from nominal width.

As in the scalar case, the key is that wind descends to
the band quotient on sensors. See the [scalar argument](../../BeadMove.lean)
and its [estimates](Outlay.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory P2 P3 SharedCat Log Scroll Proj.Hom

variable {C : Context} (B : Bead C) (z : Wrd Unit)
variable {P Q : Width}

abbrev fileW (P τ) : (B.verse z P).rational ⟶ (B.word z τ).rational :=
  B.file (B.score z) P τ

abbrev takeW (hp : B.top z ≤ P) (τ) := B.take (B.score z) hp τ
abbrev raiseW (hp : B.top z ≤ P) (τ) := B.rise z (B.reaches hp) τ

lemma fileW_raise (hp : B.top z ≤ P) (τ) :
    B.fileW z P τ ≫ (B.raiseW z hp τ).rational = (B.takeW z hp τ).rational :=
  B.file_rise (B.score z) hp τ

variable {τ : ℕ}

lemma takeW_epi (hp : B.top z ≤ P) (ht : Small τ) :
    IsSplitEpi (B.takeW z hp τ) := B.take_epi _ hp ht

lemma fileW_epi (hp : B.top z ≤ P) (ht : Small τ) :
    IsSplitEpi (B.fileW z P τ) := B.file_epi _ hp ht

namespace Bell
variable {B z} {m : B.Move} (h : B.Bell z m P Q)

def spin (ht : Small τ) : B.bandObj z P τ ⟶ B.bandObj z Q τ :=
  haveI := B.takeW_epi z h.dom ht
  section_ (B.takeW z h.dom τ) ≫ h.toll ≫ B.takeW z h.cod τ

section
variable (d : B.Day)

abbrev swing (w τ) := (h.wind d w).qslot (d.cuts τ)
abbrev swingArrow (w τ) := (h.swing d w τ).Γ.app _ _ (d.due h.feeLe)
abbrev swingPeer (w τ) :=
  (d.bandView w P τ).peer (d.bandView w Q τ) (h.swingArrow d w τ)

lemma swingPeer_square (τ) :
    d.red.map (B.takeW z h.dom τ) ≫ h.swingPeer d z τ =
    d.red.map h.toll ≫ d.red.map (B.takeW z h.cod τ) := by
  rw [← h.peer_toll d]
  symm
  exact Viewer.peer_square _ _ _ _ (d.peer_take (B.score z) h.dom τ)
    (d.peer_take (B.score z) h.cod τ)
    ((h.wind d z).π_band _ _ _ _).symm

lemma peer_spin (ht : Small τ) :
    h.swingPeer d z τ = d.red.map (h.spin ht) := by
  have := B.takeW_epi z h.dom ht
  rw [spin, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← swingPeer_square, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    IsSplitEpi.id, CategoryTheory.Functor.map_id, Category.id_comp]
end

lemma take_spin (ht : Small τ) :
    B.takeW z h.dom τ ≫ h.spin ht =
    h.toll ≫ B.takeW z h.cod τ := by
  apply Day.red_joint (B := B) ⟨2, Nat.prime_two⟩
  intro n
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← h.peer_spin]
  exact h.swingPeer_square _ _

/-- Action on the word band at nominal width. -/
def strike (ht : Small τ) : (B.word z τ).rational ⟶ (B.word z τ).rational :=
  ((B.raiseW z h.dom τ).rational ≫ (h.spin ht).rational) ≫
    inv (B.raiseW z h.cod τ).rational

lemma strike_raise (ht : Small τ) :
    h.strike ht ≫ (B.raiseW z h.cod τ).rational =
    (B.raiseW z h.dom τ).rational ≫ (h.spin ht).rational :=
  (IsIso.eq_comp_inv _).mp rfl

lemma fileW_strike (ht : Small τ) :
    B.fileW z P τ ≫ h.strike ht = h.toll.rational ≫ B.fileW z Q τ := by
  rw [← cancel_mono (B.raiseW z h.cod τ).rational, Category.assoc, Category.assoc,
    strike_raise, ← Category.assoc, fileW_raise, fileW_raise,
    ← rational_comp, take_spin, rational_comp]

lemma strike_formula (ht : Small τ) :
    h.strike ht =
    (B.place (B.score z) P τ).rational ≫ h.toll.rational ≫ B.fileW z Q τ := by
  rw [← fileW_strike _ ht, fileW, ← Category.assoc,
    B.place_file _ h.dom ht, Category.id_comp]

end Bell

namespace Spec

variable (s : Spec) {I : Type} (x : I → C.model.axes)

abbrev showsW {X Y : I → Raw C.R.A} (f : ∀ k, X k ⟶ Y k) :=
  C.R.plot.Shows (.basic 0) (fun k => C.R.palette.live (C.model.pool (x k))) f

lemma page_fits (P) : (Budget.basic 0).Fits (fun k => ((s.on C (x k)).verse z P).shape) := by
  have a := (songBook C s z).concrete P
  have t := VP.Hom.shows (𝟙 _) a a
  exact t.good.row.comp x

lemma shows_sing (hp : eaves C s z ≤ P) (i) (j) :
    showsW x (fun k => (s.on C (x k)).sing z hp j i) :=
  ((sings s z hp j i).shows ((songBook C s z).concrete P)
    ((Day.run C j).paneVP_concrete _)).reindex x

lemma shows_back {hp : eaves C s z ≤ Q} (e : Echo s z hp) (i) :
    showsW x (fun k => (e.back i).raw (x k)) :=
  ((e.back i).shows ((Day.run C e.j).paneVP_concrete _) ((songBook C s z).concrete Q)).reindex x

variable {x s z}
variable {m : ∀ k, (s.on C (x k)).Move}
variable (h : ∀ k, (s.on C (x k)).Bell z (m k) P Q)
variable (htame : Finite I ∨ TidyMotion C.R.plot (.basic 0) m)

include h htame

lemma shows_skim (j) :
    showsW x (fun k => (s.on C (x k)).skim (P infinity) (Q infinity) j (current (m k))) := by
  have f (k) := (s.on C (x k)).skim_current (h k).pays (canMove_fee rfl rfl j)
  simp_rw [f]
  refine ⟨fun k => overMono (C.R.live_of_mem (C.model.mem_pool _))
    (Proj.Hom.raw_over _), ?_⟩
  rcases htame with ff|t
  · exact Plot.Good.finite _
  · have hw := C.R.tidy_sWire (.basic 0) (fun k => (s.on C (x k)).axis)
    have a := t.repr hw (.const ..) (fun k => (h k).pays)
    exact a.onPane hw (.const ..) (.const ..) (fun k => canMove_fee rfl rfl j)

lemma shows_toll : showsW x (fun k => (h k).toll) := by
  rcases isEmpty_or_nonempty I with a|⟨⟨k⟩⟩
  · exact ⟨fun k => isEmptyElim k, Plot.Good.finite _⟩
  let e := (h k).ears
  exact Plot.Shows.sum Finset.univ (s.page_fits z x P) (s.page_fits z x Q)
    (fun i _ =>
      (s.shows_sing z x (h k).dom i e.j).comp
        ((shows_skim h htame e.j).comp (s.shows_back z x e i)))

lemma shows_strike (ht : Small τ) : viewed x (fun k => (h k).strike ht) :=
  ((((songBook C s z).shows_split P τ).rational.reindex x).comp ((shows_toll h htame).rational.comp
      (((songBook C s z).shows_restrict Q τ).reindex x))).congr
    (fun k => ((h k).strike_formula ht).symm)

end Spec

namespace Bell

variable {B z} {m : B.Move} (h : B.Bell z m P Q)

lemma toll_over : h.toll.over (C.R.palette.live B.support) :=
  (Spec.shows_toll (x := fun _ : Unit => B.x) (fun _ => h) (.inl inferInstance)).over ()

lemma strike_over (ht : Small τ) : (h.strike ht).over (C.R.paletteAQ.live B.support) :=
  (Spec.shows_strike (x := fun _ : Unit => B.x) (fun _ => h) (.inl inferInstance) ht).over ()

variable (ht : Small τ)
variable {m' : B.Move} {U U' : Width}

lemma strike_add (k : B.Bell z m' P Q) :
    (h.add k).strike ht = h.strike ht + k.strike ht := by
  have := B.fileW_epi z h.dom ht
  rw [← cancel_epi (B.fileW z P τ), Preadditive.comp_add, fileW_strike, fileW_strike,
    fileW_strike, toll_add, rational_add, Preadditive.add_comp]

lemma strike_seq (k : B.Bell z m' Q U) :
    (h.seq k).strike ht = h.strike ht ≫ k.strike ht := by
  have := B.fileW_epi z h.dom ht
  rw [← cancel_epi (B.fileW z P τ), ← Category.assoc, fileW_strike, fileW_strike,
    Category.assoc, fileW_strike, toll_seq, rational_comp, Category.assoc]

lemma strike_grow (hp : B.top z ≤ P) (le : P ≤ Q) :
    (grow hp le).strike ht = 𝟙 _ := by
  have := B.fileW_epi z hp ht
  rw [← cancel_epi (B.fileW z P τ), fileW_strike, toll_grow hp le, Category.comp_id]
  exact congrArg (fun f => f.raw B.x) ((B.score z).go_restrict hp le τ)

/-- Change the widths (lower source, raise target) to exhibit an
equivalent representative. -/
lemma strike_as (hq : Q ≤ U) :
    ∃ k : B.Bell z m (B.top z) U, h.strike ht = k.strike ht := by
  let a := grow le_rfl h.dom
  let b := grow h.cod hq
  have t : ∃ k : B.Bell z (1 * (m * 1)) (B.top z) U, h.strike ht = k.strike ht := by
    use (a.seq h).seq b
    rw [(a.seq h).strike_seq ht b, a.strike_seq ht h,
      strike_grow ht le_rfl h.dom, strike_grow ht h.cod hq, Category.comp_id, Category.id_comp]
  rwa [mul_one, one_mul] at t

theorem strike_unique (k : B.Bell z m U U') :
    h.strike ht = k.strike ht := by
  obtain ⟨a,e⟩ := h.strike_as ht (U := Q ⊔ U') le_sup_left
  obtain ⟨b,f⟩ := k.strike_as ht (U := Q ⊔ U') le_sup_right
  rw [e,f]

/-- At word 1, this is the scalar action (unit gauge needn't be wire gauge). -/
lemma strike_unit (k : B.Bell 1 m P Q) : k.strike ht = B.enact m τ := by
  have e : k.spin ht = B.turn k.dom k.cod ht m := by
    apply Day.red_joint (B := B) ⟨2, Nat.prime_two⟩
    intro n
    rw [← k.peer_spin]
    have t := Day.peer_turn (B := B) ⟨⟨2, Nat.prime_two⟩, n⟩ k.dom k.cod ht k.f k.feeLe
    rw [k.f_motion] at t
    exact t
  rw [← cancel_mono (B.raiseW 1 k.cod τ).rational, strike_raise, e]
  exact (B.act_raise k.dom k.cod ht k.pays).symm

end Bell

/-- Action of a fit motion on the word band in small thickness. -/
def enactW (m : B.Move) (τ : ℕ) : (B.word z τ).rational ⟶ (B.word z τ).rational :=
  Classical.epsilon (fun a => ∃ P Q, ∃ s : B.Bell z m P Q, ∃ ht, a = s.strike ht)

variable {m : B.Move} (ht : Small τ)

namespace Bell
variable {B z}

lemma enactW_eq (h : B.Bell z m P Q) : B.enactW z m τ = h.strike ht := by
  obtain ⟨_,_,s,_,e⟩ : ∃ P' Q', ∃ s : B.Bell z m P' Q', ∃ ht, B.enactW z m τ = s.strike ht :=
    Classical.epsilon_spec
      (show ∃ a, ∃ P Q, ∃ s : B.Bell z m P Q, ∃ ht : Small τ, a = s.strike ht
        from ⟨_, P,Q,h,ht,rfl⟩)
  exact e.trans (s.strike_unique ht h)

include ht in
lemma fileW_enactW (h : B.Bell z m P Q) :
    B.fileW z P τ ≫ B.enactW z m τ = h.toll.rational ≫ B.fileW z Q τ := by
  rw [h.enactW_eq ht, h.fileW_strike]

open Filter in
lemma eventually (hf : B.Fit m) (hp : B.top z ≤ P) :
    ∀ᶠ Q in atTop, B.Bell z m P Q := by
  filter_upwards [hf.eventually P, eventually_ge_atTop (B.top z)] with Q p q
  exact ⟨p,hp,q⟩

end Bell

section
include ht

lemma enactW_unit (hf : B.Fit m) : B.enactW 1 m τ = B.enact m τ := by
  obtain ⟨_,_,h⟩ := Bell.exists_of_fit 1 hf
  rw [h.enactW_eq ht, h.strike_unit ht]

lemma enactW_over (hf : B.Fit m) :
    (B.enactW z m τ).over (C.R.paletteAQ.live B.support) := by
  obtain ⟨_,_,h⟩ := Bell.exists_of_fit z hf
  rw [h.enactW_eq ht]
  exact h.strike_over ht

lemma enactW_one : B.enactW z 1 τ = 𝟙 _ := by
  have hp : B.top z ≤ B.top z := le_rfl
  rw [(Bell.grow hp hp).enactW_eq ht, Bell.strike_grow ht hp hp]

lemma enactW_add (hf : B.Fit m) {n} (hg : B.Fit n) :
    B.enactW z (m+n) τ = B.enactW z m τ + B.enactW z n τ := by
  have hp : B.top z ≤ B.top z := le_rfl
  obtain ⟨_,h,k⟩ := ((Bell.eventually hf hp).and (Bell.eventually hg hp)).exists
  rw [(h.add k).enactW_eq ht, h.strike_add ht k, h.enactW_eq ht, k.enactW_eq ht]

lemma enactW_mul (hf : B.Fit m) {n} (hg : B.Fit n) :
    B.enactW z (m*n) τ = B.enactW z n τ ≫ B.enactW z m τ := by
  obtain ⟨_,_,h⟩ := Bell.exists_of_fit z hg
  obtain ⟨_,k⟩ := (Bell.eventually hf h.cod).exists
  rw [(h.seq k).enactW_eq ht, h.strike_seq ht k, h.enactW_eq ht, k.enactW_eq ht]
end

def actionW : B.fitRing →+* End (B.word z τ).rational :=
  RingHom.mk' {
    toFun := fun a => B.enactW z a τ
    map_one' := B.enactW_one z ht
    map_mul' := fun a b => B.enactW_mul z ht a.property b.property
  } (fun a b => B.enactW_add z ht a.property b.property)

lemma fileW_short (hp : B.top z ≤ P) :
    B.fileW z P 2 ≫ (B.shortWord z).rational = B.fileW z P 1 :=
  congrArg (fun u => u.raw B.x) ((B.score z).restrict_short hp)

lemma enactW_short (hf : B.Fit m) :
    B.enactW z m 2 ≫ (B.shortWord z).rational =
    (B.shortWord z).rational ≫ B.enactW z m 1 := by
  obtain ⟨X,_,s⟩ := Bell.exists_of_fit z hf
  have := B.fileW_epi z s.dom (.inr rfl)
  rw [← cancel_epi (B.fileW z X 2),
    ← Category.assoc, s.fileW_enactW (.inr rfl),
    Category.assoc, B.fileW_short z s.cod,
    ← Category.assoc (B.fileW ..), B.fileW_short z s.dom,
    s.fileW_enactW (.inl rfl)]

namespace Spec

include ht in
/-- Tameness, also across axes. As in `shows_act`. -/
lemma shows_enactW (s : Spec) {I : Type} (x : I → C.model.axes)
    {m : ∀ k, (s.on C (x k)).Move} (t : TidyMotion C.R.plot (.basic 0) m)
    {e : Pole} (he : e.IsPin) (ha : ∀ k, (m k).Admits e) :
    viewed x (fun k => (s.on C (x k)).enactW z (m k) τ) := by
  let X := eaves C s z
  let Y := X ⊔ (X + e.baseMax)
  have h (k) : (s.on C (x k)).Bell z (m k) X Y := by
    refine ⟨(ha k).mono ((Pole.le_uniform_baseMax he).trans ?_), le_rfl, le_sup_left⟩
    rw [fee, totalPole, ← Pole.uniform_sub, Pole.uniform_le]
    change e.baseMax ≤ Y - X
    exact le_sub_iff_add_le'.mpr le_sup_right
  exact (shows_strike h (.inr t) ht).congr (fun k => ((h k).enactW_eq ht).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Spec
