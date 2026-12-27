module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Page
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Prism

/-!
# Reading rows on an audible pin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
  {ℓ : Nat.Primes} {S : Sense R ℓ I}

abbrev Z (S : Sense R ℓ I) := ZMod (ℓ.val ^ S.n)

variable (m : Msg)

/-- A pin is audible on the page (at a prime other than p). -/
structure Ear (v : Page S) (i : I) : Prop where
  ne : ℓ ≠ m.p
  dials : ∃ s, m.Dials S v.ps i s


def radio (S : Sense R ℓ I) (i : I) (x y : Wrd I) (f : GQ → S.TestMatrix x y) :
    WAtom x y where
  key := m.key i 0
  fee := []
  mat p := if e : p = ℓ then by subst p; exact fun g => (f g).map (fun a => a.val) else 0

structure Note {A : Type} (f : GQ → A) : Prop where
  lcd : IsLocallyConstant f
  right (g) {h} : h ∈ (Place.finite m.p).decomp → f (g*h) = f g

lemma Note.const {A : Type} (a : A) : m.Note (fun _ => a) :=
  ⟨.const _,fun _ _ _ => rfl⟩

variable {m} {v w : Page S} {i : I} {x y z : Wrd I}


omit [R.World] [Finite I] [LinearOrder I] in
lemma wf_radio (e : ℓ ≠ m.p) {f : GQ → S.TestMatrix x y}
    (n : m.Note f) : (m.radio S i x y f).WFAt ℓ where
  wf := ⟨trivial,fun _ h => nomatch h⟩
  key := (WKey.wfAt_pin ..).mpr (by simpa using e.symm)
  cont _ := by
    simp only [radio, dite_true]
    exact (n.lcd.comp (·.map (fun a => (a.val : ℤ_[ℓ])))).continuous
  decomp := by
    rintro j p a eq g h hh
    cases eq
    simp only [radio,dite_true,n.right g hh]

omit [R.World] [Finite I] [LinearOrder I] in
lemma testMat_radio (m : Msg) (i) (x y) (f : GQ → S.TestMatrix x y) :
    (m.radio S i x y f).op.testMat ℓ S.n = fun g => f (g i) := by
  ext g a b
  change PadicInt.toZModPow S.n ((m.radio S i x y f).mat ℓ (g i) a b) = _
  simp [radio]


def tone (m : Msg) (v : Page S) (i : I) (x y) (f : GQ → S.TestMatrix x y) :
    v.slot x ⟶ v.slot y :=
  (((m.radio S i x y f).op.eval S v.ps).relax (by simp [radio,WAtom.cost])).nat

def hear (m : Msg) (v : Page S) (t : STw ℓ I) (i : I) (x y) (f : GQ → S.TestMatrix x y) :=
  v.read t (m.tone v i x y f)

namespace Ear

variable (e : m.Ear v i)
include e

lemma edge (a : v.Edge w) : m.Ear w i :=
  ⟨e.ne,e.dials.imp fun _ l => l.trans a⟩

lemma listens : S.Listens v.ps (m.key i 0) := e.dials.choose_spec.listens

lemma accurate : S.Accurate (m.pinScene i) v.ps (fun _ => True) :=
  Msg.accurate e.ne e.listens

variable {f : GQ → S.TestMatrix x y} {K : WKey I → Prop}

lemma radio_heard (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) (n : m.Note f) :
    (m.radio S i x y f).op.Heard S v.ps :=
  heard_atom ((WOp.pin_availAt (wf_radio e.ne n) rfl le_rfl hx hy).ready S) e.listens

lemma visible (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) (n : m.Note f) (k : K (m.key i 0)) :
    Visible K (m.tone v i x y f) (fun g => f (g i)) := by
  rw [← testMat_radio m]
  exact .eval (e.radio_heard hx hy n) (by simp; exact k) _


lemma res_tone (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) (n : m.Note f) (a : v.Edge w) :
    S.res x a ≫ m.tone w i x y f = m.tone v i x y f ≫ S.res y a := by
  ext t : 2
  exact (e.radio_heard hx hy n).res_eval a t t (by simp [radio,WAtom.cost])

lemma common (e' : m.Ear w i) :
    ∃ p : Page S, m.Ear p i ∧ p.Edge v ∧ p.Edge w := by
  obtain ⟨a,l⟩ := e.dials
  obtain ⟨b,k⟩ := e'.dials
  let p : Page S := ⟨(m.key i (max a b)).scuts ℓ⟩
  suffices ∀ s ≤ max a b, S.Restr p.ps ((m.key i s).scuts ℓ) from
    ⟨p,⟨e.ne,max a b,S.restr_self _⟩,(this a (le_max_left ..)).trans l,
     (this b (le_max_right ..)).trans k⟩
  intro s h
  refine S.restr_of_le ?_
  intro q hq
  cases List.mem_singleton.mp hq
  exact ⟨_,List.mem_singleton_self _,(STw.ordPin ℓ i).monotone'
    (smul_le_smul_of_nonneg_right h (Pole.atBase_nonneg _))⟩


@[reassoc]
lemma turn_hear (e' : m.Ear w i)
    (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) (n : m.Note f)
    {t u} (h : v.Turn t w u) :
    h.hom x ≫ m.hear w u i x y f = m.hear v t i x y f ≫ h.hom y := by
  obtain ⟨p,g,a,b⟩ := e.common e'
  exact h.hom_read a b (g.res_tone hx hy n a) (g.res_tone hx hy n b)

end Ear

abbrev tap (m : Msg) (v : Page S) (t : STw ℓ I) (i) (x y) (M : S.TestMatrix x y) :=
  m.hear v t i x y (fun _ => M)

namespace Ear

variable (e : m.Ear v i)
include e

lemma patch (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) (M : S.TestMatrix x y) :
    Visible (m.pinScene i) (m.tone v i x y (fun _ => M)) (fun _ => M) :=
  e.visible hx hy (.const ..) (scene_pin ..)

variable (t : STw ℓ I) (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i})
include hx

lemma tap_id : m.tap v t i x x 1 = 𝟙 _ :=
  (congrArg _ (Visible.eq e.accurate (e.patch hx hx _) .id (fun _ _ => rfl))).trans (Page.read_id ..)

include hy

lemma tap_zero : m.tap v t i x y 0 = 0 := by
  refine (congrArg _ (Visible.eq e.accurate (e.patch hx hy _) (N := 0) ?_
    (fun _ _ => rfl))).trans (Page.read_zero ..)
  rw [Visible,show Sat.ofNat (0 : v.slot x ⟶ v.slot y) = 0 by ext; simp]
  exact .zero


lemma tap_add (M N : S.TestMatrix x y) :
    m.tap v t i x y (M + N) = m.tap v t i x y M + m.tap v t i x y N := by
  exact (congrArg _ (Visible.eq e.accurate (e.patch hx hy _)
    ((e.patch hx hy M).add (e.patch hx hy N))
    (fun _ _ => rfl))).trans (Page.read_add ..)

@[reassoc]
lemma tap_tap (hz : z.axes ⊆ {i}) (M : S.TestMatrix x y) (N : S.TestMatrix y z) :
    m.tap v t i x y M ≫ m.tap v t i y z N = m.tap v t i x z (N * M) :=
  (Page.read_read ..).trans (congrArg _ (Visible.eq e.accurate
    ((e.patch hx hy M).comp (e.patch hy hz N)) (e.patch hx hz _) (fun _ _ => rfl)))

@[reassoc]
lemma turn_tap (e' : m.Ear w i) (M : S.TestMatrix x y)
    {u} (h : v.Turn t w u) :
    h.hom x ≫ m.tap w u i x y M = m.tap v t i x y M ≫ h.hom y :=
  e.turn_hear e' hx hy (.const ..) h


def trace {X : _} (f : X ⟶ v.sec t x) :
    S.TestMatrix x y →+ (X ⟶ v.sec t y) where
  toFun M := f ≫ m.tap v t i x y M
  map_zero' := by rw [e.tap_zero t hx hy, Limits.comp_zero]
  map_add' M N := by rw [e.tap_add t hx hy, Preadditive.comp_add]

lemma tap_coeff (M : Matrix y.ι x.ι ℤ) (k : (coeffOp x y M).Avail) :
    v.read t (readCoeff S v.ps x y M) =
      m.tap v t i x y (M.castInt _) :=
  congrArg _ (Visible.eq e.accurate (Visible.coeff k (.inl rfl))
    (e.patch hx hy _) (fun _ _ => rfl))

end Ear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
