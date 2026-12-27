module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Restrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crest

/-!
# Tail realization for one place

Use the actual completed local tail of the rational band, after any
additive realization. Projections remain split and shrink arrows remain
split epic: the recursion uses splitting on every interval.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

open Wide

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]

/-- Cofinal reading schedule. -/
structure TrackUp (t : ℕ → ℝ) : Prop where
  mono : Monotone t
  high : ∀ d, ∃ n, d ≤ t n

def march (d : ℝ) : ℕ → ℝ
  | 0 => d
  | .succ n => d + ↑(n+1)

lemma march_eq (d : ℝ) (n : ℕ) : march d n = d + n := by
  cases n
  · simp [march]
  · rfl

lemma march_zero (d : ℝ) : march d 0 = d := rfl

lemma march_up (d : ℝ) : TrackUp (march d) where
  mono _ _ h := by simpa [march_eq] using h
  high e := by
    obtain ⟨n, hn⟩ := exists_nat_ge (e-d)
    exact ⟨n, by rw [march_eq]; linarith⟩


namespace Sound

variable (X : Band C) {Z : C} {d : ℝ} {t : ℕ → ℝ}

lemma lift (u : TrackUp t) (a : ∀ n, Z ⟶ X.B d (t n))
    (h : ∀ n, a (n+1) ≫ X.tr le_rfl (u.mono n.le_succ) = a n) :
    ∃ x, ∀ n, x ≫ X.jetπ d (t n) = a n := by
  have all {n m} (hm : n ≤ m) : a m ≫ X.tr le_rfl (u.mono hm) = a n := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [← X.tr_tr le_rfl (u.mono m.le_succ) le_rfl (u.mono hm), ← Category.assoc, h, ih]
  let b (e : ℝ) := a (u.high e).choose ≫ X.tr le_rfl (u.high e).choose_spec
  have eq {e n} (he : e ≤ t n) : b e = a n ≫ X.tr le_rfl he := by
    unfold b
    rcases le_total n (u.high e).choose with h | h
    · rw [← all h, Category.assoc, BandData.tr_tr]
    · rw [← all h, Category.assoc, BandData.tr_tr]
  have coh {i j} (hij : i ≤ j) : b j ≫ X.tr le_rfl hij = b i := by
    obtain ⟨n, hn⟩ := u.high j
    rw [eq hn, Category.assoc, BandData.tr_tr, eq (hij.trans hn)]
  exact ⟨X.jetLift b (@coh), fun n => by rw [Band.jetLift_π, eq le_rfl, X.tr_refl, Category.comp_id]⟩

lemma ext (u : TrackUp t) {x y : Z ⟶ X.J d}
    (h : ∀ n, x ≫ X.jetπ d (t n) = y ≫ X.jetπ d (t n)) : x = y := by
  refine X.jet_ext fun e => ?_
  obtain ⟨n, hn⟩ := u.high e
  rw [← X.jetπ_tr d hn, ← Category.assoc, h, Category.assoc]

lemma recursive (u : TrackUp t)
    (p : ∀ n, (Z ⟶ X.B d (t n)) → Prop)
    (x : Z ⟶ X.B d (t 0)) (hx : p 0 x)
    (step : ∀ n b, p n b →
      ∃ c, p (n+1) c ∧ c ≫ X.tr le_rfl (u.mono n.le_succ) = b) :
    ∃ z, z ≫ X.jetπ d (t 0) = x ∧ ∀ n, p n (z ≫ X.jetπ d (t n)) := by
  let a (n : ℕ) : Subtype (p n) :=
    Nat.rec ⟨x, hx⟩
      (fun m b => ⟨(step m b.1 b.2).choose, (step m b.1 b.2).choose_spec.1⟩) n
  obtain ⟨z, hz⟩ := lift X u (fun n => (a n).1) (fun n =>
    (step n (a n).1 (a n).2).choose_spec.2)
  exact ⟨z, hz 0, fun n => by rw [hz]; exact (a n).2⟩

lemma split (r : X.Frame) (d e) : IsSplitEpi (X.jetπ d e) := by
  rcases le_total e d with h | h
  · exact .mk' ⟨0, (X.empty h).eq_of_tgt _ _⟩
  let u := march_up e
  obtain ⟨z, hz, -⟩ := recursive X (d:=d) u (fun _ _ => True) (𝟙 _) trivial (by
    intro n b _
    have w : d ≤ march e n := h.trans (u.mono (Nat.zero_le n))
    exact ⟨b ≫ (r.split w (u.mono n.le_succ)).s, trivial,
      by rw [Category.assoc, Splitting.s_p, Category.comp_id]⟩)
  exact .mk' ⟨z, hz⟩

variable {X} {Y : Band C} (m : X ⟶ Y)
  (r : X.Frame) (g : ∀ a, m.Allows a a)
  (s : ∀ a b, IsSplitEpi (m.app (g a) (g b)))

include r s

omit [HasLimitsOfSize.{0,0} C] in
lemma extend {e f : ℝ} (h : d ≤ e) (k : e ≤ f) (b : Z ⟶ X.B d e)
    (y : Z ⟶ Y.B d f)
    (w : y ≫ Y.tr le_rfl k = b ≫ m.app (g d) (g e)) :
    ∃ c, c ≫ m.app (g d) (g f) = y ∧ c ≫ X.tr le_rfl k = b := by
  obtain ⟨b', hb'⟩ : ∃ b', b' ≫ X.tr le_rfl k = b :=
    ⟨b ≫ (r.split h k).s, by rw [Category.assoc, Splitting.s_p, Category.comp_id]⟩
  obtain ⟨t, ht⟩ := (Y.concat h k).kernel (y - b' ≫ m.app (g d) (g f)) (by
    rw [Preadditive.sub_comp, w, ← hb', Category.assoc, Category.assoc,
      Band.Hom.tr_app, Band.Hom.app_tr, sub_self])
  have := s e f
  refine ⟨b' + t ≫ section_ (m.app (g e) (g f)) ≫ X.tr h le_rfl, ?_, ?_⟩
  · rw [Preadditive.add_comp, Category.assoc, Category.assoc, Band.Hom.tr_app,
      ← m.app_tr (g e) (g f) h le_rfl, IsSplitEpi.id_assoc, ht, add_sub_cancel]
  · rw [Preadditive.add_comp, hb', Category.assoc, Category.assoc, (X.concat h k).zero,
      comp_zero, comp_zero, add_zero]

lemma ascends (d) : IsSplitEpi (m.mapJ (g d)) := by
  let u := march_up d
  obtain ⟨z, -, hz⟩ := recursive X (d:=d) u
    (fun n b => b ≫ m.app (g d) (g (march d n)) = Y.jetπ d (march d n))
    0 ((Y.empty le_rfl).eq_of_tgt _ _) (by
      intro n b e
      exact extend m r g s (u.mono (Nat.zero_le n)) (u.mono n.le_succ) b _
        ((Y.jetπ_tr _ _).trans e.symm))
  exact .mk' ⟨z, ext Y u fun n => by
    rw [Category.assoc, Band.Hom.mapJ_π m _ (g (march d n)),
      Category.id_comp, ← Category.assoc, hz]⟩

end Sound

/-! ## The tail realization -/

namespace Inlet

set_option maxHeartbeats 20000

open Shore Log P2

variable {R : Realization} {S : Set Nat.Primes}
  (p : Nat.Primes) (T : Raw R.W.AQ ⥤ C) [T.Additive]
  {X Y : Restrict R S}

def frame (X : Restrict R S) : (X.band p).Frame :=
  (X.rational.split 0).basis.localBasis (.finite p)

omit [HasLimitsOfSize.{0,0} C] in
lemma can (X : Restrict R S) : (X.band p).CanPush T :=
  Band.Frame.canPush T (frame p X)

abbrev inlet (X : Restrict R S) : Band C := (X.band p).push T (can p T X)

def structureMap (f : X ⟶ Y) : inlet p T X ⟶ inlet p T Y :=
  (f.under.band p).push T _ _

-- Tail as an additive functor.
variable {p} (hp : p ∉ S)

omit [HasLimitsOfSize.{0,0} C] in
include hp in
lemma goes (f : X ⟶ Y) : (structureMap p T f).Allows 0 0 :=
  (f.mem p hp).band.push T _ _

def tail : Restrict R S ⥤ C where
  obj X := (inlet p T X).J 0
  map f := (structureMap p T f).mapJ (goes T hp f)
  map_id X := by
    have e : structureMap p T (𝟙 X) = 𝟙 _ :=
      (congrArg (Band.Hom.push T _ _) (id_band p X.toShore)).trans (Band.Hom.push_id T _)
    exact (Band.Hom.congr_mapJ e (goes T hp _)).trans (Band.Hom.mapJ_id_self _ _)
  map_comp f g := by
    have e : structureMap p T (f ≫ g) = structureMap p T f ≫ structureMap p T g :=
      (congrArg (Band.Hom.push T _ _) (comp_band p f.under g.under)).trans (Band.Hom.push_comp ..)
    exact (Band.Hom.congr_mapJ e (goes T hp _)).trans
      (Band.Hom.mapJ_mapJ (goes T hp f) (goes T hp g)).symm

instance : (tail T hp).Additive where
  map_add {X Y} {f g} := by
    have e : structureMap p T (f+g) = structureMap p T f + structureMap p T g := by
      unfold structureMap
      rw [Restrict.add_under, add_band, Band.Hom.push_add]
    exact (Band.Hom.congr_mapJ e (goes T hp _)).trans
      (Band.Hom.mapJ_add (goes T hp f) (goes T hp g))

lemma crest {f : X ⟶ Y} (h : f.under.Crest) : IsSplitEpi ((tail T hp).map f) := by
  apply Sound.ascends (structureMap p T f) (Band.Frame.push T (frame p X))
    (fun a => (h.allows p a).band.push T _ _) _ 0
  intro a b
  unfold structureMap
  rw [Band.Hom.push_app _ _ _ _ (h.allows p a).band (h.allows p b).band]
  have := h.band p a b
  infer_instance

/-- Projection to an interval starting at zero (the lower depth may
be written in different units). -/
def port (X : Restrict R S) {d : ℝ} (h : d = 0) (e : ℝ) :
    (tail T hp).obj X ⟶ T.obj ((X.band p).B d e) := by
  subst d
  exact (inlet p T X).jetπ 0 e

lemma port_zero (X : Restrict R S) (e : ℝ) :
    port T hp X rfl e = (inlet p T X).jetπ 0 e := rfl

variable {d : ℝ} (h : d = 0) {e e' : ℝ} {t : ℕ → ℝ} {Z : C}

instance (X : Restrict R S) : IsSplitEpi (port T hp X h e) := by
  subst d
  exact Sound.split _ (Band.Frame.push T (frame p X)) _ _

@[reassoc]
lemma tr (X : Restrict R S) (le : e ≤ e') :
    port T hp X h e' ≫ T.map ((X.band p).tr le_rfl le) = port T hp X h e := by
  subst d
  exact (inlet p T X).jetπ_tr _ le

lemma ext (u : TrackUp t) {x y : Z ⟶ (tail T hp).obj X}
    (hz : ∀ n, x ≫ port T hp X h (t n) = y ≫ port T hp X h (t n)) :
    x = y := by
  subst d
  exact Sound.ext (inlet p T X) u hz

lemma lift (u : TrackUp t) (b : ∀ n, Z ⟶ T.obj ((X.band p).B d (t n)))
    (c : ∀ n, b (n+1) ≫ T.map ((X.band p).tr le_rfl (u.mono n.le_succ)) = b n) :
    ∃ x, ∀ n, x ≫ port T hp X h (t n) = b n := by
  subst d
  exact Sound.lift (inlet p T X) u b c

@[reassoc]
lemma map_port (f : X ⟶ Y)
    (low : f.under.Allows p d d) (high : f.under.Allows p e e') :
    (tail T hp).map f ≫ port T hp Y h e' =
      port T hp X h e ≫ T.map ((f.under.band p).app low high) := by
  subst d
  exact ((structureMap p T f).mapJ_π (goes T hp f) (high.band.push T _ _)).trans
    (congrArg (_ ≫ ·) (Band.Hom.push_app T _ _ _ low high))

end Inlet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
