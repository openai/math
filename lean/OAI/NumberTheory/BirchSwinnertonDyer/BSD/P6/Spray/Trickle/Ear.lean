module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.Fade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-! # Ears for geometric Betti classes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open Sing

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X Y : QP k} {P Q : Canopy B X} {f : X ⟶ Y}
variable {A : Type} [CommRing A]
variable {t : B.Turn} {x : B.pt X} {a : X.B B.emb A}

/-- A geometric turn fixing x. -/
structure Under (t : B.Turn) (x : B.pt X) : Prop where
  res : t.res = 1
  fixed : t.on X x = x

namespace Under

variable (h : Under t x)
include h

lemma joined (y : B.pt Y) : Joined y (t.on Y y) := by
  simpa using Vista.joined_on_of_res_eq (t := (1 : B.Turn)) (s := t)
    (by simp [h.res]) y

lemma map (f : X ⟶ Y) : Under t (B.map f x) :=
  ⟨h.res, (t.on_map f x).trans (by rw [h.fixed])⟩

lemma cover {y : B.pt P.Y} (hy : P.map y = x) : P.map (t.on _ y) = x :=
  (t.on_map P.p y).symm.trans ((congrArg (t.on X) hy).trans h.fixed)

lemma unique {v : Nibble B P.p A} {w : Nibble B Q.p A}
    (hv : P.Hears v a) (hw : Q.Hears w a)
    {y z} (hy : P.map y = x) (hz : Q.map z = x) :
    v.val y (t.on _ y) (hy.trans (h.cover hy).symm) =
      w.val z (t.on _ z) (hz.trans (h.cover hz).symm) := by
  obtain ⟨u,rfl,rfl⟩ := (P.pb Q.p).exists_lift y z (hy.trans hz.symm)
  obtain ⟨γ⟩ := h.joined u
  let p := (γ.map (P.pb Q.p).continuous_fst).cast rfl ((P.up Q.p).turn t u)
  let q := (γ.map (P.pb Q.p).continuous_snd).cast rfl (t.on_map (P.base Q.p).p u)
  apply neg_injective
  exact (hv x ⟨_,hy⟩ ⟨_,h.cover hy⟩ p).symm.trans
    ((congrArg (fun d => evalLoop (.mk d) a)
      (Path.ext (funext fun s => (P.pb Q.p).w (γ s)))).trans
        (hw x ⟨_,hz⟩ ⟨_,h.cover hz⟩ q))

end Under

/-- Evaluate H¹ on geometric monodromy. Use under `Under`. Positive
nibble convention, thus **minus** loop evaluation. On all Betti
cohomology via projection in degree one. -/
def ear (B : Vista k) (t : B.Turn) (x : B.pt X) (a : X.B B.emb A) : A :=
  Classical.epsilon fun e => ∃ (h : Under t x) (P : Canopy B X)
    (w : Nibble B P.p A) (y : B.pt P.Y) (hy : P.map y = x),
    P.Hears w a ∧ w.val y (t.on _ y) (hy.trans (h.cover hy).symm) = e

private lemma epsilon_eq {p : A → Prop} {a : A}
    (ha : p a) (h : ∀ b, p b → b = a) : Classical.epsilon p = a :=
  h _ (Classical.epsilon_spec ⟨_,ha⟩)

lemma ear_hears (h : Under t x) {w : Nibble B P.p A} (hw : P.Hears w a)
    {y} (hy : P.map y = x) :
    ear B t x a = w.val y (t.on _ y) (hy.trans (h.cover hy).symm) := by
  refine epsilon_eq ⟨h,P,w,y,hy,hw,rfl⟩ ?_
  rintro _ ⟨_,Q,v,z,hz,hv,rfl⟩
  exact h.unique hv hw hz hy

/-- A net cycle playing degree one of the class. -/
structure Plays (P : Canopy B X) (r : P.net A) (a : X.B B.emb A) : Prop where
  deg : (P.net A).Deg 1 r
  reads : P.Reads r ((X.B B.emb A).part 1 a)

namespace Plays
variable {r : P.net A}

lemma hears (hr : Plays P r a) : P.Hears (Nibble.ofCycle r hr.reads.cycle) a := by
  intro x v w p
  refine Eq.trans ?_ (hr.reads.at_loop hr.deg (.mk p) v.eqn w.eqn)
  exact ((evalLoop_part _ 1 _).trans (_root_.ite_eq_left rfl)).symm

lemma ear_eq (hr : Plays P r a) (h : Under t x) {y} (hy : P.map y = x) :
    ear B t x a =
      Net.val r 1 (.pair y (t.on _ y) (hy.trans (h.cover hy).symm)) :=
  ear_hears h hr.hears hy

end Plays

lemma eventually_plays [Finite A] (B : Vista k) (a : X.B B.emb A) :
    ∀ᶠ P : Canopy B X in atTop, ∃ r, Plays P r a := by
  obtain ⟨Q,h⟩ := Canopy.fade B X A
  obtain ⟨c,dc,hc⟩ :=
    (readout.image_one Q.full A _ (DG.deg_part _ _ a)).mpr (h _ (DG.deg_part ..))
  obtain ⟨r,cr,dr,rfl⟩ := dc.exists_cl
  have hr : Plays Q r a := ⟨dr,cr,hc⟩
  filter_upwards [Q.eventually_to] with P ⟨u⟩
  exact ⟨_, (u.pull A).graded dr, hr.reads.refine u⟩

lemma exists_hears [Finite A] (B : Vista k) (a : X.B B.emb A) :
    ∃ (P : Canopy B X), ∃ w, P.Hears w a := by
  obtain ⟨P,_,hr⟩ := (eventually_plays B a).exists
  exact ⟨_,_,hr.hears⟩

variable [Finite A]

lemma ear_add (h : Under t x) (a b : X.B B.emb A) :
    ear B t x (a+b) = ear B t x a + ear B t x b := by
  obtain ⟨P,⟨r,hr⟩,s,hs⟩ := ((eventually_plays B a).and (eventually_plays B b)).exists
  have u : Plays P (r+s) (a+b) :=
    ⟨hr.deg.add hs.deg, by rw [map_add]; exact hr.reads.add hs.reads⟩
  obtain ⟨_,hy⟩ := P.surj x
  rw [u.ear_eq h hy, hr.ear_eq h hy, hs.ear_eq h hy, Net.val_add]

lemma ear_coeff (h : Under t x) {A' : Type} [CommRing A'] (φ : A →+ A') (a : X.B B.emb A) :
    ear B t x (bCoeff _ φ a) = φ (ear B t x a) := by
  obtain ⟨P,w,hw⟩ := exists_hears B a
  have u : P.Hears (w.post φ) (bCoeff _ φ a) := by
    intro x v w p
    rw [evalLoop_bCoeff, hw, map_neg]
    rfl
  obtain ⟨_,hy⟩ := P.surj x
  rw [ear_hears h hw hy]
  exact ear_hears h u hy

lemma ear_smul (h : Under t x) (r : A) (a : X.B B.emb A) :
    ear B t x (r • a) = r * ear B t x a := by
  obtain ⟨P,w,hw⟩ := exists_hears B a
  have u : P.Hears (r • w) (r • a) := by
    intro x v w p
    rw [evalLoop_smul, hw, smul_neg]
    rfl
  obtain ⟨_,hy⟩ := P.surj x
  rw [ear_hears h hw hy]
  exact ear_hears h u hy

lemma ear_pull (h : Under t x) (f : X ⟶ Y) (a : Y.B B.emb A) :
    ear B t x (f.B B.emb A a) = ear B t (B.map f x) a := by
  obtain ⟨Q,w,hw⟩ := exists_hears B a
  obtain ⟨y,hy⟩ := (Q.base f).surj x
  rw [ear_hears (h.map f) hw (((Q.up f).w y).trans (congrArg _ hy))]
  refine (ear_hears h (hw.pull (Q.up f)) hy).trans ?_
  exact w.congr rfl ((Q.up f).turn t y).symm

lemma ear_bc (s : C.Step k) {t : C.Turn} {x : C.pt (X.bc s.map)} (h : Under t x)
    (a : X.B s.src.emb A) :
    ear C t x a = ear (X := X) s.src (s.unturn t) x a := by
  obtain ⟨P,w,hw⟩ := exists_hears s.src a
  obtain ⟨y,hy⟩ := P.surj x
  have h' : Under (X := X) (s.unturn t) x := ⟨by rw [s.unturn_res, h.res, map_one], h.fixed⟩
  rw [ear_hears h' hw hy]
  refine ear_hears h (P := P.bc s) (w := w.bc s) ?_ hy
  intro x v w p
  exact hw x ⟨_,v.eqn⟩ ⟨_,w.eqn⟩ p

lemma Under.conj (h : Under t x) (s : B.Turn) : Under (s * t * s⁻¹) (s.on X x) :=
  ⟨by simp [h.res], by simp [h.fixed]⟩

lemma ear_act (h : Under t x) (s : B.Turn) (a : X.B B.emb A) :
    ear B (s*t*s⁻¹) (s.on X x) (B.act X A s.res a) = ear B t x a := by
  obtain ⟨P,r,hr⟩ := (eventually_plays B a).exists
  have u : Plays P (P.act A s.res r) (B.act X A s.res a) :=
    ⟨(P.act ..).graded hr.deg, by rw [DG.Hom.part_apply₀]; exact hr.reads.act _⟩
  obtain ⟨y,hy⟩ := P.surj x
  rw [u.ear_eq (h.conj s) ((s.on_map _ y).symm.trans (congrArg _ hy)),
    hr.ear_eq h hy, ← P.val_act_turn s r]
  congr 1
  ext i
  · exact (s.on_map _ y).symm
  · fin_cases i <;> simp

lemma ear_transfer {I : Type} {z : B.pt Y} {y : I → B.pt X}
    (hf : f.IsEtCover) (hy : Vet.Labels B f z y) (hz : Under t z)
    (h : ∀ i, Under t (y i)) (a : X.B B.emb A) :
    ear B t z ((hf.top B.emb).bTransfer A a) = ∑ᶠ i, ear B t (y i) a := by
  obtain ⟨Q,r,hr⟩ := ((Canopy.tendsto_base hf).eventually (eventually_plays B a)).exists
  have u : Plays Q (Q.trace hf A r) ((hf.top B.emb).bTransfer A a) :=
    ⟨(Q.trace ..).graded hr.deg, by
      erw [DG.Hom.part_apply₀ ((hf.top B.emb).bTransfer A)]
      exact hr.reads.tr hf⟩
  obtain ⟨v⟩ : Nonempty (Vet Q z) := inferInstance
  let w : Vet Q z := ⟨_,hz.cover v.eqn⟩
  rw [u.ear_eq hz v.eqn]
  change v.V₁ _ w = _
  rw [Vet.V₁_trace]
  symm
  refine finsum_eq_of_bijective _ hy.bijective fun i => ?_
  rw [hr.ear_eq (h i) (v.sprig (hy.eqn i)).eqn]
  refine congrArg _ (Tuple.pair_eq rfl ?_)
  change t.on _ _ = (w.sprig (hy.eqn i)).v
  apply (Q.pb f).ext
  · rw [← (Q.up f).turn, Vet.up_sprig, Vet.up_sprig]
  · rw [Vet.eqn]
    exact (h i).cover (Vet.eqn _)

lemma ear_cup (h : Under t x) (a b : X.B B.emb A) (hb : (X.B B.emb A).Deg 0 b) :
    ear B t x (bCup _ A a b) = ear B t x a * bAtPt x b := by
  let w : B.pt X → A := fun y => bAtPt y b
  have hw : Steady w := by intro _ _ e; exact bAtPt_eq e b
  obtain ⟨P,r,hr⟩ := (eventually_plays B a).exists
  have rb : P.Reads (Net.dye _ _ hw) b := by
    obtain ⟨b',r⟩ := Canopy.Reads.exists_of_cycle (P := P) (Net.cycle_dye _ hw)
    have e : b' = b := by
      apply bAtPt_ext (r.deg (Net.deg_dye ..)) hb
      intro y
      obtain ⟨z,rfl⟩ := P.surj y
      exact (r.at_zero (Net.deg_dye ..) ⟨_,fun _ => z, fun _ => rfl⟩).trans (Net.val_dye ..)
    exact e ▸ r
  have u : Plays P (Net.cup _ A r (Net.dye _ _ hw)) (bCup _ A a b) := by
    refine ⟨(Net.cup ..).deg hr.deg (Net.deg_dye ..), ?_⟩
    rw [(bCup _ A).part_right hb]
    exact hr.reads.cup rb
  obtain ⟨_,rfl⟩ := P.surj x
  rw [u.ear_eq h rfl, hr.ear_eq h rfl, Net.val_cup_dye]
  rfl

lemma ear_zero (h : Under t x) : ear B t x (0 : X.B B.emb A) = 0 := by
  simpa using ear_smul h (0 : A) 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
