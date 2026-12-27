module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.Fuse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.Fine

/-!
# Scint class: definition and extensionality

## Comparing arithmetic representatives on refinement

`Agree`: after sufficiently fine refinement, the representatives fuse.
This relation is symmetric and transitive. On valid representatives, thanks
to prism homotopy it suffices to check on *one* refinement with *any*
choice of refining maps. In particular, reflexivity.

Agreement is respected by operations. For trace, use cofinality of Cartesian
base change along a finite étale map.

## Scint

Stores an equivalence class for agreement, with degree and twist.
See `Mark`, `exists_mark`, `actually` (eventual existence), `ext`, `paint`.
Operations should use `forge` or `paint` for opacity of the marked set,
while preserving good definitional properties on degree and twist.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

namespace Canopy

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
variable {τ σ : GalAbs k →* A} {m n : ℕ}

open Filter
variable {P' P'' : Canopy B X} {Q' : Canopy B X'}
variable {a : P.net A} {b : P'.net A} {c : P''.net A}

/-- The representatives become cohomologous after refinement. -/
def Agree (P P' : Canopy B X) (τ : GalAbs k →* A) (a : P.net A) (b : P'.net A) :=
  ∀ᶠ S : Canopy B X in atTop, ∀ (u : S.To P) (v : S.To P'), S.Fuse τ (u.pull A a) (v.pull A b)

lemma Agree.symm (h : P.Agree P' τ a b) : P'.Agree P τ b a :=
  h.mono fun _ h v u => (h u v).symm

lemma Agree.trans (h : P.Agree P' τ a b) (k : P'.Agree P'' τ b c) :
    P.Agree P'' τ a c := by
  filter_upwards [h,k,P'.eventually_to]
  rintro S h k ⟨v⟩ u w
  exact (h u v).trans (k v w)

lemma Valid.agree (ha : P.Valid n τ a) : P.Agree P τ a a :=
  Eventually.of_forall fun _ u v => ha.prism u v

lemma Valid.agree_pull (ha : P.Valid n τ a) (u : P'.To P) :
    P.Agree P' τ a (u.pull A a) := by
  refine Eventually.of_forall fun S v w => ?_
  rw [← Lift.pull_trans]
  exact ha.prism v (w.trans u)

lemma Valid.agree_fuse (ha : P.Valid n τ a) {b : P.net A} (h : P.Fuse τ a b) :
    P.Agree P τ a b :=
  Eventually.of_forall fun _ u v => (ha.prism u v).trans (h.pull v)

lemma Agree.of_pull (ha : P.Valid n τ a) (hb : P'.Valid m τ b)
    (u : P''.To P) (v : P''.To P') (h : P''.Fuse τ (u.pull A a) (v.pull A b)) :
    P.Agree P' τ a b :=
  (ha.agree_pull u).trans (((ha.pull u).agree_fuse h).trans (hb.agree_pull v).symm)

namespace Agree

lemma some (h : P.Agree P' τ a b) :
    ∃ (S : Canopy B X) (u : S.To P) (v : S.To P'), S.Fuse τ (u.pull A a) (v.pull A b) := by
  obtain ⟨S,h,⟨u⟩,⟨v⟩⟩ := (h.and (P.eventually_to.and P'.eventually_to)).exists
  exact ⟨S,u,v,h u v⟩

lemma neg (h : P.Agree P' τ a b) : P.Agree P' τ (-a) (-b) := by
  filter_upwards [h] with S h u v
  rw [map_neg,map_neg]
  exact (h u v).neg

lemma smul (h : P.Agree P' τ a b) (r : A) : P.Agree P' τ (r • a) (r • b) := by
  filter_upwards [h] with S h u v
  unfold Lift.pull
  rw [Net.linear_pull u.box r, Net.linear_pull v.box r]
  exact (h u v).smul r

lemma coeff (h : P.Agree P' τ a b) {A' : Type} [CommRing A'] (φ : A →+* A') :
    P.Agree P' (φ.toMonoidHom.comp τ) (Net.coeff P.map φ a) (Net.coeff P'.map φ b) := by
  filter_upwards [h] with S h u v
  unfold Lift.pull
  rw [← Net.coeff_pull, ← Net.coeff_pull]
  exact (h u v).coeff φ

lemma cup {c : P.net A} {d : P'.net A} (h : P.Agree P' τ a b) (k : P.Agree P' σ c d)
    (ha : P.Valid m τ a) (hd : P'.Valid n σ d) :
    P.Agree P' (τ * σ) (P.cup A a c) (P'.cup A b d) := by
  filter_upwards [h,k] with S h k u v
  unfold Lift.pull Canopy.cup
  rw [Net.pull_cup,Net.pull_cup]
  exact (h u v).cup (k u v) (ha.pull u) (hd.pull v)

lemma pull {a : Q.net A} {b : Q'.net A} (h : Q.Agree Q' τ a b)
    (ha : Q.Valid m τ a) (hb : Q'.Valid n τ b)
    (u : P.Lift Q f) (v : P'.Lift Q' f) :
    P.Agree P' τ (u.pull A a) (v.pull A b) := by
  obtain ⟨R,r,s,h⟩ := h.some
  filter_upwards [R.eventually_lift f]
  rintro S ⟨t⟩ w z
  have k := h.pull t
  rw [← Lift.pull_trans, ← Lift.pull_trans] at k ⊢
  exact (ha.prism (w.trans u) (t.trans r)).trans
    (k.trans (hb.prism (t.trans s) (z.trans v)))

lemma «trace» (h : P.Agree P' τ a b)
    {u : P.Lift Q f} {v : P'.Lift Q' f}
    (hu : u.Cartesian) (hv : v.Cartesian) (hf : f.IsEtCover) :
    Q.Agree Q' τ (hu.trace hf A a) (hv.trace hf A b) := by
  filter_upwards [(tendsto_base hf).eventually h] with S h r s
  obtain ⟨w,ew⟩ := hu.base_trace hf (A := A) r
  obtain ⟨z,ez⟩ := hv.base_trace hf (A := A) s
  unfold Lift.Cartesian.trace
  rw [ew,ez]
  exact (h w z).trace (S.cartesian_up f) hf

lemma bc (s : C.Step k) {P P' : Canopy s.src X} {a : P.net A} {b : P'.net A}
    (h : P.Agree P' τ a b) (ha : P.Valid m τ a) (hb : P'.Valid n τ b) :
    (P.bc s).Agree (P'.bc s) (τ.comp s.res.toMonoidHom) a b := by
  obtain ⟨R,r,t,h⟩ := h.some
  exact of_pull (ha.bc s) (hb.bc s) (To.bc s r) (To.bc s t) (h.bc s)

end Agree
end Canopy

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
variable {τ σ : GalAbs k →* A} {m n : ℕ}

open Filter

/-- Arithmetic Čech cohomology class. Stored by a saturated collection of
representatives (`Mark`); all are valid and pairwise agree. -/
structure Scint (B : Vista k) (X : QP k) (A : Type) [CommRing A] where
  /-- Degree. -/
  deg : ℕ
  /-- Character with which this class is twisted. -/
  tw : GalAbs k →* A
  lc : IsLocallyConstant tw
  /-- Arithmetic representatives. -/
  Mark (P : Canopy B X) (a : P.net A) : Prop
  exists_mark : ∃ P a, Mark P a
  valid {P a} : Mark P a → P.Valid deg tw a
  agree {P a P' b} : Mark P a → Mark P' b → P.Agree P' tw a b
  saturated {P a P' b} : Mark P a → P'.Valid deg tw b → P.Agree P' tw a b → Mark P' b

namespace Scint

variable {P' : Canopy B X} {a : P.net A} {b : P'.net A} {c d : Scint B X A}

lemma Mark.valid (ha : c.Mark P a) : P.Valid c.deg c.tw a := c.valid ha

lemma Mark.deg (ha : c.Mark P a) : (P.net A).Deg c.deg a := ha.valid.deg

lemma Mark.cycle (ha : c.Mark P a) : (P.net A).Cycle a := ha.valid.cycle

lemma Mark.respects (ha : c.Mark P a) : P.Respects c.tw a := ha.valid.respects

lemma Mark.agree (ha : c.Mark P a) (hb : c.Mark P' b) : P.Agree P' c.tw a b :=
  c.agree ha hb

lemma Mark.more (ha : c.Mark P a) (hb : P'.Valid c.deg c.tw b)
    (e : P.Agree P' c.tw a b) : c.Mark P' b :=
  c.saturated ha hb e

lemma Mark.refine (ha : c.Mark P a) (u : P'.To P) : c.Mark P' (u.pull A a) :=
  ha.more (ha.valid.pull u) (ha.valid.agree_pull u)

lemma actually (c : Scint B X A) : ∀ᶠ P in atTop, ∃ a, c.Mark P a := by
  obtain ⟨P,a,ha⟩ := c.exists_mark
  filter_upwards [P.eventually_to]
  rintro Q ⟨u⟩
  exact ⟨_,ha.refine u⟩

lemma ext (h : c.deg = d.deg) (t : c.tw = d.tw)
    (ha : c.Mark P a) (hb : d.Mark P a) : c = d := by
  have he : c.Mark = d.Mark := by
    funext Q b
    apply propext
    constructor
    · intro k
      exact hb.more (by rw [← h,← t]; exact k.valid) (by rw [← t]; exact ha.agree k)
    · intro k
      exact ha.more (by rw [h,t]; exact k.valid) (by rw [t]; exact hb.agree k)
  cases c; cases d; congr

lemma ext_agree (h : c.deg = d.deg) (t : c.tw = d.tw)
    (ha : c.Mark P a) (hb : d.Mark P' b) (e : P.Agree P' c.tw a b) : c = d :=
  ext h t (ha.more (by rw [h,t]; exact hb.valid) e) hb

lemma ext_fuse {b : P.net A} (h : c.deg = d.deg) (t : c.tw = d.tw)
    (ha : c.Mark P a) (hb : d.Mark P b) (e : P.Fuse c.tw a b) : c = d :=
  ext_agree h t ha hb (ha.valid.agree_fuse e)

def demo (lc : IsLocallyConstant τ) (ha : P.Valid n τ a) : Scint B X A where
  deg := n
  tw := τ
  lc := lc
  Mark Q b := Q.Valid n τ b ∧ P.Agree Q τ a b
  exists_mark := ⟨P,a,ha,ha.agree⟩
  valid h := h.1
  agree h k := h.2.symm.trans k.2
  saturated h hb e := ⟨hb,h.2.trans e⟩

lemma demo_mark (lc : IsLocallyConstant τ) (ha : P.Valid n τ a) :
    (demo lc ha).Mark P a :=
  ⟨ha,ha.agree⟩

/-- The requested class with its grading exists. -/
def Can (n : ℕ) (τ : GalAbs k →* A) (F : Scint B X A → Prop) : Prop :=
  ∃ c, c.deg = n ∧ c.tw = τ ∧ F c

lemma can_demo (lc : IsLocallyConstant τ) (ha : P.Valid n τ a) {F : Scint B X A → Prop}
    (h : F (demo lc ha)) : Can n τ F :=
  ⟨_,rfl,rfl,h⟩

def retype (c : Scint B X A) (h : c.deg = n) (t : c.tw = τ) : Scint B X A where
  deg := n
  tw := τ
  lc := by subst τ; exact c.lc
  Mark := c.Mark
  exists_mark := c.exists_mark
  valid := by subst τ n; exact fun h => c.valid h
  agree := by subst τ; exact fun h => c.agree h
  saturated := by subst τ n; exact fun h => c.saturated h

lemma retype_eq (c : Scint B X A) (h : c.deg = n) (t : c.tw = τ) :
    retype c h t = c := by subst n τ; rfl

variable {F : Scint B X A → Prop}

noncomputable opaque Can.pkg (h : Can n τ F) :
    {c // c.deg = n ∧ c.tw = τ ∧ F c} := ⟨h.choose,h.choose_spec⟩

/-- Build, with definitional grading and opaque specification witness. -/
def forge (h : Can n τ F) : Scint B X A :=
  retype h.pkg.val h.pkg.property.1 h.pkg.property.2.1

lemma forged (h : Can n τ F) : F (forge h) := by
  rw [forge,retype_eq]
  exact h.pkg.property.2.2


lemma can_mark (ha : P.Valid n τ a) (lc : IsLocallyConstant τ) :
    Can n τ (fun c => c.Mark P a) :=
  can_demo lc ha (demo_mark lc ha)

/-- The class of a valid representative. -/
def paint (ha : P.Valid n τ a) (lc : IsLocallyConstant τ) : Scint B X A :=
  forge (can_mark ha lc)

lemma paint_mark (ha : P.Valid n τ a) (lc : IsLocallyConstant τ) :
    (paint ha lc).Mark P a :=
  forged (can_mark ha lc)

end Scint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
