module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-! # Edge weight after endpoint cuts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web

open _root_.CategoryTheory CategoryTheory P3.Vol Ban
open scoped ENNReal

variable {P : Probe.{0}} [P.Saturated]

section

variable {X Y Z : Ban ℝ P} {r s : ℝ≥0∞}

def Width (S : X.Space) (r : ℝ≥0∞) : Prop :=
  ∃ (Y : Ban ℝ P) (f : X ⟶ Y), S = ker f ∧ rk f ≤ r

namespace Width

variable {S T : X.Space}

lemma mono (h : Width S r) (le : r ≤ s) : Width S s := by
  obtain ⟨Y,f,rfl,v⟩ := h
  exact ⟨Y,f,rfl,v.trans le⟩

lemma top : Width (⊤ : X.Space) r :=
  ⟨X,0,by simp, by simp⟩

lemma inf (h : Width S r) (k : Width T s) : Width (S ⊓ T) (r+s) := by
  obtain ⟨_,f,rfl,v⟩ := h
  obtain ⟨_,g,rfl,w⟩ := k
  exact ⟨_,Ban.lift f g, (ker_lift ..).symm, (rk_lift_le ..).trans (add_le_add v w)⟩

lemma pull (h : Width S r) (a : Y ⟶ X) : Width (S.pull a) r := by
  obtain ⟨_,f,rfl,v⟩ := h
  exact ⟨_,a ≫ f,(ker_comp ..).symm,(rk_comp_le_right ..).trans v⟩

lemma codim (h : Width S r) (fin : X.Finite) : S.quot.rank ≤ r := by
  obtain ⟨_,f,rfl,v⟩ := h
  rw [← ENNReal.add_le_add_iff_left ((ker f).finite fin).rank_ne_top,
    (ker f).rank_add_rank_quot, rank_nullity fin f]
  exact add_le_add le_rfl v

end Width

end

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I K D : Type} (G : Web P D) {X Y Z : I × D → Ban ℝ P}

/-- Required precision of errors (log weight sign). -/
structure Rate (I : Type) where
  w : I → ℝ
  strict : Bool

abbrev Rate.pull (R : Rate I) (r : K → I) : Rate K := ⟨R.w ∘ r,R.strict⟩

structure Cheap (u : I → ℝ) (R : Rate I) (f : G.EOp X Y) : Prop where
  wt : G.wt u R.w f
  vanish : R.strict = true → f = 0

abbrev rankFee (s : ℝ) := ENNReal.ofReal (Real.exp (-s))

omit [P.Saturated] in
lemma fee_poly (u : I → ℝ) : Poly (G.fee u) (u ∘ Prod.fst) := by
  unfold fee Function.comp
  growth_bound

omit [P.Saturated] in
lemma fee_reindex {u : I → ℝ} {v : K → ℝ} {r : K → I} (hr : Poly v (u ∘ r)) :
    Poly (G.fee v) (G.fee u ∘ rerow r) :=
  ((G.fee_poly v).trans (hr.comp Prod.fst)).abs.add (by unfold fee; growth_bound)

variable {G} {u w z s t : I → ℝ} {R R' : Rate I} {f g : G.EOp X Y}

lemma wt.pull (h : G.wt u w f) (r : K → I) {v} (hr : Poly v (u ∘ r)) :
    G.wt v (w ∘ r) (G.pull r f) :=
  (h.reindex (rerow r)).mono (G.fee_reindex hr)

lemma vwt.pull {a : VH X Y} (h : vwt u w a) (r : K → I) {v} (hr : Poly v (u ∘ r)) :
    vwt v (w ∘ r) (fun i => a (rerow r i)) :=
  (h.reindex (rerow r)).mono (hr.comp Prod.fst)

lemma wt.pre_add (h : G.wt u w f) {a : VH Z X} (ha : vwt u z a) :
    G.wt u (z+w) (G.pre a f) := by
  exact ScaledWeight.comp
    (((ha.reindex G.src).mono (G.fee_poly _)).of_ocost_le (fun _ _ => (ocost_over ..).le)) h

lemma wt.post_add (h : G.wt u w f) {a : VH Y Z} (ha : vwt u z a) :
    G.wt u (w+z) (G.post f a) := by
  exact ScaledWeight.comp h
    (((ha.reindex G.dst).mono (G.fee_poly _)).of_ocost_le (fun _ _ => (ocost_over ..).le))

lemma wt.pre (h : G.wt u w f) {a : VH Z X} (ha : vwt u 0 a) :
    G.wt u w (G.pre a f) := zero_add w ▸ h.pre_add ha

lemma wt.post (h : G.wt u w f) {a : VH Y Z} (ha : vwt u 0 a) :
    G.wt u w (G.post f a) := add_zero w ▸ h.post_add ha

namespace Cheap

lemma zero : G.Cheap u R (0 : G.EOp X Y) := ⟨ScaledWeight.zero, fun _ => rfl⟩

lemma pull (h : G.Cheap u R f) (r : K → I) {v} (hr : Poly v (u ∘ r)) :
    G.Cheap v (R.pull r) (G.pull r f) :=
  ⟨h.wt.pull r hr,fun hs => by rw [h.vanish hs]; rfl⟩

lemma add (h : G.Cheap u R f) (k : G.Cheap u R g) : G.Cheap u R (f+g) :=
  ⟨h.wt.add k.wt, fun hs => by simp [h.vanish hs,k.vanish hs]⟩

lemma neg (h : G.Cheap u R f) : G.Cheap u R (-f) :=
  ⟨h.wt.neg, fun hs => by simp [h.vanish hs]⟩

lemma pre (h : G.Cheap u R f) {a : VH Z X} (ha : vwt u 0 a) :
    G.Cheap u R (G.pre a f) :=
  ⟨h.wt.pre ha, fun hs => by rw [h.vanish hs]; simp⟩

lemma post (h : G.Cheap u R f) {a : VH Y Z} (ha : vwt u 0 a) :
    G.Cheap u R (G.post f a) :=
  ⟨h.wt.post ha, fun hs => by rw [h.vanish hs]; simp⟩

lemma mono (h : G.Cheap u R f)
    (hh : R.strict = false → R'.strict = false ∧ R.w ≤ R'.w) :
    G.Cheap u R' f := by
  cases hs : R.strict
  · obtain ⟨h',le⟩ := hh hs
    exact ⟨h.wt.of_le (fun _ => le _), by simp [h']⟩
  · rw [h.vanish hs]
    exact zero

end Cheap

section
variable (β : I → Type) [∀ i, Fintype (β i)] (hβ : Moderate u (fun i => Fintype.card (β i)))
variable {a : G.EOp (X ∘ rerow (Sigma.fst (β := β))) (Y ∘ rerow Sigma.fst)}
include hβ

lemma wt.batch (h : G.wt (u ∘ Sigma.fst) (w ∘ Sigma.fst) a) :
    G.wt u w (G.batch β a) := by
  unfold Web.batch wt
  apply ScaledWeight.sum
  · exact (G.fee_poly u).trans (hβ.comp Prod.fst)
  · exact h.reindex (fun x : Σ x : I × G.E, β x.1 => (⟨x.1.1,x.2⟩,x.1.2))

lemma Cheap.batch (h : G.Cheap (u ∘ Sigma.fst) (R.pull Sigma.fst) a) :
    G.Cheap u R (G.batch β a) :=
  ⟨h.wt.batch β hβ, fun hs => by rw [h.vanish hs]; funext; exact Finset.sum_const_zero⟩

end

/-- Split placements by fineness (site for cuts). -/
abbrev levels (G : Web P D) : Web P (ℕ × D) :=
  ⟨G.E,G.J,fun e => (G.J e, G.p e), fun e => (G.J e, G.q e), G.U⟩

abbrev foot (x : I × ℕ × D) := (x.1,x.2.2)
abbrev Cuts (X : I × D → Ban ℝ P) := ∀ x, (X (foot x)).Space

abbrev trim (G : Web P D) (S : Cuts X) (T : Cuts Y) (f : G.EOp X Y) :
    G.levels.EOp (fun x => (S x).obj) (fun x => (T x).quot) :=
  fun x => (S (G.levels.src x)).ι.over _ ≫ f x ≫ (T (G.levels.dst x)).π.over _

variable {S : Cuts X} {T : Cuts Y} {L : Cuts Z}

lemma Cheap.trim (h : G.Cheap u R f) :
    G.levels.Cheap u R (G.trim S T f) :=
  let f' : G.levels.EOp (X ∘ foot) (Y ∘ foot) := f
  have k : G.levels.Cheap u R f' := ⟨h.wt,h.vanish⟩
  (k.post (.of_ocost_zero fun x => (T x).ocost_π)).pre
    (.of_ocost_zero fun x => (S x).ocost_ι)

lemma trim_pre (h : G.levels.Cheap u R (G.trim S T f))
    {a : VH Z X} (ha : vwt u 0 a) (b : ∀ x, (L x).push (a _) ≤ S x) :
    G.levels.Cheap u R (G.trim L T (G.pre a f)) := by
  rw [show G.trim L T (G.pre a f) = G.levels.pre (fun x => Space.restrict _ (b x)) (G.trim S T f)
      from ?_]
  · exact h.pre ((ha.reindex foot).of_ocost_le fun _ _ => Space.ocost_restrict ..)
  · funext x
    simp only [trim,pre]
    rw [Category.assoc, ← Category.assoc, ← comp_over]
    erw [← Space.restrict_ι _ (b _), comp_over, Category.assoc]

lemma trim_post (h : G.levels.Cheap u R (G.trim S T f))
    {a : VH Y Z} (ha : vwt u 0 a) (b : ∀ x, (T x).push (a _) ≤ L x) :
    G.levels.Cheap u R (G.trim S L (G.post f a)) := by
  rw [show G.trim S L (G.post f a) = G.levels.post (G.trim S T f)
      (fun x => Space.quotMap _ (b x)) from ?_]
  · apply h.post
    obtain ⟨A,hA⟩ := weight_iff.mp ha
    refine weight_iff.mpr ⟨A+1,fun x h le =>
      (Space.ocost_quotMap _ _ ?_).trans (hA (foot x) h le)⟩
    simp [foot]
  · funext x
    simp only [trim,post,Category.assoc]
    rw [← comp_over]
    erw [← Space.π_quotMap _ (b _), comp_over]

lemma trim_mono (h : G.levels.Cheap u R (G.trim S T f)) {S' : Cuts X} {T' : Cuts Y}
    (s : S' ≤ S) (t : T ≤ T') :
    G.levels.Cheap u R (G.trim S' T' f) := by
  simpa using trim_post (trim_pre h ScaledWeight.id (fun x => by simpa using s x))
    ScaledWeight.id (fun x => by simpa using t x)


lemma Width.finf {A : Ban ℝ P} {ι : Type} (s : Finset ι) (S : ι → A.Space) (r : ι → ℝ≥0∞)
    (h : ∀ i, Width (S i) (r i)) :
    Width (s.inf S) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .top
  | @insert i s hi ih => simpa [hi] using (h i).inf ih

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web
