module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Build
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Same
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus.Palette

/-!
# Spreading Laurent matrices over the palette
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus

open _root_.CategoryTheory CategoryTheory BSD.SharedCat
open scoped Classical

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

namespace Layout

variable {A B : Type*} [Ring A] [Ring B] {I J E : Type} {G : Grid A}
    (L : Layout G E) (ρ : L.palette →+* B)

lemma read_lm_inj {M N : LM I L.palette}
    (h : ∀ n, LM.mapRing (L.read n) M = LM.mapRing (L.read n) N) : M = N := by
  ext1 i j
  exact L.read_inj fun n => congrArg (fun O => O.entry i j) (h n)

/-- Stamp via common lifts to Laurent matrices on the palette. -/
def spread : Stamp (LM I A) (LM I B) :=
  .ofRing (fun n => LM.mapRing (L.read n)) L.read_lm_inj (LM.mapRing ρ)

lemma spread_exists (M : ℕ → LM I A) (hp : Proper (fun i j => ∃ n, (M n).entry i j ≠ 0))
    (h : ∀ i j, (fun n => (M n).entry i j) ∈ L.palette) :
    ∃ N, (L.spread ρ).Says M N := by
  let a i j : L.palette := ⟨_, h i j⟩
  have ha : Proper (fun i j => a i j ≠ 0) := hp.mono (fun _ _ hn => by
    by_contra! k; exact hn (Subtype.ext (funext k)))
  exact ⟨_, ⟨ha.matrix, fun _ => LM.ext fun _ _ => rfl, rfl⟩⟩

variable {L ρ} {M : ℕ → LM I A} {N : LM I B}

lemma entry_stamp (h : (L.spread ρ).Says M N) (i j) :
    (L.stamp ρ).Says (fun n => (M n).entry i j) (N.entry i j) := by
  obtain ⟨O, hr, rfl⟩ := h
  exact ⟨_, fun n => congrArg (fun P => P.entry i j) (hr n), rfl⟩

lemma along (h : (L.spread ρ).Says M N) (e : I ↪ J) :
    (L.spread ρ).Says (fun n => onAxes e (M n)) (onAxes e N) := by
  obtain ⟨O, hr, rfl⟩ := h
  exact ⟨onAxes e O, fun n => by rw [LM.mapRing_onAxes, hr], LM.mapRing_onAxes ..⟩

lemma of_along (e : I ↪ J) {P : LM J B}
    (h : (L.spread ρ).Says (fun n => onAxes e (M n)) P) :
    ∃ N, (L.spread ρ).Says M N ∧ P = onAxes e N := by
  have k : (L.spread ρ).Says M (P.block e 0 0) := by
    obtain ⟨O, hr, rfl⟩ := h
    refine ⟨O.block e 0 0, fun n => ?_, LM.ext fun _ _ => rfl⟩
    trans (LM.mapRing (L.read n) O).block e 0 0
    · exact LM.ext fun _ _ => rfl
    · simp [hr, LM.block_onAxes]
  exact ⟨_, k, (L.spread ρ).unique h (along k e)⟩

lemma diagonal_spread {a : ℕ → Cell I → A} {b : Cell I → B}
    (h : ∀ i, (L.stamp ρ).Says (fun n => a n i) (b i)) :
    (L.spread ρ).Says (fun n => diagonal (a n)) (diagonal b) := by
  change ∀ i, ∃ _, _ at h
  choose z hr hb using h
  exact ⟨diagonal z, fun n => by rw [LM.mapRing_diagonal, show
    (fun m => L.read n (z m)) = a n from funext fun m => hr m n],
    by rw [LM.mapRing_diagonal, funext hb]⟩

/-- Constant inputs come from the base. -/
lemma of_const {a : A} {b : B} (h : (L.stamp ρ).Says (fun _ => a) b) :
    ∃ x ∈ L.base, (∀ n, L.read n x = a) ∧ ρ x = b := by
  obtain ⟨x, hr, hb⟩ := h
  refine ⟨x, ?_, hr, hb⟩
  change L.shift x = x
  exact L.read_inj fun n => by rw [read_shift, hr, hr]

/-- Late inputs come from the rear. -/
lemma of_late {a : ℕ → A} {b : B} (h : (L.stamp ρ).Says a b)
    (ha : ∀ n y, (∀ z ∈ L.guard n, Commute z y) → Commute y (a n)) :
    b ∈ L.rear.map ρ := by
  obtain ⟨x, hr, hb⟩ := h
  exact ⟨x, L.mem_rear_of _ (fun n y hy => by rw [hr]; exact ha n y hy), hb⟩

variable (L ρ)

/-- Any extra Laurent matrix supported on the early axes extends:
no uniformity issue. For transporting calibration masks. -/
lemma extra_spread [Fintype I] [Fintype E] (k : G.Kind) (e : I ↪ E ⊕ Bool)
    (F : G.Frame I) (he : ∀ n, (L.frame k n).along e = F)
    (P : LM I A) (hP : F.Supported P) :
    ∃ O, (L.spread ρ).Says (fun _ => onAxes e P) O := by
  have hp : ∀ i j, (fun _ : ℕ => P.entry i j) ∈ L.palette := by
    intro i j
    apply L.mem_palette_of k
    intro n _ hy
    refine hy _ (G.mono ?_ (hP i j))
    rw [← he n]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨e i, Finset.mem_univ _, rfl⟩
  obtain ⟨_, h⟩ := L.spread_exists ρ (fun _ => P) (P.proper.mono fun _ _ h => h.choose_spec) hp
  exact ⟨_, along h e⟩

end Layout

/-! ## General net stamping calculus

We use this with `spread` for the palette representation;
also with another stamp (freezing spectators) for cropping.
-/

open BSD.P3.Radial

lemma Stamp.Says.pow {A B : Type*} [Ring A] [Ring B]
    {s : Stamp A B} {x y} (h : s.Says x y) (m : ℕ) : s.Says (fun i => x i ^ m) (y ^ m) := by
  induction m with
  | zero => simpa using s.one
  | succ m ih => simpa only [pow_succ] using ih.mul h

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
variable {D : Type*} [Category* D] [Abelian D] [Length D] {Y : D}
variable {I : Type} [Fintype I] {J : Type} [Fintype J]

/-- Carry along net data via a stamp.
Crucially, all net rules can be expressed by equations. -/
structure Pattern (s : Stamp (LM J (End X)) (LM I (End Y))) (e : I ↪ J)
    (N : ℕ → Net J X) (Z : Geometry I Y) (w : Edge I → ℝ → ℝ → LM I (End Y)) : Prop where
  cut (d) : s.Says (fun n => (N n).cut (d.pull (restrict e))) (Z.cut d)
  wr (a r t) : s.Says (fun n => (N n).wr (a.map e) r t) (w a r t)

variable {s : Stamp (LM J (End X)) (LM I (End Y))} {e : I ↪ J}
    {N : ℕ → Net J X} {Z : Geometry I Y} {w : Edge I → ℝ → ℝ → LM I (End Y)}

lemma Pattern.term (h : Pattern s e N Z w) (t : Term I) :
    s.Says (fun n => (N n).eval (Term.onAxes e t)) (Term.eval Z.cut w t) := by
  induction t with
  | negOne => simpa using s.one.neg
  | cut d => simpa using h.cut d
  | wr a r b => simpa using h.wr a r b
  | add _ _ x y => simpa using x.add y
  | mul _ _ x y => simpa using x.mul y

/-- Build the new net. -/
def Pattern.net (h : Pattern s e N Z w) : Net I Y :=
  .build Z w (fun t u c => (h.term t).eq (h.term u) (fun n => c (N n) e))

/-- Relation of nets by stamping. -/
def Traces (s : Stamp (LM J (End X)) (LM I (End Y))) (e : I ↪ J)
    (N : ℕ → Net J X) (P : Net I Y) : Prop := Pattern s e N P.toGeometry P.wr

lemma Pattern.traces (h : Pattern s e N Z w) : Traces s e N h.net := h

namespace Traces

variable {P : Net I Y} (h : Traces s e N P)
include h

lemma eval (t : Term I) :
    s.Says (fun n => (N n).eval (Term.onAxes e t)) (P.eval t) :=
  h.term _

lemma transitive (r) (ht : ∀ n, (N n).Transitive r) : P.Transitive r := by
  intro a b c path x y z
  have g := (h.wr b r y).mul (h.wr a r x)
  exact (g.mul (h.wr ..)).eq g (fun n => ht n (path.map e) x y z)

lemma high (f t) :
    s.Says (fun n => (N n).cut (high (f.comp (restrict e)) t)) (P.cut (high f t)) :=
  h.cut (BSD.P3.Radial.high f t)

lemma preserves {x y} (k : s.Says x y)
    (g : ∀ n, (N n).Preserves (x n)) : P.Preserves y := by
  rw [Net.preserves_iff]
  intro a r
  have v := h.wr a r 0
  exact ((v.mul k).mul v).eq (v.mul k) (fun n => (g n).eq ..)

lemma level {x y} (k : s.Says x y) (f)
    (g : ∀ n, (N n).Level (x n) (f.comp (restrict e))) :
    P.Level y f :=
  fun t => k.commute (h.high f t) (fun n => g n t)

lemma slides {x y} (k : s.Says x y) (f d)
    (g : ∀ n, (N n).Slides (x n) (f.comp (restrict e)) d) :
    P.Slides y f d :=
  fun t => (k.mul (h.high ..)).eq ((h.high ..).mul k) (fun n => g n t)

end Traces

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus
