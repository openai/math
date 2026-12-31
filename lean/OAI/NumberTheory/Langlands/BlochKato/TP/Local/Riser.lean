module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.OnAir

/-!
# Probing a slot by sections in other twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric E.R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]

variable {K L : Set D} {a b c d : D} {s t : ℝ}


open Studio.Fabric
namespace Local

abbrev sheet (K : Set D) (d : D) := (F.slot K d).cycles 0

def dusk (ht : 0 ≤ t) (d) (s : ℝ) : Submodule E.R (sheet F {e t} d) :=
  (headKer F e ht d s).comap (sheet F _ d).subtype

namespace Act
variable {F} {n : Pin →+o D} {G : Globe} (A : Act G F n) (cl : Clear F n)
variable (k : Focus F n (⊤ : Spot p) K)

/-- Script action on sections. -/
def octave (d : D) : ScriptWord p →+* Module.End E.R (sheet F K d) :=
  (End.cyclesRing _ 0).comp (A.tune cl k d)

theorem octave_val (d a x) : (A.octave cl k d a x).val = A.recv cl k d a x.val := rfl

end Act

/-- Injective tap map strict on cuts. -/
structure Riser (K : Set D) {ι : Type} (u : ι → D) (d : D) where
  f : (∀ i, sheet F K (u i)) →ₗ[E.R] (F.slot K d)
  strict : ∀ {L} (j : F.Covers K L) x, (j.map d).f (f x) = 0 ↔
    ∀ i, (j.map (u i)).f (x i).val = 0

variable {F} {ι : Type} {u : ι → D}

namespace Riser
variable (r : Riser F K u d)

omit [IsOrderedAddMonoid D] in
theorem inj : Injective r.f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have w := r.strict (Covers.refl _ _) x
  simp only [Covers.map_self] at w
  exact funext (fun i => Subtype.ext (w.mp hx i))

variable {n : Pin →+o D} {G : Globe} (A : Act G F n) (cl : Clear F n)
variable (k : Focus F n (⊤ : Spot p) K)

def Pass (q : F.Op F K 0) : Prop :=
  ∀ x, r.f (fun i => ((q.diag (u i)).cycles 0) (x i)) = (q.diag d).f (r.f x)

omit [IsOrderedAddMonoid D] in
theorem cut_zero (a : D) (x) :
    (F.cut K a d).f (r.f x) = 0 ↔ ∀ i, (F.cut K a (u i)).f (x i).val = 0 :=
  r.strict (F.covers_subset (Set.subset_insert a K)) x

theorem pass_bit (U : Spot p) : r.Pass (cl.bit k U) := by
  intro x
  simp only [Clear.bit_diag]
  apply cl.eq_proj
  intro t ht
  constructor
  · rw [← sub_eq_zero, ← map_sub,← map_sub,r.cut_zero]
    intro i
    change (F.cut K _ _).f ((cl.proj (k.allSeen (u i)) U).f (x i).val - _) = 0
    rw [map_sub,sub_eq_zero]
    exact (cl.proj_cut (k.allSeen (u i)) U ht _).1
  · exact (r.cut_zero _ _).mpr fun i => (cl.proj_cut (k.allSeen (u i)) U ht _).2

def Relay : Prop := ∀ i m, r.Pass (A.pen cl k i m)

variable {r A cl k}

theorem Relay.radio (h : r.Relay A cl k) (a) :
    r.Pass (A.radio cl k a) := by
  change ∀ x, r.f (Tuned.piRep (fun i => A.octave cl k (u i)) a x) =
    A.recv cl k d a (r.f x)
  induction a using ScriptWord.induction_word with
  | unit => simp
  | spot U =>
    change r.Pass (A.radio cl k (ScriptWord.bit U))
    rw [Act.radio_bit]
    exact r.pass_bit cl k U
  | mark i m =>
    change r.Pass (A.radio cl k (ScriptWord.pen i m))
    rw [Act.radio_pen]
    exact h i m
  | sub a b ha hb =>
    intro x
    simp only [map_sub,LinearMap.sub_apply,ha,hb]
  | mul a b ha hb =>
    intro x
    simp only [map_mul,Module.End.mul_apply,ha,hb]

end Riser
namespace Act
variable {n : Pin →+o D} {G : Globe} (A : Act G F n) (cl : Clear F n)
variable (k : Focus F n (⊤ : Spot p) K)

def Tested (good : D → Prop) : Prop :=
  ∀ d (x : F.slot K d), ∃ (ι : Type) (_ : Finite ι) (u : ι → D) (r : Riser F K u d),
    (∀ i, good (u i)) ∧ r.Relay A cl k ∧ ∃ z, r.f z = x

variable {A cl k} {good : D → Prop}

namespace Tested

theorem eq_radio (test : A.Tested cl k good) (a b)
    (h : ∀ d, good d → A.octave cl k d a = A.octave cl k d b) :
    A.radio cl k a = A.radio cl k b := by
  refine Op.ext_diag fun d => Hom.ext_apply fun x => ?_
  obtain ⟨_,_,u,r,g,re,z,rfl⟩ := test d x
  rw [← re.radio a,← re.radio b]
  exact congrArg r.f (funext fun i => DFunLike.congr_fun (h _ (g i)) (z i))

theorem tuned (ht : 0 ≤ t)
    (test : A.Tested cl (Focus.timed (p:=p) ht) good) {S : Stalks p}
    (h : ∀ d, good d → Tuned S ⟨t,ht⟩ (A.octave cl (Focus.timed ht) d)
      (dusk F (timer p n) ht d)) (d) :
    Tuned S ⟨t,ht⟩ (A.recv cl (Focus.timed ht) d) (headKer F (timer p n) ht d) := by
  apply Tuned.of_cover
  intro x
  obtain ⟨_,_,u,r,g,re,z,rfl⟩ := test d x
  refine ScoreChart.covers (Tuned.pi _ _ (fun i => h (u i) (g i))) r.f r.inj ?_ ?_ z
  · exact fun a => re.radio a
  intro s hs le x
  rw [headKer_at _ _ hs le]
  change ((shortCover F _ hs le).map d).f (r.f x) = 0 ↔ _
  rw [r.strict]
  simp only [Submodule.mem_pi,dusk,Submodule.mem_comap,headKer_at _ _ hs le,
    Set.mem_univ,true_implies]
  rfl

end Tested

variable (A cl)

theorem pen_eq {U : Spot p} (u : Focus F n U K) (k : Focus F n (⊤ : Spot p) K) (i m) :
    A.pen cl u i m = A.pen cl k i m :=
  (Op.restrict_refl _ (Covers.refl _ _)).symm.trans (A.restrict_pen cl u i m _ k)

/-- Taylor's contact tested on high sections. -/
def Similar (good : D → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (U : Spot p) (d : ℝ) (_hd : 0 ≤ d)
    (k : Focus F n (⊤ : Spot p) {U.stepper n d})
    (i : ℕ) (a b : Intpt) (u s t : ℝ),
    (U.lens d).ge (b-a) u → 0 ≤ u → s ≤ t → d ≤ (t-s) * u →
    ∀ c, good c →
      A.octave cl k c (ScriptWord.pen i (.read b s) * ScriptWord.pen i (.read a t))
       = A.octave cl k c (ScriptWord.pen i (.read b s))

/-- Slot probe condition on every window. -/
def Probed (good : D → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (U : Spot p) (d : ℝ) (hd : 0 ≤ d),
    A.Tested cl ((Focus.win U hd).mono le_top) good

def Calibrated (S : Stalks p) (good : D → Prop) : Prop :=
  ∀ {t} (ht : 0 ≤ t) d, good d → Tuned S ⟨t,ht⟩ (A.octave cl (Focus.timed ht) d)
    (dusk F (timer p n) ht d)

variable {A cl}

theorem Probed.taylor (pr : A.Probed cl good) (sim : A.Similar cl good) :
    A.Taylor cl := by
  intro p _ U d hd i a b u s t ge hu le cost
  have k : Focus F n (⊤ : Spot p) {U.stepper n d} := (Focus.win U hd).mono le_top
  have e := (pr p U d hd).eq_radio _ _ (sim p U d hd k i a b u s t ge hu le cost)
  rw [map_mul,radio_pen,radio_pen] at e
  simp only [A.pen_eq cl (Focus.win U hd) k]
  exact e

theorem Probed.audible (pr : A.Probed cl good) {S : Stalks p}
    (cal : A.Calibrated cl S good) : A.Audible cl S :=
  fun {_} ht => Tested.tuned ht (pr p ⊤ _ ht) (cal ht)
