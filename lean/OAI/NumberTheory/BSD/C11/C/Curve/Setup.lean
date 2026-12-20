module

public import OAI.NumberTheory.BSD.C11.C.Inputs.API
public import OAI.NumberTheory.BSD.C11.C.Curve.Loom
public import OAI.NumberTheory.BSD.C11.C.Surf.Form
import OAI.NumberTheory.BSD.C11.C.GrLim.API

/-!
# Curve interpolation for a letter

Package geometric input to the interpolation proof. Start the proof:
setup, and interpolation of adjusted path codes at high degrees.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Weave

open AG AuxGeom ShaFiniteness Stage HeckeWeil.AR Function Finset Filter
open scoped AuxFast

abbrev letterDir := Fin 2 → ℤ
abbrev basePt := Fin 2 → Tors

def pull (L : Line surf.sp) (t : basePt) (w : letterDir) : Line M.sp :=
  L.pull (track t w).hom

def formLine (D : FormMat) : Line surf.sp :=
  mat D .id

def standard (n : ℕ) : Line M.sp := n • θ .id

section Square

variable {C : Stage} {W : C.Obj} (G : Gauge W (Fin 2)) (L : Line surf.sp)

abbrev squareLine := queryLine (.id : Map surf surf) L

def squareRead (t : basePt) : G.F.on (sec (squareLine L)) ⟶ₒ W :=
  (G.gauge t).hom ∘ₒ G.F.hom (queryRead .id L t t)

/-- A tuple of values obtained from the surface section test. -/
def FromSquare (z : basePt → W) : Prop :=
  ∃ v, ∀ t, squareRead G L t v = z t

def squareCode (A : Finset basePt) : (C.copies A W).Cut :=
  (Obj.Hom.pi fun t : A => squareRead G L t).range

lemma mem_squareCode (A : Finset basePt) (x : C.copies A W) :
    x ∈ squareCode G L A ↔ ∃ v, ∀ t : A, squareRead G L t v = x t := by
  rw [squareCode, Obj.Hom.mem_range]
  exact exists_congr fun _ => ⟨congrFun, funext⟩

end Square

/-- Geometric inputs. -/
class Geometry : Prop where
  deg_add {H N : Line M.sp} {d n : ℤ} :
    Deg H d → Deg N n → Deg (H + N) (d + n)
  deg_sub {H N : Line M.sp} {d n : ℤ} :
    Deg H d → Deg N n → Deg (H - N) (d - n)
  form_sub {L K : Line surf.sp} {D E : FormMat} :
    Form L D → Form K E → Form (L - K) (D - E)
  pull_deg {L : Line surf.sp} {D : FormMat} (h : Form L D) (t : basePt) (w : letterDir) :
    Deg (pull L t w) (val D w)
  reduced {H : Line M.sp} {d : ℤ} (h : Deg H d) (hd : 1 < d) (B : Finset Tors) :
    ∃ s ∈ Γ H, ∃ A : Finset Tors, (#A : ℤ) = d ∧
      (∀ r, s r = 0 ↔ r ∈ A) ∧ Disjoint B A
  square_len {L : Line surf.sp} {D : FormMat} (h : Form L D) (hd : Big D) :
    ∃ B : Finset basePt, ∀ A, B ⊆ A →
      ∀ {C : Stage} [C.Strict] {W : C.Obj} (G : Gauge W (Fin 2)), G.F.Exact →
        len (squareCode G L A) = W.vol * D.det
  square_path {L : Line surf.sp} {D : FormMat} (h : Form L D) (hd : Big D)
      {C : Stage} {W : C.Obj} {G : Gauge W (Fin 2)} {z : basePt → W}
      (hz : FromSquare G L z) (t : basePt) {w : letterDir} (hw : w ≠ 0) :
    (fun r => z (walk t w r)) ∈ G.pool t w (pull L t w)
  path_lift {C : Stage} {W : C.Obj} {G : Gauge W (Fin 2)} (hx : G.F.Exact)
      (t : basePt) {w : letterDir} (hw : Prim w) :
    ∀ᶠ m in atTop, ∀ x ∈ G.pool t w (pull (formLine (box m m)) t w),
      ∃ z, FromSquare G (formLine (box m m)) z ∧ ∀ r, z (walk t w r) = x r
  constant
    {C₀ : ℕ → Stage} [∀ n, (C₀ n).Strict] {W₀ : ∀ n, (C₀ n).Obj}
    {C : Stage} [C.Strict] {W : C.Obj}
    {G₀ : ∀ n, Gauge (W₀ n) (Fin 2)} {G : Gauge W (Fin 2)}
    {k : C.Scalars Kalg} {k₀ : ∀ n, (C₀ n).Scalars Kalg} {u : Ultrafilter ℕ}
    {g : GrLim W₀ W}
    (hi : ∀ n, (G₀ n).Good (k₀ n)) (hg : g.Good u k₀ k) (h : G.Good k)
    {H : Line M.sp} {d : ℤ} (hH : Deg H d) (hd : 0 < d)
    {A : Finset Tors} (hA : d < #A) (t : basePt) :
    g.code G₀ t 0 H A = G.code t 0 H A

structure Setup (C : Stage) (W : C.Obj) (ℓ : Type) where
  C₀ : ℕ → Stage
  [strict₀ : ∀ n, (C₀ n).Strict]
  W₀ : ∀ n, (C₀ n).Obj
  k : C.Scalars Kalg
  k₀ : ∀ n, (C₀ n).Scalars Kalg
  u : Ultrafilter ℕ
  G₀ : ∀ n, Gauge (W₀ n) (Fin 2)
  g : GrLim W₀ W
  T : ℓ → FormMat
  e : ℓ → W.End
  initial : ∀ n, (G₀ n).Good (k₀ n)
  good : g.Good u k₀ k
  diag : Diag e
  stable : ∀ l, g.Stable (e l)
  symm : ∀ l, (T l).IsSymm
  mean : ∀ i j, ∑ᶠ l, len (e l).range * T l i j = 0
  mean_det : ∑ᶠ l, len (e l).range * (T l).det = 0
  projects : g.Projects G₀ (Offset.letter T) e

attribute [instance] Setup.strict₀

lemma form_formLine {D : FormMat} (h : D.IsSymm) : Form (formLine D) D :=
  FormWith.standard h

lemma deg_standard (n : ℕ) : Deg (standard n) n := by
  rw [standard, ← natCast_zsmul]
  exact DegWith.standard _

lemma exists_sample {d : ℤ} (hd : 0 ≤ d) :
    ∃ A : Finset Tors, (#A : ℤ) = d := by
  obtain ⟨A,hA⟩ := Infinite.exists_subset_card_eq Tors d.toNat
  exact ⟨A,by omega⟩

namespace Setup

variable {C : Stage} {W : C.Obj} {ℓ : Type} (s : Setup C W ℓ)
variable {H H' : Line M.sp} {d d' : ℤ} {w : letterDir}

abbrev O := Offset.letter s.T

lemma twist_form (l) : Form (s.O.theta l) (s.T l) :=
  form_formLine (s.symm l)

lemma valid [Geometry] : s.O.Valid := fun l => Geometry.pull_deg (s.twist_form l)

lemma centered [Finite ℓ] : s.O.Centered s.e := val_mean s.mean

/-- d and all its label de-adjustments high enough. -/
structure High (w : letterDir) (d : ℤ) : Prop where
  pos : 0 < d
  off : ∀ l, s.O.Positive w (d - s.O.slope l w)

lemma eventually_high [Finite ℓ] (w : letterDir) : ∀ᶠ d in atTop, s.High w d := by
  have h (l) : ∀ᶠ d in atTop, s.O.Positive w (d - s.O.slope l w) :=
    (tendsto_atTop_add_const_right atTop _ tendsto_id).eventually (s.O.eventually_positive w)
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr h] with d hd h
  exact ⟨hd,h⟩

/-- All sufficiently large samples are large. -/
lemma eventually_large [Finite ℓ] (w : letterDir) (d : ℤ) :
    ∀ᶠ n : ℤ in atTop, ∀ A : Finset Tors, n < #A → s.O.Large w d A := by
  filter_upwards [eventually_ge_atTop d,
    eventually_all.mpr fun l => eventually_ge_atTop (d + s.O.slope l w)]
    with n h h' A ha
  exact ⟨h.trans_lt ha, fun l => (h' l).trans_lt ha⟩

def curve (t : basePt) (w : letterDir) (H : Line M.sp) : Loom Tors W :=
  s.g.code s.G₀ t w H

def adjusted (t : basePt) (w : letterDir) (H : Line M.sp) (l : ℓ) : Loom Tors W :=
  s.curve t w (H - s.O.on l t w)

def paths (t : basePt) (w : letterDir) (H : Line M.sp) : AddSubgroup (Tors → W) :=
  Loom.patch (s.adjusted t w H) s.e

lemma compat_curve (t : basePt) (w : letterDir) (H : Line M.sp) :
    (s.curve t w H).Compat := by
  intro A B h
  apply Obj.Hom.map_le.mpr
  refine fun x hx => s.good.restrict_mem
    (a := fun n => (s.G₀ n).code t w H A) (b := fun n => (s.G₀ n).code t w H B)
    (fun r : B => (⟨r,h r.property⟩ : A)) ?_ x hx
  intro n y hy
  obtain ⟨v,hv⟩ := Gauge.mem_code.mp hy
  exact Gauge.mem_code.mpr ⟨v,fun r => hv ⟨r,h r.property⟩⟩

lemma stable_paths {t : basePt} {a : W.End}
    (hst : s.g.Stable a) (ha : ∀ l, Commute a (s.e l))
    {x} (hx : x ∈ s.paths t w H) :
    (fun r => a (x r)) ∈ s.paths t w H := by
  intro l A
  have hc (y : W) : s.e l (a y) = a (s.e l y) :=
    DFunLike.congr_fun (ha l).eq.symm y
  simp_rw [hc]
  exact hst.mem (hx l A)

lemma ready_of {X : Type} {U : Loom X W} (P : ℓ → Finset X → Prop)
    (hm : ∀ l, ∃ S, P l S)
    (many : ∀ S, (∀ l, P l (S l)) → ∀ B, ∃ A, B ⊆ A ∧ Sharp (U A) s.e S)
    {l S} (h : P l S) :
    U.Ready s.e l S := by
  classical
  choose T hT using hm
  refine ⟨update T l S, update_self .., many _ ?_⟩
  intro a
  by_cases ha : a = l
  · simpa [ha]
  · simpa [ha] using hT a

variable [Geometry] [GaugeAPI] {t : basePt}

lemma paths_mul (h : Deg H d) (hd : s.High w d)
    (h' : Deg H' d') (hd' : s.High w d')
    {f} (hf : f ∈ Γ (H' - H)) {x} (hx : x ∈ s.paths t w H) :
    (fun r => s.k.map W (f r) (x r)) ∈ s.paths t w H' := by
  intro l A
  simp_rw [s.k.comm_apply]
  refine s.good.smul_restrict_mem id (fun r : A => f r) ?_ _ (hx l A)
  intro n y hy
  have ho := s.valid l t w
  exact Gauge.code_mul (s.initial n).linear (Geometry.deg_sub h ho).deg' (hd.off l).1
    (Geometry.deg_sub h' ho).deg' (hd'.off l).1 (by simpa using hf) hy

variable [Finite ℓ]

omit [Geometry] in
lemma ready_curve (hw : Prim w) (h : Deg H d) (hd : s.O.Positive w d)
    {l} {I : Finset Tors} (hI : (#I : ℤ) = d + s.O.slope l w) :
    (s.curve t w H).Ready s.e l I := by
  classical
  cases nonempty_fintype ℓ
  refine s.ready_of (fun l S => (#S : ℤ) = d + s.O.slope l w)
    (fun l => exists_sample (hd.2 l).le) ?_ hI
  intro S hS B
  obtain ⟨n,hn⟩ := (s.eventually_large w d).exists
  obtain ⟨B',hB'⟩ := Infinite.exists_subset_card_eq Tors (n.toNat+1)
  let A := B' ∪ B ∪ univ.biUnion S
  have hA := hn A (by
    have := card_le_card (show B' ⊆ A from subset_union_left.trans subset_union_left)
    omega)
  have sub (l) : S l ⊆ A :=
    (subset_biUnion_of_mem S (mem_univ l)).trans subset_union_right
  refine ⟨A, subset_union_right.trans subset_union_left, ⟨sub, ?_, ?_, fun l => s.stable l _⟩⟩
  · intro l
    exact s.projects w hw d hd t H h A hA l _ (sub l) (hS l)
  · rw [curve, s.good.len_code s.initial h.deg' hd.1 hA.1, ← s.centered.affine s.diag w]
    simp_rw [← hS, Int.cast_natCast]

lemma ready_paths (t : basePt) (hw : Prim w) (h : Deg H d) (hd : s.High w d)
    {I : Finset Tors} (hI : (#I : ℤ) = d) :
    Loom.ReadyPatch (s.adjusted t w H) s.e I :=
  ⟨s.diag, fun _ => s.compat_curve ..,
    fun l => s.ready_curve hw (Geometry.deg_sub h (s.valid l t w)) (hd.off l)
      (hI.trans (sub_add_cancel ..).symm)⟩

end Setup
end OAI.NumberTheory.BSD.C11.Weave
