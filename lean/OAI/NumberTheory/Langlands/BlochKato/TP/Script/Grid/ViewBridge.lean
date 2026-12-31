module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridCarpet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridScalar
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ScalarPres
public import OAI.NumberTheory.Langlands.AF.Scales.ColumnsScale
import OAI.NumberTheory.Langlands.AF.ColumnsBasic

/-!
# PP bridge for grid views
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

open Spike ED ArithmeticGeometry.Langlands.Script
open scoped Ac
open scoped Scalar

variable {C D : Ac.{0}} [Abel C] [Abel D]
variable {F : AF C D}

section

lemma dotPart_seq {I : Type} [Finite I] {T : I → Type} [∀ i, Finite (T i)]
    (X : C) (i : I) (j : T i) :
    dotPart (T:=T) X i ≫ₐ bipro.proj _ j = bipro.proj _ ⟨i, j⟩ := by
  apply Mor.ext
  intro x
  rw [Mor.seq_apply]
  exact dotPart_proj ..

lemma dotBundle_inf {I : Type} [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
    {X : C} (s : (i : I) → Dot (T i) X) :
    dotBundle s = Finset.univ.inf (fun i => (dotPart (T:=T) X i).pull (s i)) := by
  apply le_antisymm
  · exact Finset.le_inf (fun i _ x hx => (mem_dotBundle _ _).mp hx i)
  · intro x hx
    rw [mem_dotBundle]
    intro i
    exact (Finset.inf_le (f := fun i => (dotPart (T:=T) X i).pull (s i))
      (Finset.mem_univ i)) hx

lemma dotBundle_col {I : Type} [Finite I] {T : I → Type} [∀ i, Finite (T i)]
    {X : C} {Y : D} (e : IsoA (F X) Y) (he : F.Exact) (s : (i : I) → Dot (T i) X) :
    F.colVia e (dotBundle s) = dotBundle (fun i => F.colVia e (s i)) := by
  let := Fintype.ofFinite I
  rw [dotBundle_inf, dotBundle_inf, AF.colVia, he.subVia_finset_inf]
  congr 1
  funext i
  apply AF.Carries.subVia_pull _ he
  rw [F.carries_into_bipro_iff]
  intro j
  rw [dotPart_seq, dotPart_seq]
  exact F.carries_proj_bipro _ _

end

variable {P Q : Type} [SemilatticeSup P] [Nonempty P] [SemilatticeSup Q] [Nonempty Q]
variable {g : Grid C P} {g' : Grid D Q} [Scalar C] [Scalar D]

lemma scalar_hands (g : Grid C P) (p) :
    Hands (g.incl p) (Scalar.op (g.obj p)) :=
  fun c x => incl_smul p c x

variable [Measured C] [Measured D]

lemma carpet (g : Grid C P) :
    ∃ a : Carpet K0 g.Space, g.Physical a :=
  g.exists_physical fun p => ⟨_, g.scalar_hands p⟩

namespace View

open Filter

variable {j : P → Q} (v : g.View g' j F)

lemma exists_bridge {r : ℝ} (hr : F.Scales r) (hf : Scalar.Pres F)
    {a : Carpet K0 g.Space} {d : Carpet K0 g'.Space}
    (ha : g.Physical a) (hd : g'.Physical d) :
    ∃ b : Bridge a d r, ∀ {I : Type} [Finite I] (p) (s : Dot I (g.obj p)),
      b.Rel (plot (g.incl p) s)
        (plot (g'.incl (j p)) (F.colVia (v.frame p) s)) := by
  let R {I : Type} [Finite I] (s : Set (I → g.Space)) (t : Set (I → g'.Space)) (p : P) :=
    ∃ z : Dot I (g.obj p), s = plot (g.incl p) z ∧
      t = plot (g'.incl (j p)) (F.colVia (v.frame p) z)
  have up {I : Type} [Finite I] (p) (s : Dot I (g.obj p)) :
      ∀ᶠ q in atTop, R (plot (g.incl p) s)
        (plot (g'.incl (j p)) (F.colVia (v.frame p) s)) q := by
    filter_upwards [eventually_ge_atTop p] with q h
    refine ⟨_, (plot.map _ (g.incl_inc h) s).symm, ?_⟩
    rw [dotMap, (v.natural h).colVia_push hr.exact]
    exact (plot.map _ (g'.incl_inc (v.mono h)) _).symm
  let b : Bridge a d r := {
    Rel := fun s t => ∀ᶠ p in atTop, R s t p
    valid := by
      intro I _ s t h
      obtain ⟨p, z, rfl, rfl⟩ := h.exists
      refine ⟨ha.good _, hd.good _, ?_⟩
      rw [ha.rank, hd.rank, mul_comm]
      exact hr.colVia_mul ..
    bund := by
      intro I _ T _ s t h
      filter_upwards [eventually_all.mpr h] with p hp
      choose z hz hz' using hp
      exact ⟨dotBundle z, by rw [funext hz, plot.bundle],
        by rw [funext hz', dotBundle_col _ hr.exact, plot.bundle]⟩
    pen := by
      intro I J _ _ s t h u
      obtain ⟨p, z, rfl, rfl⟩ := h.exists
      have hc : F.Carries (F.biproFrame (fun _ : I => v.frame p))
          (F.biproFrame (fun _ : J => v.frame p))
          (u.dot (Scalar.op (g.obj p))) (u.dot (Scalar.op (g'.obj (j p)))) :=
        F.carries_bipro_matrix _ _ (fun _ _ => hf.op _ _)
      constructor
      · rw [←(g.scalar_hands p).push, ←(g'.scalar_hands _).push,
          AF.colVia, ←hc.subVia_push hr.exact]
        exact up ..
      · rw [←(g.scalar_hands p).kernel (g.incl_injective _),
          ←(g'.scalar_hands _).kernel (g'.incl_injective _), AF.colVia,
          ←hc.subVia_ker hr.exact, ←hr.exact.subVia_inf]
        exact up .. }
  exact ⟨b, up⟩

end View
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
