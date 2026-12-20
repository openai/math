module
public import OAI.NumberTheory.BSD.RADCOM.C12.Axes
public import OAI.NumberTheory.BSD.RADCOM.C12.Axes.Center
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Diary
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.QMat.Entries

/-!
# Embedding the basis stage into the diagonal diary's Gram space
Also realization after changing curve, in either oven.

Also Gram invariance from invariant degrees. Applied to unit vertical phases.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Axes
open scoped Quaternion RealInnerProductSpace
open Eul
variable {T : Tower} {W : Coh} [W.C.Linear KB] {Z : Type 1} [One Z]

/-- Heat and good batches, for a single oven. -/
structure Hot (Y : Tests T W.N) (V : Oven T W Z) : Prop extends V.Heat Y.c where
  supp {S} : Batch S → (Y.c S).supp = footprint S
  sound {S} : Batch S → (Y.c S).Sound W.Bundle
  emp : (Y.c ∅).IsOne

variable {Y : Tests T W.N} {V : Oven T W Z} [V.Laws] {s : Z → ℍ}

lemma ep_invariant (st : V.Stable s)
    {F} (k : V.Kept F) {z} (hz : ‖s z‖ = 1) :
    (F z).ep W.d = (F 1).ep W.d := by
  have hd : Set.EqOn (fun u => W.d ((F z).obj u)) (fun u => W.d ((F 1).obj u)) (F 1).dom :=
    fun _ hu => st.deg k hz hu
  unfold Pen.ep fit
  rw [k.supp z, k.dom z]
  congr 1
  funext p
  exact propext (and_congr Iff.rfl ⟨(·.trans hd), (·.trans hd.symm)⟩)

private lemma gram_congr {s' : Finset ℕ} {P P' : PSys} (h : ∀ S, Fresh s' S → P S = P' S) (u) :
    gram s' P u = gram s' P' u := by
  have h₁ (c d k) : Fresh s' {GramAux.edge s' c d k} :=
    Fresh.singleton.mpr (exists_edge s' c d (qb.orthonormal.1 k)).choose_spec.1
  unfold gram GramAux.raw
  simp only [h _ (h₁ _ _ _)]

theorem Hot.gram_invariant (hv : Hot Y V) (st : V.Stable s) {F} (k : V.Kept F)
    (hf : ∀ z, (F z).Sound W.Bundle) {z} (hz : ‖s z‖ = 1) (u) :
    (F z).gram Y.c W.d u = (F 1).gram Y.c W.d u := by
  unfold Pen.gram
  rw [k.supp z]
  refine gram_congr (fun S hs => ?_) u
  exact ep_invariant st
    (k.prod (hv.kept hs.batch) hf (fun _ => hv.sound hs.batch)
      (by rw [hv.supp hs.batch]; exact hs.disjoint))
    hz

variable {a : ℕ} {J : Type} [Fintype J] {c : BasisStage T W a J Z}
variable (D : Diary T W Y) [D.Laws] (g : c.Good s)

private lemma color13 : color 1 = color 3 := rfl

section
omit [One Z]
include g in
lemma diagonal (i ρ) : D.Diagonal (c.F i ρ) := by
  apply D.unary ⟨g.family i ρ, g.rk i ρ, g.neutral i ρ⟩ (g.supp ..)
    (by decide : (1:ℕ) ≠ 3) color13
  change W.d ((c.pair ..).obj _) = _
  rw [g.sum, g.unary, ← two_smul ℝ, norm_smul]
  norm_num
  ring

private lemma swap_color : ∀ i ∈ ({3} : Finset ℕ), color (Equiv.swap 1 3 i) = color i := by
  simpa using color13

include g

private lemma swapped (j τ) : D.Diagonal ((c.F j τ).ren {3} (Equiv.swap 1 3)) :=
  (diagonal D g ..).ren swap_color (by simp [g.supp])

private lemma pair (i j ρ τ) :
    D.Diagonal (c.pair i j ρ τ) ∧
    D.vec (c.pair i j ρ τ) 1 = D.vec (c.F i ρ) 1 ∧
    D.vec (c.pair i j ρ τ) 3 = D.vec (c.F j τ) 1 := by
  have h := diagonal D g i ρ
  have k := swapped D g j τ
  have hd : Disjoint (c.F i ρ).supp ((c.F j τ).ren {3} (Equiv.swap 1 3)).supp := by
    simp [g.supp]
  refine ⟨h.prod k hd, h.vec_prod_left k hd (by simp [g.supp]),
    (h.vec_prod_right k hd (by simp)).trans ?_⟩
  rw [(diagonal D g j τ).vec_ren swap_color (by simp [g.supp]) (by simp)]
  simp
private lemma inner (i j ρ τ) :
    ⟪D.vec (c.F i ρ) 1, D.vec (c.F j τ) 1⟫ =
      ⟪c.read s i ρ, c.read s j τ⟫ := by
  have n (i ρ) : ‖D.vec (c.F i ρ) 1‖ ^ 2 = ‖c.read s i ρ‖ ^ 2 := by
    rw [← (diagonal D g ..).degree_unit (by simp [g.supp]), g.unary]
  obtain ⟨p, h₁, h₃⟩ := pair D g i j ρ τ
  have hp := p.degree_sum (by simp [BasisStage.pair, g.supp])
    (by simp [BasisStage.pair, g.supp]) color13
  rw [g.sum, h₁, h₃, norm_add_sq_real, norm_add_sq_real, n, n] at hp
  linarith only [hp]

private lemma pair_H (i j ρ τ) :
    D.L.H (D.vec (c.F i ρ) 1) (D.vec (c.F j τ) 1) =
      (c.pair i j ρ τ).gram Y.c W.d 0 1 3 := by
  obtain ⟨p, h₁, h₃⟩ := pair D g i j ρ τ
  rw [← h₁, ← h₃, p.H]

end

/-- Embedded, with adjunction, and identifying the diary vectors at every read. -/
theorem embed (hv : Hot Y V) (st : V.Stable s) (hs : Span s)
    {H : Oven T W PUnit} (hc : Launch H V s c) :
    ∃ I : QCol (Fin a) →ₗᵢ[ℝ] D.L, Adjoint I ∧ ∀ i ρ,
      I (c.read s i ρ) = D.vec (c.F i ρ) 1 := by
  have g := hc.good
  obtain ⟨I,hI⟩ := gram_embed (fun x : J × Setting Z => c.read s x.1 x.2)
    (fun x => D.vec (c.F x.1 x.2) 1) (fun i => (i,.lhs))
    (by simpa [BasisStage.read] using g.basis) (fun _ _ => inner D g ..)
  refine ⟨I, adjoint_of_invariance I g.basis.2 hs.sum ?_, fun i ρ => hI (i,ρ)⟩
  intro i j z hz
  have vert (i z) :
      I (c.v i * QMat.scalar (s z)) = D.vec (c.F i (.vert 1 z)) 1 := by
    simpa [BasisStage.read] using hI (i, .vert 1 z)
  have base (i) : I (c.v i) = D.vec (c.F i (.vert 1 1)) 1 := by
    simpa [hs.one] using vert i 1
  rw [vert, vert, base, base, pair_H D g, pair_H D g]
  have k : V.Kept (fun t => c.pair i j (.vert 1 t) (.vert 1 t)) :=
    (hc.vert i 1).prod ((hc.vert j 1).ren swap_color)
      (fun _ => (g.family ..).sound)
      (fun _ => (swapped D g ..).family.sound)
      (by simp [g.supp])
  rw [hv.gram_invariant st k (fun _ => (pair D g ..).1.family.sound) hz]

variable (V)

/-- Realizable on any E-axis. -/
def Shows (v : Z → D.L) : Prop :=
  ∀ x, color x = .E → ∃ F, V.Kept F ∧ (∀ z, D.Diagonal (F z)) ∧
    (∀ z, (F z).supp = {x}) ∧ (∀ z, D.vec (F z) x = v z)

variable {V}

private lemma shows_zero (hv : Hot Y V) : Shows V D 0 := by
  have d := D.of_one hv.emp
  intro x _
  refine ⟨fun _ => (Y.c ∅).pull {x} 0 0, (hv.kept .empty).pull .zero,
    fun _ => d.pull .zero (by simp) (by simp) (by simp), fun _ => rfl, fun z => ?_⟩
  rw [d.vec_pull .zero (by simp) (by simp) (by simp)]
  simp

private lemma shows_add {v w : Z → D.L} (hv : Shows V D v) (hw : Shows V D w) :
    Shows V D (v+w) := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := exists_mark {x} .E
  have hxy : x ≠ y := Ne.symm (by simpa using hyx)
  obtain ⟨F,k,d,f,vf⟩ := hv x hx
  obtain ⟨G,k',d',g,vg⟩ := hw y hy
  have hd (z) : Disjoint (F z).supp (G z).supp := by simp [f,g,hxy]
  let P := QMat.single x x 1 + QMat.single x y 1
  have hp : P.Allowed := .add (.single rfl (one_mem _))
    (.single (hx.trans hy.symm) (one_mem _))
  have hr : P.EntriesIn qReal := by
    apply QMat.EntriesIn.add <;> simp
  have hs : P.Rows {x} := by
    apply QMat.Rows.add <;> exact QMat.rows_single (by simp) _ _
  have ht (z) : P.Cols ((F z).prod (G z)).supp := by
    apply QMat.Cols.add <;> exact QMat.cols_single _ (by simp [f,g]) _
  have dp (z) := (d z).prod (d' z) (hd z)
  refine ⟨fun z => ((F z).prod (G z)).pull {x} P 0,
    (k.prod k' (fun z => (d z).family.sound)
      (fun z => (d' z).family.sound) (hd 1)).pull hp,
    fun z => (dp z).pull hp hr hs (ht z), fun _ => rfl, fun z => ?_⟩
  rw [(dp z).vec_pull hp hr hs (ht z), Pen.prod_supp, Finset.sum_union (hd z),
    f, g, Finset.sum_singleton, Finset.sum_singleton,
    (d z).vec_prod_left (d' z) (hd z) (by simp [f]),
    (d z).vec_prod_right (d' z) (hd z) (by simp [g]), vf, vg]
  simp [P, QMat.single_apply, hxy, Ne.symm hxy]

private def monoid (hv : Hot Y V) : AddSubmonoid (Z → D.L) where
  carrier := {v | Shows V D v}
  zero_mem' := shows_zero D hv
  add_mem' := shows_add D

variable [T.Laws] [Pen.Laws] [W.C.Compatible KB]

/-- The diary changes curve across a fresh edge to an E-axis, by adjoining
a test and forming the coker. The oven retains diagrams on this step. -/
lemma shows_changeCurve (hv : Hot Y V) {F} (k : V.Kept F)
    (d : ∀ z, D.Diagonal (F z)) (hf : ∀ z, (F z).supp = {1}) (i) :
    Shows V D (fun z => qb i • D.vec (F z) 1) := by
  intro x hx
  have ne (y) (hy : color y = .M) : y ≠ x := by
    rintro rfl
    simp [hx] at hy
  let e : Edge := ⟨3,x,qb i,ne 3 rfl,qb.orthonormal.1 i⟩
  have disj (z) : Disjoint (F z).supp e.supp := by
    simp [hf,e,Edge.supp, ne 1 rfl]
  have step : (QMat.unitRow 1 - QMat.unitRow e.a).sq.Step :=
    .sq (.sub (.unitRow 1) (by rw [show color 1 = color e.a from color13]; exact .unitRow _))
  obtain ⟨s,t,p⟩ := T.exists_pencil step
  choose G dg sg cg vg using fun z =>
    (d z).changeCurve (by simp [hf]) color13 (disj z) p
  have b : Batch {e} := .singleton e
  have hd (z) : Disjoint (F z).supp (Y.c {e}).supp := by
    rw [hv.supp b, footprint_singleton]
    exact disj z
  have snd (z) := (d z).family.sound
  have kg : V.Kept G :=
    (k.prod (hv.kept b) snd (fun _ => hv.sound b) (hd 1)).coker
      (fun z => (snd z).prod_bundle (hv.sound b) (hd z)) (fun z => (dg z).family) cg
  have sub (z) : {x} ⊆ (G z).supp := by simp [sg,e,Edge.supp]
  exact ⟨_, kg.slice, fun z => (dg z).slice (sub z), fun _ => rfl,
    fun z => ((dg z).vec_slice (sub z) (by simp)).trans (vg z)⟩

/-- There is an orthonormal frame for which we realize the desired
horizontal combinations and the vertical rotations. -/
theorem realized_frame {H : Oven T W PUnit} [H.Laws]
    (hh : Hot Y H) (hv : Hot Y V) (st : V.Stable s) (hs : Span s)
    (hc : Launch H V s c) :
    ∃ o : Fin a → D.L, Ortho o ∧
      (∀ v, Shows H D (fun _ => eval o v)) ∧
      ∀ i, Shows V D (fun z => s z • o i) := by
  obtain ⟨I,adj,hI⟩ := embed D hv st hs hc
  obtain ⟨o,ho,cent⟩ := central_frame I adj
  have sur := hc.good.basis.2
  refine ⟨o, ho, ?_, ?_⟩
  · intro v
    change _ ∈ monoid D hh
    convert (monoid D hh).sum_mem (t := Finset.univ)
      (f := fun i _ => v i • o i) ?_ using 1
    · funext z; simp [eval]
    intro i _
    have r := realize I (fun _ => 1) sur (monoid D hh) ?_ (cent i) (v i)
    · simpa using r
    intro k j q
    simp only [mul_one]
    rw [show I (c.v j * QMat.scalar q.val) = D.vec _ 1 from hI j (.hor q)]
    exact shows_changeCurve D hh (hc.hor j q) (fun _ => diagonal D hc.good ..)
      (fun _ => hc.good.supp ..) k
  · intro i
    change _ ∈ monoid D hv
    have r := realize I s sur (monoid D hv) ?_ (cent i) 1
    · simpa using r
    intro k j q
    have e (z) : I (c.v j * QMat.scalar (q.val * s z)) =
        D.vec (c.F j (.vert q z)) 1 := hI j (.vert q z)
    simp_rw [e]
    exact shows_changeCurve D hv (hc.vert j q) (fun _ => diagonal D hc.good ..)
      (fun _ => hc.good.supp ..) k

end OAI.NumberTheory.BSD.RADCOM.C12.Axes
