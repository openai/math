module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Join
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thread.Guides
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat Real

/-- A measured string for controlled kernel and arrow constructions. -/
structure Thread.Measured (t : Thread p) (c D : ℝ) : Prop where
  length : (t.len : ℝ) + 1 ≤ exp (D+c)
  piece i : Aster.Plates c D (t.piece i).val
  overlap i : Aster.Plates c D (t.overlap i).val
  dominant : ∃ A : Subtype p, Aster.Plates c D A.val ∧
    (∀ i, Trim A.val (t.piece i).val) ∧ (∀ i, Trim A.val (t.overlap i).val)

/-- Nearly critical insertion. -/
structure Insertion.Measured {J : Finset ι} (e : Insertion p J)
    (ℓ : ℝ) (bw : ι → ℝ) (c D : ℝ) : Prop where
  large : e.Large ℓ bw
  mass : ∀ i ∈ J, (e.w i 1).mass - bw i ∈ Set.Icc (exp (-c-D)) (exp (c-D))
  plates s : Aster.Plates c D (e.stars.obj s).val

structure Tape.Measured {A : Subtype p} {J : Finset ι} (t : Tape A J)
    (ℓ : ℝ) (bw : ι → ℝ) (c D : ℝ) : Prop where
  thread s : (t.thread s).Measured c D
  piece i : (t.piece i).Measured ℓ bw c D
  overlap i : (t.overlap i).Measured ℓ bw c D

namespace Join

variable [LinearOrder ι] {A B : Sample p} (j : Join A B)

/-- A measured deleted join. -/
structure Measured (ℓ : ℝ) (bw : ι → ℝ) (c D : ℝ) : Prop where
  art x : (j.art x).Measured c D
  tape a : (j.tape a).Measured ℓ bw c D
  guides ⦃x y⦄ (l : x ≤ y) : Thread.Guides (exp (-D)) (j.art x) (j.art y)

variable {j} {ℓ : ℝ} {bw : ι → ℝ} {c D : ℝ}

lemma Measured.large (h : j.Measured ℓ bw c D) : j.Large ℓ bw :=
  fun a => ⟨fun i => ((h.tape a).piece i).large,fun i => ((h.tape a).overlap i).large⟩

lemma Measured.source (h : j.Measured ℓ bw c D) (s) :
    Aster.Plates c D (A.stars.obj s).val := by
  have := h.art (Mix.source _ _ s)
  rw [j.art_source] at this
  exact this.piece 0

lemma Measured.target (h : j.Measured ℓ bw c D) (s) :
    Aster.Plates c D (B.stars.obj s).val := by
  have := h.art (Mix.target _ _ s)
  rw [j.art_target] at this
  exact this.piece 0

/-- Direct piecewise sending. -/
def Direct (j k : Join A B) : Prop :=
  ∀ x i, ∃ r, (j.art x).piece r ≤ (k.art x).piece i

lemma Direct.arrow {k} (h : j.Direct k) : j.Arrow k :=
  ⟨Sample.arrow le_rfl,Sample.arrow le_rfl,fun x => Thread.le_direct (h x)⟩

end Join

section Mono

variable {ℓ : ℝ} {bw : ι → ℝ} {c c' D D' : ℝ} {J : Finset ι}

lemma Thread.Measured.mono {t : Thread p} (h : t.Measured c D)
    (hc : c ≤ c') (hs : D + c ≤ D' + c') : t.Measured c' D' where
  length := h.length.trans (exp_le_exp.mpr hs)
  piece i := (h.piece i).mono hc hs
  overlap i := (h.overlap i).mono hc hs
  dominant :=
    let ⟨A,a,r⟩ := h.dominant
    ⟨A,a.mono hc hs,r⟩

lemma Insertion.Measured.mono {e : Insertion p J} (h : e.Measured ℓ bw c D)
    (hs : D + c ≤ D' + c') (hm : c - D ≤ c' - D') : e.Measured ℓ bw c' D' where
  large := h.large
  mass i hi := Set.Icc_subset_Icc (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr hm) (h.mass i hi)
  plates s := (h.plates s).mono (by linarith) hs

lemma Tape.Measured.mono {A : Subtype p} {t : Tape A J} (h : t.Measured ℓ bw c D)
    (hs : D + c ≤ D' + c') (hm : c - D ≤ c' - D') : t.Measured ℓ bw c' D' where
  thread s := (h.thread s).mono (by linarith) hs
  piece i := (h.piece i).mono hs hm
  overlap i := (h.overlap i).mono hs hm

lemma Join.Measured.mono [LinearOrder ι] {A B : Sample p} {j : Join A B}
    (h : j.Measured ℓ bw c D)
    (hd : D ≤ D') (hm : c - D ≤ c' - D') : j.Measured ℓ bw c' D' where
  art x := (h.art x).mono (by linarith) (by linarith)
  tape a := (h.tape a).mono (by linarith) hm
  guides _ _ l := (h.guides l).mono (exp_le_exp.mpr (neg_le_neg hd))

end Mono

variable [LinearOrder ι]

structure JoinRun (A B : Sample p) (ℓ : ℝ) (bw : ι → ℝ) where
  c : ℝ
  d : ℝ
  Δ : ℝ
  c_nonneg : 0 ≤ c
  d_nonneg : 0 ≤ d
  Δ_pos : 0 < Δ
  comparison : ℕ → Join A B
  ordinary : ℕ → Join A B
  cmp j : (comparison j).Measured ℓ bw c (d + Δ * j)
  ord j : (ordinary j).Measured ℓ bw c (d + Δ * j)
  succ (j : ℕ) : (comparison (j+1)).Measured ℓ bw c (d + Δ * j)
  left j : (comparison j).Direct (ordinary j)
  right j : (comparison (j+1)).Direct (ordinary j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
