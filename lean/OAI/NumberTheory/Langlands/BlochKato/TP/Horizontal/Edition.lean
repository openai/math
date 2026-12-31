module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Scanner.Clarity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Printed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Folio.FolioBalance
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Ridge

/-!
# Printing a folio
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Filter Y ED

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {d J : Type} [Fintype d] [Fintype J] {I : Batch}
    {E : Point} {T X : ℕ → Type}
    [∀ n, AddCommGroup (T n)] [∀ n, Module E.R (T n)]
    [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    {s : ∀ n, Setting K d E (T n) (X n)}

/-- Template to print out a folio. Includes a scanner for one movement row. -/
structure Edition (s : ∀ n, Setting K d E (T n) (X n)) (I : Batch) (J : Type) where
  p : Floorplan K I
  scan : Scanner K I J
  pm : J → d → GaussRat
  home : J
  Z : ∀ n, (s n).table.Moves
  cap : ℕ → ℝ

namespace Edition

variable (B : Edition s I J)

def mold (n : ℕ) (i : I n) : Mold (s n) J where
  Z := B.Z n
  pm := B.pm
  i := B.home
  S := B.p.S
  amp := q n ^4
  p := B.p.row n i
  c := B.scan.b.c n i
  cap := B.cap n
  trial := B.scan.trial n i

abbrev folio : Folio (fun n => (s n).table) I J := ⟨fun n i => (B.mold n i).docket⟩

/-- Claims about the row movement, scan, and tests authorizing an edition. -/
structure Licensed (R : Rates K) (F : Profile K)
    (U : TimeGroup K → Matrix J J ℝ) (k : Knobs) : Prop where
  rates (n) : (s n).R = R
  m (n) : (s n).m = mg n
  ink (n) : (s n).Inked
  uses (n) : (s n).table.uses B.p.x ∧ (s n).table.uses B.p.y
  y (n) : (s n).table.Laws k (B.Z n)
  pass (n) : MarkerPass (s n).χ U B.pm
  scan : B.scan.Aimed R F (fun j z => U z B.home j) B.p
  cap : ∀ᶠ n in uf.f, 1 ≤ B.cap n

structure Legible (n : ℕ) (i : I n) : Prop where
  prints : (B.mold n i).Prints
  crew : (B.mold n i).docket.Crew
  tune : (B.mold n i).docket.Tune (q n) (Trial.count J n)

def Passes : Prop := ∃ R F U k, B.Licensed R F U k

variable {B}

lemma Passes.legible (h : B.Passes) : ∀ᶠ n in uf.f, ∀ i, B.Legible n i := by
  obtain ⟨R,F,U,k,h⟩ := h
  have card : ∀ᶠ n in uf.f, (Fintype.card J : ℝ) ≤ q n :=
    Folio.cheaper (qp_std _)
  filter_upwards [h.scan.exposure,h.cap,card] with n hn cap card i
  have r := hn i
  have prints : (B.mold n i).Prints := by
    refine ⟨h.ink n,(h.uses n).1,(h.uses n).2,r.shape,r.width,
      ?_,r.side,?_,cap,?_⟩
    · rw [h.rates]; exact r.ok
    · exact congrArg (Finsupp.single B.p.x) r.fee.symm
    · intro i'
      exact (Ridge.moment_le ((r.ok.le i').trans r.eq.le)).trans r.moment.le
  refine ⟨prints,prints.crew r.thin r.cover,?_⟩
  have hum : (B.mold n i).docket.Hum U B.home (B.scan.key n i) (q n) (Trial.count J n) :=
    ⟨by exact_mod_cast q_gt_one n, card, (Trial.count_eq J n).ge, r.good,r.reads⟩
  exact hum.tune (h.pass n) (fun _ => rfl) (fun _ _ => rfl) rfl rfl

lemma Passes.honest (h : B.Passes) : B.folio.Honest :=
  h.legible.mono fun _ hn i => (hn i).prints.honest

instance (B : Edition s I J) (n i) : Fintype (B.folio.row n i).Tooth := (B.mold n i).c.fin

lemma Passes.price (h : B.Passes) : B.folio.LeanPrice := by
  obtain ⟨R,F,U,k,h⟩ := h
  refine ⟨Folio.qp_price h.m, ?_, RowQP.const (B.p.S.card : ℝ), ?_⟩
  · apply (RowQP.const (F.mass + F.moment)).of_abs_le
    filter_upwards [h.scan.exposure] with n hn i
    have t := hn i
    rw [← t.eq]
    exact Ridge.total t.ok
  · exact HB.qp B.p.A

variable {κ : ℕ → Cardinal} {L : Transfer (fun _ => E) κ}

/-- Sufficient room for cap and input. -/
structure Funds (B : Edition s I J) (d : ℕ → ℝ) (x : L.Obj (PacketsOf I T)) : Prop where
  ge : ∀ᶠ n in uf.f, 1 ≤ d n
  cap : ∀ᶠ n in uf.f, d n * q n ^ 4 * Trial.count J n ≤ B.cap n
  small : ∀ᶠ ω in L.env, ∀ i, L.rep x ω i ∈ (s (L.idx ω)).sm (d (L.idx ω) * q (L.idx ω))

theorem Passes.covers (h : B.Passes) {d : ℕ → ℝ} {x : L.Obj (PacketsOf I T)} (f : B.Funds d x) :
    ∃ g, B.folio.Covers x g := by
  obtain ⟨k,y⟩ : ∃ k, ∀ n, (s n).table.Laws k (B.Z n) := by
    obtain ⟨_,_,_,_,l⟩ := h
    exact ⟨_,l.y⟩
  apply Folio.Balanced.covers h.honest
  exact Folio.balanced (F := B.folio) (x := x) (k.mixed (Fintype.card J))
    (.of_forall fun n _ => (y n).bridges J) h.honest h.price
    (h.legible.mono fun _ hn i => (hn i).prints.orderly)
    (h.legible.mono fun _ hn i => (hn i).crew)
    d (fun n => Trial.count J n) f.ge
    (h.legible.mono fun _ hn i => (hn i).tune)
    (f.cap.mono fun _ cap _ => cap) f.small

lemma Passes.strand (h : B.Passes) (x : L.Obj (PacketsOf I T)) (v : Place ℚ) (j : Option J) :
    ∃ y, B.folio.Strand v x j y := by
  refine Folio.strand (h.legible.mono fun _ hn i => (hn i).prints.joins_v _) _ ?_
  filter_upwards [L.eventually_iff.mp h.legible] with ω hn i
  obtain ⟨_,_,_,_,l⟩ := h
  exact (hn i).prints.mem (l.y _).plays (hn i).tune.leaf (hn i).tune.a_pos _ _ _

theorem Passes.slot (h : B.Passes) {x : L.Obj (PacketsOf I T)} {g} (hg : B.folio.Covers x g)
    {v : Place ℚ} (hv : v ∈ B.p.S) :
    ∃ w, B.folio.Paid v x g w ∧
      ∃ y : Option J → L.Obj (B.folio.StrandBox v), ∀ j, B.folio.Strand v x j (y j) := by
  obtain ⟨w,hw⟩ := hg.paid h.honest (v := v) (.of_forall fun _ _ => hv)
  choose y hy using h.strand x v
  exact ⟨w,hw,y,hy⟩

lemma Passes.safe (h : B.Passes) : B.p.Safe := by
  obtain ⟨_,_,_,_,l⟩ := h
  exact l.scan.safe

end Edition

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
