module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Selection
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Glass
public import OAI.NumberTheory.Langlands.ED.FieldPass
public import OAI.NumberTheory.Langlands.ED.Diagram.Determined
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Casting
public import OAI.NumberTheory.Langlands.ED.FieldPass.FieldPassOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps
import OAI.NumberTheory.Langlands.ED.Diagram.Proj
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Pane
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesCanonical
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ED.Ext

/-!
# Casting an ultralimit frame

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter MeasureTheory
open scoped Ac Topology

/-! ## Printing an event selector on an ultra-limit -/

section

section
variable [Division] {d : Type} [Fintype d]
variable {T : Arith} {A : Diagram d T.B} {Y : Type} [MeasurableSpace Y]
variable {p : ArrayProj A Y} {μ : Measure Y} {m : Label (A 0) Y}

theorem Displays.proj (h : Displays A p μ m) (dA : A.Determined)
    {E} (he : MeasurableSet E) (W) : A.proj m E W = p E W :=
  h.paints.proj_eq dA he (h.projects he).nat ((h.projects he).gen he) W
end

variable {J : Type} {u : UFrame J} {S T : Arith} {v' : Passage u (fun _ => S) T}

section arrives
variable {X X' : J → S.B} {Y Y' : T.B} {a : Bridge v' X Y} {b : Bridge v' X' Y'}
variable {f f' : ∀ n, Mor (X n) (X' n)} {g g' : Mor Y Y'}

theorem arrived_eq (h : a.Arrives b f g) (h' : a.Arrives b f' g')
    (eq : ∀ n, f n = f' n) : g = g' := h.unique (h'.of_eq eq)

theorem imageRank_tendsto (h : a.Arrives b f g) :
    Tendsto (fun n => imageRank (f n)) u.f (𝓝 (imageRank g)) := by
  rw [← h.eq]
  exact (a.GenMor_mor b f).range.tendsto_rk
end arrives

variable [Division] {d : Type} [Fintype d]
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
variable {μ : J → Measure Y}
variable {A : J → Diagram d S.B} {B : Diagram d T.B}
variable (σ : Selection u μ) (a : FieldPass v' A B) (m : ∀ n, Label (A n 0) Y)

private def draw : ArrayProj B Y :=
  fun E W => (a.bridge W).morB (a.bridge W) fun n => (A n).proj (m n) (σ.send E n) W

private theorem arr (E) (W) :
    (a.bridge W).Arrives (a.bridge W) (fun n => (A n).proj (m n) (σ.send E n) W)
      (draw σ a m E W) := rfl

structure Print (m' : Label (B 0) Y) : Prop where
  paints : B.Paints m'
  law : m'.law = σ.law
  arrives {E} : MeasurableSet E → ∀ W,
    (a.bridge W).Arrives (a.bridge W) (fun n => (A n).proj (m n) (σ.send E n) W)
      (B.proj m' E W)


private theorem glass (pm : ∀ n, (A n).Paints (m n)) (lm : ∀ n, (m n).law = μ n)
    (hp : 0 < brank (B 0)) : Glass B (draw σ a m) σ.law := by
  have row {E} (he : MeasurableSet E) (n) := (pm n).projects (σ.meas he n)
  have rk : Tendsto (fun n => brank (A n 0)) u.f (𝓝 (brank (B 0))) := (a.bridge 0).tendsto_rank
  refine ⟨hp,σ.probability,?_,?_,?_,?_⟩
  · intro E he W V hw hv f
    exact arrived_eq ((a.map f).seq (arr σ a m E V)) ((arr σ a m E W).seq (a.map f))
      fun n => (row he n).nat hw hv f
  · intro E he W
    exact arrived_eq ((arr σ a m E W).seq (arr σ a m E W)) (arr σ a m E W)
      fun n => (row he n).idem W
  · intro E F he hf hd
    apply imageRank_zero.mp
    have e := σ.fixed (E := ∅) (by simp [cells])
    have h := rk.mul (σ.inter he hf)
    simp only [hd.inter_eq,e,show ∀ s : Set Y, symmDiff ∅ s = s by simp [symmDiff],mul_zero] at h
    refine tendsto_nhds_unique
      (imageRank_tendsto ((arr σ a m E 0).seq (arr σ a m F 0)))
      (h.congr fun n => ?_)
    exact (lm n ▸ projects_rank_seq (σ.meas he n) (σ.meas hf n) (row he n) (row hf n)).symm
  · intro E he
    refine tendsto_nhds_unique (imageRank_tendsto (arr σ a m E 0))
      ((rk.mul (σ.tendsto he)).congr fun n => ?_)
    rw [←lm n]
    exact (projects_rank (σ.meas he n) (row he n)).symm


theorem exists_print (pm : ∀ n, (A n).Paints (m n)) (lm : ∀ n, (m n).law = μ n)
    (hp : 0 < brank (B 0)) (dB : B.Determined) : ∃ m', Print σ a m m' := by
  obtain ⟨m',h⟩ := (glass σ a m pm lm hp).displays
  refine ⟨m',h.paints,h.law,?_⟩
  intro E he W
  rw [h.proj dB he W]
  exact arr σ a m E W

end

/-! ## Printing a frame, and arriving base isomorphisms -/

section

section

variable [Division] [FrameAPI] {S : Arith} {Y : Type} [MeasurableSpace Y]
variable {X Z : S.B} {m : Label X Y} {n : Label Z Y}

theorem iso_iff (hm : Integral m) (hn : Integral n) (i : IsoA X Z) :
    m.iso i = n ↔ ∀ E, MeasurableSet E → project m E ≫ₐ i.hom = i.hom ≫ₐ project n E := by
  constructor
  · rintro rfl E he
    rw [FrameAPI.project_iso hm i he]
    simp
  · exact fun h => iso_meter i fun E he =>
      ⟨_,_,(hm.isProject he).range,(hn.isProject he).range,h E he⟩
end

variable [Division] {J : Type} {u : UFrame J} {S T : Arith} [Full S] [Full T] {s : Scalar S}
variable {τ : Scalar T} {v' : Passage u (fun _ => S) T} {d : Type} [Fintype d]
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  [StandardBorelSpace H]
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) H} {Q' : T.B} {r' : Label (Q' ⊗ₒ Q') H}
variable {c : Bridge v' (fun _ => Q) Q'}
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
variable {μ : J → Measure Y} {σ : Selection u μ}
variable {A : J → FramedList Q d Y} {A' : FramedList Q' d Y}
variable {a : FieldPass v' (fun n => (A n).A) A'.A}

structure Cast (s : Scalar S) (τ : Scalar T)
    (r : Label (Q ⊗ₒ Q) H) (r' : Label (Q' ⊗ₒ Q') H)
    (σ : Selection u μ) (c : Bridge v' (fun _ => Q) Q')
    (A : J → FramedList Q d Y) (A' : FramedList Q' d Y)
    (a : FieldPass v' (fun n => (A n).A) A'.A) : Prop where
  good (n) : GoodFrame s r (A n)
  good' : GoodFrame τ r' A'
  label : Print σ (a.tensor c) (fun n => (A n).m) A'.m

variable [FrameAPI]

namespace Cast
variable (h : Cast s τ r r' σ c A A' a)
include h

theorem arrives {E} (he : MeasurableSet E) :
    let k := (a.bridge 0).tensor c
    k.Arrives k (fun n => project (A n).m (σ.send E n)) (project A'.m E) := by
  have step := h.label.arrives he 0
  rw [h.good'.project_eq he]
  exact step.of_eq fun n => (h.good n).project_eq (σ.meas he n)

theorem link {E} (he : E ∈ cells σ.law) : Link s τ r r' c A A' E :=
  ⟨he.1,h.good,h.good',a,(h.arrives he.1).of_eq (fun n => by rw [σ.fixed he n])⟩

theorem same {B : J → FramedList Q d Y} {B' : FramedList Q' d Y}
    {b : FieldPass v' (fun n => (B n).A) B'.A}
    (k : Cast s τ r r' σ c B B' b) (i : ∀ n, IsoA ((A n).A 0) ((B n).A 0))
    (hi : ∀ n, (A n).m.iso ((i n).tensor (.refl Q)) = (B n).m) :
    ∃ i' : IsoA (A'.A 0) (B'.A 0),
      A'.m.iso (i'.tensor (.refl Q')) = B'.m ∧
      (a.bridge 0).Arrives (b.bridge 0) (fun n => (i n).hom) i'.hom := by
  let i' : IsoA (A'.A 0) (B'.A 0) := (a.bridge 0).isoB (b.bridge 0) i
  have ar : (a.bridge 0).Arrives (b.bridge 0) (fun n => (i n).hom) i'.hom := rfl

  refine ⟨i', (iso_iff h.good'.integral k.good'.integral _).mpr ?_, ar⟩
  intro E he
  have t := ar.tensor c.arrives_aid
  exact arrived_eq ((h.arrives he).seq t) (t.seq (k.arrives he)) fun n =>
    (iso_iff (h.good n).integral (k.good n).integral _).mp (hi n) _ (σ.meas he n)

end Cast

private theorem printed
    (w : Wall s τ r r' c) (g : ∀ n, GoodFrame s r (A n))
    (hx : τ.Horizontal A'.A)
    (p : Print σ (a.tensor c) (fun n => (A n).m) A'.m) :
    Cast s τ r r' σ c A A' a := by
  refine ⟨g, ⟨⟨hx,p.paints,?_⟩,w.scalar',w.edge'⟩,p⟩
  apply (FrameAPI.comm (F := A') w.scalar' w.edge' hx p.paints).1.mpr
  intro E G he hg
  let d := a.bridge 0
  have q := d.arrives_aid.tensor (w.arrives hg)
  have t := (d.arrives_tAssoc_inv c c).seq <|
    ((p.arrives he 0).tensor c.arrives_aid).seq (d.arrives_tAssoc c c)
  exact arrived_eq (t.seq q) (q.seq t) fun n =>
    (g n).rules.leftComm 0 _ _ (σ.meas he n) hg


variable [PencilExtension.{0}]

theorem Wall.cast (w : Wall s τ r r' c) (σ : Selection u μ)
    (g : ∀ n, GoodFrame s r (A n)) (l : ∀ n, (A n).m.law = μ n)
    {X : Diagram d T.B} (a : FieldPass v' (fun n => (A n).A) X)
    (hx : τ.Horizontal X) (hp : 0 < brank Q') :
    ∃ m, Cast s τ r r' σ c A ⟨X,m⟩ a := by
  have hf := hx.spect w.scalar' hp
  obtain ⟨m,p⟩ := exists_print σ (a.tensor c) (fun n => (A n).m)
    (fun n => (g n).paints) l hf.pos (hf.determined w.scalar')
  exact ⟨_,printed w g hx p⟩

end

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
