module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Inscribe
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Promulgate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Generate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Taps
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer

/-!
# Firing the raw writer

Here we realize simultaneous predictions, assuming the ability to widen
off a pair of cuts. On a tap we stitch a candidate output; to test it
against any prediction we first widen. We can then read the stencil itself
by cell CRT; by the anchor test this agrees with stitching modulo cuts
(the potentially larger "spoiled" error is absorbed in the transfer).
The result holds also at the initial width by monicity. This proves
prolificacy because taps generate.

Thus any anticipated writer, on taps, honors the inscription graph.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Filter Lens Fabric
open scoped ENNReal

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable {U : Raw P b T} {R : Rates K}

local notation "bar₀" => P.hbar I b
local notation "sc₀" => hyperScore I K

structure Liftable (U : Raw P b T) (I : ℕ → Type) (R : Rates K) : Prop where
  sl : ∀ n x, Slatted (U.X n) (P.bar b).High (mark x)
  gen (d) : (P.hbar I b).Generated (fun e => ((U.F I).w e).space) d
  late (p : Entry I K) : p.Valid R → ∀ d, ∀ᶠ u in (hyperScore I K).late, p.Ample P b (d+u)
  boost (p : Entry I K) : p.Valid R → ∀ q, p.Aligned q → ∀ t, (P.hbar I b).High t →
    ∃ u, (U.F I).Monic (p.cut q) u ∧ p.Spacious P b q.a.pole q.b.pole (t+u) ∧
      (P.hbar I b).High (t+u-q.A-q.B)

namespace Line
variable (l : Line U I R)
include l

theorem seed : (bar₀).Seed U.w :=
  l.toOK.w_source.toSeed

theorem mono {t u : HD I K} (ht : (bar₀).High t) (hu : (bar₀).High u) (k : t ≤ u) :
    U.w t ≤ U.w u :=
  l.seed.mono ht hu k

end Line

namespace Entry

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem bill_lace (c : Light.Comb K) (a : Light.Lace K)
    (hc : 0 ≤ c.fee) (i) :
    a.total ⊓ c.bill i = 0 := by
  by_cases e : i = c.side
  · rw [e, Light.Comb.bill, Pi.single_eq_same]
    exact a.pin_apart hc
  rw [Light.Comb.bill, Pi.single_eq_of_ne e]
  exact inf_eq_right.mpr a.total_nonneg

variable {p : Entry I K}

theorem Valid.clearBill (v : p.Valid R) (q : Duo I K) :
    p.ClearBill q.a.pole q.b.pole := by
  filter_upwards [q.a.draw_pole.eventually,q.b.draw_pole.eventually,v.2.ok]
    with n a b h i
  rw [a i,b i,← q.a.total_lace q.u,← q.b.total_lace q.u]
  exact ⟨bill_lace _ _ (h i).1.fee _,bill_lace _ _ (h i).1.fee _⟩

theorem Valid.high_add {t : HD I K} (v : p.Valid R) (ok : (bar₀).OK)
    (ht : (bar₀).High t) : (bar₀).High (t+p.fee) :=
  ht.add ok v.fee_nonneg ((bar₀).null_mark _ _)

variable {l : Line U I R} {z : Zrows p.brush.teeth} {X Y : U.ambient I} {t d : HD I K}
variable {S : Stencil (U.F I)} {m : ℕ} {j : Dot m}

private theorem Inscribed.masked
    (h : p.Inscribed l t z X Y) (v : p.Valid R)
    (rise : Liftable U I R) (pa : S.Paints)
    (q : Duo I K) (a : p.Aligned q)
    (ht : p.Spacious P b q.a.pole q.b.pole t)
    (wide : (bar₀).High (t-q.A-q.B))
    (hx : X ∈ U.w t)
    {w} (fill : p.Fills q z w)
    (e : d + (sc₀).bill j = t) :
    ((S.ink q w).cut (p.cuts_subset q)).Writes d d (tap _ _ j X) (tap _ _ j Y) := by
  have hi := ht.high
  obtain ⟨Z,hz,c⟩ := exists_cellwise rise.sl q w wide hx
  have g := (h.spoiled v q a ht fill hz c).den v ht (v.clearBill q)
    q.a.pole_nonneg q.b.pole_nonneg e
    (p.wall_subset q (Set.mem_singleton _))
    (by rw [← a.1]; exact p.cuts_subset q (Set.mem_insert _ _))
    (by rw [← a.2]; exact p.cuts_subset q (Set.mem_insert_of_mem _ rfl))
  rw [map_sub] at g
  have ha : (bar₀).High (t-q.A) := by
    simpa only [sub_add_cancel] using wide.add l.seed.ok q.B_nonneg ((bar₀).null_mark _ _)
  have hb : (bar₀).High (t-q.B) := by
    rw [sub_right_comm] at wide
    simpa only [sub_add_cancel] using wide.add l.seed.ok q.A_nonneg ((bar₀).null_mark _ _)
  have k := pa q w j e hi ha hb hx hz c
  refine ((k.restrict ((U.F I).covers_subset (p.cuts_subset q))).by_den
    (U.tap_mem l.seed e hi h.mem)).mpr ?_
  rw [← neg_mem_iff, neg_sub]
  exact g

theorem Inscribed.record
    (h : p.Inscribed l (t+p.fee) z X Y) (v : p.Valid R)
    (rise : Liftable U I R) (pa : S.Paints)
    (ht : (bar₀).High t) (hx : X ∈ U.w t)
    (e : d + (sc₀).bill j = t) :
    (p.predictions v.fee_nonneg S z).Entry d (tap _ _ j X) (tap _ _ j Y) := by
  have hi := v.high_add l.seed.ok ht
  have e' : d + p.fee + (sc₀).bill j = t + p.fee := by rw [add_right_comm, e]
  have tx := U.tap_mem l.seed e ht hx
  have ty := U.tap_mem l.seed e' hi h.mem
  refine ⟨tx,ty,?_⟩
  rintro _ _ ⟨q,a,w,fill⟩
  obtain ⟨u,mon,s,g⟩ := rise.boost p v q a _ hi
  have eu : d + p.fee + u + (sc₀).bill j = t + p.fee + u := by rw [add_right_comm, e']
  have f (d) : d ≤ d + p.fee := le_add_of_nonneg_right v.fee_nonneg
  have fee (d) : d + p.fee ≤ d + p.fee + u := le_add_of_nonneg_right mon.nonneg
  have padu (d) := (f d).trans (fee d)
  have k := (h.mono hi s.high (fee t)).masked v rise pa q a s g (l.mono ht s.high (padu t) hx)
    fill eu
  exact (k.shrink (padu d) (fee d) le_rfl mon (by rw [add_zero]; exact f d) tx ty).pay _ le_rfl

end Entry

variable {S : Stencil (U.F I)}

theorem Stencil.Paints.prolific (pa : S.Paints)
    (l : Line U I R) (rise : Liftable U I R) : S.Prolific R := by
  intro p v z d
  let story := (p.predictions v.fee_nonneg S z).story
  refine rise.gen d _ fun e he k => le_trans ?_ (story.mono_dom k)
  apply U.generate_taps l.seed he
  filter_upwards [rise.late p v (e+p.fee)] with u room m j hj high x hx
  rw [add_right_comm] at room
  obtain ⟨y,h⟩ := v.inscribe l z (v.high_add l.seed.ok high) room
    (X := x) (by rw [add_sub_cancel_right]; exact hx)
  exact ⟨_,h.record v rise pa high hx (j := j) (by rw [hj])⟩

namespace Writer

/-- Receipts for the writer at taps. -/
def Receipts (w : Writer (U.F I)) (l : Line U I R) : Prop :=
  ∀ p : Entry I K, p.Valid R → ∀ z {m} (j : Dot m) {d t},
    d + (sc₀).bill j = t → (bar₀).High t →
    ∀ {X Y}, X ∈ U.w t → p.Inscribed l (t+p.fee) z X Y →
      (w.op p z).Writes d (d+p.fee) (tap _ _ j X) (tap _ _ j Y)

variable {a : Dust (U.F I)}

theorem Anticipated.receipts {w : Writer (U.F I)} (t : w.Anticipated R S)
    (l : Line U I R) (rise : Liftable U I R) (pa : S.Paints)
    (ready : ∀ p : Entry I K, p.Valid R → p.Ready a) (foc : FocusAPI K) :
    w.Receipts l := by
  have := l.finiteI
  intro p v z m j d u e hi X Y hx h
  have g := h.record v rise pa hi hx e
  apply ((ready p v).spots v foc v.fee_nonneg S z).writes le_rfl g.src g.tgt
  rintro _ ⟨_,q,a',v',f⟩ i
  change ((w.op p z).cut (p.wall_subset q)).Writes _ _ _ _
  rw [t p v z q a' v' f]
  exact g.writes (.showPage _ a' _ f)

end Writer

/-- The lower leader: given a bottom signature, geometry hypotheses,
and row/entry requirements, deliver the writer with receipts and declaration. -/
theorem Mask.Bottom.launch {a : Dust (U.F I)} {m : Mask a.X} (h : m.Bottom)
    (l : Line U I R) (rise : Liftable U I R)
    (ready : ∀ p : Entry I K, p.Valid R → p.Ready a) (foc : FocusAPI K) :
    ∃ w, Writer.Receipts w l ∧ w.Declares R m := by
  have := l.finiteI
  obtain ⟨_,pa,sm⟩ := h
  obtain ⟨_,t⟩ := Writer.obtain_anticipated ready foc (pa.prolific l rise)
  exact ⟨_,t.receipts l rise pa ready foc,t.declares ready foc sm⟩

/-! A second kind of receipt needed for windows. If the output has
the toothwise labels, tested only modulo the joint kernels, it
realizes the operator at the slot with two added pins. -/

namespace Entry

variable (p : Entry I K)

def pins (a c : HP I K) : Set (HD I K) :=
  {mark p.x a, mark p.y c}

def Pinned (l : Line U I R) (a c : HP I K) (t : HD I K) (z : Zrows p.brush.teeth)
    (X Y : U.ambient I) : Prop :=
  ∀ᶠ ω in T.env, ∀ i j,
    T.rep Y ω i - z _ ⟨i,j⟩ • T.rep X ω i ∈
      Folio.joint (l.pen _) p.x p.y (reps a _ i) (reps c _ i)
        ((p.brush.c _ i).F j) (reps t _ i)

variable {p} {l : Line U I R} {a c : HP I K} {t : HD I K} {z : Zrows p.brush.teeth}

theorem Pinned.spoiled {X Y Z} (h : p.Pinned l a c t z X Y) (hy : Y ∈ U.w t)
    (g : p.Inscribed l t z X Z) :
    p.Spoiled l a c t (Z-Y) := by
  unfold Spoiled
  unfold Inscribed at g
  unfold Pinned at h
  filter_upwards [h,g,T.rep_sub Z Y,U.mem_w.mp hy] with ω h g r hy i
  rw [r,Pi.sub_apply,Folio.bad,Submodule.mem_inf,Submodule.mem_iInf]
  refine ⟨sub_mem (g i).1 (hy i),?_⟩
  intro j
  rw [← sub_sub_sub_cancel_right _ _ (z _ ⟨i,j⟩ • T.rep X ω i)]
  exact sub_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ((g i).2 j))) (h i j)

theorem Pinned.writes {X Y} (h : p.Pinned l a c (t+p.fee) z X Y)
    (v : p.Valid R)
    {w : Writer (U.F I)} (recpt : w.Receipts l)
    (cover : (U.F I).Covers {p.wall} (p.pins a c))
    (ha : 0 ≤ a) (hc : 0 ≤ c) (cb : p.ClearBill a c)
    (ht : (bar₀).High t)
    (ample : p.Ample P b (t+p.fee)) (big : p.Spacious P b a c (t+p.fee))
    (hx : X ∈ U.w t) (hy : Y ∈ U.w (t+p.fee))
    {m} {j : Dot m} {d} (e : d + (sc₀).bill j = t) :
    ((w.op p z).restrict cover).Writes d (d+p.fee) (tap _ _ j X) (tap _ _ j Y) := by
  obtain ⟨Z,g⟩ := v.inscribe l z big.high ample (X := X) (by rw [add_sub_cancel_right]; exact hx)
  have k := (recpt p v z j e ht hx g).restrict cover
  have e' : d+p.fee+(sc₀).bill j = t+p.fee := by rw [add_right_comm,e]
  refine (k.by_den (U.tap_mem l.seed e' big.high hy)).mpr ?_
  rw [← map_sub]

  have i : (U.F I).Covers (insert p.wall (p.pins a c)) (p.pins a c) := by
    intro d
    apply Fabric.den_le
    rintro _ (rfl|hq) nn
    · exact ((U.F I).le_den (Set.mem_singleton _) nn d).trans (cover d)
    · exact (U.F I).le_den hq nn d
  exact i _ ((h.spoiled hy g).den v big cb ha hc e'
    (Set.mem_insert ..)
    (Set.mem_insert_of_mem _ (Set.mem_insert ..))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

end Entry
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
