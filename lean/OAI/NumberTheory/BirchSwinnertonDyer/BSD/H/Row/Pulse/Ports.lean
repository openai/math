module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pulse.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Stems

/-!
# Residual budgets and contraction on pencils
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Mat Filter Topology
open scoped Classical

variable {J K I α β : Type} [Field K] {m : Hub J K}
  {A B A' B' : Shape J}

namespace Pulse

variable {r : Pulse m}

/-- One side of a residual presentation. -/
structure Port (m : Hub J K) (A : Shape J) where
  {side : Shape J}
  {bank : Shape J}
  F : Col m side
  G : Col m bank
  head : Mat A side K
  check : Mat bank side K

variable {X : Port m A} {X' : Port m A'}

/-- Adapter attaching the old port to the new. -/
structure Plug (X : Port m A) (X' : Port m A') where
  map : Mat A' A K
  side : Mat X'.side X.side K
  bank : Mat X'.bank X.bank K
  free : X'.F.Free X.F side
  spare : X'.G.Free X.G bank
  main : X'.head ◆ side = map ◆ X.head
  sq : X'.check ◆ side = bank ◆ X.check

structure Circuit (r : Pulse m) (A B : Shape J) where
  x : Port m A
  y : Port m B
  hx : r.FiniteBid x.G x.F x.check
  hy : r.FiniteBid y.F y.G y.check.tr

namespace Circuit

variable (z : r.Circuit A B)

def lift (L : Mat B A K) := z.y.head.tr ◆ L ◆ z.x.head

def debt (L : Mat B A K) (τ : ℝ) :=
  r.oldResidual z.y.F z.x.F z.x.G z.y.G (z.lift L) (m.cash τ • z.x.check) (m.cash τ • z.y.check.tr)

structure Rank (L : Mat B A K) (c : ℝ) : Prop where
  finite : r.FiniteBid z.y.F z.x.F (z.lift L)
  tendsto : Tendsto (z.debt L) atTop (𝓝 c)

end Circuit

/-- Integral scalar pencil. -/
structure Mono (r : Pulse m) (I : Type) where
  ink : I → J → K
  ok (i : I) : m.OK (ink i • (1 : Mat (1 : Shape J) 1 K))

def Mono.scalar (T : r.Mono I) (i : I) : Mat (1 : Shape J) 1 K := T.ink i • 1

theorem Mono.sound (T : r.Mono I) : r.Sound (root m) (root m) T.scalar := r.sound T.ok

variable [Fintype I]

/-- Column and row pens of variables repeated on a diagonal. -/
def reed (r : Pulse m) (I α : Type) [Fintype I] [Fintype α] : r.Pen I :=
  ⟨m.here (gray α * gray I), m.here (gray α), slot (gray α),
    r.sound (α:=α × I) (fun _ => m.ok_slot _)⟩

def whistle (r : Pulse m) (I β : Type) [Fintype I] [Fintype β] : r.Pen I :=
  ⟨m.here (gray β), m.here (gray β * gray I), fun i => (slot (gray β) i).tr,
    r.sound (fun _ => (m.ok_slot _).tr)⟩

variable [Fintype α] [Fintype β]

/-- Integral pencils as common tensors for arrows on these pens. -/
theorem reed_arrow {s : I → Mat (gray β : Shape J) (gray α) K} (h : ∀ i, m.OK (s i)) :
    (r.reed I α).Arrow (r.whistle I β) s := by
  have ha (i) := (h i).mm (m.ok_slot i).tr
  have hb (i) := (m.ok_slot i).mm (h i)
  refine ⟨r.sound h, _, _, (Hub.OK.sum ha Finset.univ).free.bdd,
    (Hub.OK.sum hb Finset.univ).free.bdd, ?_, ?_⟩
  · simp [reed, whistle, apply_ite (mm _)]
  · simp [reed, whistle, ← mm_assoc, apply_ite mm, ite_apply]

namespace Circuit

variable (z : r.Circuit A B)

abbrev host (X : Port m A) (α : Type) [Fintype α] := X.F.prod (m.here (gray α))
abbrev annex (X : Port m A) (I α : Type) [Fintype I] [Fintype α] :=
  X.G.prod (m.here (gray α * gray I))

def b (z : r.Circuit A B) (α : Type) [Fintype α] (i : I) :=
  z.x.check ⍟ slot (gray α) i

def c (z : r.Circuit A B) (β : Type) [Fintype β] (i : I) :=
  z.y.check.tr ⍟ (slot (gray β) i).tr

theorem hb (α : Type) [Fintype α] :
    r.Sound (annex z.x I α) (host z.x α) (z.b α) :=
  z.hx.cross (r.reed I α).ok

theorem hc (β : Type) [Fintype β] :
    r.Sound (host z.y β) (annex z.y I β) (z.c β) :=
  z.hy.cross (r.whistle I β).ok

/-- The shared constraints for the contraction argument. -/
def cost (z : r.Circuit A B) (t : r.Tune I) (α β : Type) [Fintype α] [Fintype β] (x) :=
  t.depth (host z.y β) (host z.x α) (annex z.x I α) (annex z.y I β)
    x (z.b α) (z.c β)

variable {z} (t : r.Tune I)

theorem paid {L v} (h : z.Rank L v)
    {s : I → Mat (gray β : Shape J) (gray α) K} (hs : ∀ i, m.OK (s i)) :
    z.cost t α β (fun i => z.lift L ⍟ s i) =
      v * t.price (m.here (gray β)) (m.here (gray α)) s := by
  let d : r.Deal := ⟨z.y.F, z.x.F, z.x.G, z.y.G, z.lift L, z.x.check, z.y.check.tr,
    v, h.finite, z.hx, z.hy, h.tendsto⟩
  have k := d.arrow t (reed_arrow hs)
  exact k

/-- Lifted corner of a pencil with coefficients actual matrices. -/
def corner (z : r.Circuit A B) (w : I → Mat B A K) (i : I) :=
  z.lift (w i) ⍟ (1 : Mat (1 : Shape J) 1 K)

structure Quote (z : r.Circuit A B) (t : r.Tune I) (w : I → Mat B A K) (v : ℝ) : Prop where
  sound : r.Sound (host z.y Unit) (host z.x Unit) (z.corner w)
  bound : z.cost t Unit Unit (z.corner w) ≤ v

namespace Quote
variable {t} {w w' : I → Mat B A K} {v v' : ℝ}

theorem zero : z.Quote t 0 0 := by
  have e : (z.corner 0 : I → _) = 0 := by funext i; simp [corner,lift]
  constructor <;> rw [e]
  · exact r.sound_zero ..
  · exact (t.depth_le (r.sound_zero ..) (z.hb _) (z.hc _)).trans_eq t.zero

theorem add (h : z.Quote t w v) (g : z.Quote t w' v') :
    z.Quote t (w+w') (v+v') := by
  have e : z.corner (w+w') = z.corner w + z.corner w' := by funext i; simp [corner,lift]
  constructor <;> rw [e]
  · exact h.sound.add g.sound
  · exact (t.depth_add h.sound g.sound (z.hb _) (z.hc _)).trans (add_le_add h.bound g.bound)

theorem sum {f : α → I → Mat B A K} {b : α → ℝ}
    (h : ∀ i, z.Quote t (f i) (b i)) : z.Quote t (∑ i, f i) (∑ i, b i) := by
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simpa using (show z.Quote t 0 0 from zero)
  | @insert i s hi ih => simpa [hi] using (h i).add ih

theorem collect {L c} (hr : z.Rank L c) (T : r.Mono I)
    (h : z.Quote t (fun i => T.ink i • L) v) :
    c * t.price (root m) (root m) T.scalar ≤ v := by
  refine le_trans ?_ h.bound
  rw [show z.corner (fun i => T.ink i • L) = fun i => z.lift L ⍟ T.scalar i by
    funext i; simp [corner, lift, Mono.scalar]]
  exact (paid t hr T.ok).ge

end Quote
end Circuit

def key (j i : I) : Mat (1 : Shape J) 1 K := if j=i then 1 else 0

omit [Fintype I] in
theorem ok_key (m : Hub J K) (j i : I) : m.OK (key j i) := by
  rw [key]; split
  · exact m.ok_one ..
  · exact m.ok_zero ..

def Tune.note (t : r.Tune I) (j : I) := t.price (root m) (root m) (key j)

namespace Circuit

theorem harvest_key {z : r.Circuit A B} (t : r.Tune I) {W c} (h : z.Rank W c) (j : I) :
    z.Quote t (fun i => if j=i then -W else 0) (c * t.note j) := by
  have e : z.corner (fun i => if j=i then -W else 0) = fun i => z.lift W ⍟ (-key j i) := by
    funext i
    by_cases a : j=i <;> simp [key, corner, lift, a]
  constructor <;> rw [e]
  · exact h.finite.cross (r.sound (ok_key m j)).neg
  · exact le_of_eq ((paid t h (fun i => (ok_key m j i).neg)).trans
      (congrArg (c * ·) (t.price_neg (r.sound (ok_key m j)))))

end Circuit

section
variable (p : α → Plug X X')

def spring := ∑ j, (p j).side ⍟ stem j
def wire (I : Type) [Fintype I] := ∑ j, (p j).bank ⍟ (stem j ⍟ (1 : Mat (gray I) (gray I) K))

theorem free_spring :
    (Circuit.host X' α).Free (Circuit.host X Unit) (spring p) :=
  Col.Free.sum (fun j => (p j).free.kron (m.ok_stem j).free) _

theorem free_wire :
    (Circuit.annex X' I α).Free (Circuit.annex X I Unit) (wire p I) :=
  Col.Free.sum (fun j => (p j).spare.kron ((m.ok_stem j).kron (m.ok_one _)).free) _

theorem spring_wire (i : I) :
    X'.check ⍟ slot (gray α) i ◆ spring p =
      wire p I ◆ X.check ⍟ slot (gray Unit) i := by
  rw [spring, mm_sum, wire, sum_mm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kron_mm, kron_mm, slot_kron, (p j).sq]

theorem wire_spring (i : I) :
    (spring p).tr ◆ X'.check.tr ⍟ (slot (gray α) i).tr =
      X.check.tr ⍟ (slot (gray Unit) i).tr ◆ (wire p I).tr := by
  simpa using congrArg tr (spring_wire p i)

end

def catchMat (p : α → Mat A' A K) (q : β → Mat B' B K) (L : Mat B' A' K)
    (s : Mat (gray β : Shape J) (gray α) K) :=
  ∑ k, ∑ j, ink s k j • ((q k).tr ◆ L ◆ p j)

namespace Circuit

variable (z : r.Circuit A B) (z' : r.Circuit A' B')
  (p : α → Plug z.x z'.x) (q : β → Plug z.y z'.y) (L : Mat B' A' K)

theorem attach (P : Plug z.x z'.x) (Q : Plug z.y z'.y) :
    Q.side.tr ◆ z'.lift L ◆ P.side = z.lift (Q.map.tr ◆ L ◆ P.map) := by
  have h := congrArg tr Q.main
  rw [tr_mm,tr_mm] at h
  rw [lift,mm_assoc,← mm_assoc Q.side.tr,h]
  simp [lift,P.main]

theorem strikes (s : Mat (gray β : Shape J) (gray α) K) :
    (spring q).tr ◆ z'.lift L ⍟ s ◆ spring p =
      z.lift (catchMat (fun j => (p j).map) (fun k => (q k).map) L s) ⍟ (1 : Mat (1 : Shape J) 1 K) := by
  rw [spring,tr_sum,sum_mm,spring]
  unfold catchMat
  conv_rhs =>
    rw [lift,sum_mm,mm_sum,sum_kron]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mm_sum,mm_sum,sum_mm,mm_sum,sum_kron]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tr_kron,kron_mm,kron_mm,mark,attach,kron_smul,smul_mm,mm_smul,smul_kron]
  rfl

variable {z z' L} (t : r.Tune I)

/-- Attach any integral pencil on auxiliary indices. -/
theorem harvest {c : ℝ} (h : z'.Rank L c)
    {s : I → Mat (gray β : Shape J) (gray α) K} (g : ∀ i, m.OK (s i)) :
    z.Quote t (fun i => catchMat (fun j => (p j).map) (fun k => (q k).map) L (s i))
      (c * t.price (m.here (gray β)) (m.here (gray α)) s) := by
  have k : z.corner (fun i => catchMat (fun j => (p j).map) (fun k => (q k).map) L (s i)) =
      (fun i => (spring q).tr ◆ z'.lift L ⍟ s i ◆ spring p) :=
    funext (fun i => (strikes z z' p q L (s i)).symm)
  have u := h.finite.cross (r.sound g)
  constructor
  · rw [k]
    exact (u.right (free_spring p)).left (free_spring q).tr
  · rw [← paid t h g]
    exact t.depth_compress u (z'.hb _) (z'.hc _) (z.hb _) (z.hc _)
      (free_spring q).tr (free_spring p) (free_wire p).bdd (free_wire q).tr.bdd
      (spring_wire p) (wire_spring q) (congrFun k.symm)

variable (T : r.Mono I)

/-- Combine primary and auxiliary budgets. -/
theorem yield_bound {z' : r.Circuit A' B'} (p : α → Plug z.x z'.x)
    (q : β → Plug z.y z'.y)
    {W l} (h : z.Rank W l) {L n} (k : z'.Rank L n)
    {d : I → Mat B A K} {v : I → ℝ} (hd : ∀ i, z.Rank (d i) (v i))
    {s : I → Mat (gray β : Shape J) (gray α) K} (g : ∀ i, m.OK (s i))
    (eq : ∀ i,
      catchMat (fun j => (p j).map) (fun j => (q j).map) L (s i) =
        d i + T.ink i • W) :
    l * t.price (root m) (root m) T.scalar ≤
      n * t.price (m.here (gray β)) (m.here (gray α)) s + ∑ i, v i * t.note i := by
  have b := (harvest (z:=z) p q t k g).add
    (Quote.sum (fun i => harvest_key t (hd i) i))
  apply Quote.collect h T
  convert b using 1
  funext i; simp [eq]

end Circuit

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
