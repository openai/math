module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PECDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Cuts
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Fraction
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shape
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.VMark

open Cones Sheet

/-- Interpretation laws for events on the various tails. -/
structure TailLattice {Λ : Type*} (s : Finset ℕ) (B : Box) (m : Pairing Λ)
    {L : Type*} [Lattice L] [Bot L]
    (full : HMat ℕ → L) (K : Event → HMat ℕ → L) : Prop where
  top {D : HMat ℕ} : D.PD s → K .top D = ⊥
  bot {D : HMat ℕ} : D.PD s → K .bot D = full D
  sup {e f : Event} {D} : e.Valid B m.s → f.Valid B m.s →
    D ∈ Event.tail (.sup e f) s B m →
    K (.sup e f) D = K e D ⊓ K f D
  inf {e f : Event} {D} : e.Valid B m.s → f.Valid B m.s →
    D ∈ Event.tail (.inf e f) s B m →
    K (.inf e f) D = K e D ⊔ K f D
  anti {e f : Event} {D : HMat ℕ} : e.Valid B m.s → f.Valid B m.s →
    e.Implies f → D.PD s → K f D ≤ K e D

section

variable {T : Tower} [T.CoreBridge] {h : Color} {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P] (v : VMark T h W P)
  (y z : Finset ℕ) (c : ℝ)

abbrev res (B A : Box) (w : ℝ) (D : HMat ℕ) : W.C.Arr :=
  (W.rf ((v.joint z).obj D)).res B A w

abbrev gres (B A : Box) (w : ℝ) (D : HMat ℕ) : W.G.Arr :=
  W.η.arr (v.res z B A w D)

structure EventCuts (m : Pairing (h.curve T.E).dyadic) : Prop where
  pec {B} {e : Event} : e.Valid B m.s → ∀ w,
    (v.slot z B w).PEC (e.tail (v.y ∪ z) B m) (v.eventKer z B w m e)
  lattice (B w) :
    TailLattice (y ∪ z) B m (v.slot z B w).gen.full (v.eventKer z B w m)
  dp {B} {e : Event} {A C : HMat ℕ} : e.Valid B m.s → A.DP y → C.DP z → ∀ w,
    v.eventKer z B w m e (A+C) = ((v.loom A C).net B w).event B m e
  rank {B} {e : Event} {D : HMat ℕ} : e.Valid B m.s → D.DP (y ∪ z) → ∀ w,
    ((v.eventQ z B w m e).obj D).rk =
      (c * ∏ i ∈ y ∪ z, D.diagonal i) *
      B.cell.integral (e.frac (fun i => cap (D.diagonal i) (D.diagonal (m.j i))))
  spec_dp {B} {e : Event} {A C : HMat ℕ} {p : Nat.Primes} {d : ℝ} :
    e.Valid B m.s → A.DP y → C.DP z → p ∈ P → 0 ≤ d → ∀ w,
    (v.slot z B w).spec (W.place p) d (v.eventKer z B w m e) (A+C) =
      ((v.loom A C).locNet B w p d).event B m e
  box {A B : Box} {D : HMat ℕ} : A ≤ B → D.PD (y ∪ z) → ∀ w,
    v.eventKer z B w m (Event.box A) D = (v.gres z B A w D).ker
  comap {A B : Box} {e : Event} {D : HMat ℕ} :
    e.Valid B m.s → A ≤ B → e.Valid A m.s → D.PD (y ∪ z) → ∀ w,
    (v.gres z B A w D).comap (v.eventKer z A w m e D) =
      v.eventKer z B w m (.inf e (Event.box A)) D
  map_dp {A B : Box} {e : Event} {D : HMat ℕ} :
    e.Valid B m.s → A ≤ B → e.Valid A m.s → D.DP (y ∪ z) → ∀ w,
    (v.gres z B A w D).map (v.eventKer z B w m e D) =
      v.eventKer z A w m e D

structure PECLaw : Prop where
  rf_dp {A C : HMat ℕ} : A.DP y → C.DP z →
    W.rf ((v.joint z).obj (A+C)) = (v.q.rf A).right (W.horiz T.E C)
  obj_dp {A C : HMat ℕ} : A.DP y → C.DP z → ∀ B w,
    (v.slot z B w).obj (A+C) = (v.loom A C).obj B w
  mult {A C : HMat ℕ} : A.DP y → C.DP z →
    (v.loom A C).mult = (c * ∏ i ∈ y, A.diagonal i) * ∏ i ∈ z, C.diagonal i
  loom {m : Pairing (h.curve T.E).dyadic} {A C : HMat ℕ} :
    A.DP y → C.DP z → m.Valid y z → m.Signed →
    (v.loom A C).Law P (.diag y z A C) m
  gres_hom {A B : Box} : A ≤ B → ∀ w,
    (v.slot z B w).gen.Hom (v.slot z A w).gen (v.gres z B A w)
  gres_epi {A B : Box} : A ≤ B → ∀ w D, (v.gres z B A w D).Epi
  rect {B} {r : Rect (h.curve T.E).dyadic} : r.Valid B (y.disjSum z) → ∀ w,
    (v.slot z B w).PEC (r.tail (y ∪ z)) (v.rectKer z B w r)
  rect_dp {B} {r : Rect (h.curve T.E).dyadic} {A C : HMat ℕ} :
    r.Valid B (y.disjSum z) → A.DP y → C.DP z → ∀ w,
    v.rectKer z B w r (A+C) = ((v.loom A C).net B w).anyRect r
  rect_spec_dp {B} {r : Rect (h.curve T.E).dyadic} {A C : HMat ℕ} {p : Nat.Primes} {d : ℝ} :
    r.Valid B (y.disjSum z) → A.DP y → C.DP z → p ∈ P → 0 ≤ d → ∀ w,
    (v.slot z B w).spec (W.place p) d (v.rectKer z B w r) (A+C) =
      ((v.loom A C).locNet B w p d).anyRect r
  events {m : Pairing (h.curve T.E).dyadic} : m.Valid y z → m.Signed → v.EventCuts y z c m

structure SpecPECLaw (p : Nat.Primes) (d : ℝ) : Prop where
  rect {B} {r : Rect (h.curve T.E).dyadic} : r.Valid B (y.disjSum z) → ∀ w,
    (v.slot z B w).SpecPEC (r.tail (y ∪ z)) (v.rectKer z B w r) (W.place p) d
  event {m : Pairing (h.curve T.E).dyadic} {B} {e : Event} :
    m.Valid y z → m.Signed → e.Valid B m.s → ∀ w,
    (v.slot z B w).SpecPEC (e.tail (v.y ∪ z) B m) (v.eventKer z B w m e) (W.place p) d
  lattice {m : Pairing (h.curve T.E).dyadic} : m.Valid y z → m.Signed → ∀ B w,
    TailLattice (y ∪ z) B m ((v.slot z B w).red (W.place p) d).full
      (fun e => (v.slot z B w).spec (W.place p) d (v.eventKer z B w m e))

variable {v y z c} {K : ℝ} {B : Box} {m : Pairing (h.curve T.E).dyadic}
  {e : Event} {D : HMat ℕ}

lemma Valid.eventSlot_dom (hv : v.Valid y c K) (z B w m e) :
    (v.eventSlot z B w m e).dom = e.tail (y ∪ z) B m := by
  rw [← hv.y_eq]; rfl

omit [T.CoreBridge] in
lemma Valid.event_mem (hv : v.Valid y c K) (hD : D ∈ e.tail (y ∪ z) B m) :
    D ∈ e.tail (v.y ∪ z) B m := by rwa [hv.y_eq]

omit [T.CoreBridge] in
lemma Valid.event_mem_dp (hv : v.Valid y c K) (hD : D.DP (y ∪ z))
    (hl : e.Legal B m D) :
    D ∈ e.tail (v.y ∪ z) B m :=
  hv.event_mem (hD.mem_dpHull hl)

lemma EventCuts.quotient (h : v.EventCuts y z c m) (he : e.Valid B m.s) (w) :
    (v.eventQ z B w m e).Fine :=
  (h.pec he w).quotient

end

class PECTheory : Prop where
  generic {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {h : Color} {v : VMark T h W P} {y z c K}
    (hv : v.Valid y c K) (good : ∀ p ∈ P, T.E.Good p) (room : Room h y z) :
    v.PECLaw y z c
  spec {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {h : Color} {v : VMark T h W P} {y z c K}
    (hv : v.Local y c K) (good : ∀ p ∈ P, T.E.Good p) (room : Room h y z)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) :
    v.SpecPECLaw y z p d

alias Valid.pec := PECTheory.generic
alias Local.spec_pec := PECTheory.spec

end OAI.NumberTheory.BSD.RADCOM.VMark
