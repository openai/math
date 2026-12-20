module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Run
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Exposure
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Lens
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomGood
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.UPRep
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomAPI
import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Canvas
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Zone
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Unspool

/-!
# Concrete shots

The board of a `Run` is the source of a core table. At each index we
have an `Exposed` embedding relative to configuration shift, with
range (after composing with table) exactly the zone cut. These rules
are tensorial and respect desk isomorphisms. Every shot is neutral by
the zone dev estimate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Exposure
open Sheet Diag Filter Topology

variable [UPTheory] {W V D : Coh} [W.Here] [V.Here] [D.Here]
    {U : Ultrafilter ℕ} {J : Joint U W V} {L : Joint NW.ul V D}
    {K : Joint (NW.total U) W D}
    {ν : Coh.Limit.Flatten Prod.mk (fun _ => W) (fun _ => J) L K}
    {δ : J.Const} {o : Outer δ.toStrong L}
open OAI.NumberTheory.HeckeWeil.AR
variable {G : QGroup} {a : ℕ} {r : Room W G a} {d : Desk} {q : d.I → Cfg G NW}

/-- Table downstairs and termwise. -/
structure Mount (r : Room W G a) (d : Desk) (X : r.limit.N.Ob)
    (f : r.limit.N.Arr) (x : NW → W.N.Ob) (j : NW → W.N.Arr) : Prop where
  pos : d.P.base.PosDef
  table (i) : d.Table (r.kit i) (x i) (j i)
  rep : UP.RepOb x X
  repArr : UP.RepArr j f

/-- Termwise exposures. -/
structure Lit (r : Room W G a) (d : Desk) (q : d.I → Cfg G NW)
    (x : NW → W.N.Ob) (j : NW → W.N.Arr)
    (g : NW × ℕ → W.G.Arr) (A : NW × ℕ → W.C.Ob) : Prop where
  exposed (ij) : Exposed (r.zShift d q ij) (A ij) (x ij.1) (g ij)
  range (ij) : (W.νη.arr (j ij.1) ⊚ g ij).im = r.zCut d q ij

variable (ν o)

def Shot (r : Room W G a) (d : Desk) (q : d.I → Cfg G NW)
    (e : o.g.Link) (f : r.limit.N.Arr) (B : D.C.Ob) (P : Pack δ.toStrong L) : Prop :=
  ∃ x j g A, Mount r d e.src f x j ∧ Lit r d q x j g A ∧ Run ν o e x g A B ∧
    ((∀ i, (q i).IsH) → P.tgt = B ∧ Dive ν o e x g A P)

variable {ν o}
variable {e : o.g.Link} {x : NW → W.N.Ob} {P : Pack δ.toStrong L}
    {g : NW × ℕ → W.G.Arr} {A : NW × ℕ → W.C.Ob} {B : D.C.Ob}
    {f : r.limit.N.Arr} {j : NW → W.N.Arr} {X : r.limit.N.Ob}


variable [r.Good]

theorem Mount.limit (m : Mount r d X f x j) : d.Table r.limit X f where
  on := m.repArr.on m.rep (r.rep_desk _) (.of_forall fun i => (m.table i).on)
  mono := by
    rw [← m.repArr.eq]
    exact UP.arr_mono m.repArr.fits (.of_forall fun i => (m.table i).mono)
  im := m.repArr.im.eq_of_eq (r.rep_core _) (.of_forall fun i => (m.table i).im)

theorem Shot.table (h : Shot ν o r d q e f B P) : d.Table r.limit e.src f :=
  let ⟨_,_,_,_,m,_⟩ := h
  m.limit

omit [r.Good] in
theorem Shot.form (h : Shot ν o r d q e f B P) : D.Form B e.tgt :=
  let ⟨_,_,_,_,_,_,rn,_⟩ := h
  ⟨rn.bundle.1, rn.bundle.2⟩

omit [r.Good] in
theorem Shot.pack_tgt (h : Shot ν o r d q e f B P) (hq : ∀ i, (q i).IsH) :
    P.tgt = B :=
  let ⟨_,_,_,_,_,_,_,k⟩ := h
  (k hq).1

theorem Shot.retag {d' : Desk} (w : d.Iso d') {q : d'.I → Cfg G NW}
    (h : Shot ν o r d (fun i => q (w.anc i)) e f B P) :
    Shot ν o r d' q e (w.retag r.limit ⊚ f) B P := by
  obtain ⟨x,j,g,A,m,l,rn,k⟩ := h
  refine ⟨x, fun i => w.retag (r.kit i) ⊚ j i, g, A, ?_, ?_, rn, fun hq => k fun _ => hq _⟩
  · exact ⟨w.pos_iff.mp m.pos, fun i => (m.table i).retag w, m.rep,
      (r.rep_desk_retag w).comp m.repArr⟩
  · constructor
    · intro ij
      rw [Room.zShift, r.shift_iso w m.pos]
      exact l.exposed ij
    · intro ij
      have := (m.table ij.1).on
      rwₒ [Room.zCut, r.zone_iso w, W.νη.arr_compT, Arr.comp_assoc, Arr.im_comp, l.range]
      rfl

omit [UPTheory] in
theorem range_mul {f f' : W.N.Arr} {g g' : W.G.Arr}
    (h : g.tgt = W.νη.ob f.src) (h' : g'.tgt = W.νη.ob f'.src) :
    (W.νη.arr (f*f') ⊚ (g*g')).im = (W.νη.arr f ⊚ g).im * (W.νη.arr f' ⊚ g').im := by
  rwₒ [W.νη.arr_mul, ← Arr.comp_mul_comp, Arr.im_mul]

theorem Shot.mul {d₁ d₂ : Desk} (w : Desk.Sum d₁ d₂ d)
    {e' : o.g.Link} {f' : r.limit.N.Arr} {B' P'}
    (a₁ : Shot ν o r d₁ (fun i => q (w.left.anc i)) e f B P)
    (a₂ : Shot ν o r d₂ (fun i => q (w.right.anc i)) e' f' B' P') :
    Shot ν o r d q (e*e') (f*f') (B*B') (P*P') := by
  obtain ⟨x,j,g,A,m,l,rn,k⟩ := a₁
  obtain ⟨x',j',g',A',m',l',rn',k'⟩ := a₂
  refine ⟨x*x', j*j', g*g', A*A', ⟨w.pinSum.base_posDef m.pos m'.pos,
    fun i => (m.table i).mul (m'.table i) w, m.rep.mul m'.rep, m.repArr.mul m'.repArr⟩,
    ⟨?_,?_⟩, rn.mul rn', ?_⟩
  · intro ij
    rw [Room.zShift, r.shift_sum w m.pos m'.pos]
    exact (l.exposed ij).mul (l'.exposed ij)
  · intro ij
    rw [Pi.mul_apply, Pi.mul_apply, range_mul, l.range, l'.range, Room.zCut, Room.zCut, Room.zCut,
      r.zone_sum w]
    · rfl
    · rw [(m.table _).on.src]; exact (l.exposed _).on.tgt
    · rw [(m'.table _).on.src]; exact (l'.exposed _).on.tgt
  · intro hq
    obtain ⟨rfl,b⟩ := k fun _ => hq _
    obtain ⟨rfl,b'⟩ := k' fun _ => hq _
    exact ⟨rfl,b.mul b'⟩

namespace Lit

variable (l : Lit r d q x j g A) (m : Mount r d X f x j)
include l m

omit [r.Good] in
theorem inside (ij) :
    Exposed (r.zShift d q ij) (A ij) (d.board (r.kit ij.1)) (W.νη.arr (j ij.1) ⊚ g ij) :=
  (l.exposed _).enlarge (m.table _).on (m.table _).mono

omit [r.Good] in
theorem rk_eq (ij) : (W.η.ob (A ij)).rk = len (r.zCut d q ij) := by
  rw [← (l.inside m ij).on.src, ← l.range]
  exact (l.inside m ij).mono.len_eq.symm

variable [r.Seq] (U : Ultrafilter ℕ) [FreeUl U]

theorem rk :
    Tendsto (fun ij => (W.η.ob (A ij)).rk) (NW.total U) (𝓝 X.rk) := by
  rw [← m.limit.len_core]
  exact (r.zLen U d q).congr fun ij => (l.rk_eq m ij).symm

omit [r.Good] in
theorem rk_H (hq : ∀ i, (q i).IsH) (i) :
    Tendsto (fun j => (W.η.ob (A (i,j))).rk) U (𝓝 (x i).rk) := by
  rw [← (m.table i).len_core]
  exact (r.zLen_H U d hq i).congr fun j => (l.rk_eq m _).symm

omit [r.Good] in
theorem dev :
    Tendsto (fun ij => (W.slope (A ij)).dev 0) (NW.total U) (𝓝 0) := by
  refine (r.zDev U d m.pos q (y := fun _ => 1) UP.fits_one).congr fun ij => ?_
  rw [(l.inside m ij).slope, l.range, Room.zDeg, W.νη.ob_one, Ob.full_one, mul_one, mul_one]
  rfl

theorem adm : Coh.Adm (NW.total U) (fun _ => W) A :=
  adm_dev (l.rk m U) (l.dev m U) fun ij => (l.exposed ij).bundle

end Lit

omit [r.Good] in
theorem Shot.neutral [r.Seq] [FreeUl U] (h : Shot ν o r d q e f B P) :
    D.Neutral B :=
  let ⟨_,_,_,_,m,l,rn,_⟩ := h
  rn.neutral (l.dev m U)

end OAI.NumberTheory.BSD.RADCOM.C10.Exposure
