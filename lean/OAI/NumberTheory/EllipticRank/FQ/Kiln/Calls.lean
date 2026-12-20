module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Browse
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Many

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX
namespace Stamp

/-- Stamp presents zone through depth `d`. -/
structure Calls (s : Stamp a) (d : ℝˢ) (U : (C z).Zone a) : Prop where
  ready : s.Ready
  depth : s.depth ≤ d
  eq : s.batch.zone ready = U

variable {d : ℝˢ} {s : Stamp a} {U : (C z).Zone a}

theorem Calls.mono (h : s.Calls d U) {e} (l : d ≤ e) : s.Calls e U :=
  ⟨h.ready,h.depth.trans l,h.eq⟩

theorem Calls.valid (h : s.Calls d U) : s.Valid d :=
  Stamp.valid h.ready h.depth

@[internal] def map (s : Stamp a) (f : z.sig.Arr a b) := s.batch.sortI f
@[internal] def ker (s : Stamp a) (f : z.sig.Arr a b) := s.batch.sortK f
@[internal] def pair (s : Stamp a) (t : Stamp b) := (s.batch.pair t.batch).press

theorem Calls.map (h : s.Calls d U) (f : z.sig.Arr a b) :
    (s.map f).Calls (d+1) (U.image f) := by
  rw [Stamp.map, ← h.eq]
  refine ⟨Batch.Ready.sortI h.ready _,?_,Batch.zone_sortI ..⟩
  rw [Batch.depth_sortI]; exact add_le_add h.depth le_rfl

theorem Calls.ker (h : s.Calls d U) (f : z.sig.Arr a b) :
    (s.ker f).Calls (d+1) (U.ker f) := by
  rw [Stamp.ker, ← h.eq]
  refine ⟨Batch.Ready.sortK h.ready _,?_,Batch.zone_sortK ..⟩
  rw [Batch.depth_sortK]; exact add_le_add h.depth le_rfl

theorem Calls.pair (h : s.Calls d U) {t : Stamp b} {V} (k : t.Calls d V) :
    (s.pair t).Calls (d+1) (U.prod V) := by
  rw [Stamp.pair, ← h.eq, ← k.eq, ← Batch.zone_pair]
  refine ⟨(Batch.Ready.pair h.ready k.ready).press,?_,Batch.zone_press ..⟩
  rw [Batch.depth_press,Batch.depth_pair]
  exact add_le_add (max_le h.depth k.depth) le_rfl

variable {I : NSA.Obj.{0}} [z.G.Small I] {w : I → z.sig.Wire}

@[internal] def many (s : ∀ i, Stamp (w i)) : Stamp (pi w) :=
  (Batch.many fun i => (s i).batch).press

theorem calls_many {s : ∀ i, Stamp (w i)} {U : ∀ i, (C z).Zone (w i)}
    (hd : 0 ≤ d) (h : ∀ i, (s i).Calls d (U i)) (hw : Legal w) (hs : Legal s) :
    (many s).Calls (d+1) (Zone.pi U) := by
  rw [many, ← show (fun i => (s i).batch.zone (h i).ready) = U from funext fun i => (h i).eq,
    ← Batch.zone_many hw (by legal)]
  refine ⟨(Batch.many_ready hw (by legal) (fun i => (h i).ready)).press,?_,Batch.zone_press ..⟩
  rw [Batch.depth_press]
  exact add_le_add (Batch.depth_many hw (by legal) hd (fun i => (h i).depth)) le_rfl

theorem pad_calls : (pad a).Calls 0 ⊥ :=
  ⟨pad_ready _,depth_pad.le,Batch.zone_pad⟩

theorem present {P : NSA.Obj} [Testable P] {a : P → z.sig.Wire}
    {U : ∀ p, (C z).Zone (a p)} (ha : Legal a) (hu : Legal U) :
    ∃ (N : ℕ) (s : ∀ p, Stamp (a p)), Legal s ∧
      ∀ p, (s p).Calls (z.A * (N:ℝˢ)) (U p) := by
  obtain ⟨s,h,hs,rfl⟩ := present_stamp ha hu
  obtain ⟨N,k⟩ := Stamp.bound ha hs h
  exact ⟨N,s,hs,fun p => ⟨h p,k p,rfl⟩⟩

theorem legal_calls {P : NSA.Obj} {a : P → z.sig.Wire}
    {U : ∀ p, (C z).Zone (a p)} {s : ∀ p, Stamp (a p)} {d : P → ℝˢ}
    (ha : Legal a) (hs : Legal s) (h : ∀ p, (s p).Calls (d p) (U p)) : Legal U := by
  rw [← show (fun p => (s p).batch.zone (h p).ready) = U from funext fun p => (h p).eq]
  legal
