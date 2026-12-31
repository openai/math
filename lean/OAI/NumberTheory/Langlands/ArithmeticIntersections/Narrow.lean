module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Narrowing bandwidth of tapes

No closure hypotheses needed. Slot kernels restrict. For tape kernels themselves see
also `NarrowKernel`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {L M : ℝ}

theorem Box.le_relax_relax {B C : Box L} (h : L ≤ M) :
    B.relax h ≤ C.relax h ↔ B ≤ C := Iff.rfl

theorem Box.exists_relax {B : Box L} {C : Box M} {h : L ≤ M} (le : C ≤ B.relax h) :
    ∃ D : Box L, C = D.relax h := by
  have k : C.band.len ≤ B.band.len := sub_le_sub le.1.2 le.1.1
  exact ⟨⟨⟨_, _, C.band.lt, k.trans B.band.len_le⟩,_, C.pos⟩, rfl⟩

theorem Cross.relax {B C : Box L} {p j a b} (c : Cross p j B C a b) (h : L ≤ M) :
    Cross p j (B.relax h) (C.relax h) a b where
  band := congrArg (fun I => I.relax h) c.band
  age := c.age
  le := c.le
  bound := c.bound

def FBand.relaxEmb (h : L ≤ M) : FBand L ↪ FBand M :=
  ⟨fun I => I.relax h, fun _ _ eq =>
    FBand.ext (congrArg (@FBand.lo M) eq) (congrArg (@FBand.hi M) eq)⟩

theorem FBand.Partition.relax {s : Finset (FBand L)} {a b} (ps : FBand.Partition s a b)
    (h : L ≤ M) : FBand.Partition (s.map (FBand.relaxEmb h)) a b where
  le := ps.le
  disjoint := by
    intro I hI J hJ ne
    obtain ⟨I,hi,rfl⟩ := Finset.mem_map.mp hI
    obtain ⟨J,hj,rfl⟩ := Finset.mem_map.mp hJ
    exact ps.disjoint hi hj (fun eq ↦ ne (congrArg _ eq))
  union_eq := by
    rw [← ps.union_eq]
    simp only [Finset.mem_map]
    ext
    simp only [Set.mem_iUnion, exists_prop, exists_exists_and_eq_and]
    rfl

namespace Tape

variable {R : Arith} {P : PrimePlaces R}

/-- Restrict a tape along a bandwidth comparison. -/
@[instance_reducible]
def narrow (t : Tape P M) (h : L ≤ M) : Tape P L where
  toTapeSource := t.toTapeSource
  uses := t.uses
  radT := t.radT
  S B := t.S (B.relax h)
  ev B := t.ev (B.relax h)
  res B C := t.res (B.relax h) (C.relax h)
  radS p B := t.radS p (B.relax h)
  cross p B C := t.cross p (B.relax h) (C.relax h)

variable {t : Tape P M}

theorem Laws.narrow (ht : t.Laws) (h : L ≤ M) (hL : 0 < L) : (t.narrow h).Laws where
  toValid := ht.toValid
  pos := hL
  short := h.trans ht.short
  sparse := ht.sparse
  rankS B := ht.rankS (B.relax h)
  res_self B := ht.res_self _
  res_res {B C D} w := ht.res_res (B := B.relax h) (C := C.relax h) (D := D.relax h) w
  ev_res {B C _} := ht.ev_res (B := B.relax h) (C := C.relax h)
  radT_self := ht.radT_self
  radT_trans := ht.radT_trans
  radT_comm := ht.radT_comm
  radS_self B := ht.radS_self (B.relax h)
  radS_trans B := ht.radS_trans (B.relax h)
  radS_comm B := ht.radS_comm (B.relax h)
  radS_res {_ B C _ _} := ht.radS_res (B := B.relax h) (C := C.relax h)
  radT_ev B := ht.radT_ev (B.relax h)
  twoPrime := ht.twoPrime
  sharp B := ht.sharp (B.relax h)
  lower B := ht.lower (B.relax h)
  price := ht.price.imp fun _ H B => H (B.relax h)
  period hh _ _ _ hp ps e e' hab := by
    have k := ht.period hh hp (ps.relax h) e e' hab
    rw [Finset.inf_map] at k
    exact k
  ev_cross hp c := ht.ev_cross hp (c.relax h)
  radS_cross hp hq c := ht.radS_cross hp hq (c.relax h)

theorem Valid.narrow (ht : t.Valid) (h : L ≤ M) (hL : 0 < L) : (t.narrow h).Valid :=
  ⟨ht.toLaws.narrow h hL, ht.places⟩

theorem Full.narrow (ht : t.Full) (h : L ≤ M) : (t.narrow h).Full :=
  fun B ↦ ht (B.relax h)

namespace Label

variable {G : Type}

/-- Restrict labels along a bandwidth comparison. -/
@[instance_reducible]
def narrow (l : t.Label G) (h : L ≤ M) : (t.narrow h).Label G where
  cell B := l.cell (B.relax h)

variable {l : t.Label G} [Group G] [MeasurableSpace G]

theorem LocalAt.narrow {p φ} (hl : l.LocalAt p φ) (h : L ≤ M) : (l.narrow h).LocalAt p φ where
  disjoint B := hl.disjoint (B.relax h)
  cross w _ _ _ e c := hl.cross w e (c.relax h)

variable [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem Valid.narrow (hl : l.Valid) (h : L ≤ M) : (l.narrow h).Valid where
  inter B := hl.inter (B.relax h)
  rank B := hl.rank (B.relax h)
  res {B C} w := hl.res (B := B.relax h) (C := C.relax h) w
  rad B := hl.rad (B.relax h)

theorem narrow_slotK (l : t.Label G) (h : L ≤ M) (B w f) :
    (l.narrow h).slotK B w f = l.slotK (B.relax h) w f := by
  unfold slotK
  apply congrArg greatest
  funext X
  apply propext
  constructor
  · intro k C le
    obtain ⟨D,rfl⟩ := Box.exists_relax le
    exact k D le
  · intro k C le
    exact k (C.relax h) le

theorem narrow_qdeg (l : t.Label G) (h : L ≤ M) (B w f) :
    (l.narrow h).qdeg B w f = l.qdeg (B.relax h) w f := by
  simp only [qdeg, narrow_slotK]
  rfl

theorem Regular.narrow {f} (r : l.Regular f) (h : L ≤ M) : (l.narrow h).Regular f := by
  intro B w
  rw [narrow_slotK]
  exact r _ _

theorem Separation.narrow (s : l.Separation) (h : L ≤ M) : (l.narrow h).Separation := by
  intro K U hK hU sub
  obtain ⟨δ,d,H⟩ := s K U hK hU sub
  refine ⟨δ,d, fun x hx le => ?_⟩
  obtain ⟨c,hc,H⟩ := H x hx le
  refine ⟨c,hc, fun B len => ?_⟩
  obtain ⟨f,hf⟩ := H (B.relax h) len
  exact ⟨f,hf.regular.narrow h,hf.lsc,hf.le,hf.upper,
    (l.narrow_qdeg h B 0 f).trans_le hf.cost⟩

theorem PrePhase.narrow {m} (hl : l.PrePhase m) (h : L ≤ M) (hL : 0 < L) :
    (l.narrow h).PrePhase m where
  tape := hl.tape.narrow h hL
  motion := hl.motion
  label := hl.label.narrow h
  separation := hl.separation.narrow h
  subset := hl.subset
  localAt hp := (hl.localAt hp).narrow h

theorem Phase.narrow {m} (hl : l.Phase m) (h : L ≤ M) (hL : 0 < L) : (l.narrow h).Phase m :=
  ⟨hl.toPrePhase.narrow h hL, hl.horizon⟩

end Label
end Tape
end OAI.NumberTheory.Langlands.ArithmeticIntersections
