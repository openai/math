module

public import OAI.NumberTheory.BSD.C07.Persistence.Packet.Link
public import OAI.NumberTheory.BSD.C07.Persistence.Packet.Fixed
import OAI.NumberTheory.BSD.C07.Persistence.Red
import OAI.NumberTheory.BSD.C03.Strong.Sat

/-!
# Transfer packet systems through slot links

Given `PacketCompat` (to be verified for strong extensions,
neutral amplification and their combination), transfer all geometric
axioms. For the price assumptions we require `PLink.Gain`.
The diagonal bound uses the pairing of the vertical and horizontal
functors; the latter needn't agree on the nose with the former.
The width-varying wall actions on restriction families, not just on slots,
transfer because we can test at one generic slot.

We also give reflection statements (scale 1).
-/

@[expose] public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.PlaceEnv.Map

section
variable {pr : Set Nat.Primes}
  {A A' : AC} [A.Tensor] [A'.Tensor] {V : PlaceEnv A pr} {V' : PlaceEnv A' pr}
  {M : V.Map V'} {R : RDiag A pr} {R' : RDiag A' pr}

theorem RLink.rel_dslotCut (l : M.RLink R R') (B w C) :
    (l.slot B w).fiber.relDCut (R.slotCut B w C) (R'.slotCut B w C) := by
  unfold BDiag.slotCut
  split
  · exact (l.res _ _).ker
  · exact (l.slot B w).fiber.rel_dbot

theorem RLink.rel_dageCut (l : M.RLink R R') (B w u) :
    (l.slot B w).fiber.relDCut (ageCut B (R.slotCut B w) u) (ageCut B (R'.slotCut B w) u) := by
  unfold ageCut
  split
  · exact l.rel_dslotCut ..
  · exact (l.slot B w).fiber.rel_dbot

end

variable {S T : ArithSys} {E : Geo} {M : (S.goodEnv E).Map (T.goodEnv E)}
  {c : ℝ}

structure PacketCompat (M : (S.goodEnv E).Map (T.goodEnv E)) (c : ℝ) : Prop where
  scales : M.F.G.Scales c
  degree : M.F.Degree c 0
  linear : M.F.G.Linear S.k.G.toScalars T.k.G.toScalars
  spot {F : Amb} [NumberField F] {p} (v : Spot F p) : M.F.BarePlaceLink (S.spot v) (T.spot v)
  horiz (C : ℚ) (hC : 0 < C) :
    ∃ (H : AddFun S.A.G T.A.G) (_ : M.F.G.Pairing M.F.G H)
      (l : H.Link (Horiz.Z S.coord C).fiber (Horiz.Z T.coord C).fiber),
      ∀ (g : Dyad) (d : ℝ), l.relDCut (Horiz.pkt S.coord E C g d) (Horiz.pkt T.coord E C g d)

theorem PacketCompat.compat (hc : M.PacketCompat c) :
    (S.relabel E).Compat M (T.relabel E) := by
  rintro _ _ _ _ _ ⟨F,_,_,v,rfl,h⟩
  exact ⟨_, S.branch v, T.branch v, hc.spot v, S.frobTest_spot h⟩

theorem PacketCompat.coCompat (hc : M.PacketCompat c) :
    (S.relabel E).CoCompat M (T.relabel E) := by
  rintro _ _ _ _ _ ⟨F,_,_,v,rfl,h⟩
  exact ⟨_, S.branch v, T.branch v, hc.spot v, T.frobTest_spot h⟩

namespace PLink

variable [RFClosed]
  {ι κ : Type} [Finite ι] [Finite κ]
  {X : PacketSys S E ι} {x : PacketSys T E ι}
  (l : M.PLink X x)
  {L : MarkAlg} {inc : Herm κ ℚ →+ Herm ι ℚ}
  {μ : MarkerAct L inc X.W} {μ' : MarkerAct L inc x.W}
  {A C : Herm ι ℚ} {f : X.W A ⟶ₒ X.W C} {f' : x.W A ⟶ₒ x.W C}
  {B : Box} {w : ℝ} {v : Col ι}
  {m : PktMode} {b K : ℝ}

abbrev test := M.gradeLink X.W x.W l.r

theorem walls : l.test.Walls X.D x.D :=
  fun p A C => M.rel_grade _ _ l.r (l.wall p A C)

theorem Mark.test {l : M.PLink X x} (hm : l.Mark μ μ') : l.test.Marks μ μ' :=
  fun a A C => M.rel_grade _ _ l.r (hm a A C)

theorem rel_iInf {α : Type} [Fintype α] (A B w) (v : α → Col ι) (g : α → Dyad) (d : α → ℝ) :
    ((l.r A).slot B w).fiber.relDCut
      (⨅ i, X.Y A B w (v i) (g i) (d i))
      (⨅ i, x.Y A B w (v i) (g i) (d i)) :=
  AddFun.Link.relDCut.iInf_fin fun _ => l.dpkt ..


theorem rel_cell {α : Type} [Fintype α] (A B w) (v : α → Col ι)
    (a : α → ℝ) (n : ℕ) (g : α → Dyad) :
    ((l.r A).slot B w).fiber.relDCut
      (pktCell a (fun i => X.Y A B w (v i)) n g)
      (pktCell a (fun i => x.Y A B w (v i)) n g) :=
  l.rel_iInf ..

include l

theorem vol (hc : M.PacketCompat c) (A) : (x.W A).vol = c * (X.W A).vol :=
  M.vol_rf hc.scales _ _ (l.r A)

theorem rho (hc : M.PacketCompat c) (A) : (x.R A).rho = c * (X.R A).rho := by
  rw [show (x.R A).rho = _ from (x.W A).rf_rho, l.vol hc, ← (X.W A).rf_rho]

/-! ### Transfer -/

theorem respects (hf : (l.r A).Rel (l.r C) f.rf f'.rf) (h : X.Respects f) :
    x.Respects f' :=
  fun B w v g d => (hf B w).map_le (l.pkt ..) (l.pkt ..) (h B w v g d)

theorem markValid (hc : M.PacketCompat c) (hm : l.Mark μ μ') (h : X.MarkValid μ) :
    x.MarkValid μ' where
  linear := hm.test.linear (hc.linear.comp (S.k.linear_rfG _ _)) (T.k.linear_rfG _ _) h.linear
  commutes := hm.test.commutes l.walls h.commutes
  cover := hm.test.cover h.cover
  respects a A C := l.respects (hm a A C) (h.respects a A C)


theorem complement (h : X.Complement A B w v) : x.Complement A B w v := by
  intro s hs j g C e
  obtain ⟨h,hp⟩ := h s hs j g C e
  refine ⟨((l.pkt ..).inf (l.wall _ C A B w).range).congr_eq
    ((l.r A).slot B w).fiber.rel_bot h, fun p t ht => ?_⟩
  exact ((((l.r A).slot B w).rel_spec p t (l.pkt ..)).inf
    ((l.wall _ C A).red p t B w).range).congr_eq
    (((l.r A).slot B w).red p t).rel_bot (hp p ht)

omit l in
theorem Gain.good {l : M.PLink X x} (hg : l.Gain c m)
    (hA : m.PD A) (hv : m.Column v) (B w g d) :
    (x.slot A B w).DGood (x.Y A B w v g d) := by
  have h := (hg.gain hA B w (fun _ : Unit => v) (fun _ => hv) (fun _ => g) (fun _ => d)).1
  rw [← (l.dpkt ..).eq]
  simpa using h

theorem base (hc : M.PacketCompat c) (h : X.Base m b) (hg : l.Gain c m) :
    x.Base m (c * b) where
  wall := {
    vol A := by rw [l.vol hc, h.vol, mul_assoc]
    cover ha hab A := l.walls.coverAt (h.wall.cover ha hab A) }
  triangle e := l.walls.triangle (h.triangle e)
  respects p A C := l.respects (l.wall p A C) (h.respects p A C)
  off hv A B w g d := (l.dpkt ..).congr_eq ((l.r A).slot B w).fiber.rel_dbot (h.off hv ..)
  neg A B w v g d := (l.dpkt ..).congr_eq (l.dpkt ..) (h.neg ..)
  packets hv := (h.packets hv).transfer hc.scales hc.compat (l.r _)
    (fun _ _ _ _ _ => l.dpkt ..) (fun B w i => hg.good hv.pd (hv.column i) B w)
  complement hA _ hv B w := l.complement (h.complement hA hv B w)
  mix e _ ha hd B w _ _ hn g g' _ _ h₁ h₂ :=
    ((l.dpkt ..).inf (l.dpkt ..)).le (l.dpkt ..) (h.mix e ha hd B w hn g g' h₁ h₂)

theorem valid (hc : M.PacketCompat c) (h : X.Valid m b K) (hg : l.Gain c m) :
    x.Valid m (c * b) K where
  toBase := l.base hc h.toBase hg
  nonneg := h.nonneg
  degree A B w := by
    rw [hg.mass, l.rho hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.degree A B w) hc.scales.nonneg
  grid {_} _ _ A v hv B n hn g hg' := by
    have r := l.rel_cell A B B.m v (fun i => (A.span ((v i).vec ℚ) : ℝ)) n g
    rw [r.len_of_scales hc.scales, mul_assoc, ← r.eq]
    apply le_trans (hg.gain hv.pd B B.m v hv.column g _).2
    exact mul_le_mul_of_nonneg_left (h.grid hv B hn g hg') hc.scales.nonneg
  diagonal {A} hA v hv B w C hC := by
    obtain ⟨_,P,k,hk⟩ := hc.horiz C hC
    exact (h.diagonal hA hv B w C hC).transfer hc.scales P _ k
      ((l.r A).rel_dageCut B w) (l.dpkt A B w v) hk

/-! ### Reflection -/

variable [M.F.G.Vol]

theorem reflect_respects (hf : (l.r A).Rel (l.r C) f.rf f'.rf) (h : x.Respects f') :
    X.Respects f :=
  fun B w v g d => ((hf B w).map_le_iff (l.pkt ..) (l.pkt ..)).mp (h B w v g d)

theorem reflect_markValid (hc : M.PacketCompat 1) (hm : l.Mark μ μ') (h : x.MarkValid μ') :
    X.MarkValid μ where
  linear := hm.test.symm.linear (T.k.linear_rfG _ _) (hc.linear.comp (S.k.linear_rfG _ _)) h.linear
  commutes := hm.test.symm.commutes l.walls.symm h.commutes
  cover := hm.test.symm.cover h.cover
  respects a A C := l.reflect_respects (hm a A C) (h.respects a A C)

variable [M.F.C.Faithful]

theorem reflect_complement (h : x.Complement A B w v) : X.Complement A B w v := by
  intro s hs j g C e
  obtain ⟨h,hp⟩ := h s hs j g C e
  refine ⟨(((l.pkt ..).inf (l.wall _ C A B w).range).eq_iff
    ((l.r A).slot B w).fiber.rel_bot).mp h, fun p t ht => ?_⟩
  exact (((((l.r A).slot B w).rel_spec p t (l.pkt ..)).inf
    ((l.wall _ C A).red p t B w).range).eq_iff
    (((l.r A).slot B w).red p t).rel_bot).mp (hp p ht)


theorem reflect_base (hc : M.PacketCompat 1) (h : x.Base m b)
    (good : ∀ A B w v g d, (X.slot A B w).DGood (X.Y A B w v g d)) :
    X.Base m b where
  wall := {
    vol A := by rw [← h.vol, l.vol hc, one_mul]
    cover ha hab A := l.walls.symm.coverAt (h.wall.cover ha hab A) }
  triangle e := l.walls.symm.triangle (h.triangle e)
  respects p A C := l.reflect_respects (l.wall p A C) (h.respects p A C)
  off hv A B w g d :=
    ((l.dpkt ..).eq_iff ((l.r A).slot B w).fiber.rel_dbot).mp (h.off hv ..)
  neg A B w v g d := ((l.dpkt ..).eq_iff (l.dpkt ..)).mp (h.neg ..)
  packets hv := (h.packets hv).reflect hc.coCompat (l.r _)
    (fun _ _ _ _ _ => l.dpkt ..) (fun _ _ _ _ _ => good ..)
  complement hA _ hv B w := l.reflect_complement (h.complement hA hv B w)
  mix e _ ha hd B w _ _ hn g g' _ _ h₁ h₂ :=
    (((l.dpkt ..).inf (l.dpkt ..)).le_iff (l.dpkt ..)).mp (h.mix e ha hd B w hn g g' h₁ h₂)

end PLink
end OAI.NumberTheory.BSD.PlaceEnv.Map
