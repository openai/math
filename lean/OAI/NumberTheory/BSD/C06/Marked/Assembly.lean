module

public import OAI.NumberTheory.BSD.C06.Marked.Marking
public import OAI.NumberTheory.BSD.C06.Marked.Tests
public import OAI.NumberTheory.BSD.C06.Transfer.Spec
public import OAI.NumberTheory.BSD.C06.Symm.Packet
public import OAI.NumberTheory.BSD.C04.Packet.Grade
public import OAI.NumberTheory.BSD.C04.Packet.Ultra
public import OAI.NumberTheory.BSD.C04.Packet.Descent
public import OAI.NumberTheory.BSD.C04.RF.UI
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.Central.Arith.TestTransfer

import OAI.NumberTheory.BSD.C06.Marked.CameraModel
import OAI.NumberTheory.BSD.C06.Marked.Transport
import OAI.NumberTheory.BSD.C04.Wall.Compare
import OAI.NumberTheory.BSD.Central.Arith.Diag
import OAI.NumberTheory.BSD.C07.Persistence.Packet.Map
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Single
import OAI.NumberTheory.BSD.C04.Packet.Slice
import OAI.NumberTheory.BSD.C04.Herm.SliceGood

/-!
## First transfer

Obtain arbitrarily good marking candidates for the first block,
with split packet preservation.
-/

namespace OAI.NumberTheory.BSD.C06.Marked
open ShaFiniteness Stage Obj RankCircuits.EC Transfer

variable [RFClosed] {S : ArithSys} {E : Geo} {K : ℝ}

variable [PacketSys.Grading]

lemma grade {N : Stage} [N.Tensor] {P : Shape N} {M : P.S.Model (S.R E)}
    {d : P.S.Obj} {X : Paint P (front M d)}
    {k : N.Scalars Kalg} (hx : Light X k K)
    {l} (s : Frame M d l) (c : Fin l → ℝ)
    (hg : ∀ i, Good P (s.grade i) (c i)) (hs : s.Honest)
    (ι : Type) [Finite ι] :
    (PacketSys.pi fun i => (X.grade s i).system ι).Valid .full (M.obj d).vol K := by
  let f : (X.system ι).Flag (Fin l) :=
    ⟨c, fun i => (hg i).valid.sys ι, page s⟩
  refine PacketSys.Grading.grade (hx.valid ι) f
    ⟨fun _ => exhaust s _, square_wall s, fun i => (hg i).triangle ι, ?_⟩
  intro i A ha v hv b w
  dsimp only [f, page]
  rw [pull_bot, pull_top]
  have h := hx.stable s hs A (PktMode.pd_full.mpr ha) v (PktMode.column_full.mpr hv) b w
  exact ⟨h _, h _⟩

omit [PacketSys.Grading] in
lemma comparison : Camera.Comparison (S.R E) :=
  fun U V f hf A => U.rk_eq V f hf A

theorem split_approx [SlotAPI] [HasShape] [ViaFlags]
    (hs : S.Tests) (w : SymPacket S E K)
    {m : MarkAlg} (hm : m.Rich) (hy : C05.Ripe m) {n : ℕ} (hn : 2 ≤ n) :
    Approximates S E m K (split (Fin n)) := by
  intro ts ε hε
  obtain ⟨P, hp⟩ := HasShape.make S.A.N
  obtain ⟨a⟩ := get_camera P w hp
  obtain ⟨d, l, s, c, g, hd, hv, _, _, hg, hflag, hgraph, herr⟩ :=
    ViaFlags.approx hm hy (.of S.A.N S.k.N) hs.sep P hp a.M (a.good comparison) hn ts.toLeft hε
  obtain ⟨X, hx⟩ := a.lighting hd
  let Y := fun i => (X.grade s i).system (Fin n ⊕ Fin n)
  obtain ⟨r, hr⟩ := sum_cost (z := split (Fin n)) (M := m) Y g
  refine ⟨.pi Y, _, r, grade hx s c hg hflag _, hv, fun t ht => ?_⟩
  rw [hr]
  rcases t with t|p
  · refine le_trans ?_ (herr t (Finset.mem_toLeft.mpr ht)).le
    exact (Finset.sum_congr rfl (fun i _ => hx.law_cost s i (g i) t)).le
  · refine le_trans ?_ (mul_pos hε hv).le
    exact (Finset.sum_eq_zero (fun i _ => hx.packet_cost s i (g i) (hgraph i) p)).le

end OAI.NumberTheory.BSD.C06.Marked

/-!
## Upgrading approximations

Achieve any family of approximate marking problems in a common ultrapower.
-/

namespace OAI.NumberTheory.BSD.C06.Marked
open ShaFiniteness Stage Obj RankCircuits.EC

variable [RFClosed] {S T : ArithSys} {E : Geo} {M : MarkAlg} {K : ℝ}
  {α β : Type} [Finite α] [Finite β] {z : Zone α β}

/-! ### Normalization -/

lemma push_cost (X : PacketSys S E β) (r : Raw X M z)
    (f : (S.goodEnv E).Map (T.goodEnv E))
    (a : f.F.RFAction (S.goodEnv E) (T.goodEnv E))
    {c : ℝ} (hc : f.F.G.Scales c)
    (h : a.rf.Linear (S.kRF E) (T.kRF E)) :
    ∃ s : Raw (X.push f a) M z, ∀ t, cost (X.push f a) s t = c * cost X r t := by
  refine move_cost (X := fun _ : Unit => X) (Y := X.push f a)
    (fun _ => (a.rf.root _).transport)
    (fun b w A => ((a.droot (X.W A)).slot b w).fiber.transport)
    (fun g y => y = c * g ())
    (fun l => l.desingle.vol_of_scales (a.scales hc))
    (fun l => l.desingle.vol_of_scales hc)
    (fun b w => (a.sqG (.slot b w)).symm.transport) ?_
    (fun _ _ _ _ _ _ => rfl)
    (fun p A B => a.rf.root_map ((X.D p).run A B))
    (fun A d => h.rel_scalar (a.rf.root (X.W A)) d) (fun _ => r)
  intro b w A
  apply (a.sqG (.slot b w)).symm.transport_compat.mpr
  have := (a.compatG (a.rf.root (X.W A)) (.slot b w)).symm
  rw [a.dlink_root] at this
  exact this

lemma amp_cost (X : PacketSys S E β) (r : Raw X M z) (N : S.A.N.Obj) :
    ∃ s : Raw (X.amp N) M z, ∀ t, cost (X.amp N) s t = N.vol * cost X r t :=
  push_cost X r (S.pktAmp E N) (S.pktAmpAction E N) (S.pktAmp_compat E N).scales
    ((S.pktAmpAction E N).linear (S.k.C.tensRight_linear _))

lemma Approximates.normalized [SlotAPI] (h : Approximates S E M K z)
    (ts : Finset (Test M z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : PacketSys S E β) (r : Raw X M z), X.Valid .full 1 K ∧ ∀ t ∈ ts, cost X r t ≤ ε := by
  obtain ⟨X, c, r, hx, hc, hr⟩ := h ts hε
  let b := S.A.scaler c hc
  let N := b.V.nobj b.neutral_V
  have hv : N.vol = c⁻¹ := b.rank_V
  obtain ⟨s, hs⟩ := amp_cost X r N
  refine ⟨X.amp N, s, ?_, fun t ht => ?_⟩
  · simpa only [hv, inv_mul_cancel₀ hc.ne'] using hx.amp N
  rw [hs, hv, inv_mul_le_iff₀ hc, mul_comm]
  exact hr t ht

/-! ### Limit -/

open Filter Topology
variable {I : Type} {u : Ultrafilter I}
  (P : ArithSys.Transport u (fun _ => S) T)

lemma limit_cost
    {h : P.F.RFProps (fun _ => S.goodEnv E) (T.goodEnv E)}
    {X : I → PacketSys S E β} {Y : PacketSys T E β} (l : PacketSys.ULink h X Y)
    (r : ∀ i, Raw (X i) M z) :
    ∃ s : Raw Y M z, ∀ t, Tendsto (fun i => cost (X i) (r i) t) u (𝓝 (cost Y s t)) := by
  refine move_cost (X := X) (Y := Y) l.link (fun b w A => (l.slot A b w).fiber)
    (fun g x => Tendsto g u (𝓝 x)) ?_ ?_
    (fun b w => h.sqG (.slot b w)) (fun _ _ A => h.compatG (l.link A) _)
    (fun b w A => l.pkt A b w) l.wall
    (fun A c => (h.linear P.linear.C).rel_scalar (l.link A) c) r
  · intro _ _ l
    simpa only [Pi.one_apply, one_mul] using h.limit.tendsto_vol l
  intro _ _ l
  simpa only [Pi.one_apply, one_mul] using P.F.limit.tendsto_vol l

omit [RFClosed] in
lemma joint {J : Type} (Task : J → Type) :
    ∃ (I : Type) (u : Ultrafilter I) (ε : I → ℝ)
      (ts : ∀ j, I → Finset (Task j)), UFree u ∧ (∀ i, 0 < ε i) ∧ Tendsto ε u (𝓝 0) ∧
        ∀ j t, ∀ᶠ i in u, t ∈ ts j i := by
  classical
  let I := ℕ × (∀ j, Finset (Task j))
  let u : Ultrafilter I := .of atTop
  have hu : (u : Filter I) ≤ atTop := Ultrafilter.of_le _
  have ht : Tendsto Prod.fst (u : Filter I) atTop := by
    apply tendsto_atTop.2
    exact fun n => hu ((eventually_ge_atTop (n, fun _ => ∅)).mono fun _ h => h.1)
  refine ⟨I, u, fun i => 1 / ((i.1 : ℝ) + 1), fun j i => i.2 j, ⟨_, ht⟩, fun i => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht, ?_⟩
  intro j t
  let ts := Function.update (fun k => (∅ : Finset (Task k))) j {t}
  exact hu ((eventually_ge_atTop (0, ts)).mono fun _ h => h.2 j (by simp [ts]))

variable [SlotAPI] [RFUI] [PacketSys.ULAPI]

include P in
lemma achieve (h : Approximates S E M K z)
    {ε : I → ℝ} (pos : ∀ i, 0 < ε i) (zero : Tendsto ε u (𝓝 0))
    (ts : I → Finset (Test M z)) (hts : ∀ t, ∀ᶠ i in u, t ∈ ts i) :
    Achieved T E M K z := by
  choose X r hx hr using fun i => h.normalized (ts i) (pos i)
  have hp := RFUI.rfProps P.F (S.goodEnv E) (T.goodEnv E)
    (fun p => (P.place p.val).bare)
  obtain ⟨Y, ⟨l⟩⟩ :=
    PacketSys.exists_ulink_of_valid (S := fun _ => S) hp X (Eventually.of_forall hx)
  obtain ⟨s, hs⟩ := limit_cost P l r
  refine exact_of_zero (l.valid P.data (Eventually.of_forall hx)) s (fun t => ?_)
  exact le_antisymm (le_of_tendsto_of_tendsto (hs t) zero
    ((hts t).mono fun i ht => hr i t ht)) (cost_nonneg ..)

theorem upgrade [ArithSys.Build] {J : Type} {α β : J → Type}
    [∀ j, Finite (α j)] [∀ j, Finite (β j)]
    (z : ∀ j, Zone (α j) (β j))
    (h : ∀ j, Approximates S E M K (z j)) :
    ∃ T : ArithSys, Nonempty (S.Ext T) ∧ ∀ j, Achieved T E M K (z j) := by
  obtain ⟨I, u, ε, ts, _, pos, zero, hts⟩ := joint (fun j => Test M (z j))
  obtain ⟨T, P, _⟩ := ArithSys.exists_limit u (fun _ => S)
  exact ⟨T, ⟨P.diagId⟩, fun j => achieve P (h j) pos zero (ts j) (hts j)⟩

end OAI.NumberTheory.BSD.C06.Marked

/-! ## Final assembly -/

namespace OAI.NumberTheory.BSD.C06.Marked
open RankCircuits.EC

variable [RFClosed] {S : ArithSys} {E : Geo} {K : ℝ} {m : MarkAlg}

abbrev Ax (n : ℕ) := Fin (n+2)

lemma marked_of_ax (hk : 0 < K)
    (h : ∀ n, Achieved S E m K (whole (Ax n))) :
    Marked S E m := by
  refine ⟨K, hk, fun ι _ => ?_⟩
  obtain ⟨X, hx, μ, hμ⟩ := h (Nat.card ι)
  let e : ι ↪ Ax (Nat.card ι) :=
    (Finite.equivFin ι).toEmbedding.trans (Fin.castAddEmb 2)
  have hg := Herm.Slice.good_padI (R := ℚ) e
  refine ⟨X.slice (.padI e), ?_, _, (Sound.markValid (X := X) (m := μ) hμ).slice hg.toOk⟩
  simpa only [Rat.cast_one, mul_one] using hx.slice hg

lemma trim [PacketSys.Descent] [ArithSys.Pull]
    (h : Marked S E m) : Marked S.trim E m := by
  obtain ⟨K, hk, h⟩ := h
  refine ⟨K, hk, fun ι _ => ?_⟩
  obtain ⟨X, hx, μ, hμ⟩ := h ι
  obtain ⟨Y, hy, hy'⟩ := PacketSys.Descent.descend S.trimExt hx
  exact ⟨Y, hy, hy' hμ⟩

public theorem marking [SlotAPI] [PacketSys.Grading] [Transfer.HasShape] [Transfer.ViaFlags]
    [RFUI] [PacketSys.ULAPI] [ArithSys.Build] [PacketSys.Descent] [ArithSys.Pull]
    [AC.TestsWith.Transfer] [C06.Symm.API] [C06.Marked.Cross] :
    Marking where
  get S _ _ hs E rich m hm hy := by
    obtain ⟨K, hk, seed⟩ := rich
    obtain ⟨U, ⟨e⟩, ⟨w⟩⟩ := Symm.API.get S E K seed
    obtain ⟨V, ⟨f⟩, hv⟩ := upgrade (fun n => split (Ax n))
      (fun n => split_approx (hs.map e) w hm hy (Nat.le_add_left _ _))
    obtain ⟨T, ⟨g⟩, ht⟩ := upgrade (fun n => whole (Ax n))
      (fun n => Cross.move (hv n))
    exact ⟨T.trim, inferInstance, inferInstance, ⟨(g.comp (f.comp e)).narrow⟩,
      trim (marked_of_ax hk ht)⟩

end OAI.NumberTheory.BSD.C06.Marked
