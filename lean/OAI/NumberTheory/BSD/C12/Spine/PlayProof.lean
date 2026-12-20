module

public import OAI.NumberTheory.BSD.C12.Spine.Joint
public import OAI.NumberTheory.BSD.C12.Spine.Seed
public import OAI.NumberTheory.BSD.C07.Persist
public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.Central.Arith.TestTransfer
public import OAI.NumberTheory.BSD.C09.Mask.Upgrade
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C09.Vol.PlayerAPI
import OAI.NumberTheory.BSD.Central.Arith.Diag

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C12

open C09

private theorem link_after_trim
    {A B C : AC} [A.Tensor] [B.Tensor] [C.Tensor]
    {I : Type} {u : Ultrafilter I} (P : AC.Transport u (fun _ => A) B)
    (j : C.Strong B) (e : A.Strong C)
    (d : P.Accompanies (j.comp e) (fun _ => .id _))
    {G} (T : Kernel A G) (S : Kernel C G) (k : e.KLink T S) (w : ℝ) :
    ∃ y, ∃ (l : P.Link (fun _ => T.tape w) y) (r : j.Link (S.tape w) y), ∀ p,
      l.fiber.cut (fun _ => T.K w p) = r.fiber.cut (S.K w p) := by
  let r := j.root (S.tape w)
  refine ⟨_, d.link (fun _ => .id _) (r.comp (k.tape w)), r, fun p => ?_⟩
  exact (d.compat_link (fun _ => .id _) (r.comp (k.tape w))).fiber.relCut
    (fun _ => AddFun.Link.id_cut (T.K w p))
    ((k.K w p).trans (r.fiber.rel_cut _))

variable [RFClosed]

private theorem sound_of_good {S : ArithSys} {E : Geo} {G : PhaseGroup}
    {q : C07.Payload S E G} {T : Kernel S.A G} (h : T.Good q.r) (r : T.rho = 1) :
    T.Sound := ⟨r, _, _, _, h⟩

private theorem upgrade
    [Mask.Upgrade] [DiagTheory] [ArithSys.Build] [ArithSys.Pull] [C07.Persist]
    [AC.BarePlace.EvalGap] [AC.BarePlace.PullEvalGap]
    {S : ArithSys} [S.A.Dense] [S.A.Trimmed]
    {E : Geo} {G : PhaseGroup} {p : C07.Payload S E G}
    {T : Kernel S.A G} (h : T.Good p.r) (r : T.rho = 1) :
    ∃ (A : ArithSys) (q : C07.Payload A E G) (U : Kernel A.A G) (m : Tickets U),
      A.A.Dense ∧ A.A.Trimmed ∧ Nonempty (S.Ext A) ∧
      U.Good q.r ∧ U.rho = 1 ∧ U.cost = T.cost ∧ Nonempty (Silks U) ∧ m.Pressure := by
  obtain ⟨I, u, hu, step⟩ := Mask.Upgrade.upgrade
  obtain ⟨B, P, hP⟩ := ArithSys.exists_limit u (fun _ => S)
  -- Trimmed system; narrow diagonal to it
  let e := P.diagId.narrow
  obtain ⟨q, ⟨l⟩⟩ := C07.Persist.step p e
  -- Kernel before amplification
  let V := T.map e.F.toMap 1
  have g : V.Good q.r := by
    rw [l.r]
    exact h.map (e.persists_eMap _) zero_lt_one
  have s : V.rho = 1 := by rw [Kernel.map_rho, one_mul, r]
  have c : V.cost = T.cost := T.map_cost _
  have := sound_of_good h r
  have := sound_of_good g s
  obtain ⟨Q, hn, hr, mask⟩ := step P.F B.trimExt.F
    (fun y => ⟨y.trim, ⟨B.trimExt.F.root y.trim⟩⟩)
    (fun r => fun h => r.trim_clear _ h)
    T V c.symm
    (link_after_trim _ B.trimExt.F e.F P.diagIdAccompanies _ _ (e.F.kRoot T 1))
  let U := V.rten Q
  have hg : U.Good q.r := g.rten hn (by rw [hr]; exact zero_lt_one)
  have hc := hg.cost_eq g
  obtain ⟨silks, m, hm⟩ := mask U.rho hc
  exact ⟨B.trim, q, U, m, inferInstance, inferInstance, ⟨e⟩, hg,
    by rw [Kernel.rten_rho, hr, one_mul, s], hc.trans c, silks, hm⟩

public theorem play [Seed] [Deck.Rotation] [Mask.Upgrade] [DiagTheory]
    [ArithSys.Build] [ArithSys.Pull] [C07.Persist]
    [AC.BarePlace.EvalGap] [AC.BarePlace.PullEvalGap]
    [AC.TestsWith.Transfer] [Energy.Theorem] [WaveBudgetRule]
    [KernelCrossAPI] [PlayerAPI] :
    Play where
  step X ha h7 := by
    obtain ⟨S, G, _, _, ht, ⟨p⟩⟩ := h7
    obtain ⟨T, h, r, hc, hb, hcol⟩ := Seed.exists_kernel p
    -- get wave bounds first
    obtain ⟨K, hK, wb⟩ := Energy.Theorem.bound ha p.standard hc hb hcol
    have reg := WaveBudgetRule.regular_profile hc hb
    obtain ⟨A, q, U, m, hd, ht', ⟨e⟩, g, s, cost, ⟨silks⟩, pressure⟩ := upgrade h r
    rw [← cost] at wb reg
    have := sound_of_good g s
    have := g.rich
    obtain ⟨N, na, full⟩ := PlayerAPI.exists_full q.standard (q.deck q.r.isLawful) U m silks
      (fun w _ hp => ⟨g.good_K w hp, g.core_K _ _⟩)
      (fun w P _ => g.tr_K w P)
      pressure X.a X.pos K hK.le reg wb
    exact ⟨A, G, q, q.r.isLawful, ⟨U, m, N⟩, ht.map e, hd, ht', full, na⟩

end OAI.NumberTheory.BSD.C12
