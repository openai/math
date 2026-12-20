module

public import OAI.NumberTheory.BSD.C06.Symm.Packet
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.C04.RF.UI
public import OAI.NumberTheory.BSD.C04.Packet.Ultra
import OAI.NumberTheory.BSD.Central.Arith.Diag
import OAI.NumberTheory.BSD.C06.Symm.Family
import OAI.NumberTheory.BSD.C04.Packet.Pi
import OAI.NumberTheory.BSD.C04.Packet.Slice

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.RankCircuits.EC Filter

namespace OAI.NumberTheory.BSD.C06.Symm

section

private theorem thin (n : ℕ) {c : ℚ} (hc : 0 < c) :
    ∃ s : Herm.Slice (Fin n) (Fin (n+1)) ℚ, s.Good c := by
  let B : Herm (Fin 1) ℚ := .diag (fun _ => c)
  have hB : B.PD := by
    simpa [B, Herm.pd_iff, Matrix.posDef_diagonal_iff] using hc
  have hd : B.det = c := by simp [B, Herm.det_eq]
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  have hg := (Herm.Slice.good_blockInl hB (Herm.isDiag_diag _)).trans
    (Herm.Slice.good_reindex e)
  rw [hd, mul_one] at hg
  exact ⟨_, hg⟩

private theorem sum_placements (n : ℕ) {ι : Type} [Finite ι] [Fintype (Placement n ι)]
    (h : Nat.card ι ≤ n) :
    ∑ _i : Placement n ι, ((Nat.card (Equiv.Perm (Fin n)))⁻¹ : ℝ) = 1 := by
  have hp : (0 : ℝ) < Nat.card (Equiv.Perm (Fin n)) := Nat.cast_pos.mpr Nat.card_pos
  simp [← Nat.card_eq_fintype_card, placement_card h, hp.ne']

variable [RFClosed] {S : ArithSys} {E : Geo} {K : ℝ}

namespace Sum

variable {n : ℕ} (X : PacketSys S E (Fin n))

/-- The family built from a single packet system. -/
def family : Family S E where
  X ι _ := PacketSys.pi fun i : Placement n ι => X.slice (.padI (emb i))
  s := action X.W
  preserves := preserves X
  commutes := by
    apply commutes X.W X.D
    intro ι _ p A B
    rw [PacketSys.pi_D, WallAct.pi_run]
    refine congrArg Hom.piMap (funext fun i => ?_)
    exact X.D.slice_run (.padI (emb i)) p A B

theorem family_valid [SlotAPI]
    (hx : X.Valid .full ((Nat.card (Equiv.Perm (Fin n)))⁻¹ : ℝ) K)
    (ι : Type) [Finite ι] (hi : Nat.card ι ≤ n) :
    (family X).Valid K ι := by
  constructor
  · let := Fintype.ofFinite (Placement n ι)
    rw [← sum_placements n hi]
    refine PacketSys.Valid.pi hx.nonneg fun i => ?_
    simpa using hx.slice (Herm.Slice.good_padI (emb i))
  exact bijAt X.W hi

end Sum

theorem finite_family [SlotAPI]
    (seed : ∀ n, ∃ X : PacketSys S E (Fin n), X.Valid .full 1 K) (n : ℕ) :
    ∃ F : Family S E, ∀ (ι : Type) [Finite ι], Nat.card ι ≤ n → F.Valid K ι := by
  obtain ⟨Z, hz⟩ := seed (n+1)
  obtain ⟨s, hs⟩ := thin n
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.card_pos (α := Equiv.Perm (Fin n)))))
  exact ⟨Sum.family (Z.slice s), Sum.family_valid _ (by simpa using hz.slice hs)⟩

section Limit

variable {u : Ultrafilter ℕ} {T : ArithSys} {P : AC.Transport u (fun _ => S.A) T.A}
variable {h : P.RFProps (fun _ => S.goodEnv E) (T.goodEnv E)}
variable {F : ℕ → Family S E} {X : ∀ (ι : Type) [Finite ι], PacketSys T E ι}
variable (l : ∀ (ι : Type) [Finite ι], PacketSys.ULink h (fun n => (F n).X ι) (X ι))

def limit : Family T E where
  X := X
  s := Action.transport (fun i _ => (l i).link) (fun n => (F n).s)
  commutes := Action.transport_commutes _ _ _ (fun i _ => (l i).wall)
    (fun n => (F n).commutes)
  preserves := by
    intro i j _ _ f A A' hf B w v g d
    have r := Action.rel_map (fun k _ => (l k).link) (fun n => (F n).s) f hf
    have r' := (h.dlink_relHom ..).mp r (.slot B w)
    exact P.limit.le (r'.fiber.map ((l i).pkt A B w v g d))
      ((l j).pkt A' B w (v.pad f.e) g d)
      (Eventually.of_forall fun n => (F n).preserves f hf B w v g d)

theorem limit_valid [PacketSys.ULAPI] (e : ArithSys.TransportData (fun _ => S) T P)
    (ι : Type) [Finite ι] (hF : ∀ᶠ n in u, (F n).Valid K ι) :
    (limit l).Valid K ι :=
  ⟨(l ι).valid e (hF.mono fun _ hn => hn.1),
   Action.transport_bij _ _ h.limit (hF.mono fun _ hn => hn.2)⟩

theorem get_aux [SlotAPI] [PacketSys.ULAPI] (hu : (u : Filter ℕ) ≤ atTop)
    (h : P.RFProps (fun _ => S.goodEnv E) (T.goodEnv E))
    (e : ArithSys.TransportData (fun _ => S) T P)
    (seed : ∀ n, ∃ X : PacketSys S E (Fin n), X.Valid .full 1 K) :
    Nonempty (SymPacket T E K) := by
  choose G hg using finite_family seed
  have hf (ι : Type) [Finite ι] : ∀ᶠ n in u, (G n).Valid K ι :=
    ((eventually_ge_atTop (Nat.card ι)).mono fun n => hg n ι).filter_mono hu
  choose Y hY using fun (ι : Type) [Finite ι] =>
    PacketSys.exists_ulink_of_valid h _ ((hf ι).mono fun _ hn => hn.1)
  let k (ι : Type) [Finite ι] := (hY ι).some
  exact ⟨(limit k).sym (fun i _ => limit_valid k e i (hf i))⟩

end Limit
end

public theorem api [SlotAPI] [ArithSys.Build] [RFUI] [PacketSys.ULAPI] : API where
  get S E K seed := by
    let u : Ultrafilter ℕ := .of atTop
    have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have := UFree.of_nat hu
    obtain ⟨T, P, hP⟩ := ArithSys.exists_limit u (fun _ => S)
    refine ⟨T, ⟨P.diagId⟩, ?_⟩
    have h : P.F.RFProps (fun _ => S.goodEnv E) (T.goodEnv E) :=
      RFUI.rfProps _ _ _ fun p => (P.place p).bare
    exact get_aux hu h P.data seed

end OAI.NumberTheory.BSD.C06.Symm
