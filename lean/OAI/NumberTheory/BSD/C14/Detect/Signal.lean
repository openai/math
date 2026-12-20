module

public import OAI.NumberTheory.BSD.C14.Separate.Spans
public import OAI.NumberTheory.BSD.C14.Cost.Link
public import OAI.NumberTheory.BSD.C14.Signed.Spec
public import OAI.NumberTheory.BSD.C14.Detect.Beacon
import OAI.NumberTheory.BSD.C14.Register.API

/-!
# From the signed-price estimate to a beacon

Realize all cuts in finite registers. Interpret the price estimate
after adjoining two spectators, ready for interpolation.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {u : Param} {w : Word A} {F : Frames w}
  {m : ℕ} (s : Separator u F.B) (b : Reg (Fin m))
  {Y V Z : A.Bundle} {I : Sites A}

private theorem spare (F : Frames w) (hp : 0 < Y.rank) (hn : Y.Neutral)
    (T : Sites A) : ∃ S, Disjoint S T ∧ Nonempty (F.Frame Y S) := by
  let R : Register A := ⟨Y,hn,hp⟩
  let i := T.sup Addr.index + 1
  refine ⟨{.slot R i}, Finset.disjoint_singleton_left.mpr ?_, ⟨F.slot R i⟩⟩
  intro h
  exact (Nat.lt_succ_self _).not_ge (Finset.le_sup (f := Addr.index) h)

private def shifter (z : u.Γ) : Gate :=
  s.y.subGate (fun a => (b a).val • z)

private theorem shifter_on (z : u.Γ) :
    (shifter s b z).On (↑(s.I ∪ b.bits : Finset ℕ)) :=
  Reg.subGate_on (fun _ h => Finset.mem_union_left _ (s.sub h))
    (fun _ _ h => congrArg (fun n : Fin m => n.val • z)
      (b.dep (fun _ a => h _ (Finset.mem_union_right _ a))))

private theorem shift_probe (d : Disjoint s.I b.bits) (z t : u.Γ) :
    F.B.gate (shifter s b z) (s.probed b t) = s.probed b (z+t) := by
  have hc (v : u.Γ) : s.y.Control (fun a => (b a).val • v) :=
    (Reg.control_reg (d.mono_left s.sub)).map (fun n : Fin m => n.val • v)
  rw [Separator.probed, shifter, ← s.translate_add (hc z) (hc t), Separator.probed]
  congr 1
  funext
  rw [Pi.add_apply, smul_add]

private theorem probed_zero : s.probed b 0 = s.X := by
  simpa only [Separator.probed, smul_zero] using! s.translate_zero

private theorem send_shot (t : u.Γ) :
    (F.page _).send (s.shot b t) = s.probed b t :=
  (F.page _).send_back (s.here_translate (fun _ _ h =>
    congrArg (fun n : Fin m => n.val • t) (b.dep h)))

private theorem detects (d : Disjoint s.I b.bits) (hd : s.Detects m) :
    ∃ t, (len s.X + 0.001) * (w.page (s.I ∪ b.bits)).rank ≤
      len (s.shot b 0 ⊔ s.shot b t) := by
  obtain ⟨t,h⟩ := hd b d
  refine ⟨t,?_⟩
  rw [mul_comm, ← le_inv_mul_iff₀ (F.page _).pos, ← (F.page _).len_send,
    (F.page _).send_sup, send_shot, send_shot, probed_zero]
  rw [Separator.probed]
  have e := len_val s.X (s.translate (fun a => (b a).val • t))
  rw [s.len_translate] at e
  linarith only [h,e]

private theorem cheap (f : F.Frame Y I)
    (sub : bits (s.I ∪ b.bits) ⊆ I)
    (hc : s.Cheap) (d : Disjoint s.I b.bits)
    (t : u.Γ) (x : Y.DCut) (hx : f.send x = s.probed b t) :
    Y.DGood x ∧ Y.fee x ≤ 3 * Y.rank := by
  obtain ⟨i,h⟩ := f.exists_handles (shifter_on s b (-t)) sub
  have hx' : (f.pre i).send x = s.X := by
    rw [f.pre_send, h.send, hx, shift_probe s b d, neg_add_cancel, probed_zero]
  rw [← (f.pre i).back_send x, hx']
  exact hc (f.pre i) ((bits_mono Finset.subset_union_left).trans sub)

variable {q : Purse F.B}

private theorem plus_price (sound : q.Sound) (f : F.Frame Z I)
    (block : Key u → Z.DCut)
    (bank : Blocks F.B.L (Key u)) (send : ∀ i, f.send (block i) = bank.block i)
    (d : Disjoint s.I b.bits) (e : Fin u.d → ℤ) (price : Signed.Price s q bank b e)
    (disj : Disjoint I (bits (s.I ∪ b.bits)))
    (k : ℤ) (hk : |(k : ℝ)| ≤ u.L) (z : u.Γ) :
    q.weigh (⨆ i, f.send (block i) ⊓ s.probed b (k • (∑ j, e j • i j) + z)) ≤
      u.X ^ (-1/32 : ℝ) := by
  have p0 := price k hk
  rw [Blocks.glue, ← sound.weigh_gate (shifter s b z)] at p0
  refine le_trans (le_of_eq (congrArg q.weigh ?_)) p0
  let φ := (F.B.gate (shifter s b z)).toOrderIso
  change _ = φ _
  rw [map_iSup]
  congr 1
  funext i
  rw [map_inf, ← send]
  have hz : φ (f.send (block i)) = _ :=
    (f.send_here _).gate_fix (shifter_on s b z) disj.symm
  rw [hz, add_comm _ z, ← shift_probe s b d]
  unfold Separator.probed
  have eq (t : u.Γ) : (fun a => (k * (b a).val) • t) =
      (fun a => (b a).val • (k • t)) := by
    funext
    rw [mul_comm, mul_smul, natCast_zsmul]
  rw [eq]

/-- Any signed price estimate with a good separator yields a beacon. -/
public theorem beacon (v : A.Place) (lift : F.Lifted v u.T q)
    (f : F.Frame Z I) (block : Key u → Z.DCut)
    (bank : Blocks F.B.L (Key u)) (send : ∀ i, f.send (block i) = bank.block i)
    (y_pos : 0 < Y.rank) (yn : Y.Neutral) (v_pos : 0 < V.rank) (vn : V.Neutral)
    (Q : u.Γ → V.DCut) (hc : s.Cheap) (hd : s.Detects m)
    (small : s.Small m V Q) (d : Disjoint s.I b.bits)
    (disj : Disjoint I (bits (s.I ∪ b.bits)))
    (e : Fin u.d → ℤ) (price : Signed.Price s q bank b e) :
    Nonempty (Beacon v u Z block (fun i => ∑ j, e j • i j) Y V Q) := by
  let J := s.I ∪ b.bits
  obtain ⟨SV,hv,⟨gV⟩⟩ := spare F v_pos vn (I ∪ bits J)
  rw [Finset.disjoint_union_right] at hv
  obtain ⟨SY,hy,⟨gY⟩⟩ := spare F y_pos yn (I ∪ (SV ∪ bits J))
  rw [Finset.disjoint_union_right] at hy
  have sep : Disjoint I (SY ∪ (SV ∪ bits J)) :=
    Finset.disjoint_union_right.mpr
      ⟨hy.1.symm, Finset.disjoint_union_right.mpr ⟨hv.1.symm,disj⟩⟩
  have ybits : Disjoint (bits J) SY :=
    (hy.2.mono_right Finset.subset_union_right).symm
  let g := gY.tens (gV.tens (F.page J) hv.2) hy.2
  have sub : bits J ⊆ SY ∪ (SV ∪ bits J) :=
    fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _ h)
  have packed (y : Y.DCut) (t : u.Γ) :
      g.send (y ⊗ᵈ (⊤ : V.DCut) ⊗ᵈ s.shot b t) =
      gY.send y ⊓ s.probed b t := by
    rw [gY.tens_send, gV.tens_send, gV.send_top, top_inf_eq, send_shot]
  have tagged (t : u.Γ) :
      g.send ((⊤ : Y.DCut) ⊗ᵈ (⊤ : V.DCut) ⊗ᵈ s.shot b t) =
      s.probed b t := by rw [packed, gY.send_top, top_inf_eq]

  refine ⟨{
    B := w.page J
    X := s.shot b
    theta := len s.X
    L := s.screen V Q b
    pos := (F.page J).pos
    neutral := (F.page J).neutral
    detects := detects s b d hd
    contains := fun t => le_iSup (fun t => Q t ⊗ᵈ s.shot b t) t
    small := small.len b d
    cheap := small.cheap b d
    shift := ?_
    cheapX := fun t => cheap s b g sub hc d t _ (tagged t)
    price := ?_
  }⟩
  · intro z
    obtain ⟨j,hj⟩ := g.exists_handles (shifter_on s b z) sub
    refine ⟨j.fiber.dmapIso.symm, j.fiber.len_dcomap, fun y t => ?_⟩
    apply g.send_injective
    rw [j.fiber.dmapIso_symm_apply, hj.send, packed, packed]
    rw [(F.B.gate _).embed.inf, shift_probe s b d,
      (gY.send_here _).gate_fix (shifter_on s b z) ybits]
  · intro k hk z
    rw [← lift.weigh_send (f.tens g sep), (f.tens g sep).send_iSup]
    refine le_trans (le_of_eq <| congrArg q.weigh ?_)
      (plus_price s b lift.sound f block bank send d e price disj k hk z)
    exact iSup_congr fun i => by rw [f.tens_send, tagged]

end OAI.NumberTheory.BSD.C14.Detect
