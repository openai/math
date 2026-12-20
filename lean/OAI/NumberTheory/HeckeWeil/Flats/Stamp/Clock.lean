module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Fuel
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Emit

/-!
# Gate count for signs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

namespace Engine

variable (E : Engine)

attribute [local oom_hint] Job.base_large bases baseD baseA baseN basedenom baseCoin cellWidth

@[local wire_rule] lemma info_wire (i) : Gates (E.info i) (E.Y ^ 4) :=
  E.oracle _ (by oom) (by oom)

@[local wire_rule] lemma cell_wire (s i) :
    Gates (fun p : _ × _ × _ => E.cellSign s i p.1 p.2.1 p.2.2) (E.Y ^ 4) :=
  E.oracle _ (by oom) (by oom)

attribute [local oom_hint]
  hw hb higher logX power cover mark mass

@[local wire_rule] lemma code_wire : Gates E.code (E.X * E.Y ^ 10) := by
  have payload_wire (a : E.M.A) :
      Gates (fun t : E.Tag => E.head a + E.payload t a) (E.X * E.Y ^ 7) := by
    unfold payload
    wire [info_wire]; oom
  have width_wire (a : E.M.A) :
      Gates (fun t : E.Tag => ⟨E.head a + E.payload t a, Nat.lt_succ_of_le (E.packed_le t a)⟩ :
        E.Tag → Fin (E.w + 1)) (E.X * E.Y ^ 8) := by
    exact (Cost.fin (fun t => Nat.lt_succ_of_le (E.packed_le t a)) (payload_wire a)).le (by oom)
  unfold code
  wire [width_wire]
  have exponent_bound : span (fun s : E.Tag => ∑ i, (E.info i (s i)).exponent.val.natAbs) ≤
      Nat.clog 2 (E.b + 1) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (peak_le fun s =>
      E.sum_le (fun i => Signed.bound (E.info i (s i)).exponent)))
  have lo_bound : span (fun s : E.Tag => ∑ i, (E.info i (s i)).lo.val) ≤
      Nat.clog 2 (E.b + 1) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (peak_le fun s =>
      E.sum_le (fun i => Fin.is_le (E.info i (s i)).lo)))
  have hi_bound : span (fun s : E.Tag => ∑ i, (E.info i (s i)).hi.val) ≤
      Nat.clog 2 (E.b + 1) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (peak_le fun s =>
      E.sum_le (fun i => Fin.is_le (E.info i (s i)).hi)))
  simp only [tally_eq, add_zero, zero_add, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  oom [exponent_bound, lo_bound, hi_bound, E.size]

@[local wire_rule] lemma output_wire (s) :
    Gates (fun p : _ × _ × _ => E.output s p.1 p.2.1 p.2.2) (E.X * E.Y ^ 16) := by
  unfold output slots
  have gather := Ribbon.gather_wire E.power E.hw (E.size.trans E.hw)
    (E.bases.trans E.cover) E.logX E.higher
  wire [gather, pins_wire]; oom

lemma sign_wire (s) :
    Gates (fun p : _ × _ × _ => E.form.sign s p.1 p.2.1 p.2.2) (E.X * E.Y ^ 40) := by
  simp only [form]
  have tags_wire : Gates E.tags 0 := Ribbon.static_wire rfl
  unfold emit checked keep Market.audible Market.Sees Market.tell Market.hear head
  wire [tags_wire]
  oom [fun i => show E.M.publicLen E.headLen i ≤ E.w from E.head_le i]

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
