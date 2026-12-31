module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Taut

/-!
# Probe: witness for a unary modification

Comparing an original fabric F with a modified fabric G. We ask for

* an interleaving (`peek` from modified to original, `veil` opposite)
  charging a fee in either direction;
* a decoder at windows of the distinguished pin, an isomorphism
  with zero fee.

Note we do NOT ask here for an equation tying the decoder to the
interleaving. Such an equation will be used for computations, but is
not needed to make regularity and cohomological range arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {K L : Set D} {a b : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
structure Probe (F G : Fabric R D) (e : ℝ →+o D) (b : ℝ) where
  peek : Op G F ∅ (e b)
  veil : Op F G ∅ (e b)
  dec : Taut G F e
  enc : Taut F G e

namespace Probe

structure OK (p : Probe F G e b) : Prop where
  nonneg : 0 ≤ b
  veil_peek : p.veil.comp p.peek =
    (Op.id G ∅).pay (add_nonneg (map_nonneg e nonneg) (map_nonneg e nonneg))
  peek_veil : p.peek.comp p.veil =
    (Op.id F ∅).pay (add_nonneg (map_nonneg e nonneg) (map_nonneg e nonneg))
  enc_dec : p.enc.comp p.dec = Taut.id G e
  dec_enc : p.dec.comp p.enc = Taut.id F e

variable (p : Probe F G e b)

abbrev peekAt (K : Set D) := p.peek.cut (Set.empty_subset K)
abbrev veilAt (K : Set D) := p.veil.cut (Set.empty_subset K)

def symm : Probe G F e b := ⟨p.veil, p.peek, p.enc, p.dec⟩

@[simp] theorem peekAt_empty : p.peekAt ∅ = p.peek := Op.restrict_refl _ _
@[simp] theorem veilAt_empty : p.veilAt ∅ = p.veil := Op.restrict_refl _ _

/-- Decoder on an auxiliary slot. -/
abbrev decode (K : Set D) (a : ℝ) (ha : 0 ≤ a) (d : D) :=
  (p.dec.cut K a ha).diag d

abbrev encode (K : Set D) (a : ℝ) (ha : 0 ≤ a) (d : D) :=
  (p.enc.cut K a ha).diag d

theorem decode_up (K : Set D) (ha : 0 ≤ a) {d t : D} (h : d ≤ t) :
    (p.decode K a ha t).comp (G.up _ h) =
      (F.up _ h).comp (p.decode K a ha d) :=
  (p.dec.cut_naturality ha ha h (G.to_up _ h) (F.to_up _ h)).symm

namespace OK

variable {p} (s : p.OK)
include s

theorem nn : 0 ≤ e b := map_nonneg e s.nonneg

theorem symm : p.symm.OK := ⟨s.nonneg, s.peek_veil, s.veil_peek, s.dec_enc, s.enc_dec⟩

theorem vp (K : Set D) :
    (p.veilAt K).comp (p.peekAt K) =
      (Op.id G K).pay (add_nonneg s.nn s.nn) := by
  unfold veilAt peekAt
  rw [← Op.cut_comp, s.veil_peek, Op.cut, Op.restrict_pay, Op.restrict_id]

theorem pv (K : Set D) :
    (p.peekAt K).comp (p.veilAt K) =
      (Op.id F K).pay (add_nonneg s.nn s.nn) :=
  s.symm.vp K

theorem earn {d t : D} (h : d + e b ≤ t) : d ≤ t :=
  (le_add_of_nonneg_right s.nn).trans h

theorem vp_map (K : Set D) {d u t : D} (h : d + e b ≤ u) (k : u + e b ≤ t) :
    ((p.veilAt K).map k).comp ((p.peekAt K).map h) =
      G.up K ((s.earn h).trans (s.earn k)) := by
  rw [← Op.comp_map, s.vp, Op.pay_map, Op.id_map]

theorem pv_map (K : Set D) {d u t : D} (h : d + e b ≤ u) (k : u + e b ≤ t) :
    ((p.peekAt K).map k).comp ((p.veilAt K).map h) =
      F.up K ((s.earn h).trans (s.earn k)) :=
  s.symm.vp_map K h k

theorem vp_apply {d u t : D} (h : d + e b ≤ u) (k : u + e b ≤ t) (z : G.slot K d) :
    ((p.veilAt K).map k).f (((p.peekAt K).map h).f z) =
      (G.up K ((s.earn h).trans (s.earn k))).f z :=
  congrArg (fun f => Hom.f f z) (s.vp_map K h k)

theorem pv_apply {d u t : D} (h : d + e b ≤ u) (k : u + e b ≤ t) (z : F.slot K d) :
    ((p.peekAt K).map k).f (((p.veilAt K).map h).f z) =
      (F.up K ((s.earn h).trans (s.earn k))).f z :=
  congrArg (fun f => Hom.f f z) (s.pv_map K h k)

theorem peekAt_inj (h : G.Monic K (e b)) (d : D) :
    Injective ((p.peekAt K).map (le_refl (d + e b))).f := by
  intro x y ee
  apply h.inj_add d
  apply h.inj_add
  rw [up_up, up_up, ← s.vp_apply le_rfl le_rfl, ← s.vp_apply le_rfl le_rfl, ee]

theorem peek_inj (d : D) : Injective (p.peek.map (le_refl (d + e b))).f := by
  rw [← p.peekAt_empty]
  exact s.peekAt_inj (G.monic_empty s.nn) d

theorem enc_dec_cut (K : Set D) (ha : 0 ≤ a) (d : D) :
    (p.encode K a ha d).comp (p.decode K a ha d) = DC.id _ := by
  unfold encode decode
  rw [← Taut.comp_diag, s.enc_dec, Taut.id_cut, Op.id_diag]

theorem dec_enc_cut (K : Set D) (ha : 0 ≤ a) (d : D) :
    (p.decode K a ha d).comp (p.encode K a ha d) = DC.id _ :=
  s.symm.enc_dec_cut K ha d

theorem decode_bij (K : Set D) (ha : 0 ≤ a) (d : D) :
    Bijective (p.decode K a ha d).f := by
  have h : LeftInverse (p.encode K a ha d).f (p.decode K a ha d).f :=
    fun x => congrArg (fun f => Hom.f f x) (s.enc_dec_cut K ha d)
  exact ⟨h.injective, fun y => ⟨_, congrArg (fun f => Hom.f f y) (s.dec_enc_cut K ha d)⟩⟩

end OK

end Probe

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
