module

public import OAI.NumberTheory.BSD.C07.Spin.Action
public import OAI.NumberTheory.BSD.C07.Spin.Switch
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Patching

Given a gate, patch two motions by taking one where the gate
is one and the other where it is zero.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {C D : Stage} {E : Geo}


section
variable {X Y : C.Obj}

private theorem idem_prod {p : X ⟶ₒ X} (h : p ∘ₒ p = p) :
    p.prodMap p ∘ₒ p.prodMap p = p.prodMap p :=
  congrArg (fun f => f.prodMap f) h

private theorem switch_left (p : X ⟶ₒ X) (a b c d : X ⟶ₒ Y) :
    (switch p a b).prod (switch p c d) = switch p (a.prod c) (b.prod d) :=
  rfl

private theorem switch_right (p : X ⟶ₒ X) (a b c d : X ⟶ₒ Y) :
    (-switch p c d).desc (switch p a b) =
      switch (p.prodMap p) ((-c).desc a) ((-d).desc b) := by
  refine Hom.ext fun z => ?_
  change -(c (p z.1) + d (z.1 - p z.1)) + (a (p z.2) + b (z.2 - p z.2)) =
    (-c (p z.1) + a (p z.2)) + (-d (z.1 - p z.1) + b (z.2 - p z.2))
  rw [neg_add, add_add_add_comm]

variable {p : X ⟶ₒ X} {q : Y ⟶ₒ Y} {a b : X ⟶ₒ Y}

private theorem sq_left (ha : Sq p q a a) (hb : Sq p q b b) :
    Sq p (q.prodMap q) (a.prod b) (a.prod b) := by
  constructor
  exact congrArg₂ Hom.prod ha.w hb.w

private theorem sq_right (ha : Sq p q a a) (hb : Sq p q b b) :
    Sq (p.prodMap p) q ((-b).desc a) ((-b).desc a) := by
  apply Sq.of_apply
  intro z
  change q (-b z.1 + a z.2) = _
  rw [map_add, map_neg, ha.w_apply, hb.w_apply]
  rfl

end

variable {K : C.Scalars Kalg} {L : D.Scalars Kalg}

section

variable {V : ℚ → C.Obj} {v w : Voice V}

def patchVoice (g : ∀ d, V d ⟶ₒ V d) (v w : Voice V) : Voice V where
  op d d' s := switch (g d) (v.op d d' s) (w.op d d' s)

theorem valid_patchVoice [MarkAPI] {g : ∀ d, V d ⟶ₒ V d} {p i}
    (idem : ∀ d ∈ p, g d ∘ₒ g d = g d)
    (hv : v.Valid E K i p) (hw : w.Valid E K i p)
    (gv : v.Intertwines v E i p g) (gw : w.Intertwines w E i p g) :
    (patchVoice g v w).Valid E K i p where
  div := hv.div
  nonempty := hv.nonempty
  upper := hv.upper
  one ha := by dsimp [patchVoice]; rw [hv.one ha, hw.one ha, switch_both]
  add ha hb hs ht := by
    dsimp [patchVoice]
    rw [hv.add ha hb hs ht, hw.add ha hb hs ht, switch_add]
  smul ha hb r hs := by
    dsimp [patchVoice]
    rw [hv.smul ha hb r hs, hw.smul ha hb r hs]
    exact (switch_post ..).symm
  mul ha hb hc ht hs := by
    dsimp [patchVoice]
    rw [hv.mul ha hb hc ht hs, hw.mul ha hb hc ht hs,
      switch_comp (idem _ ha) (gv.sq ha hb hs) (gw.sq ha hb hs)]
  basic {a} ha := by
    have hb : a+2 ∈ p := hv.upper (le_add_of_nonneg_right zero_le_two) ha
    have hc : a+2+2 ∈ p := hv.upper (le_add_of_nonneg_right zero_le_two) hb
    dsimp [Voice.Pencil, patchVoice]
    rw [switch_left, switch_right]
    exact switch_short (idem _ ha) (idem_prod (idem _ hb))
      (sq_left (gv.sq ha hb Voice.basic_mem₁) (gv.sq ha hb Voice.basic_mem₂))
      (sq_left (gw.sq ha hb Voice.basic_mem₁) (gw.sq ha hb Voice.basic_mem₂))
      (sq_right (gv.sq hb hc Voice.basic_mem₁) (gv.sq hb hc Voice.basic_mem₂))
      (sq_right (gw.sq hb hc Voice.basic_mem₁) (gw.sq hb hc Voice.basic_mem₂))
      (hv.basic ha) (hw.basic ha)

end

namespace Motion

variable {F : AddFun C D}

def patch (B : Gate) (m n : Motion F) : Motion F where
  run p v := patchVoice (fun d => F.map (v.gate B d)) (m.run p v) (n.run p v)

variable {m n : Motion F} {p r : Set ℚ} {X : ℚ → ℚ → C.Obj} {u : GDuet X}

theorem run_patch_op (B) (m n : Motion F) (p) {V : ℚ → C.Obj} (v : GVoice V) (d d' s) :
    ((patch B m n).run p v).op d d' s =
      switch (F.map (v.gate B d)) ((m.run p v).op d d' s) ((n.run p v).op d d' s) :=
  rfl

theorem Valid.patch [MarkAPI] (hm : m.Valid E K L) (hn : n.Valid E K L) (B) :
    (patch B m n).Valid E K L := by
  apply Valid.of_voice
  · intro p X v hv
    exact valid_patchVoice (fun _ => (hm.maps hv).idem B)
      (hm.maps hv).voice (hn.maps hv).voice ((hm.maps hv).gate B) ((hn.maps hv).gate B)
  · intro p q V W v w s hv hw h f hf d hd d' hd' t ht
    exact (switch_sq ((hf.gate B hd).map F)
      ((hm.natural_shift hv hw h hf).voice.sq hd hd' ht)
      ((hn.natural_shift hv hw h hf).voice.sq hd hd' ht)).w

theorem Passenger.patch [C.Tensor] [D.Tensor] {H : AddFun C D} {pair : F.Pairing F H}
    (hm : m.Passenger E K pair) (hn : n.Passenger E K pair) (B) :
    (patch B m n).Passenger E K pair := by
  apply Passenger.of_voice
  intro p V v hv Y d hd d' hd' s hs
  rw [Voice.push_op, run_patch_op, run_patch_op, switch_map]
  exact (switch_sq ((hm hv Y).gate B hd)
    ((hm hv Y).voice.sq hd hd' hs)
    ((hn hv Y).voice.sq hd hd' hs)).w

theorem inter_first_patch_one {B} (h : ∀ d ∈ p, ∀ e ∈ r, u.gate B d e = (X d e).id) {j} :
    ((patch B m n).first p u).toDuet.Intertwines (m.first p u).toDuet E x j p r
      (fun d e => (F.obj (X d e)).id) where
  a he := by
    intro d hd d' _ s _
    rw [Hom.id_comp, Hom.comp_id, first_a, run_patch_op, GDuet.va_gate,
      h d hd _ he, F.map_id, switch_id, first_a]
  b _ := .refl

theorem inter_first_patch_zero {B} (h : ∀ d ∈ p, ∀ e ∈ r, u.gate B d e = 0) {j} :
    ((patch B m n).first p u).toDuet.Intertwines (n.first p u).toDuet E x j p r
      (fun d e => (F.obj (X d e)).id) where
  a he := by
    intro d hd d' _ s _
    rw [Hom.id_comp, Hom.comp_id, first_a, run_patch_op, GDuet.va_gate,
      h d hd _ he, F.map_zero, switch_zero, first_a]
  b _ := .refl

end Motion
end OAI.NumberTheory.BSD.Spin
