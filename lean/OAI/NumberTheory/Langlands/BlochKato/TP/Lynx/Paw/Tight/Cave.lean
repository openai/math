module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Hollow
import OAI.NumberTheory.Langlands.BlochKato.Price.Coverage

/-!
# Reading coupon activations as arrow activations

For the two end sites of the thermal room. The same arithmetic object
can be used across both ends. The room stabilized the category and coupons
are untyped; this calculates the effect using corners.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
namespace Paw.Tight

open Price
open scoped Ac

variable {C : Ac.{0}} [Tensor C]
  {X : Type} {s : Set X} {D : Room k s} {x y : s}

structure Hatch (F : TFun C (D.toPre.venue x))
    (r : D.toPre.venue x) (Z : C) where
  send : Mor r (F Z)
  call : Mor (F Z) r
  retract : send ≫ₐ call = aid r

namespace Hatch

variable {F : TFun C (D.toPre.venue x)} {r : D.toPre.venue x} {Z : C}

lemma lift (h : Hatch F r Z) (full : F.Full) (a : (D.S x).R) :
    ∃ b : Mor Z Z, stamp (F.map b) = stamp h.send * (a * stamp h.call) := by
  let c : Mor (F Z) (F Z) := ⟨stamp h.send * (a * stamp h.call),
    show spot (F Z) * _ = _ by rw [← mul_assoc, spot_stamp],
    show _ * spot (F Z) = _ by rw [mul_assoc, mul_assoc, stamp_spot]⟩
  obtain ⟨b, hb⟩ := full c
  exact ⟨b, congrArg stamp hb⟩

def ofIso {Y : C} (e : IsoA (F Y) r)
    (i : Mor Y Z) (p : Mor Z Y) (ip : i ≫ₐ p = aid Y) :
    Hatch F r Z where
  send := e.inv ≫ₐ F.map i
  call := F.map p ≫ₐ e.hom
  retract := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc (F.map i), ← AF.map_seq, ip,
      AF.map_aid, Mor.aid_seq, e.inv_hom]

end Hatch

variable [Abel C] [Measured C] [QLinear C]
  {w : ℝ} {p : Paw C w D x y} (hp : p.Tight)
  {r : D.toPre.venue x} {s' : D.toPre.venue y}

include hp in
lemma common (r : D.toPre.venue x) (s' : D.toPre.venue y) :
    ∃ Z : C, Nonempty (Hatch p.A r Z) ∧ Nonempty (Hatch p.B s' Z.op) := by
  obtain ⟨Y, ⟨e⟩⟩ := hp.output.essSurj r
  obtain ⟨W, ⟨d⟩⟩ := hp.input.essSurj s'
  refine ⟨bip Y W.unop, ⟨.ofIso e bip.inl bip.fst (bip.inl_fst ..)⟩, ?_⟩
  let q : Mor (bip Y W.unop) W.unop := bip.snd
  let j : Mor W.unop (bip Y W.unop) := bip.inr
  exact ⟨.ofIso d q.op j.op (congrArg Mor.op (bip.inr_snd Y W.unop))⟩

include hp in
lemma as_arrow {Z : C} (b : Hatch p.A r Z) (a : Hatch p.B s' Z.op)
    (z : D.V) (fit : D.toPre.gate y x (spot s') (spot r) z = z) :
    ∃ f : Mor Z Z, p.m.val f = D.toPre.gate y x (stamp a.send) (stamp b.send) z ∧
      D.toPre.gate y x (stamp a.call) (stamp b.call) (p.m.val f) = z ∧
      (len C).rk f ^ w = D.h z := by
  obtain ⟨f, eq⟩ := hp.onto Z Z (D.toPre.gate y x (stamp a.send) (stamp b.send) z)
    (by rw [D.toPre.gate_mul p.m.ne, spot_stamp, spot_stamp])
  have inv : D.toPre.gate y x (stamp a.call) (stamp b.call) (p.m.val f) = z := by
    rw [eq, D.toPre.gate_mul p.m.ne, ← stamp_seq, ← stamp_seq, a.retract, b.retract]
    exact fit
  refine ⟨f, eq, inv, ?_⟩
  rw [← p.price f]
  apply le_antisymm
  · rw [eq]
    exact D.charge.h_gate_le ..
  · rw [← inv]
    exact D.charge.h_gate_le ..

include hp in
public theorem arrow {I U V : Type} [Fintype U] [Fintype V]
    (hw : 0 < w) {f g : D.V}
    {b : U → (D.S x).R} {a : V → (D.S y).R}
    {r : I × U × V → ℚ} {t : I → ℚ}
    (play : ∀ i, ofQ (t i) • f =
      ∑ u, ∑ v, ofQ (r (i, u, v)) • D.act x (b u) (D.act y (a v) g)) :
    ∃ (Z : C) (F G : Mor Z Z) (B : U → Mor Z Z) (A : V → Mor Z Z),
      (len C).rk F ^ w = D.h f ∧ (len C).rk G ^ w = D.h g ∧
      ∀ i, t i • F = ∑ u, ∑ v, r (i, u, v) • (B u * G * A v) := by
  classical
  obtain ⟨s', o', fit⟩ := D.toPre.gate_fit y x {f, g} id
  obtain ⟨Z, ⟨H⟩, ⟨L⟩⟩ := hp.common o' s'
  obtain ⟨F, eq, _, hF⟩ := hp.as_arrow H L f (fit f (by simp))
  obtain ⟨G, _, back, hG⟩ := hp.as_arrow H L g (fit g (by simp))
  choose B hB using fun u => H.lift hp.output.full (b u)
  have lt v : ∃ A : Mor Z Z,
      stamp (p.B.map A.op) = stamp L.send * (a v * stamp L.call) := by
    obtain ⟨c, hc⟩ := L.lift hp.input.full (a v)
    exact ⟨c.unop, hc⟩
  choose A hA using lt
  refine ⟨Z, F, G, B, A, hF, hG, fun i => p.inj hw Z Z ?_⟩
  rw [p.smul, eq, ← map_smul, play, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, p.smul]
  change _ • D.toPre.gate _ _ _ _
    (D.toPre.gate x y (b u) (a v) g) = _ • p.m.val (A v ≫ₐ G ≫ₐ B u)
  rw [p.m.around, hB, hA, D.toPre.gate_swap p.m.ne.symm, ← back,
    D.toPre.gate_mul p.m.ne (a v), D.toPre.gate_mul p.m.ne]

end Paw.Tight
end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
