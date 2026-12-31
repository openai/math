module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Pair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vertical
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Same

/-! Moving butterflies between slots, including mixed costs. -/

@[expose] public noncomputable section

/-! Moving butterflies between slots and grids. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open DC Function

open Studio

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (K : Set D) {x a b z : D}

variable {F K}
namespace Box

variable {c d : D} {h : (F.slot K x).H 1} {s : F.slot K z}

abbrev Flies (g : Box x a b z) (h : (F.slot K x).H 1) (s : F.slot K z) : Prop :=
  (g.cross F K).Butterfly h s

lemma Flies.restrict {L} {g : Box x a b z} (k : g.Flies h s) (sub : K ⊆ L) :
    g.Flies ((F.res sub x).H 1 h) ((F.res sub z).f s) :=
  Cross.Butterfly.map k _ (F.res sub x) (F.res sub a) (F.res sub b) (F.res sub z)
    (F.res_up sub g.xa) (F.res_up sub g.xb) (F.res_up sub g.az) (F.res_up sub g.bz)

lemma Flies.extend {w} {g : Box x a b z} (k : g.Flies h s) (j : Box x c d w)
    (ha : a ≤ c) (hb : b ≤ d) (hz : z ≤ w) :
    j.Flies h ((F.up K hz).f s) := by
  have step := Cross.Butterfly.map k (j.cross F K)
    (DC.id _) (F.up K ha) (F.up K hb) (F.up K hz)
    (fun _ => by simp only [cross, F.up_up]; rfl)
    (fun _ => by simp only [cross, F.up_up]; rfl)
    (fun _ => by simp only [cross, F.up_up])
    (fun _ => by simp only [cross, F.up_up])
  simpa using step

lemma Flies.shift_criterion {G : Fabric R D} {u : F.A ⟶d G.A} (t : F.Goes G u)
    {g : Box x a b z} (k : g.Flies h s)
    (hinj : Injective ((t.map K x).H 1))
    (p : (g.cross G K).Pullback) :
    h = 0 ↔ (g.cross G K).Floats ((t.map K z).f s) := by
  have f := Cross.Butterfly.map k (g.cross G K)
    (t.map K x) (t.map K a) (t.map K b) (t.map K z)
    (t.map_up K g.xa) (t.map_up K g.xb) (t.map_up K g.az) (t.map_up K g.bz)
  rw [← p.deflection f, ← hinj.eq_iff, map_zero]

end Box
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

/-! Mixed cost comparison. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open DC Function

open Studio

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (K : Set D) {x a b z : D}

open REC Fabric.Op

namespace Box

variable {F K} {J : Type} {C : AddSubmonoid D} {r s : D}
  {f : Mat F J K r} {g : Mat F J K s}

lemma same_apply (strong : Strong C F K) (h : Same C f g) (i j : J)
    (p : x + r ≤ z) (q : x + s ≤ z) (u : F.slot K x) :
    ((f i j).map p).f u = ((g i j).map q).f u :=
  congrArg (fun M => ((M i j).map (show x + (z-x) ≤ z by simp)).f u)
    (h.strict strong (le_sub_iff_add_le'.mpr p) (le_sub_iff_add_le'.mpr q))

lemma Flies.double (strong : Strong C F K) (h : Same C f g) (i j : J)
    {S : Box x a b z} {m : (F.slot K x).H 1} {u : F.slot K z} (k : S.Flies m u)
    {x' a' b' z'} (T : Box x' a' b' z')
    (hx : x + s ≤ x') (ha : a + r ≤ a') (hb : b + s ≤ b') (hz : z + r ≤ z') :
    T.Flies (((g i j).map hx).H 1 m) (((f i j).map hz).f u) := by
  apply Cross.Butterfly.map k _ _ ((f i j).map ha) ((g i j).map hb)
  all_goals
    intro v
    simp only [cross, Fabric.Op.pre_apply, Fabric.Op.post_apply]
  all_goals exact same_apply strong h i j _ _ _

end Box

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
