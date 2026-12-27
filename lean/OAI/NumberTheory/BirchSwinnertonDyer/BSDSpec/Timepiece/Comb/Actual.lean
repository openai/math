module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Same
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Build
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Masks

/-!
# Tests and mask addition on actual nets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Radial
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {X : C} {G : Grid (End X)} {I J : Type} [Fintype I]
variable {W : Weft G} {F : G.Frame I}
variable {e f g : Edge I} {r s t a b : ℝ}

namespace Weft

variable (W F)

lemma net_wr_rev (e : Edge I) (r a) :
    (W.net F).wr e.rev r a = onAxes e.emb ((W.slot (F.along e.emb) r).write true a) :=
  W.w_rev ..

lemma net_wr_rev_edge (e r a) :
    (W.net F).wr (edge e).rev r a = onAxes e ((W.slot (F.along e) r).write true a) := by
  rw [net_wr_rev, emb_edge]

lemma net_wr_map [Fintype J] (k : J ↪ I) (e : Edge J) (r a) :
    (W.net F).wr (e.map k) r a = onAxes k ((W.net (F.along k)).wr e r a) :=
  W.w_map ..

lemma net_wr_pair (P : G.Pair) (r a) :
    (W.net P).wr (edge (.refl _)) r a = (W.slot P r).write false a := by
  rw [net_wr_edge, LM.onAxes_refl]
  rfl

lemma net_wr_pair_rev (P : G.Pair) (r a) :
    (W.net P).wr (edge (.refl _)).rev r a = (W.slot P r).write true a := by
  rw [net_wr_rev_edge, LM.onAxes_refl]
  rfl

lemma transport_iff (h : Spans e f g) :
    (W.net F).Transport e f g r s t ↔
      Triangle (W.slot (F.along e.emb) r) (W.slot (F.along f.emb) s)
        (W.slot (F.along g.emb) t) := by
  rw [W.triangle_iff F h 0 0 0]
  exact Net.transport_iff h.away 0 0 0

lemma turns_iff (T : G.Frame Tri) (r) :
    W.Turns T r ↔ (W.net T).Transport (edge xy) (edge yz) (edge xz) r r r := by
  rw [W.transport_iff T spans_xyz, emb_edge, emb_edge, emb_edge]
  rfl

lemma turns_along (h : Spans e f g) :
    W.Turns (F.along h.emb) r ↔ (W.net F).Transport e f g r r r := by
  rw [W.turns_along_iff F h 0 0 0]
  symm
  exact Net.transport_iff h.away 0 0 0

lemma Transitive.net {W : Weft G} (ht : W.Transitive r) (F : G.Frame I) :
    (W.net F).Transitive r :=
  fun _ _ _ h => (W.turns_along F h).mp (ht _)

end Weft

variable {m : (Bool ↪ I) → ℝ → LM Bool (End X)}

/-- Mask addition under any operator respecting both restrictions. -/
lemma AddMask.factor (k : AddMask W F m) (h : Spans e f g) {x}
    (he : x * (W.net F).wr e r a = x)
    (hf : x * (W.net F).wr f s b = x) :
    x * onAxes g.emb (m g.emb (r + s)) =
      x * (onAxes e.emb (m e.emb r) + onAxes f.emb (m f.emb s)) := by
  have H := congrArg (onAxes h.emb) (k h.emb r s)
  simp only [map_mul, map_add, ← LM.onAxes_trans] at H
  rw [h.xy_emb, h.yz_emb, h.xz_emb, W.path_image] at H
  rw [← W.path_factor F he hf, mul_assoc x, mul_assoc x, H]

lemma AddMask.net (k : AddMask W F m) (h : Spans e f g) (r s a b) :
    let x := (W.net F).wr f s b * (W.net F).wr e r a
    x * onAxes g.emb (m g.emb (r + s)) =
      x * (onAxes e.emb (m e.emb r) + onAxes f.emb (m f.emb s)) :=
  k.factor h (a := a) (absorb_left _ ((W.net F).common ..)) ((W.net F).leaf h.away ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
