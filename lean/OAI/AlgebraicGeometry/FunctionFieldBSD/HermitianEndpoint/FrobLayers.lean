module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Frob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PowLayers
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC

/-!
# Frobenius layers

After a Frobenius-type forward image, restriction back to a divisor is
filtered by the forward images of twisted restrictions. We will use
this both for panels and relative to the parameter.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

variable {X Y Z T : Scheme.{0}}

theorem isClosedEmbedding_over {f : X ⟶ Y} (hf : Topology.IsClosedEmbedding f)
    {i : Z ⟶ X} {j : T ⟶ Y} [IsClosedImmersion i] [IsClosedImmersion j] {g : Z ⟶ T}
    (w : g ≫ j = i ≫ f) : Topology.IsClosedEmbedding g := by
  apply j.isClosedEmbedding.of_comp_iff.mp
  change Topology.IsClosedEmbedding (g ≫ j)
  rw [w]
  exact hf.comp i.isClosedEmbedding

variable (X) (p : ℕ) [Fact p.Prime] (h : (p : Γ(X, ⊤)) = 0) (q : ℕ) (x : X.Raw) (m : ℕ)

lemma thickFrob_isClosedEmbedding :
    Topology.IsClosedEmbedding (X.thickFrob p h q x m) :=
  isClosedEmbedding_over Topology.IsClosedEmbedding.id (X.thickFrob_ι ..)

instance : IsAffineHom (X.thickFrob p h q x m) := by
  have : IsAffineHom (X.thickFrob p h q x m ≫ X.thickι x m) := by
    have : IsAffineHom (X.iterateFrobenius p h q) := by constructor; intro U h; exact h
    rw [thickFrob_ι]; infer_instance
  exact .of_comp _ (X.thickι x m)

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y Z T : Scheme.{0}} {x : X.Raw} {L : X.Line} {y : Y.Raw}
variable {f : X ⟶ Y} [IsAffineHom f] {i : Z ⟶ X} {j : T ⟶ Y}
variable {g : Z ⟶ T} {d e : ℕ} {M : X.Mod}

lemma PowFlat.fwd_layer_induction (h : M.PowFlat x d) (qc : M.QC) (hx : L.Reg x)
    (hf : Topology.IsClosedEmbedding f) (hi : i.IsHypersurface x)
    (hj : j.IsHypersurface y) (w : g ≫ j = i ≫ f)
    (he : f.rawMap y = x ^ e) (pos : 0 < e) (le : e ≤ d)
    (P : ℕ → T.Mod → Prop)
    (equiv : ∀ {n} {A B : T.Mod}, A.Equiv B → P n A → P n B)
    (ext : ∀ {a b} {A B C : T.Mod} {u : A.Hom B} {v : B.Hom C},
      ShortExact u v → P a A → P b C → P (a + b) B)
    (layer : ∀ k : ℕ, k < e →
      P 1 (((M.pb i).twist (i.lineMap L ^ (-(k:ℤ)))).fwd g)) :
    P e ((M.fwd f).pb j) := by
  let sq := IsPullback.of_hasPullback f j
  let a := Limits.pullback.fst f j
  let b := Limits.pullback.snd f j
  have ha : a.IsHypersurface (x ^ e) := (hj.pull sq.flip).congr he
  let l := sq.lift i g w.symm
  have := hj.closed
  have hl : l.IsHypersurface (a.rawMap x) := hi.factor (sq.lift_fst ..)
  have hb : Topology.IsClosedEmbedding b := Scheme.isClosedEmbedding_over hf sq.w.symm
  have hma := h.restrict le ha (M.isBC_unit a)
  apply equiv (pbFwd sq qc).symm
  apply hma.layer_induction pos (hx.pull a) hl (fun n N => P n (N.fwd b))
  · exact fun t => equiv (t.fwd b)
  · exact fun s => ext (s.fwd_closed hb)
  · intro k hk
    apply equiv (fwdComp ..).symm
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
      show l ≫ b = g from sq.lift_snd ..]
    apply equiv (((M.pbComp l a).twist _).fwd g)
    rw [show l ≫ a = i from sq.lift_fst ..]
    exact layer k hk

end OAI.NumberTheory.Transcendence.ModSh
