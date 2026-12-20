module

public import OAI.NumberTheory.BSD.C14.Separate.Spans
public import OAI.NumberTheory.BSD.C07.Pair.Horiz
import OAI.NumberTheory.BSD.C14.Dual.BundleTensor
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.C14.Dual.TensorFlat
import OAI.NumberTheory.BSD.C14.Dual.Cylinder
import OAI.NumberTheory.BSD.Cat.Grid.Cyl
import OAI.NumberTheory.BSD.C03.Nary

/-!
# Copying probes

Pass the small-span hypothesis on a literal unary packet bundle
to an isomorphic copy with a neutral rank-one spectator.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {V Q K : A.Bundle}

def Copies {I : Type*} (V : A.Bundle) (pkt : I → V.DCut) (Q : A.Bundle) (p : I → Q.DCut) : Prop :=
  ∃ (K : A.Bundle) (e : Q ≅ᵦ V ⊗ᵦ K),
    K.Neutral ∧ K.rank = 1 ∧ ∀ i, e.fiber.hom.dmap (pkt i ⊗ᵈ ⊤) = p i

variable {I : Type*} {pkt : I → V.DCut} {p : I → Q.DCut}

namespace Copies

theorem rank (h : Copies V pkt Q p) : Q.rank = V.rank := by
  obtain ⟨K,e,_,hk,_⟩ := h
  rw [e.rank_eq, AC.Bundle.rank_tens, hk, mul_one]

theorem len_eq (h : Copies V pkt Q p) (i : I) : len (p i) = len (pkt i) := by
  obtain ⟨K,e,_,hk,g⟩ := h
  rw [← g, e.fiber.len_dmap, DCut.len_tens, DCut.len_top]
  exact (congrArg (len (pkt i) * ·) hk).trans (mul_one _)

theorem dgood (h : Copies V pkt Q p) {i : I} (hi : V.DGood (pkt i)) :
    Q.DGood (p i) := by
  obtain ⟨K,e,_,_,g⟩ := h
  rw [← g, e.dgood_dmap]
  exact hi.tens K.dgood_top

theorem fee (h : Copies V pkt Q p) {i : I} (hi : V.DGood (pkt i)) :
    Q.fee (p i) = V.fee (pkt i) := by
  obtain ⟨K,e,n,hk,g⟩ := h
  rw [← g, e.fee_dmap, V.fee_tens_top K hi, hk, n.1]
  simp

theorem reindex (h : Copies V pkt Q p) {J : Type*} (f : J → I) :
    Copies V (pkt ∘ f) Q (p ∘ f) := by
  obtain ⟨K,e,n,hk,g⟩ := h
  exact ⟨K,e,n,hk,fun i => g (f i)⟩

theorem iSup (h : Copies V pkt Q p) :
    Copies V (fun _ : Unit => ⨆ i, pkt i) Q (fun _ => ⨆ i, p i) := by
  obtain ⟨K,e,n,hk,g⟩ := h
  refine ⟨K,e,n,hk,fun _ => ?_⟩
  rw [DCut.iSup_tens]
  exact (map_iSup e.fiber.dmapIso _).trans (iSup_congr g)

theorem tens (h : Copies V pkt Q p) (B : A.Bundle) (u : I → B.DCut) :
    Copies (V ⊗ᵦ B) (fun i => pkt i ⊗ᵈ u i) (Q ⊗ᵦ B) (fun i => p i ⊗ᵈ u i) := by
  obtain ⟨K,e,n,hk,g⟩ := h
  refine ⟨K, (((e.tens (.refl B)).trans (V.assoc K B)).trans
    ((AC.Bundle.Iso.refl V).tens (K.braid B))).trans (V.assoc B K).symm, n, hk, fun i => ?_⟩
  simp [Iso.trans_hom, Hom.comp_dmap, Hom.dmap_tens, dmap_assoc_symm_tens, dmap_braid_tens, dmap_assoc_tens, g]

theorem source {V' : A.Bundle} {pkt' : I → V'.DCut}
    (h : Copies V pkt Q p) (f : V ≅ᵦ V')
    (hf : ∀ i, f.fiber.hom.dcomap (pkt i) = pkt' i) :
    Copies V' pkt' Q p := by
  obtain ⟨K,e,n,hk,g⟩ := h
  refine ⟨K, e.trans (f.tens (.refl _)), n,hk,fun i => ?_⟩
  rw [← hf i]
  simpa [Iso.trans_hom, Hom.comp_dmap, Hom.dmap_tens, -Hom.dmap_top] using g i

open RankCircuits RankCircuits.EC

/-- From a one-factor copy, remove the tensor wrapper. -/
theorem unary (C : A.Coord ⊤) (E : Geo) (d : ℚ) (g : I → Pt) (k : I → ℝ)
    (h : Copies (C07.horizObj C (fun _ : Fin 1 => d))
      (fun i => C07.horizPkt C E (fun _ : Fin 1 => d) 0 (g i) (k i)) Q p) :
    Copies (Horiz.Z C d) (fun i => Horiz.pkt C E d (g i) (k i)) Q p := by
  refine h.source (AC.Bundle.tensorOne (fun _ : Fin 1 => Horiz.Z C d)) (fun i => ?_)
  exact congrArg OrderDual.toDual (map_tensorOne_cyl
    (X := fun _ : Fin 1 => (Horiz.Z C d).fiber)
    (OrderDual.ofDual (Horiz.pkt C E d (g i) (k i))))

end Copies

namespace Separator

variable {w : Word A} {F : Frames w} {u : Param} {s : Separator u F.B}
  {m : ℕ} {x : u.Γ → V.DCut} {y : u.Γ → Q.DCut}

theorem Small.copy (a : s.Small m V x) (h : Copies V x Q y) :
    s.Small m Q y := by
  have c (b : Reg (Fin m)) :
      Copies (V ⊗ᵦ w.page (s.I ∪ b.bits)) (fun _ : Unit => s.screen V x b)
        (Q ⊗ᵦ w.page (s.I ∪ b.bits)) (fun _ => s.screen Q y b) :=
    (h.tens _ (s.shot b)).iSup
  constructor
  · intro b hb
    have g := (a.cheap b hb).1
    refine ⟨(c b).dgood (i := ()) g, ?_⟩
    rw [(c b).fee (i := ()) g, (c b).rank]
    exact (a.cheap b hb).2
  · intro b hb
    rw [(c b).len_eq (), (c b).rank]
    exact a.len b hb

end Separator
end OAI.NumberTheory.BSD.C14
