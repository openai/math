module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PowLayers
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.ConnectedRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FrameDual
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact

/-!
# Vanishing helpers

* Sections of a bundle on a projective integral curve vanish after
  twisting by a line of sufficiently negative degree.
* Propagation through layers.
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {M : X.Mod}

public lemma VB.exists_vanish_of_degree {k : Type} [Field k] [IsIntegral X]
    (f : X ⟶ Sp k) [IsProjective f] (hd : Order.krullDim X ≤ 1)
    (h : M.VB) :
    ∃ c : ℤ, ∀ A : X.Line, A.degree f < c → Subsingleton (M.twist A).Sections := by
  have := IsProjective.isProper f
  obtain ⟨n, hv⟩ := h.exists_rank
  obtain ⟨L, hL⟩ := IsProjective.exists_isVeryAmple f
  obtain ⟨b, _, hb⟩ := h.dual.fp.exists_regular hL.polarized
  obtain ⟨d, _, hg⟩ := hL.polarized.regular_generated
  let K := L ^ (b + d)
  have g : (M.dual.twist K).Generated := hg h.dual.fp hb _ le_rfl
  refine ⟨- K.degree f, fun A hA => ⟨fun s t => ?_⟩⟩
  have : Subsingleton (K.toMod.twist A).Sections := by
    rw [← LineBundle.toMod_mul]
    apply LineBundle.subsingleton_sections (f := f) hd
    rw [LineBundle.degree_mul f hd]; omega
  ext x
  obtain ⟨q, hq⟩ := g.dual_frame_at hv x
  apply hq.1
  funext i
  exact congrArg (fun u => u x ())
    (Subsingleton.elim ((q i).twist A |>.sections s) ((q i).twist A |>.sections t))

namespace PowFlat

variable {L : X.Line} {s : X.Raw} {d : ℕ} {i : Y ⟶ X} {N : Y.Mod}

public lemma vanish_twist (h : M.PowFlat s d) (hs : L.Reg s)
    (hi : i.IsHypersurface s) (e : (M.pb i).Equiv N) (K : X.Line) (q : ℤ)
    (hv : ∀ a : ℕ, a < d →
      Subsingleton ((N.twist (i.lineMap (L ^ (-(a:ℤ)) * K))).H q)) :
    Subsingleton ((M.twist K).H q) := by
  have hu := (M.isBC_unit i).postcomp e.toHom (fun _ => (e _).bijective)
  have w := (h.twist K).tail_vanish hs hi (hu.twist K) (Nat.zero_le d)
    (q := q) (fun a _ ha => by
       simpa only [twist_twist, map_mul, map_zpow] using! hv a ha)
  rw [pow_zero, cutSub_one] at w
  let t := Sub.topEquiv (M.twist K)
  exact (t.toHom.bijective_H (fun x => (t x).bijective) q).surjective.subsingleton

public lemma acyclic_twist (h : M.PowFlat s d) (hs : L.Reg s)
    (hi : i.IsHypersurface s) (e : (M.pb i).Equiv N) (K : X.Line)
    (hv : ∀ a : ℕ, a < d →
      (N.twist (i.lineMap (L ^ (-(a:ℤ)) * K))).Acyclic) :
    (M.twist K).Acyclic :=
  fun q hq => h.vanish_twist hs hi e K q (fun a ha => hv a ha q hq)

public lemma sections_twist (h : M.PowFlat s d) (hs : L.Reg s)
    (hi : i.IsHypersurface s) (e : (M.pb i).Equiv N) (K : X.Line)
    (hv : ∀ a : ℕ, a < d →
      Subsingleton (N.twist (i.lineMap (L ^ (-(a:ℤ)) * K))).Sections) :
    Subsingleton (M.twist K).Sections := by
  apply (hZero _).toEquiv.subsingleton_congr.mpr
  exact h.vanish_twist hs hi e K 0 (fun a ha => (hZero _).toEquiv.subsingleton_congr.mp (hv a ha))

end PowFlat
end OAI.NumberTheory.Transcendence.ModSh
