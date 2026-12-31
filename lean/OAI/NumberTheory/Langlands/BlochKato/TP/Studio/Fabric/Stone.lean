module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Finite pin descent for Stone sections

Direct proof using the finite decoder window (no inverse limits).
For an open slot, sections in the modified world embed into the
original sections at raised pin by the peek operator. The criterion
for being in the image is exactly dying in the sections of a single
larger window under an explicit map. This gives the Stone property
and an upper bound for length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC Function

/-! ### A Stone criterion -/

section

variable {E : Point} {X Y Z : DC E.R}

private theorem cycles_stone (f : X ⟶d Y) (g : Y ⟶d Z)
    (hf : Injective f.f) (h : Exact f.f g.f)
    (i : ℤ) (hy : E.Stone (Y.cycles i)) (hz : E.Stone (Z.cycles i)) :
    E.Stone (X.cycles i) := by
  apply hy.sub (E.equivar_linearMap (f.cycles i))
    (fun _ _ q => Subtype.ext (hf (congrArg Subtype.val q)))
  have hk : Set.range ⇑(f.cycles i) = (g.cycles i).ker := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (h.apply_apply_eq_zero x)
    · intro e
      obtain ⟨x, hx⟩ := (h y).mp (congrArg Subtype.val e)
      have : x ∈ X.cycles i := by
        constructor
        · change X.p i x = x
          exact hf (by rw [← f.p_f, hx, y.2.1])
        · exact hf (by rw [← f.d_f, hx, y.2.2, map_zero])
      exact ⟨⟨x, this⟩, Subtype.ext hx⟩
  rw [hk]
  exact hy.ker hz _

end

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {E : Point} {F G : Fabric E.R D} {e : ℝ →+o D}
  {b : ℝ} {K : Set D} {p : Probe F G e b}

namespace Probe.OK

variable (s : p.OK)
include s

theorem cycles_stone_probe (hf : F.Monic K (e b)) (hg : G.Monic K (e b))
    (i : ℤ) (d : D)
    (h : E.Stone ((F.slot K (d + e b)).cycles i))
    (w : E.Stone ((F.slot (insert (e (b + b)) K) (d + e b + e b)).cycles i)) :
    E.Stone ((G.slot K d).cycles i) := by
  let u := d + e b
  let t := u + e b
  let c := e (b + b)
  let v := (p.veilAt K).map (le_refl (u + e b))
  have hv : Injective v.f := s.symm.peekAt_inj hf _
  have hp := s.peekAt_inj hg d
  have hb := add_nonneg s.nonneg s.nonneg
  have hc : 0 ≤ c := map_nonneg e hb
  have hd : d + c = t := by simp [c, t, u, add_assoc]
  apply cycles_stone _ ((p.decode K _ hb t).comp ((G.cut K c t).comp v)) hp _ i h w
  intro y
  constructor
  · intro hy
    have hk : (G.cut K c t).f (v.f y) = 0 := (s.decode_bij K hb _).1
      (hy.trans (map_zero _).symm)
    obtain ⟨x, hx⟩ := (G.exact_cut K hc _ _).mp hk
    refine ⟨(G.up K (sub_le_iff_le_add.mpr hd.ge)).f x, hv ?_⟩
    unfold v
    rw [s.vp_apply, up_up, hx]
  · rintro ⟨x, rfl⟩
    simp only [Hom.comp_f, LinearMap.comp_apply, v, s.vp_apply]
    rw [cut, G.res_up]
    rw [(G.guard_mem (Set.mem_insert ..) hc).zero _ hd.le, map_zero]

theorem cycles_length_le (hg : G.Monic K (e b)) (i : ℤ) (d : D) :
    E.length ((G.slot K d).cycles i) ≤ E.length ((F.slot K (d + e b)).cycles i) :=
  E.length_le_of_injective (((p.peekAt K).map le_rfl).cycles i)
    (fun _ _ h => Subtype.ext (s.peekAt_inj hg _ (congrArg Subtype.val h)))

omit s in
private def wc (F : Fabric E.R D) (d : D) :
    F.W d ≃ₗ[E.R] (F.slot ∅ d).cycles 0 :=
  let f := F.rf ∅ d
  let h := F.rf_empty_bij d
  let u : ((F.w d).cx.cycles 0) ≃ₗ[E.R] (F.slot ∅ d).cycles 0 := {
    (f.cycles 0) with
    invFun := (f.inv h).cycles _
    left_inv := fun _ => Subtype.ext (f.inv_f_f h _)
    right_inv := fun _ => Subtype.ext (f.f_inv_f h _)
  }
  (F.Wcycles d).trans u

theorem W_stone (d : D)
    (h : E.Stone (F.W (d + e b)))
    (w : E.Stone ((F.slot {e (b + b)} (d + e b + e b)).cycles 0)) :
    E.Stone (G.W d) := by
  have hf := h.of_bijective (E.equivar_linearMap (wc F _).symm.toLinearMap)
    (wc F _).symm.bijective
  have hg := s.cycles_stone_probe (F.monic_empty s.nn) (G.monic_empty s.nn) 0 d hf
    (by rw [show insert (e (b + b)) (∅ : Set D) = {e (b + b)} by simp]; exact w)
  exact hg.of_bijective (E.equivar_linearMap (wc G _).toLinearMap) (wc G _).bijective

theorem W_length_le (d : D) :
    E.length (G.W d) ≤ E.length (F.W (d + e b)) := by
  rw [E.length_equiv (wc G _), E.length_equiv (wc F _)]
  exact s.cycles_length_le (G.monic_empty s.nn) 0 d

end Probe.OK

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
