module
public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Climb
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Spans
import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-! # Horizontal layers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain

open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh} [W.Core] {Λ R : Type} [AddCommGroup Λ] {p : Param} {H : Hz W p Λ}

section
variable {K : R → W.G.Back.Cut}
variable {O : W.G.Back.Ob} (h : H.Good) (hK : ∀ r, K r ≤ O.full) (atSite : R → Sites p Λ)
include h hK

theorem layer_spans (t e) :
    Spans (layer H K atSite t e)
      (fun P => ∀ r x, 0 ≤ x → (∑ i, x i) ≤ e → P (K r * H.rect (t + atSite r) x)) := by
  refine (Spans.sSup ?_).iff fun P _ => ?_
  · refine ⟨(O * W.H H.E).full, ?_⟩
    rintro _ ⟨r,x,_,_,rfl⟩
    exact Cut.mul_le_full (hK r) (h.le _ x)
  · exact ⟨fun f r x hx hx' => f _ ⟨r,x,hx,hx',rfl⟩, by
      rintro f _ ⟨r,x,hx,hx',rfl⟩; exact f r x hx hx'⟩

theorem layer_le (t e) : layer H K atSite t e ≤ (O * W.H H.E).full :=
  (layer_spans h hK atSite t e).le (fun r x _ _ => Cut.mul_le_full (hK r) (h.le _ x))

theorem layer_mono (t) : Monotone (layer H K atSite t) := by
  intro e e' le
  exact (layer_spans h hK atSite t e).le (fun r x hx hx' =>
    (layer_spans h hK atSite t e').gens r x hx (hx'.trans le))

end

variable [BackAPI] [AddCommGroup R] [Fintype R]

/-- The layer fraction. -/
def beta (L : Lodge W R) (H : Hz W p Λ) (atSite : R →+ Sites p Λ) (e : ℝ) : ℝ :=
  len (layer H L.K atSite 0 e) / W.r L.U

variable {L : Lodge W R} {a : R →+ Sites p Λ} {v : W.Place}

theorem K_le (lg : L.Good v) (r) : L.K r ≤ (W.H (L.pkt * L.sep)).full :=
  (lg.regular_K r).le

namespace Site
variable (site : Site L H a) (lg : L.Good v)
include site lg

omit [W.Core] [BackAPI] [Fintype R] lg in
theorem U_eq : L.U = L.pkt * L.sep * H.E := by rw [site.matchE]; rfl

theorem layer_bdd (t e) : layer H L.K a t e ≤ (W.H L.U).full := by
  rw [site.U_eq, W.H_mul]
  exact layer_le site.toGood (K_le lg) a t e

theorem contains (r) {e} (he : baseD p ≤ e) : L.I r ≤ layer H L.K a (a r) e := by
  refine Finset.sup_le fun σ _ => ?_
  rw [site.sector, show a σ = a r + a (σ-r) by rw [map_sub, add_sub_cancel]]
  refine (layer_spans site.toGood (K_le lg) a _ _).gens _ _ ?_ ?_
  · exact fun _ => (grain_pos p (A_pos p)).le
  · simpa only [capD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, baseD, nsmul_eq_mul]
      using he

omit [BackAPI] in
theorem len_layer (t e) : len (layer H L.K a t e) = W.r L.U * beta L H a e := by
  rw [site.same t, beta, mul_div_cancel₀ _ lg.register_U.pos.ne']

theorem beta_mem (e) : beta L H a e ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg ?_ lg.register_U.pos.le, (div_le_one lg.register_U.pos).mpr ?_⟩
  · simpa using len_mono (bot_le : ⊥ ≤ layer H L.K a 0 e)
  · simpa using len_mono (site.layer_bdd lg 0 e)

theorem beta_le {e} (he : e ≤ gate p) : beta L H a e ≤ L.theta + 1 / p.L ^ 5 := by
  rw [beta, div_le_iff₀ lg.register_U.pos, mul_comm]
  exact (len_mono (layer_mono site.toGood (K_le lg) a 0 he)).trans site.rank

end Site
end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
