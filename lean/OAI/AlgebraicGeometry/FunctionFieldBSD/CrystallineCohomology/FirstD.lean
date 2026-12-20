module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.First
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dlog
/-!
# Logarithmic derivative of a small point
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.AGp.TanBasis

open DualNumber

variable {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
  {G : AGp (Sp K)} {ι : Type} (b : G.TanBasis ι)
  {s : K →+* R} {t : K →+* S}

/-- Coordinate logarithmic derivative. -/
def cLog (s : K →+* R) (δ : Derivation ℤ R R) (h : δ.Fixed (Sp.pt s)) :
    G.atPt s →+ (ι → R) :=
  (b.coord s).toLinearMap.toAddMonoidHom.comp (G.dlogD _ δ h)

private lemma reindexMap {α : (Sp K).pt R} {β γ : (Sp K).pt S}
    (φ : R →+* S) (h : α.map φ = β) (h' : α.map φ = γ)
    (e : β = γ) (x : G.pt α) :
    G.ptReindex e (G.map φ h x) = G.map φ h' x := by
  cases e
  exact G.ptReindex_rfl _

private lemma thickEdge (s : K →+* R) (φ : R →+* R[ε])
    (h : (Sp.pt s).map φ = thick (Sp.pt s))
    (e : φ.comp s = thickOver s) (x : G.atPt s) :
    G.thickEquiv s (G.map φ h x) = G.mapPt φ e x := by
  unfold thickEquiv mapPt
  exact reindexMap ..

lemma jet_cLog (s : K →+* R) (δ : Derivation ℤ R R) (h : δ.Fixed (Sp.pt s))
    (e : δ.edge.comp s = thickOver s) (x : G.atPt s) :
    b.jet s (b.cLog s δ h x) =
      G.mapPt δ.edge e x - G.mapPt (algebraMap R R[ε]) rfl x := by
  rw [jet_vec]
  change ((b.coord s).symm (b.coord s _)).over = _
  rw [LinearEquiv.symm_apply_apply]
  rw [Tan.over_eq,pt_dlogD,map_sub,thickEquiv_liftDual,thickEdge s _ h e]

variable (δ : Derivation ℤ R R) (h : δ.Fixed (Sp.pt s))

include h in
lemma edge_base : δ.edge.comp s = thickOver s := by
  apply RingHom.ext; intro x
  exact TrivSqZeroExt.ext rfl ((Derivation.fixed_sp s).mp h x)

private lemma jet_cLog_first
    {d : ℕ} {x : G.atPt s} {v : ι → R} (hx : b.First d x v)
    (π : R →+* S) (hd : (d : S) ^ 2 = 0) :
    π ∘ b.cLog s δ h x = (d : S) • (π ∘ δ ∘ v) := by
  have hd' : (d : S[ε]) ^ 2 = 0 := by
    rw [← map_natCast (algebraMap S S[ε]), ← map_pow,hd,map_zero]
  apply b.jet_injective (π.comp s)
  rw [← mapCoeff_jet b π rfl, jet_cLog b s δ h (edge_base δ h),
    map_sub,mapPt_mapPt,mapPt_mapPt,hx _ _ hd',hx _ _ hd',← map_sub]
  rw [show ⇑((mapCoeff π).comp δ.edge) ∘ v -
      ⇑((mapCoeff π).comp (algebraMap R R[ε])) ∘ v =
      (ε : S[ε]) • (algebraMap S S[ε] ∘ π ∘ δ ∘ v) from by ext <;> simp]
  rw [← tiny_eps,
    show algebraMap S S[ε] ∘ ((d : S) • (π ∘ δ ∘ v)) =
      (d : S[ε]) • (algebraMap S S[ε] ∘ π ∘ δ ∘ v) by
        funext i; simp]
  have hh : ((d : S[ε]) * ε) ^ 2 = 0 := by rw [mul_pow,hd',zero_mul]
  rw [b.tiny_smul _ hd' _ _ _ hh rfl,
    b.tiny_smul ε _ _ _ _ hh (mul_comm ..)]

lemma cLog_first {d : ℕ} {x : G.atPt s} {v : ι → R} (hx : b.First d x v) (i : ι) :
    (d : R) ^ 2 ∣ b.cLog s δ h x i - d * δ (v i) := by
  let I := Ideal.span {(d : R) ^ 2}
  let π := Ideal.Quotient.mk I
  have hd : (d : R ⧸ I) ^ 2 = 0 := by
    rw [← map_natCast π, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,
    map_natCast,sub_eq_zero]
  exact congrFun (jet_cLog_first b δ h hx π hd) i

lemma cLog_dvd_of_faint {d : ℕ} {x : G.atPt s} (hx : Faint (d : R) x) (i : ι) :
    (d : R) ∣ b.cLog s δ h x i := by
  obtain ⟨v,hv⟩ := b.exists_first hx
  have : (d : R) ∣ b.cLog s δ h x i - d * δ (v i) :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (b.cLog_first δ h hv i)
  exact (dvd_sub_left (dvd_mul_right ..)).mp this

end OAI.NumberTheory.Transcendence.AGp.TanBasis
