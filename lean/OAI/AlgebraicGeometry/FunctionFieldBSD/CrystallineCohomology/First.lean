module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Faint
/-!
# First-order part of a small point
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.AGp.TanBasis

open DualNumber

variable {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
  {G : AGp (Sp K)} {ι : Type} (b : G.TanBasis ι)
  {s : K →+* R} {t : K →+* S}

/-- `First d x v` means x vanishes mod d and is given by d·v mod d². -/
def First (d : ℕ) (x : G.atPt s) (v : ι → R) : Prop :=
  ∀ ⦃T : Type⦄ [CommRing T] ⦃u : K →+* T⦄ (φ : R →+* T) (e : φ.comp s = u)
    (h : (d : T) ^ 2 = 0),
    G.mapPt φ e x = b.tiny u d h (φ ∘ v)

open Ideal.Quotient

lemma exists_first {d : ℕ} {x : G.atPt s} (hx : Faint (d : R) x) :
    ∃ v, b.First d x v := by
  let I := Ideal.span {(d : R) ^ 2}
  let π := Ideal.Quotient.mk I
  have h : (d : R ⧸ I) ^ 2 = 0 := by
    rw [← map_natCast π, ← map_pow]
    exact eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨w,hw⟩ := b.exists_tiny _ h (hx.map π rfl (map_natCast ..))
  choose v hv using fun i => mk_surjective (w i)
  have ev : π ∘ v = w := funext hv
  refine ⟨v,?_⟩
  intro T _ u φ e hd
  have le : I ≤ RingHom.ker φ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, map_natCast, hd]
  obtain ⟨ψ,rfl⟩ : ∃ ψ, RingHom.comp ψ π = φ :=
    ⟨lift I φ (fun _ hx => le hx), RingHom.ext fun _ => rfl⟩
  rw [← mapPt_mapPt G π rfl ψ (show ψ.comp (π.comp s) = u by
    rw [← RingHom.comp_assoc,e]), ← hw,
    b.mapPt_tiny _ h ψ _ _ hd (map_natCast ..), ← ev]
  rfl

lemma first_zero (d : ℕ) : b.First d (0 : G.atPt s) 0 := by
  intro T _ u φ e _
  rw [show φ ∘ (0 : ι → R) = 0 from funext fun _ => map_zero φ, map_zero, map_zero]

namespace First

variable {b} {d : ℕ} {x y : G.atPt s} {v w : ι → R}

lemma add (hx : b.First d x v) (hy : b.First d y w) :
    b.First d (x+y) (v+w) := by
  intro T _ u φ e h
  rw [map_add,hx φ e h,hy φ e h,← map_add]
  exact congrArg _ (funext fun _ => (map_add φ _ _).symm)

lemma map (hx : b.First d x v) (φ : R →+* S) (e : φ.comp s = t) :
    b.First d (G.mapPt φ e x) (φ ∘ v) := by
  intro T _ u ψ e' h
  rw [mapPt_mapPt,hx _ _ h]
  rfl

lemma change (hx : b.First d x v) (h : ∀ i, (d : R) ∣ v i - w i) :
    b.First d x w := by
  intro T _ u φ e hd
  rw [hx φ e hd, tiny_eq_iff]
  funext i
  change (d : T) * φ (v i) = d * φ (w i)
  rw [← sub_eq_zero, ← mul_sub, ← map_sub]
  obtain ⟨z,hz⟩ := h i
  rw [hz,map_mul,map_natCast,← mul_assoc, ← sq, hd, zero_mul]

lemma unique_mod (reg : IsRegular (d : R)) (hx : b.First d x v) (hy : b.First d x w)
    (i : ι) : (d : R) ∣ v i - w i := by
  let I := Ideal.span {(d : R) ^ 2}
  let π := Ideal.Quotient.mk I
  have h : (d : R ⧸ I) ^ 2 = 0 := by
    rw [← map_natCast π, ← map_pow]
    exact eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have eq := (hx π rfl h).symm.trans (hy π rfl h)
  rw [tiny_eq_iff] at eq
  have e : π (d * (v i - w i)) = 0 := by
    rw [map_mul,map_natCast,map_sub,mul_sub,sub_eq_zero]
    exact congrFun eq i
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (eq_zero_iff_mem.mp e)
  rw [sq,mul_assoc] at hz
  exact ⟨z, reg.1 hz⟩

end First
end OAI.NumberTheory.Transcendence.AGp.TanBasis
