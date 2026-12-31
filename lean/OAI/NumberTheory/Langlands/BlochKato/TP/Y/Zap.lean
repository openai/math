module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CapLabel

/-!
# Labelwise integer multiplication on actor points

Only additivity is needed, no ring-module structure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Cap

variable {R S : Type} [CommRing R] [Algebra K0 R] [CommRing S] [Algebra K0 S]
  [Quartic] [Package]

/-- Labelwise action of a variable integer. -/
def zap (t : Label R ℤ) : Line R →+ Line R where
  toFun x := Cap.lookup R (t.map (· • x))
  map_zero' := by
    apply germ_ext
    simp [Label.map_apply]
  map_add' x y := by
    apply germ_ext
    simp [Label.map_apply, smul_add]

theorem zap_apply (t : Label R ℤ) (x : Line R) :
    zap t x = Cap.lookup R (t.map (· • x)) := rfl

@[simp] theorem germ_zap (t : Label R ℤ) (x : Line R) (p : PrimeSpectrum R) :
    map (germ p) (zap t x) = t p • map (germ p) x := by
  simp [zap_apply, Label.map_apply]

theorem map_zap (φ : R →ₐ[K0] S) (t : Label R ℤ) (x : Line R) :
    map φ (zap t x) = zap (Label.push φ.toRingHom t) (map φ x) := by
  rw [zap_apply, zap_apply, map_lookup]
  congr 1
  ext
  simp only [Label.map_apply, Label.push_apply, map_zsmul]

theorem zap_tor {M : ℕ} (t : Label R ℤ) (a : J M) :
    zap t (tor R (J.into M a)) = J.tor M R (t.map (· • a)) := by
  apply germ_ext
  intro p
  rw [germ_zap, J.germ_tor, Label.map_apply, map_tor, map_zsmul, map_zsmul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
