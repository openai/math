module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Annihilating components (API)

`GS.Kills` is a factorization criterion: multiplication by an integer
factors through some geometrically connected group locally of finite type.
For groups locally of finite type this amounts to killing geometric
components. Applied to special fibres of Néron models this gives
`AV.KillsComponents`.

`AV.GoodRam` specifies the extensions along which we will use
base change of Néron models.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

variable {K : Type} [Field K] {m n : ℤ}

namespace GS

def Kills (G : GS K) (m : ℤ) : Prop :=
  ∃ H : GS K, H.LocallyFiniteType ∧ H.GeomConnected ∧
    ∃ (i : G ⟶ H) (p : H ⟶ G), i ≫ p = m • 𝟙 G

variable {G G' : GS K}

lemma kills_of_geomConnected [G.LocallyFiniteType] [G.GeomConnected] (m : ℤ) :
    G.Kills m :=
  ⟨G, inferInstance, inferInstance, m • 𝟙 G, 𝟙 G, Category.comp_id _⟩

lemma Kills.iso (h : G.Kills m) (e : G ≅ G') : G'.Kills m := by
  obtain ⟨H, ft, c, i, p, w⟩ := h
  refine ⟨H, ft, c, e.inv ≫ i, p ≫ e.hom, ?_⟩
  rw [Category.assoc, ← Category.assoc i, w]
  rw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, e.inv_hom_id]

lemma Kills.bc {L : Type} [Field L] (h : G.Kills m) (a : K →+* L) :
    (G.bc a).Kills m := by
  obtain ⟨H, ft, c, i, p, w⟩ := h
  exact ⟨H.bc a, inferInstance, inferInstance, i.bc a, p.bc a,
    congrArg (fun t : G ⟶ G => t.bc a) w⟩

lemma Kills.of_dvd (h : G.Kills m) (hm : m ∣ n) : G.Kills n := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨H, ft, c, i, p, w⟩ := h
  refine ⟨H, ft, c, i, k • p, ?_⟩
  rw [Preadditive.comp_zsmul, w, mul_comm, mul_smul]

end GS

variable [NumberField K] [Places K]

namespace AV

variable (A : AV K)

/-- Annihilation of geometric components of the special fibre. -/
def KillsComponentAt (v : FPlace K) (m : ℤ) : Prop :=
  (A.locAV v).special.Kills m

def KillsComponents (m : ℤ) : Prop :=
  ∀ v, A.KillsComponentAt v m

def ComponentUnit (p : ℕ) : Prop :=
  ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ A.KillsComponents m

/-- Good reduction or unramified extension, at each finite place. -/
def GoodRam (L : Type) [Field L] [NumberField L] [Places L] [Algebra K L] : Prop :=
  ∀ w : FPlace L, A.GoodAt (w.below K) ∨ w.ramificationIdx K = 1

variable {A}

lemma KillsComponentAt.kills {v : FPlace K} (h : A.KillsComponentAt v m) :
    (A.locAV v).special.Kills m := h

lemma KillsComponentAt.of_dvd {v : FPlace K} (h : A.KillsComponentAt v m) (hm : m ∣ n) :
    A.KillsComponentAt v n :=
  h.kills.of_dvd hm

lemma KillsComponents.of_dvd (h : A.KillsComponents m) (hm : m ∣ n) :
    A.KillsComponents n :=
  fun v => (h v).of_dvd hm

lemma KillsComponents.componentUnit (h : A.KillsComponents m) {p : ℕ} (hm : ¬ (p : ℤ) ∣ m) :
    A.ComponentUnit p := ⟨m, hm, h⟩

lemma ComponentUnit.exists_modEq {p : ℕ} (h : A.ComponentUnit p) (hp : p.Prime) (a : ℕ) :
    ∃ m : ℤ, m ≡ 1 [ZMOD (p : ℤ)^a] ∧ A.KillsComponents m := by
  obtain ⟨m, hm, hk⟩ := h
  obtain ⟨u, v, huv⟩ : IsCoprime ((p : ℤ)^a) m :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hm).pow_left
  exact ⟨v * m, Int.modEq_iff_dvd.mpr ⟨u, by rw [← huv]; ring⟩,
    hk.of_dvd (dvd_mul_left ..)⟩

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
