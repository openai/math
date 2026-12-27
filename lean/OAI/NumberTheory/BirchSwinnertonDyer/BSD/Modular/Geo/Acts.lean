module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Galois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Clean

/-!
# Actions on modular power classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

/-- Power classes at modular level `U`. -/
abbrev Kummer (m : ℕ) (U : Level) := Kum m (E U)

open E

variable {U V : Level} {m : ℕ}
variable {q : Nat.Primes}

namespace Kum

instance : DistribMulAction (ℂ ≃+* ℂ) (Kummer m U) where
  smul σ := map (gal U σ)
  one_smul := map_id _ (by simp)
  mul_smul σ τ x := (map_map (gal U τ) (gal U σ) (gal U (σ*τ)) (by simp) x).symm
  smul_zero _ := map_zero _
  smul_add _ := map_add _

instance : DistribMulAction (Gq q) (Kummer m U) :=
  DistribMulAction.compHom _ (atGal q)

variable (σ : ℂ ≃+* ℂ) (τ : Gq q)
variable (x : Kummer m U)

lemma gal_def : σ • x = map (gal U σ) x := rfl
lemma galAt_def : τ • x = atGal q τ • x := rfl

lemma gal_shift (g : G) (hg : Shift U V g) :
    σ • map (shift g hg) x = map (shift g hg) (σ • x) :=
  map_comm _ _ _ _ (E.gal_shift σ g hg) x

lemma gal_pull (le : V ≤ U) :
    σ • map (pull le) x = map (pull le) (σ • x) :=
  map_comm _ _ _ _ (E.gal_pull σ le) x

lemma galAt_pull (le : V ≤ U) :
    τ • map (pull le) x = map (pull le) (τ • x) := gal_pull (atGal q τ) x le

lemma gal_deck (g : G) (hg : g ∈ Subgroup.normalizer U.sub) :
    σ • map (deck g hg) x = map (deck g hg) (σ • x) :=
  map_comm _ _ _ _ (E.gal_deck σ g hg) x

lemma galAt_deck (g : G) (hg : g ∈ Subgroup.normalizer U.sub) :
    τ • map (deck g hg) x = map (deck g hg) (τ • x) := gal_deck (atGal q τ) x g hg

lemma gal_prod {ι : Type} [Fintype ι] {r : ι → G} (c : Corr U V r) :
    σ • map c.prod x = map c.prod (σ • x) :=
  map_comm _ _ _ _ (Corr.gal_prod σ c) x

lemma gal_up {n : ℕ} (h : m ∣ n) :
    σ • up h x = up h (σ • x) := map_up (gal U σ) h x

lemma map_deck_one : map (deck 1 (by simp)) x = x :=
  map_id _ (by rw [deck_one]; exact fun _ => rfl) _

lemma map_deck_mul {g h : G}
    (hg : g ∈ Subgroup.normalizer U.sub) (hh : h ∈ Subgroup.normalizer U.sub) :
    map (deck (g*h) (mul_mem hg hh)) x = map (deck g hg) (map (deck h hh) x) :=
  (map_map _ _ _ (by rw [deck_mul hg hh]; exact fun _ => rfl) _).symm

lemma map_deck_comm {g h : G}
    (hg : g ∈ Subgroup.normalizer U.sub) (hh : h ∈ Subgroup.normalizer U.sub) (c : Commute g h) :
    map (deck g hg) (map (deck h hh) x) = map (deck h hh) (map (deck g hg) x) := by
  rw [← map_deck_mul, ← map_deck_mul]
  congr 3

lemma map_pull_deck (le : V ≤ U) (g : G) (hv hu) :
    map (pull le) (map (deck g hu) x) = map (deck g hv) (map (pull le) x) :=
  map_comm _ _ _ _ (pull_deck le g hv hu) x

/-- Invariance under the center of the finite adelic group. -/
def Centered : Prop :=
  ∀ z, ∀ h : z ∈ Subgroup.center G, map (deck z (Subgroup.center_le_normalizer _ h)) x = x

variable {x} {y : Kummer m U}

lemma Rep.gal {f : E U} (r : x.Rep f) : (σ • x).Rep (gal U σ f) := r.map _
lemma Rep.galAt {f : E U} (r : x.Rep f) : (τ • x).Rep (E.gal U (atGal q τ) f) := r.gal _

lemma Clean.gal (h : x.Clean ℂ) : (σ • x).Clean ℂ :=
  h.semilinear _ σ (gal_const σ)

lemma Clean.galAt (h : x.Clean ℂ) : (τ • x).Clean ℂ := h.gal _

lemma Clean.deck (h : x.Clean ℂ) (g : G) (hg : g ∈ Subgroup.normalizer U.sub) :
    (Kum.map (deck g hg) x).Clean ℂ := h.linear _ (AlgEquiv.commutes _)

namespace Centered

lemma zero : Centered (0 : Kummer m U) := fun _ _ => map_zero _
lemma add (h : x.Centered) (k : y.Centered) : (x+y).Centered :=
  fun _ hz => by rw [map_add, h _ hz, k _ hz]
lemma neg (h : x.Centered) : (-x).Centered :=
  fun _ hz => by rw [map_neg,h _ hz]
lemma sub (h : x.Centered) (k : y.Centered) : (x-y).Centered :=
  fun _ hz => by rw [map_sub, h _ hz, k _ hz]
lemma nsmul (h : x.Centered) (n : ℕ) : (n • x).Centered :=
  fun _ hz => by rw [map_nsmul, h _ hz]
lemma zsmul (h : x.Centered) (n : ℤ) : (n • x).Centered :=
  fun _ hz => by rw [map_zsmul, h _ hz]

lemma sum {ι : Type*} (s : Finset ι) (x : ι → Kummer m U)
    (h : ∀ i ∈ s, (x i).Centered) : (∑ i ∈ s, x i).Centered := by
  intro z hz
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi z hz

lemma gal (h : x.Centered) : (σ • x).Centered :=
  fun _ hz => by rw [← gal_deck,h _ hz]
lemma galAt (h : x.Centered) : (τ • x).Centered := h.gal _

lemma deck (h : x.Centered) (g : G) (hg : g ∈ Subgroup.normalizer U.sub) :
    (map (deck g hg) x).Centered := by
  intro z hz
  rw [map_deck_comm, h _ hz]
  exact (Subgroup.mem_center_iff.mp hz _).symm

lemma pull (h : x.Centered) (le : V ≤ U) :
    (map (pull le) x).Centered := by
  intro z hz
  rw [← map_pull_deck _ _ _ _ (Subgroup.center_le_normalizer _ hz), h _ hz]

end Centered
end Kum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
