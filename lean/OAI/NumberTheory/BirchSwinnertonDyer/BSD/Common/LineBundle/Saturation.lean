module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PowerSpan.Clearing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Presents

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace LineBundle

open Filter MvPolynomial PowerSpan AlgebraicGeometry

variable {R : Type} [CommRing R] {Y : Sch R}
variable {L : LineBundle Y} {ι κ : Type*} {d m n : ℕ}

/-- y vanishes where t vanishes. -/
def ZeroOn (y : (L ^ n).Section) (t : κ → (L ^ d).Section) : Prop :=
  ∀ {S : Type} [CommRing S] [IsLocalRing S] {f : R →+* S} (u : L.Total f),
    (∀ j, u.read (t j) = 0) → u.read y = 0

lemma ZeroOn.of_generated (y : (L ^ n).Section) {t : κ → (L ^ d).Section}
    (ht : Generated t) : ZeroOn y t := by
  intro _ _ _ _ u h
  obtain ⟨j,hj⟩ := ht.exists_spansAt u.point
  have : IsUnit (u.read (t j)) :=
    (LineMod.Generates.iff_coord _).mp hj
  rw [h] at this
  exact (this.ne_zero rfl).elim

lemma ZeroOn.ideal {y : (L ^ n).Section} {t : κ → (L ^ d).Section}
    (h : ZeroOn y t) {S : Type} [CommRing S] {f : R →+* S} (u : L.Total f) :
    u.read y ∈ Ideal.span (Set.range fun j => u.read (t j)) := by

  let I := Ideal.span (Set.range fun j => u.read (t j))
  change u.read y ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine Module.eq_zero_of_localization_maximal _
    (fun P _ => Algebra.linearMap (S ⧸ I) (Localization.AtPrime P)) _ ?_
  intro P _
  let i := (algebraMap _ (Localization.AtPrime P)).comp (Ideal.Quotient.mk I)
  change i (u.read y) = 0
  rw [← u.map_read i rfl]
  apply h
  intro j
  rw [Total.map_read]
  unfold i
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
    (show u.read (t j) ∈ I from Ideal.subset_span (Set.mem_range_self j)), map_zero]

namespace Presents

variable {ι : Type} {s : ι → L.Section} {D : Set (MvPolynomial ι R)}
variable {F : Type} [Field F] [Algebra R F]
variable (h : Presents s D) (u : L.Total (algebraMap R F))
include h

lemma exists_chart (i : ι) (hi : u.coord (s i) ≠ 0) :
    let x := fun j => u.coord (s j)
    ∃ v : L.Total (algebraMap R (chart R x i)),
      ∀ {n : ℕ} (y : (L ^ n).Section),
        (v.read y : F) = ((x i)⁻¹)^n * u.read y := by
  intro x
  let S := chart R x i
  let a (j : ι) : S := ⟨_, chart_mem R x i hi j⟩
  let w := Units.mk0 (x i) hi • u
  let φ := S.val.toRingHom
  have ha : φ ∘ a = fun j => w.coord (s j) := by
    funext j
    rw [Total.smul_coord]
    rfl

  have gen : Ideal.span (Set.range a) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨i, Subtype.ext (inv_mul_cancel₀ hi)⟩)
  have van (p) (hp : p ∈ D) : eval₂ (algebraMap R S) a p = 0 := by
    apply (show Function.Injective φ from Subtype.val_injective)
    rw [eval₂_comp_left, ha, map_zero]
    exact h.vanishes w p hp
  obtain ⟨v,hv,-⟩ := h.lift a gen van
  have he : L.mapTotal (g := algebraMap R F) φ rfl v = w := h.ext _ _ (fun j => by
    rw [mapTotal_coord, congrFun hv j]
    exact congrFun ha j)
  refine ⟨v, fun y => ?_⟩
  change φ _ = _
  rw [← v.map_read (g := algebraMap R F) φ rfl, he, Total.smul_read]
  rfl

lemma exists_pow_mem (y : (L ^ n).Section) (i : ι) (hi : u.coord (s i) ≠ 0) :
    ∃ k : ℕ, u.coord (s i)^k * u.read y ∈ hull R (fun j => u.coord (s j)) ^ (n+k) := by
  obtain ⟨v,hv⟩ := h.exists_chart u i hi
  apply clear_mem
  rw [← hv y]
  exact (v.read y).property

variable [Finite ι] [IsNoetherianRing R]

private lemma saturation' (t : κ → (L ^ d).Section) :
    let V := hull R (fun j => u.coord (s j))
    ∀ᶠ n in atTop, ∀ y : (L ^ (d+n)).Section, ZeroOn y t →
      u.read y ∈ V ^ (d+n) → u.read y ∈ hull R (fun j => u.read (t j)) * V ^ n := by
  intro V

  filter_upwards [eventually_clear (fun i => u.coord (s i)) (hull R (fun j => u.read (t j))) d]
    with n hn y hy hp
  apply hn _ hp
  intro i
  by_cases hi : u.coord (s i) = 0
  · exact ⟨1, by simp [hi]⟩
  obtain ⟨v,hv⟩ := h.exists_chart u i hi
  exact clear_of_ideal _ _ _ _ _ _ _ _ (fun j => hv (t j)) (hv y) (hy.ideal v)

lemma eventually_pow_mem :
    ∀ᶠ n in atTop, ∀ y : (L ^ n).Section, u.read y ∈ hull R (fun j => u.coord (s j)) ^ n := by
  obtain ⟨i,hi⟩ := Generated.field h.generated u.point
  have hx : u.coord (s i) ≠ 0 := (map_ne_zero_iff _ u.frame.coord.injective).mpr hi
  let t := (s i).pow 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.saturation' u (fun _ : Unit => t))
  filter_upwards [eventually_ge_atTop N] with n hn y
  obtain ⟨k,hk⟩ := h.exists_pow_mem u y i hx
  induction k generalizing n with
  | zero => simpa using hk
  | succ k ih =>
    have hz : ZeroOn (t.gmul y) (fun _ : Unit => t) := by
      intro _ _ _ _ v hv
      rw [Total.read_gmul, hv (), zero_mul]
    have hz' := hN n hn _ hz (ih (n := 1+n) (by omega) (t.gmul y) (by
      rw [Total.read_gmul, Total.read_pow, pow_one, ← mul_assoc, ← _root_.pow_succ,
        show 1+n+k = n+(k+1) by omega]
      exact hk))

    rw [Total.read_gmul, hull, Set.range_const, Total.read_pow, pow_one,
      Submodule.mem_span_singleton_mul] at hz'
    obtain ⟨z,hz,he⟩ := hz'
    rwa [← mul_left_cancel₀ hx he]

lemma saturation (t : κ → (L ^ d).Section) :
    ∀ᶠ n in atTop, ∀ y : (L ^ (d+n)).Section, ZeroOn y t →
      u.read y ∈ hull R (fun j => u.read (t j)) * hull R (fun i => u.coord (s i)) ^ n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_pow_mem u)
  filter_upwards [eventually_ge_atTop N, h.saturation' u t] with n hn hn' y hy
  exact hn' y hy (hN _ (by omega) _)

end Presents

/-- Veronese words. -/
def word (s : ι → L.Section) :
    {n : ℕ} → (Fin n → ι) → (L ^ n).Section
  | 0, _ => .one
  | _ + 1, w => (word s (fun i => w i.succ)).mul (s (w 0))

variable {S : Type} [CommRing S] {f : R →+* S}

@[simp] lemma Total.read_word (u : L.Total f) (s : ι → L.Section) (w : Fin n → ι) :
    u.read (word s w) = ∏ i, u.coord (s (w i)) := by
  induction n with
  | zero =>
    rw [word]
    simp
  | succ n ih =>
    rw [word, Total.read_mul, Fin.prod_univ_succ, ih, mul_comm]

def gword (t : κ → (L ^ d).Section) (w : Fin n → κ) :
    (L ^ (d*n)).Section :=
  (Iso.powMul L d n).sections (word t w)

@[simp] lemma Total.read_gword (u : L.Total f) (t : κ → (L ^ d).Section)
    (w : Fin n → κ) :
    u.read (gword t w) = ∏ i, u.read (t (w i)) := by
  rw [gword, Total.read_powMul, Total.read_word]
  rfl

lemma realizes (s : ι → L.Section) (p : MvPolynomial ι R)
    (hp : p.IsHomogeneous n) :
    ∃ z : (L ^ n).Section, ∀ {S : Type} [CommRing S] {f : R →+* S} (u : L.Total f),
      u.read z = eval₂ f (fun i => u.coord (s i)) p := by
  have : p ∈ hull R X ^ n := by
    rw [hull, ← homogeneousSubmodule_one_eq_span_X, homogeneousSubmodule_one_pow]
    exact hp

  rw [pow_hull] at this
  clear hp
  induction this using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,rfl⟩ := hp
    exact ⟨word s w, fun u => by simp [eval₂_prod]⟩
  | zero => exact ⟨0, fun u => by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b, fun u => by rw [map_add, ha, hb, eval₂_add]⟩
  | smul r p _ hp =>
    obtain ⟨a,ha⟩ := hp
    exact ⟨r • a, fun u => by rw [Total.read_smul, ha, smul_eq_C_mul, eval₂_mul, eval₂_C]⟩

/-- Evaluate a homogeneous polynomial in sections. -/
def realize (s : ι → L.Section) (p : MvPolynomial ι R) (hp : p.IsHomogeneous n) :
    (L ^ n).Section := (realizes s p hp).choose

@[simp] lemma Total.read_realize (u : L.Total f) (s : ι → L.Section)
    (p : MvPolynomial ι R) (hp : p.IsHomogeneous n) :
    u.read (realize s p hp) = eval₂ f (fun i => u.coord (s i)) p :=
  (realizes s p hp).choose_spec u

namespace Total

variable [Algebra R S]
variable (u : L.Total (algebraMap R S))

def readLinear (n : ℕ) : (L ^ n).Section →ₗ[R] S where
  toFun := u.read
  map_add' := map_add _
  map_smul' a y := (u.read_smul a y).trans (Algebra.smul_def ..).symm

@[simp] lemma readLinear_apply (y : (L ^ n).Section) : u.readLinear n y = u.read y := rfl

lemma pow_le (s : ι → L.Section) (n : ℕ) :
    hull R (fun i => u.coord (s i)) ^ n ≤ (u.readLinear n).range := by
  rw [pow_hull, hull, Submodule.span_le]
  rintro _ ⟨w,rfl⟩
  exact ⟨word s w, u.read_word ..⟩

lemma mem_pow_iff (hu : Function.Injective (u.readLinear n))
    (s : ι → L.Section) (y : (L ^ n).Section) :
    u.read y ∈ hull R (fun i => u.coord (s i)) ^ n ↔
      ∃ (p : MvPolynomial ι R) (hp : p.IsHomogeneous n), realize s p hp = y := by
  rw [PowerSpan.mem_pow_iff]
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,hu ((u.read_realize ..).trans h)⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,(u.read_realize ..).symm⟩

lemma span_top {t : ι → (L ^ n).Section}
    (hu : Function.Injective (u.readLinear n))
    (h : ∀ y : (L ^ n).Section, u.read y ∈ hull R (fun i => u.read (t i))) :
    Submodule.span R (Set.range t) = ⊤ := by
  refine top_unique (fun y _ => ?_)
  have hm : u.readLinear n y ∈ (Submodule.span R (Set.range t)).map (u.readLinear n) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact h y
  obtain ⟨z,hz,e⟩ := hm
  exact hu e ▸ hz

end Total

variable {ι : Type} {s : ι → L.Section} {D : Set (MvPolynomial ι R)}

lemma Presents.eventually_mixed [Finite ι] [IsNoetherianRing R]
    (h : Presents s D) {F : Type} [Field F] [Algebra R F]
    (u : L.Total (algebraMap R F))
    (t : κ → (L ^ d).Section) (ht : Generated t) :
    ∀ᶠ n in atTop, ∀ j : ℕ, (u.readLinear (n + d*j)).range ≤
      hull R (fun i => u.coord (s i)) ^ n * hull R (fun i => u.read (t i)) ^ j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.saturation u t)
  filter_upwards [eventually_ge_atTop N, h.eventually_pow_mem u] with n hn hn' j
  induction j with
  | zero =>
    rw [mul_zero, add_zero, _root_.pow_zero, mul_one]
    rintro _ ⟨y,rfl⟩
    exact hn' y
  | succ j ih =>
    rw [show n + d*(j+1) = d+(n+d*j) by ring, _root_.pow_succ, ← mul_assoc, mul_comm _ (hull R _)]
    refine le_trans ?_ (mul_le_mul_right ((u.pow_le s _).trans ih) _)
    rintro _ ⟨y,rfl⟩
    exact hN _ (by omega) y (ZeroOn.of_generated y ht)

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
