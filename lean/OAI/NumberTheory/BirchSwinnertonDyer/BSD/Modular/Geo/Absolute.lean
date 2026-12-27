module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Dictionary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin

/-!
# Construction of the global Galois action
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open Filter
open scoped Topology

variable {p : Nat.Primes} {t : Packet p}

lemma realize (x : H t) :
    ∃ (m : ℕ) (U : Level) (y : Kummer m U), Power p m ∧ Marked U ∧ Matches x y := by
  obtain ⟨V,hx⟩ := x.smooth
  obtain ⟨U,hUV,hU⟩ := marked_cofinal V
  obtain ⟨n,hn⟩ := x.primary
  obtain ⟨y,h⟩ := exists_match (.pow p n) hU (hx.mono hUV) hn
  exact ⟨_,_,y,.pow ..,hU,h⟩

namespace Absolute

/-- Action of an absolute Galois element is characterized by compatibility
with all marked realizations and all lifts to ℂ. -/
private def Moves (g : Gℚ) (x x' : H t) : Prop :=
  ∀ {m : ℕ} {U} {y : Kummer m U}, Power p m → Marked U → Matches x y →
    ∀ σ, autRat σ = g → Matches x' (σ • y)

variable {m : ℕ} {U : Level} {x x' : H t} {y : Kummer m U}

private lemma lift_unique (hm : Power p m) (hU : Marked U) (h : Matches x y)
    {σ τ} (e : autRat σ = autRat τ) : σ • y = τ • y := by
  have eq : autRat (σ⁻¹ * τ) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
  have r := ((dictionary hm hU).continuous (h.clean hm hU)).self_of_nhds _ eq
  rw [mul_smul,inv_smul_eq_iff] at r
  exact r.symm

private lemma exists_moves (g : Gℚ) (x : H t) : ∃ x', Moves g x x' := by
  obtain ⟨σ,rfl⟩ := autRat_surjective g
  obtain ⟨_,_,_,hm,hU,h⟩ := realize x
  obtain ⟨x',hx'⟩ := h.exists_gal hm hU σ
  refine ⟨x', ?_⟩
  intro _ _ _ hn hV k τ e
  obtain ⟨x'',hx''⟩ := k.exists_gal hn hV σ
  rw [lift_unique hn hV k e,h.eq_gal hm hn σ hx' k hx'']
  exact hx''

private def act (g : Gℚ) (x : H t) : H t := (exists_moves g x).choose

private lemma acts (hm : Power p m) (hU : Marked U) (h : Matches x y) (σ) :
    Matches (act (autRat σ) x) (σ • y) :=
  (exists_moves ..).choose_spec hm hU h _ rfl

private lemma unique (hm : Power p m) (hU : Marked U) (h : Matches x y)
    {σ : ℂ ≃+* ℂ} (k : Matches x' (σ • y)) : act (autRat σ) x = x' :=
  (acts hm hU h σ).left k hm

private lemma act_one (x : H t) : act 1 x = x := by
  obtain ⟨_,_,_,hm,hU,h⟩ := realize x
  rw [← map_one autRat]
  exact unique hm hU h (by rwa [one_smul])

private lemma act_mul (g g' : Gℚ) (x : H t) : act (g*g') x = act g (act g' x) := by
  obtain ⟨_,_,_,hm,hU,h⟩ := realize x
  obtain ⟨σ,rfl⟩ := autRat_surjective g
  obtain ⟨τ,rfl⟩ := autRat_surjective g'
  rw [← map_mul]
  apply unique hm hU h
  rw [mul_smul]
  exact acts hm hU (acts hm hU h τ) σ

private lemma act_add (g : Gℚ) (x x' : H t) : act g (x+x') = act g x + act g x' := by
  obtain ⟨m,U,_,hm,hU,h⟩ := realize x
  obtain ⟨n,V,_,hn,-,k⟩ := realize x'
  have hp : Power p (m*n) := by
    obtain ⟨a,rfl⟩ := hm
    obtain ⟨b,rfl⟩ := hn
    exact ⟨_, (pow_add _ a b).symm⟩
  have u := (h.up (dvd_mul_right m n)).pull (inf_le_left (a := U) (b := V))
  have v := (k.up (dvd_mul_left n m)).pull (inf_le_right (a := U) (b := V))
  have huv := hU.mono (inf_le_left (b := V))
  obtain ⟨σ,rfl⟩ := autRat_surjective g
  apply unique hp huv (u.add v)
  rw [smul_add]
  exact (acts hp huv u σ).add (acts hp huv v σ)

private def actAdd (g : Gℚ) : H t →+ H t := AddMonoidHom.mk' (act g) (act_add g)

private lemma nsmul_eq {n : ℕ} (hx : p.val^n • x = 0) (a : ℤ_[p]) :
    a • x = (PadicInt.toZModPow n a).val • x := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
  obtain ⟨b,hb⟩ : ((p.val^n : ℕ) : ℤ_[p]) ∣ a - (PadicInt.toZModPow n a).val := by
    rw [Nat.cast_pow, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
    simp
  rw [hb,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul,hx,smul_zero]

private lemma act_smul (g : Gℚ) (a : ℤ_[p]) (x : H t) : act g (a • x) = a • act g x := by
  obtain ⟨n,hx⟩ := x.primary
  change actAdd g _ = a • actAdd g x
  have hy : p.val^n • actAdd g x = 0 := by rw [← map_nsmul,hx,map_zero]
  rw [nsmul_eq hx,nsmul_eq hy,map_nsmul]

/-- The absolute Galois action. -/
@[no_expose]
def action (t : Packet p) : Gℚ →* Module.End ℤ_[p] (H t) where
  toFun g := {
    toFun := act g
    map_add' := act_add g
    map_smul' := act_smul g
  }
  map_one' := LinearMap.ext act_one
  map_mul' _ _ := LinearMap.ext (act_mul _ _)

theorem matchesAction (hm : Power p m) (hU : Marked U) (h : Matches x y) (σ) :
    Matches (action t (autRat σ) x) (σ • y) :=
  acts hm hU h σ

theorem translate (g : Gℚ) (a : G) (x : H t) :
    action t g (a • x) = a • action t g x := by
  obtain ⟨m,U,_,hm,hU,h⟩ := realize x
  obtain ⟨σ,rfl⟩ := autRat_surjective g
  obtain ⟨V,hV⟩ := U.shrink_sub a
  obtain ⟨W,le,hW⟩ := marked_cofinal V
  have e : Shift U W a := fun _ hw => hV _ (Level.sub_mono le hw)
  apply unique hm hW (h.shift a e)
  rw [Kum.gal_shift]
  exact (matchesAction hm hU h σ).shift a e

theorem lc (x : H t) : IsLocallyConstant (fun g => action t g x) := by
  change IsLocallyConstant (fun g => act g x)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ht : Tendsto (fun u => g⁻¹ * u) (𝓝 g) (𝓝 1) := by
    rw [← inv_mul_cancel g]
    exact (continuous_const.mul continuous_id').tendsto g
  obtain ⟨m,U,y,hm,hU,h⟩ := realize x
  filter_upwards [ht.eventually ((dictionary hm hU).continuous (h.clean hm hU))] with u hu
  obtain ⟨σ,hσ⟩ := autRat_surjective (g⁻¹ * u)
  have e : act (autRat σ) x = x :=
    unique hm hU h (by rwa [hu σ hσ])
  simpa [hσ,← act_mul] using congrArg (act g) e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Absolute
