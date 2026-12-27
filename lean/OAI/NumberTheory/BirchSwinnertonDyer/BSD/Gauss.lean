module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeCtrl

/-!
# Gaussian-color splitting and its guard
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common P2 P3.Stars
open NumberField

lemma gauss_res_inertia {F : Level} (hi : iQbar ∈ F.field.toIntermediateField)
    (w : FPlace F) (hp : w.p.val ≠ 2)
    (g : GQ) (h : F.res g ∈ w.inertiaOver ℚ) :
    gaussChar g = 1 := by
  by_contra hne
  have neg := (Int.units_eq_one_or _).resolve_left hne
  let i : F := ⟨iQbar,hi⟩
  have isq : i^2 = -1 := Subtype.ext iQbar_sq
  have gi : (F.res g) i = -i :=
    Subtype.ext ((Level.coe_res g i).trans (show g iQbar = -iQbar by simp [gal_iQbar,neg]))
  let z : 𝓞 (F : Type) := ⟨i, .of_pow (n:=2) (by decide) (isq.symm ▸ isIntegral_one.neg)⟩
  have e : (F.res g • z - z)*z = ((2:ℕ):𝓞 (F : Type)) := by
    apply Subtype.ext
    change ((F.res g) i - i)*i = ↑(2:ℕ)
    simp [gi]
    linear_combination -2*isq
  have m := (FPlace.natCast_mem w 2).mp (e ▸ w.asIdeal.mul_mem_right z (h z))
  exact hp ((Nat.prime_dvd_prime_iff_eq w.p.2 Nat.prime_two).mp m)

lemma gauss_factors {F : Level} (hi : iQbar ∈ F.field.toIntermediateField) :
    Function.FactorsThrough gaussChar F.res := by
  intro g h e
  rw [← gal_iQbar_eq g,← gal_iQbar]
  exact (Level.coe_res g ⟨_,hi⟩).symm.trans (e.symm ▸ Level.coe_res h _)

namespace P4.Spoke
variable {w : Spoke} {F : Level} {s : ℤˣ}

def green (w : Spoke) (s : ℤˣ) : Spoke :=
  fun g => if gaussChar g = s then w g else 0

lemma green_le (w : Spoke) (s : ℤˣ) : w.green s ≤ w := by
  intro g
  unfold green
  split
  · exact le_rfl
  exact (w g).nonneg

lemma arg_green {g t} (h : 0 < w.green s g t) : gaussChar g = s := by
  by_contra e; simp [green,e] at h

lemma AtLevel.green (h : w.AtLevel F) (hi : iQbar ∈ F.field.toIntermediateField) :
    (w.green s).AtLevel F :=
  fun _ _ e => by rw [Spoke.green,Spoke.green,gauss_factors hi e,h e]

lemma Valid.green (h : w.Valid) : (w.green s).Valid := by
  obtain ⟨E,h⟩ := h
  obtain ⟨K,hi⟩ := Level.exists_mem iQbar
  exact ⟨_, (h.mono le_sup_left).green ((le_sup_right : K ≤ E ⊔ K) hi)⟩

lemma green_add (w : Spoke) (g t) : w.green 1 g t + w.green (-1) g t = w g t := by
  rcases Int.units_eq_one_or (gaussChar g) with e|e <;> simp [green,e]

lemma Valid.seam_green (h : w.Valid) :
    (w.green 1).seam + (w.green (-1)).seam = w.seam := by
  ext
  simp [h.green.apply,h.apply,green_add]

lemma Valid.apart_green (h : w.Valid) :
    apart (w.green 1).seam (w.green (-1)).seam := by
  rw [Seam.apart_def]
  simp only [seam_toProfile,h.green.apply]
  intro z
  rcases Int.units_eq_one_or (gaussChar z.g) with e|e <;> simp [Spoke.green,e]

variable {I : Type} {u : I → ℝ} {X : I → Spoke}

lemma Ctrl.green (h : Ctrl u X) (s : ℤˣ) : Ctrl u (fun i => (X i).green s) where
  level := by
    obtain ⟨E,b⟩ := h.level
    obtain ⟨K,hi⟩ := Level.exists_mem iQbar
    exact ⟨_, fun i => ((b i).mono le_sup_left).green ((le_sup_right : K ≤ E ⊔ K) hi)⟩
  radius := h.radius.imp fun _ => And.imp_right fun b i g t p =>
    b i g t (p.trans_le (green_le ..))
  deriv k := by
    obtain ⟨C,c,b⟩ := h.deriv k
    refine ⟨_,c,fun i g t => ?_⟩
    unfold Spoke.green; split
    · exact b i g t
    simpa [show Window.toFun 0 = 0 from rfl] using (abs_nonneg _).trans (b i g t)

open Guard Rx

lemma cost_green (hw : w.AtLevel F) (hi : iQbar ∈ F.field.toIntermediateField)
    (v : FPlace F) (odd : v.p.val ≠ 2)
    (short : ShortWind (Real.log v.p.val) w) :
    cost F (.finite v) (ofSeam (w.green 1).seam) (ofSeam (w.green (-1)).seam) = 0 := by
  rw [seam_toProfile,seam_toProfile]
  apply cost_fin_zero
  rintro a b
  obtain ⟨x,rfl⟩ := F.surjective_resTime a
  obtain ⟨y,rfl⟩ := F.surjective_resTime b
  rw [(hw.green hi).profile.down_resTime,(hw.green hi).profile.down_resTime,
      hw.valid.green.apply,hw.valid.green.apply]
  intro hx hy r
  have e : (F.resTime x).t = (F.resTime y).t := by
    obtain ⟨l,u,h,f⟩ := short
    obtain ⟨x₁,x₂⟩ := f x.g x.t (hx.trans_le (green_le ..))
    obtain ⟨y₁,y₂⟩ := f y.g y.t (hy.trans_le (green_le ..))
    apply r.t_eq
    exact (show |y.t - x.t| ≤ u-l by rw [abs_le]; constructor <;> linarith).trans_lt h
  have z := gauss_res_inertia hi v odd (x.g⁻¹ * y.g) (by
    rw [map_mul,map_inv]; exact (sameOrbit_iff_of_eq e).mp r)
  simp [arg_green hx,arg_green hy] at z

lemma Ctrl.guard_green (h : Ctrl u X) (p : I → Nat.Primes) (odd : ∀ i, (p i).val ≠ 2)
    (short : ∀ i, ShortWind (Real.log (p i).val) (X i)) :
    ∃ G, Controlled u G ∧ ∀ i,
      Guards (ofSeam ((X i).green 1).seam) (ofSeam ((X i).green (-1)).seam) (G i) ∧
      apart (G i) (Pole.atBase (.finite (ratPlace (p i)))) := by
  obtain ⟨E,hE⟩ := h.level
  obtain ⟨K,hK⟩ := Level.exists_mem iQbar
  let F := E ⊔ K
  have hi := (le_sup_right : K ≤ F) hK
  refine ⟨_, controlled_leastGuard (F:=F) (h.green _).seam (h.green _).seam
    (h.green _).short (h.green _).short (fun _ => seam_nonneg _) (fun _ => seam_nonneg _)
    (fun i => (h.valid i).apart_green), fun i => ?_⟩
  have lv : (X i).AtLevel F := (hE i).mono le_sup_left
  have hb s : (ofSeam ((X i).green s).seam).AtLevel F := ⟨(lv.green hi).profile, .zero _, .zero _⟩
  have g := (finiteCosts_apart (seam_nonneg _) (seam_nonneg _) (h.valid i).apart_green
    (compact _) (compact _)).guardsAt (hb _) (hb _)
  refine ⟨g.guards, Pole.apart_def.mpr ?_⟩
  rintro (x|x)
  · rw [Pole.atBase_inl]
    split
    next hx =>
      left
      rw [← g.level.down_res]
      apply leastGuard_zero
      rw [← x.below F] at hx
      generalize x.res F = v at *
      cases v with
      | infinite => cases hx
      | finite w =>
        have e : w.p = p i := by
          simpa using! congrArg FPlace.p
            (show FPlace.below ℚ w = ratPlace (p i) from Place.finite.inj hx)
        exact cost_green lv hi w (e.symm ▸ odd i) (e.symm ▸ short i)
    · right; rfl
  · right; simp

end P4.Spoke
namespace P4.Ribbon
variable {I : Type} {C : Context} {u : I → ℝ} {X : I → Ribbon}

def green (x : Ribbon) (j : ℝ) (s : ℤˣ) : Ribbon :=
  { x with star := { x.star with
      wind := fun a => if a = j then (x.star.spoke j).green s else x.star.spoke a } }

section
variable (x : Ribbon) (j : ℝ) (s : ℤˣ)

lemma green_spoke (a) : (x.green j s).star.spoke a =
    if a = j then (x.star.spoke j).green s else x.star.spoke a := rfl

lemma green_spoke_eq : (x.green j s).star.spoke j = (x.star.spoke j).green s :=
  ite_eq_left rfl

lemma green_shrink : x.Shrink (x.green j s) where
  face := rfl
  root := rfl
  base := rfl
  coeff := rfl
  scale := rfl
  spoke := by
    intro i hi
    rw [green_spoke]; split
    next e => subst i; exact Spoke.green_le _ _
    exact le_rfl

lemma green_arg (a : j ∈ x.leaves) {t g}
    (h : (x.green j s).star.Positive t g) :
    gaussChar (g j / g x.star.root) = s := by
  have p := h j ((x.green j s).mem_leaves.mp a)
  change 0 < (x.green j s).star.spoke j _ _ at p
  rw [green_spoke_eq] at p
  rw [div_eq_mul_inv]
  exact Spoke.arg_green p
end

lemma Skinny.of_shrink {Y : I → Ribbon} (h : Skinny C u X)
    (w : ∀ i, (X i).Shrink (Y i))
    (e : Spoke.Ctrl (fun i : I × ℝ => u i.1) (fun i => (Y i.1).edge i.2)) :
    Skinny C u Y := by
  have a i : (Y i).Valid C := (w i).good (h.valid i) fun j hj => by
    simpa only [(Y i).edge_of_mem ((Y i).mem_leaves.mpr hj)] using e.valid (i,j)
  obtain ⟨M,b⟩ := h.mass_bound
  exact {
    bases := h.bases.congr (fun i => congrFun (w _).base _)
    edges := e
    coeff := h.coeff.congr (fun _ => (w _).coeff)
    scale := h.scale.congr (fun _ => (w _).scale)
    inv_scale := h.inv_scale.congr (fun _ => congrArg _ (w _).scale)
    valid := a
    card := h.card.congr fun i => by rw [(w i).support]
    scalar := fun i => (w i).coeff.symm.trans (h.scalar i)
    nonneg := fun i j => (w i).width ▸ h.nonneg i j
    base_bound := h.base_bound.imp (fun _ k i j => (w i).base ▸ k i j)
    mass_bound := ⟨_, fun i j hy =>
      let hx := (w i).leaves.symm ▸ hy
      (Spoke.mass_mono ((a i).spoke hy) ((h.valid i).spoke hx)
        ((w i).spoke j hx)).trans (b i j hx)⟩
  }

lemma Skinny.green (h : Skinny C u X) (j : I → ℝ) (s : ℤˣ) :
    Skinny C u (fun i => (X i).green (j i) s) := by
  refine h.of_shrink (fun i => green_shrink ..)
    (((h.edges.green s).ite h.edges
      (fun i => i.2 = j i.1 ∧ i.2 ∈ (X i.1).leaves)).congr ?_)
  rintro ⟨i,a⟩
  have E := (green_shrink (X i) (j i) s).leaves
  simp only [edge,← E, green_spoke]
  split_ifs <;> grind

end P4.Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
