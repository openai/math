module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.SpotKum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Principal

/-!
# Global descent and Laurent tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

open Filter

lemma Carries.shift {P : p.Point i} {Q : p.Point j} (c : Carries h P Q)
    (hh : Steady (G q) h) {x} (hx : x ∈ G q) :
    h (i.shift x) = j.shift x := by
  have s : Steady (G q) (h*i.shift) := fun _ ha =>
    (hh _ (i.shiftG.to ha)).trans (i.shift_steady _ ha)
  refine s.closure_unique j.shift_steady ?_ x hx
  intro a ha
  obtain ⟨r,rfl⟩ := (Spot.origin q).of_F ha
  change h (i.shift _) = _
  rw [i.shift_rat,j.shift_rat,← P.rat,← Q.rat,c]

/-- Point functions over all spots. -/
abbrev Family (p : Projects s) (q : Nat.Primes) :=
  (i : Spot q) → p.Point i → ProbeField q

/-- Vertex values (pointwise interpretation). -/
def Consistent (u : p.Family q) : Prop :=
  ∀ h, Steady (G q) h → ∀ ⦃i j⦄ (P : p.Point i) (Q : p.Point j),
    Carries h P Q → h (u i P) = u j Q

variable {u v : p.Family q}

lemma Consistent.pt (a : L) :
    Consistent (p := p) (q := q) (fun _ P => P a) :=
  fun _ _ _ _ _ _ c => c a

lemma Consistent.mul (hu : Consistent u) (hv : Consistent v) :
    Consistent (fun i P => u i P * v i P) :=
  fun _ h _ _ _ _ c => by rw [map_mul,hu _ h _ _ c,hv _ h _ _ c]

lemma Consistent.pow (hu : Consistent u) (n : ℕ) : Consistent (fun i P => u i P ^ n) :=
  fun _ h _ _ _ _ c => by rw [map_pow,hu _ h _ _ c]

lemma Consistent.over (hu : Consistent u) (i) : Over (G q) (u i) :=
  fun _ h P Q => hu _ h.steady P Q

lemma Consistent.coord (hu : Consistent u) (T : p.Frame q) (i) (j) :
    i.shift (T.coord (u (Spot.origin q)) j) = T.coord (u i) j :=
  T.coord_congr _ (p.shift_car i) (fun _ => hu _ i.shift_steady _ _ (p.shift_car i _)) _

open Polynomial in
lemma eventual_integral_shift {x} (hx : IsIntegral (F q) x) :
    ∀ᶠ i : Spot q in cofinite, IsIntegral (D q) (i.shift x) := by
  obtain ⟨a,ha,e⟩ := hx
  have hc : ∀ᶠ i : Spot q in cofinite,
      ∀ n : a.support, i.shift ((a.coeff n : F q).val) ∈ D q :=
    eventually_all.mpr fun n => Spot.eventual_D (a.coeff n).property
  filter_upwards [hc] with i hi
  let f := (i.shift.toRingHom.comp (algebraMap (F q) (ProbeField q)))
  refine integral_of_eval (.id _) (ha.map f) (fun n => ?_) ?_
  · rw [coeff_map]
    have : f (a.coeff n) ∈ D q := by
      by_cases h : a.coeff n = 0
      · rw [h,map_zero]; exact zero_mem _
      exact hi ⟨_,mem_support_iff.mpr h⟩
    exact ⟨⟨_,this⟩,rfl⟩
  · unfold f
    change eval (i.shift.toRingHom x) _ = _
    rw [← Polynomial.map_map,eval_map,eval₂_at_apply,eval_map,e,map_zero]

lemma eventual_integral (p : Projects s) (q : Nat.Primes) (x : L) :
    ∀ᶠ i : Spot q in cofinite, ∀ P : p.Point i, IsIntegral (D q) (P x) := by
  have h : ∀ᶠ i : Spot q in cofinite, ∀ P : p.Point (Spot.origin q),
      IsIntegral (D q) (i.shift (P x)) :=
    eventually_all.mpr fun P => eventual_integral_shift (P.integral x)
  filter_upwards [h] with i hi Q
  obtain ⟨P,rfl⟩ := (p.shift i).surjective Q
  rw [← p.shift_car i]
  exact hi P

lemma descend (hu : Consistent u)
    (over : ∀ i, Over (E q) (u i))
    (integral : ∀ᶠ i in cofinite, ∀ P, IsIntegral (D q) (u i P)) :
    ∃ x : L, ∀ i (P : p.Point i), P x = u i P := by
  obtain ⟨T⟩ := (inferInstance : Nonempty (p.Frame q))
  let w := Spot.origin q
  have mem (j) : T.coord (u w) j ∈ F q := by
    have h (i) : T.coord (u i) j ∈ E q :=
      T.coord_mem (over i) FE (modestE q) j
    refine patch_scalar (T.coord_mem (hu.over _) FG (rigidG q).modest j)
      (fun i => (hu.coord T i j).symm ▸ h i) ?_
    filter_upwards [integral,p.eventual_integral q (T.c j)] with i hi gi
    rw [hu.coord]
    exact D_of_integral (h i) (IsIntegral.sum _ fun P _ => (hi P).mul (gi P))
  obtain ⟨x,hx⟩ := T.expand_F (i := w) mem
  refine ⟨x,fun i Q => ?_⟩
  obtain ⟨P,rfl⟩ := (p.shift i).surjective Q
  rw [← p.shift_car i, ← hx P,T.expand_coord]
  exact hu _ i.shift_steady _ _ (p.shift_car i P)

/-- A family of roots descends when all cluster tests pass. -/
lemma descend_root {m : ℕ} (hm : 0 < m) (hu : Consistent u)
    (over : ∀ i, Over (E q) (u i))
    {x : L} (eqn : ∀ i P, (u i P)^m = P x) :
    ∃ y, y^m = x := by
  obtain ⟨y,hy⟩ := descend hu over ((p.eventual_integral q x).mono fun i hi P =>
    IsIntegral.of_pow hm ((eqn i P).symm ▸ hi P))
  exact ⟨y,p.separate (Spot.origin q) (fun P => by rw [map_pow,hy,eqn])⟩

/-- Vertex separation when cluster tests respect vertices. -/
lemma unique_vert (link : ∀ i : Spot q, ∀ P Q : p.Point i, Cluster P Q → P.vert = Q.vert)
    {v w : Widget q L} (hv : v.Gauss s) (hw : w.Gauss s)
    (he : v.ker = w.ker) : v = w := by
  classical
  let e : p.Family q := fun _ P => if P.vert = v then 0 else 1
  have c : Consistent e := by
    intro _ h _ _ P Q t
    simp [e,t.vert h,apply_ite]
  have ov (i) : Over (E q) (e i) := by
    intro _ h P Q t
    simp [e,link i _ _ ⟨_,h,t⟩, apply_ite]
  have integ (i P) : IsIntegral (D q) (e i P) := by
    unfold e; split
    · exact isIntegral_zero
    · exact isIntegral_one
  obtain ⟨x,hx⟩ := descend c ov (Eventually.of_forall integ)
  have x0 : x ∈ v.ker := by
    obtain ⟨P,pv⟩ := p.at_vertex (Spot.origin q) hv
    rw [Widget.mem_ker,← pv,Point.vert_apply,hx]
    simp [e,pv]
  obtain ⟨Q,qw⟩ := p.at_vertex (Spot.origin q) hw
  by_contra ne
  rw [he,Widget.mem_ker,← qw,Point.vert_apply,hx] at x0
  simp [e,qw,Ne.symm ne] at x0

/-! ### Kummer clean criterion -/

open LaurentSeries

lemma clean_by_point {m : ℕ} {χ : Kum m L} {a} (ha : χ.Rep a)
    (h : ∀ i : Spot q, ∀ P : p.Point i, ∃ x y, Captured (E q) P x ∧
      IsIntegral (D q) y ∧ IsIntegral (D q) y⁻¹ ∧ P a = x^m * y) :
    χ.Clean ℂ := by
  rw [ha.clean_iff ℂ]
  intro f
  let u := (laurMap (atPlace q).toRingHom).comp f.toRingHom
  have eu (c : ℂ) : u (algebraMap _ _ c) = algebraMap _ _ (atPlace q c) := by
    change laurMap _ (f _) = _
    rw [f.commutes,laurMap_algebraMap]; rfl
  have ht : Transcendental (Cp q) (u s) := by
    rw [trans_iff]
    intro c
    obtain ⟨c,rfl⟩ := (atPlace q).surjective c
    rw [← sub_ne_zero, ← eu, ← map_sub]
    exact ((p.unit c).map u).ne_zero
  obtain ⟨i,j,js,le,jd⟩ := Spot.laur_place ht
  let P : p.Point i := ⟨{
    j.toRingHom.comp u with
    commutes' c := by
      change j (u _) = _
      rw [eu,j.commutes,from_arch]
  },js⟩
  obtain ⟨x,y,hx,hy,hi,e⟩ := h i P
  change j (u a) = _ at e
  have xn := left_ne_zero_of_mul (e.symm.trans_ne (ha.isUnit.map P).ne_zero)
  have mem : x ∈ j.toRingHom.fieldRange :=
    Ambient.fixed ((modest_cp q).laur.range j) fun g hg =>
      hx _ (hg.mono le) (fun b => hg _ ⟨u b,rfl⟩)
  obtain ⟨x,ex⟩ := mem
  change j x = _ at ex
  subst_vars
  let y' := (x^m)⁻¹ * u a
  have ey : j y' = y := by
    unfold y'; rw [map_mul,map_inv₀,map_pow,e,inv_mul_cancel_left₀ xn]
  have ord : y'.order = 0 := by
    refine le_antisymm ?_ (jd _ (ey.symm ▸ hy))
    rw [← neg_nonneg,← laur_order_inv]
    exact jd _ (by rw [map_inv₀,ey]; exact hi)
  have eq : u a = x^m * y' := j.injective (by change j _ = j _; rw [e,map_mul,map_pow,ey])
  obtain ⟨n,n'⟩ := mul_ne_zero_iff.mp (eq.symm.trans_ne (ha.isUnit.map u).ne_zero)
  rw [← laurMap_order (atPlace q).toRingHom]
  change _ ∣ (u a).order
  rw [eq,HahnSeries.order_mul n n',ord,add_zero,HahnSeries.order_pow,nsmul_eq_mul]
  exact dvd_mul_right ..

end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
