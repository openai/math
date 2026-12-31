module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Hom.Double
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.RankStone

/-!
# Length accounting for masks and packing near-full cells
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Local


namespace Point
open LinearMap

variable (E : Point) {W X Y Z : Type}
  [AddCommGroup W] [Module E.R W] [AddCommGroup X] [Module E.R X]
  [AddCommGroup Y] [Module E.R Y] [AddCommGroup Z] [Module E.R Z]

lemma length_le_target (f : X →ₗ[E.R] Y) (g : X →ₗ[E.R] Z)
    (le : ∀ x, f x = 0 → g x = 0) (epi : Function.Surjective g) :
    E.length Z ≤ E.length Y := calc
  _ = E.length (range g) := by rw [range_eq_top.mpr epi, E.length_top]
  _ ≤ E.length (range f) := by
    rw [E.length_range, E.length_range]
    exact E.h_mono Set.Subset.rfl (fun x hx => le x hx)
  _ ≤ _ := E.length_submodule_le _

set_option backward.isDefEq.respectTransparency.types false in
lemma rk_pair_ker {f : X →ₗ[E.R] Y} {g : X →ₗ[E.R] Z}
    (le : ∀ x, f x = 0 → g x = 0) (u : W →ₗ[E.R] X) (kill : ∀ w, g (u w) = 0)
    (fin : E.length Y ≠ ⊤) :
    E.rk g + E.rk (f ∘ₗ u) ≤ E.rk f := by
  let i : range f →ₗ[E.R] Z :=
    (ker f).liftQ g (fun x hx => le x hx) ∘ₗ (quotKerEquivRange f).symm.toLinearMap
  have eq : g = i ∘ₗ f.rangeRestrict := by
    ext x
    have h : f.quotKerEquivRange.symm (f.rangeRestrict x) = f.ker.mkQ x :=
      quotKerEquivRange_symm_apply_image f x _
    simp [i, h]
  have hy : E.length (range f) ≠ ⊤ := ne_top_of_le_ne_top fin (E.length_submodule_le _)
  have k := E.rk_sylvester i (f.rangeRestrict ∘ₗ u) hy
  rw [← comp_assoc, ← eq, show g ∘ₗ u = 0 from ext kill, rk_zero, zero_add,
      ← E.rk_comp_surjective i _ f.surjective_rangeRestrict, ← eq,
      ← E.rk_comp_injective (range f).subtype (f.rangeRestrict ∘ₗ u) Subtype.val_injective] at k
  exact k

lemma rk_le_ker_target {f : X →ₗ[E.R] Y} {g : X →ₗ[E.R] Z}
    (le : ∀ x, f x = 0 → g x = 0) (fin : E.length Y ≠ ⊤) :
    E.rk g ≤ E.rk f := by
  simpa using E.rk_pair_ker le (0 : X →ₗ[E.R] X) (by simp) fin

lemma zero_of_rk_le (f : X →ₗ[E.R] Y) (stone : E.Stone Y)
    (fin : E.length Y ≠ ⊤) (le : E.rk f ≤ 0) : f = 0 := by
  have h : (range f).subtype = 0 :=
    (E.rk_eq_zero _ stone (ne_top_of_le_ne_top fin (E.length_submodule_le _))).mp (by
      rw [E.rk_of_injective _ Subtype.val_injective]
      exact le.antisymm (E.rk_nonneg f))
  exact show (range f).subtype ∘ₗ f.rangeRestrict = 0 from by rw [h]; simp

lemma rk_add_target (f g : X →ₗ[E.R] Y) (fin : E.length Y ≠ ⊤) :
    E.rk (f + g) ≤ E.rk f + E.rk g := by
  apply E.rk_add_le' <;> exact ne_top_of_le_ne_top fin (E.length_submodule_le _)


lemma rk_add_masks (f g : Module.End E.R X) (ff : f*f=f) (gg : g*g=g)
    (gf : g*f=0) (fin : E.length X ≠ ⊤) : E.rk (f+g) = E.rk f + E.rk g := by
  refine (E.rk_add_le _ _ fin).antisymm ?_
  have a : (f+g) ∘ₗ f = f := by change (f+g)*f = _; rw [add_mul, ff, gf, add_zero]
  have b : g ∘ₗ (f+g) = g := by change g*(f+g) = _; rw [mul_add, gf, gg, zero_add]
  simpa only [a, b] using E.rk_pair (f+g) f g (by rw [a]; exact gf) fin

end Point

variable {p : ℕ}

namespace Local.Near.Cell
variable [Fact p.Prime]
variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (x y : Light p →+* Module.End E.R X)


lemma masks_adds (e : Module.End E.R X) (idem : e*e=e)
    (comm : ∀ a, Commute e (x a)) (fin : E.length X ≠ ⊤) :
    Adds (fun I : Gap p => E.rk (e * x I.zone.ind)) := by
  have eq (I J : Gap p) :
      e * x I.zone.ind * (e * x J.zone.ind) = e * x (I.zone.ind * J.zone.ind) := by
    rw [← mul_assoc, mul_assoc e _ e, ← (comm _).eq,
      ← mul_assoc, idem, map_mul, mul_assoc]
  intro I J K h
  dsimp only
  rw [h.zone_ind, map_add, mul_add]
  apply E.rk_add_masks _ _ _ _ _ fin
  · rw [eq, Sector.ind_mul_self]
  · rw [eq, Sector.ind_mul_self]
  · rw [eq, ← Sector.ind_inf, h.zone_disjoint.symm.eq_bot, Sector.ind_bot, map_zero, mul_zero]

lemma masks_bi (comm : ∀ a b, Commute (x a) (y b)) (fin : E.length X ≠ ⊤) :
    Bi (fun I J : Gap p => E.rk (x I.zone.ind * y J.zone.ind)) where
  x J I I' I'' h := by
    rw [(comm _ _).eq, (comm I.zone.ind _).eq, (comm I'.zone.ind _).eq]
    apply masks_adds x (y J.zone.ind) _ (fun _ => (comm _ _).symm) fin h
    rw [← map_mul, Sector.ind_mul_self]
  y I := masks_adds y (x I.zone.ind) (by rw [← map_mul, Sector.ind_mul_self]) (comm _) fin

end Local.Near.Cell


namespace Tower.Hom

variable {E : Point} {S T : Tower E.R}

lemma rk_image_quot (j : S ⟶t T) (e : T ⟶t T)
    (fl : j.coker.Flat p) (fin : E.length (j.coker.X 1) ≠ ⊤)
    (idem : e*e=e) (stable : ∀ n x, j.quot.f n (e.f n (j.f n x)) = 0)
    (n) :
    E.rk (j.quot.f n ∘ₗ e.f n) = n * E.rk (j.quot.f 1 ∘ₗ e.f 1) := by
  let ρ := j.desc (j.quot.comp e) stable
  have hi : ρ.comp ρ = ρ := by
    apply j.coker_ext
    intro i x
    change j.quot.f i ((e*e).f i x) = _
    rw [idem]
    rfl
  have a i : E.rk (j.quot.f i ∘ₗ e.f i) = E.rk (ρ.f i) := by
    have sq : ρ.f i ∘ₗ j.quot.f i = j.quot.f i ∘ₗ e.f i :=
      LinearMap.ext fun x => j.desc_quot (j.quot.comp e) stable i x
    rw [← sq, E.rk_comp_surjective (ρ.f i) _ (j.quot_surjective i)]
  rw [a, a]
  exact fl.rk_eq fin ρ hi n


lemma rk_unary (f e : T ⟶t T)
    (fl : f.coker.Flat p) (fin : E.length (f.coker.X 1) ≠ ⊤)
    (idem : e*e=e) (c : Commute e f) (n) :
    E.rk (f.quot.f n ∘ₗ e.f n) = n * E.rk (f.quot.f 1 ∘ₗ e.f 1) :=
  rk_image_quot f e fl fin idem (fun _ _ => by rw [commute_f _ _ c, quot_f]) n

lemma rk_double (f g e : T ⟶t T)
    (fl : (f.double g).Flat p) (fin : E.length ((f.double g).X 1) ≠ ⊤)
    (idem : e*e=e) (c : Commute e f) (d : Commute e g) (n) :
    E.rk ((f.pairQuot g).f n ∘ₗ e.f n) = n * E.rk ((f.pairQuot g).f 1 ∘ₗ e.f 1) :=
  rk_image_quot (f.stack g) e fl fin idem (fun i x => by
    change (f.pairQuot g).f i (e.f i (f.f i x.1 + g.f i x.2)) = _
    rw [map_add, map_add, commute_f _ _ c, commute_f _ _ d, pairQuot_left,
        pairQuot_right, add_zero]) n

end Tower.Hom


namespace Local.Near.Cell

variable {ℓ : ℝ}

structure SubBi (f : Cell ℓ → Cell ℓ → ℝ) : Prop where
  x (s) ⦃i j k⦄ : Join i j k → f k s ≤ f i s + f j s
  y (s) ⦃i j k⦄ : Join i j k → f s k ≤ f s i + f s j

lemma SubBi.slack {f g : Cell ℓ → Cell ℓ → ℝ} (sf : SubBi f) (bg : Bi g)
    (hℓ : 0 < ℓ) (i₀ j₀) (C : ℝ)
    (small : ∀ r i j, Thin r i j → i ≤ i₀ → j ≤ j₀ →
      f i j ≤ C*(1-r^5)*g i j) :
    f i₀ j₀ ≤ 0 := by
  suffices f i₀ j₀ ≤ C*(1-(1:ℝ)^5)*g i₀ j₀ by simpa
  have : Continuous (fun x => C*(1-x^5)*g i₀ j₀) := by fun_prop
  refine ge_of_tendsto (this.continuousWithinAt (s := Set.Iio 1) (x := 1)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by simp)] with r hr
  have h : 0 < min (-Real.log r) (min ℓ (Real.log 2)/4) :=
    lt_min (neg_pos.2 (Real.log_neg hr.1 hr.2)) (by positivity)

  refine subdiv h (fun j => j ≤ j₀ → f i₀ j ≤ C*(1-r^5)*g i₀ j) ?_ ?_ j₀ le_rfl
  · intro i j k hj x y z
    rw [bg.y i₀ hj, mul_add]
    exact (sf.y _ hj).trans (add_le_add (x (hj.left_le.trans z)) (y (hj.right_le.trans z)))
  · intro j hj z
    refine subdiv (mul_pos (sub_pos.mpr hr.2) j.width_pos)
      (fun i => i ≤ i₀ → f i j ≤ C*(1-r^5)*g i j) ?_ ?_ i₀ le_rfl
    · intro i l k hk x y d
      rw [bg.x j hk, mul_add]
      exact (sf.x _ hk).trans (add_le_add (x (hk.left_le.trans d)) (y (hk.right_le.trans d)))
    · intro i hi d
      exact small _ _ _ ⟨hr.1, hr.2, hj, hi⟩ d z

lemma amount_le {a L L' r j S T n K H : ℝ}
    (thin : r ∈ Set.Ioo (0:ℝ) 1) (l : 0 ≤ L) (linear : L = j / ℓ * L')
    (nn : 0 ≤ n) (ps : 0 ≤ S) (pt : 0 ≤ T) (s : S ≤ K) (t : T ≤ H)
    (bound : n*(r*S)*((r^4*T*j) / ℓ)*L' + a ≤ n*S*T*L) :
    a ≤ (n*K*H)*(1-r^5)*L := by
  calc
    _ ≤ n*S*T*L - n*(r*S)*((r^4*T*j) / ℓ)*L' := le_sub_iff_add_le'.mpr bound
    _ = n*S*T*(1-r^5)*L := by rw [linear]; ring
    _ ≤ _ := by
      have : 0 ≤ 1-r^5 := sub_nonneg.mpr (pow_le_one₀ thin.1.le thin.2.le)
      have := ps.trans s
      gcongr


variable [Fact p.Prime] (E : Point) {X Y Z : Type}
    [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    [AddCommGroup Z] [Module E.R Z]

lemma rk_sub_bi (x y : Light p →+* Module.End E.R Y)
    (u : X →ₗ[E.R] Y) (q : Y →ₗ[E.R] Z) (fin : E.length Z ≠ ⊤) :
    SubBi (fun i j : Gap p => E.rk (q ∘ₗ (x i.zone.ind * y j.zone.ind) ∘ₗ u)) := by
  constructor
  · intro s i j k h
    rw [h.zone_ind, map_add, add_mul, LinearMap.add_comp, LinearMap.comp_add]
    exact E.rk_add_target _ _ fin
  · intro s i j k h
    rw [h.zone_ind, map_add, mul_add, LinearMap.add_comp, LinearMap.comp_add]
    exact E.rk_add_target _ _ fin

end Local.Near.Cell

end OAI.NumberTheory.Langlands.BlochKato.TP
