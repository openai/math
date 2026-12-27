module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Rung
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Relative

/-!
# Reaching over a patch; finiteness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Z : QP ℚ} {F G H : Fabric X}
  {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X}
  {c : Z.space.AffChart} {x : X.space.All}

section

variable {d : X.space.AffChart} {s : Scale X} {r : X.space.All → ℂ}

/-- Multiply by a frame. -/
def scaleSect (F : Fabric X) (h : ∀ x ∈ d.region, s.Reg r x) :
    F.Sect d →ₗ[d.S] (F.twist s).Sect d where
  toFun y := {
    val := r • y.val
    valid hx := F.scale_in (h _ hx) (y.valid hx)
    out hx := by simp [y.out hx]
  }
  map_add' _ _ := Sect.val_injective (smul_add ..)
  map_smul' _ _ := Sect.val_injective (smul_comm ..)

theorem val_scaleSect (h : ∀ x ∈ d.region, s.Reg r x) (y : F.Sect d) :
    (F.scaleSect h y).val = r • y.val := rfl

theorem scaleSect_bijective (F : Fabric X)
    (h : ∀ x ∈ d.region, s.Reg r x)
    (k : ∀ x ∈ d.region, r x ≠ 0) :
    Function.Bijective (F.scaleSect h) := by
  constructor
  · exact fun _ _ e ↦ Sect.ext fun x hx ↦ smul_right_injective _ (k x hx)
      (congrArg (fun y ↦ y.val x) e)
  · intro y
    have m : F.On d.region (r⁻¹ • y.val) :=
      fun _ hx ↦ F.scale_out (h _ hx) (k _ hx) (y.valid hx)
    exact ⟨cut d m,Sect.ext fun x hx ↦ by
      rw [val_scaleSect,Pi.smul_apply',cut_val _ hx,Pi.smul_apply',Pi.inv_apply,smul_inv_smul₀ (k x hx)]⟩

end

namespace View

variable {a : X.space.All → ℂ} {i k : Bool}
  (v : View q ℓ a c i) (w : View q ℓ a c k)

theorem over (hx : x ∈ v.d.region) : x ∈ Fabric.over q c :=
  ((v.region _).mp hx).1

theorem ne (hx : x ∈ v.d.region) : u ℓ i x ≠ 0 :=
  ((v.region _).mp hx).2

theorem cover (e : i ≠ k) : Fabric.over q c ⊆ v.d.region ∪ w.d.region := by
  intro x hx
  obtain ⟨m,h⟩ := psVal_cover (ℓ.hom.allApp x)
  have tr : m = i ∨ m = k := by
    cases i <;> cases k <;> cases m <;> first | contradiction | exact .inl rfl | exact .inr rfl
  rcases tr with rfl|rfl
  · exact .inl ((v.region _).mpr ⟨hx,h⟩)
  · exact .inr ((w.region _).mpr ⟨hx,h⟩)

theorem value_ratio (e : i ≠ k) (hx : x ∈ v.d.region) :
    v.d.value v.t x = u ℓ k x / u ℓ i x := by
  have r : (!i) = k := by cases i <;> cases k <;> first | rfl | contradiction
  rw [v.value_t x hx,r]

theorem ne_t_iff (e : i ≠ k) (hx : x ∈ v.d.region) :
    v.d.value v.t x ≠ 0 ↔ x ∈ w.d.region := by
  rw [v.value_ratio e hx,div_ne_zero_iff,and_iff_left (v.ne hx),
    w.region]
  exact (and_iff_right (v.over hx)).symm

theorem mutual_t (e : i ≠ k) (hx : x ∈ v.d.region) (hy : x ∈ w.d.region) :
    v.d.value v.t x * w.d.value w.t x = 1 := by
  rw [v.value_ratio e hx,w.value_ratio e.symm hy]
  rw [div_mul_div_comm,mul_comm,div_self (mul_ne_zero (v.ne hx) (w.ne hy))]

/-- Reaching: global (over base chart) sections generate on this chart,
using only polynomials in the patch coordinate. -/
def Reaching (F : Fabric X) : Prop :=
  ∃ P, P.FG ∧ ∀ y, Reach (F.localizeAt v.maps) v.t P y

private theorem reg_n (n : ℕ) :
    ∀ x ∈ v.d.region, Scale.Reg (twistLine ℓ ^ n) (u ℓ i ^ n) x :=
  fun _ _ ↦ (u_reg ..).pow n

private theorem eventually_extend (h : F.Co) (s : F.Sect v.d) :
    ∀ᶠ n : ℕ in atTop, ∃ y, (F.twist (twistLine ℓ ^ n)).localizeAt v.maps y =
      F.scaleSect (v.reg_n n) s := by
  filter_upwards [h.extend_twist (over_open q c) (fun _ _ ↦ u_reg ℓ i _)
    (fun _ hx k ↦ s.valid ((v.region _).mpr ⟨hx,k⟩))] with n hn
  exact ⟨relativeSect hn,Sect.ext fun _ hx ↦ by
    rw [val_local _ _ hx,field_relativeSect _ (v.over hx),val_scaleSect]⟩

theorem eventually_reaching (h : F.Co) :
    ∀ᶠ n : ℕ in atTop, v.Reaching (F.twist (twistLine ℓ ^ n)) := by
  have := h.finite v.d
  obtain ⟨_,s,hs⟩ := Module.Finite.exists_fin (R := v.d.S) (M := F.Sect v.d)
  filter_upwards [eventually_all.mpr fun j ↦ v.eventually_extend h (s j),
    eventually_all.mpr fun j ↦ v.eventually_extend h (v.e • s j)] with n h1 h2
  choose p hp using h1
  choose r hr using h2
  have gen : Submodule.span v.d.S (Set.range (F.scaleSect (v.reg_n n) ∘ s)) = ⊤ := by
    rw [Set.range_comp,←Submodule.map_span,hs,Submodule.map_top,LinearMap.range_eq_top]
    exact (F.scaleSect_bijective _ (fun x hx ↦ by rw [Pi.pow_apply]; exact pow_ne_zero n (v.ne hx))).2
  refine ⟨_,Submodule.fg_span ((Set.finite_range p).union (Set.finite_range r)),
    Reach.of_span gen v.basis.surjective ?_⟩
  rintro _ ⟨b,rfl⟩
  constructor
  · rw [Function.comp_apply,←hp]
    exact .of_mem (Submodule.subset_span (.inl ⟨_,rfl⟩))
  · rw [Function.comp_apply,←map_smul,←hr]
    exact .of_mem (Submodule.subset_span (.inr ⟨_,rfl⟩))

variable {v w}

theorem Reaching.reach (h : v.Reaching F) (s : F.Sect v.d) :
    Reach (F.localizeAt v.maps) v.t ⊤ s :=
  have ⟨_,_,k⟩ := h; (k s).mono le_top

theorem Reaching.span (h : v.Reaching F) :
    Submodule.span v.d.S (Set.range (F.localizeAt v.maps)) = ⊤ :=
  top_unique fun _ _ ↦ (h.reach _).span


variable {P : Submodule c.S ((F.push q).Sect c)}

/-- Reciprocal polynomial. -/
private theorem reverse_poly (v : View q ℓ a c i) (e : i ≠ k)
    {n y} (h : Rung (F.localizeAt w.maps) w.t P n y) :
    ∃ s, Rung (F.localizeAt v.maps) v.t P (n+1) s ∧
      ∀ x ∈ v.d.region, x ∈ w.d.region →
        s.val x = (v.d.value v.t x)^n • y.val x := by
  induction h with
  | void => exact ⟨_,.zero,by simp⟩
  | @step n _ _ hm _ ih =>
    obtain ⟨s,hs,j⟩ := ih
    have b : Rung (F.localizeAt v.maps) v.t P 1 _ := .of_mem hm
    refine ⟨_,((b.shifts (n+1)).mono (by omega)).add (hs.mono (by omega)),?_⟩
    intro x hx hy
    simp only [Sect.val_add,Sect.val_smul,Pi.add_apply,Pi.smul_apply',j x hx hy,
      val_local _ _ hx,val_local _ _ hy,v.d.value_pow hx,smul_add]
    rw [←mul_smul,pow_succ,mul_assoc,v.mutual_t w e hx hy,mul_one]

private theorem opposite (v : View q ℓ a c i) (e : i ≠ k)
    (h : ∀ y, Reach (F.localizeAt w.maps) w.t P y)
    (m : (F.push q).Sect c) :
    ∃ n : ℕ, Rung (F.localizeAt v.maps) v.t P (n+1)
      (v.t^n • F.localizeAt v.maps m) := by
  obtain ⟨n,r⟩ := h (F.localizeAt w.maps m)
  obtain ⟨s,hs,j⟩ := reverse_poly v e r
  have z : v.t^(n+1) • F.localizeAt v.maps m = v.t • s := by
    refine Sect.ext fun x hx ↦ ?_
    rw [Sect.val_smul,Sect.val_smul,Pi.smul_apply',Pi.smul_apply',
      v.d.value_pow hx,pow_succ',mul_smul]
    by_cases u : v.d.value v.t x = 0
    · simp [u]
    · have hy := (v.ne_t_iff w e hx).mp u
      rw [j x hx hy,val_local _ _ hx,val_local _ _ hy]
  exact ⟨n+1,by rw [z]; exact hs.shift⟩

theorem Reaching.finite (e : i ≠ k) (h : v.Reaching F) (l : w.Reaching F) :
    Module.Finite c.S ((F.push q).Sect c) := by
  have := noeth Z c
  obtain ⟨P,m,h⟩ := h
  obtain ⟨Q,n,l⟩ := l
  have p y : Reach _ _ (P ⊔ Q) y := (h y).mono le_sup_left
  have r y : Reach _ _ (P ⊔ Q) y := (l y).mono le_sup_right
  exact finite_of_opposites (m.sup n) p r (opposite v e r) (opposite w e.symm p)
    (fun _ _ ↦ ext_local _ _ (v.cover w e))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.View
