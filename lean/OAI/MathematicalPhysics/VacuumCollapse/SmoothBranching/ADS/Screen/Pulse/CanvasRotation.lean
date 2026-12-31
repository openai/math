module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPolar

/-!
# Angular and spatial differentiation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

variable [Zoom] [KmanTheory] [ArcTheory]

variable {n : ℕ}

omit [KmanTheory] [ArcTheory] in
lemma krad_nonzero {x : KV (n+1)} (hx : x ≠ 0) : krad x ≠ 0 :=
  fun h => hx (by rw [← KSph.krad_smul_toSph x, h, zero_smul])

omit [ArcTheory] in
lemma holAt_krad {x : KV n} (hx : x ≠ 0) : HolAt krad x :=
  let ⟨_, h⟩ := exists_low hx
  ⟨_, (regularZ_krad ..).hol _ h⟩

omit [ArcTheory] in
lemma holAt_toSph {x : KV (n+1)} (hx : x ≠ 0) : HolAt (fun u => (KSph.toSph u).1) x :=
  let ⟨p, h⟩ := exists_low hx
  ⟨p, fun _ ha m => ((regularZ_toSph ..).hol _ h ha m).ksph_val⟩

lemma hasDifZ_krad {x : KV (n+1)} (hx : x ≠ 0) (v) :
    HasDifZ krad x v ((KSph.toSph x).1 ⬝ᵥ v) := by
  have h := (holAt_krad hx).hasDifZ v
  have eq := (h.mul h).difZ
  have e : difZ (fun y => y ⬝ᵥ y) x v = v ⬝ᵥ x + x ⬝ᵥ v :=
    ((HasDifZ.id (x:=x) (v:=v)).bilinear .id (dotProductBilin K K)).difZ
  simp only [← sq, krad_sq, e, dotProduct_comm v x] at eq
  refine h.congr_value (mul_left_cancel₀ (krad_nonzero hx) ?_)
  rw [← smul_eq_mul (krad x) (_ ⬝ᵥ v), ← smul_dotProduct, KSph.krad_smul_toSph]
  linear_combination -eq/2

lemma hasDifZ_toSph {x : KV (n+1)} (hx : x ≠ 0) (v) :
    HasDifZ (fun u => (KSph.toSph u).1) x v
      ((krad x)⁻¹ • (v - ((KSph.toSph x).1 ⬝ᵥ v) • (KSph.toSph x).1)) := by
  have h := (holAt_toSph hx).hasDifZ v
  have e := ((hasDifZ_krad hx v).smul h).difZ
  simp only [KSph.krad_smul_toSph, HasDifZ.id.difZ] at e
  refine h.congr_value ?_
  rw [sub_eq_iff_eq_add'.mpr e, inv_smul_smul₀ (krad_nonzero hx)]

omit [KmanTheory] [ArcTheory] in
lemma hasDifZ_space (x v : KV 4) : HasDifZ space x v (space v) :=
  HasDifZ.id.linear (⟨⟨space, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : KV 4 →ₗ[K] KV 3)

lemma hasDifZ_dirAt {x : KV 4} (hx : space x ≠ 0) (v) :
    HasDifZ (fun u => (dirAt u).1) x v
      ((krad (space x))⁻¹ • (space v - ((dirAt x).1 ⬝ᵥ space v) • (dirAt x).1)) :=
  ((hasDifZ_space x v).comp (holAt_toSph hx)).congr_value (hasDifZ_toSph hx _).difZ

lemma hasDifZ_rhoAt {x : KV 4} (hx : space x ≠ 0) (v) :
    HasDifZ rhoAt x v (2 * ((dirAt x).1 ⬝ᵥ space v)) :=
  (((hasDifZ_space x v).comp (holAt_krad hx)).congr_value
    (hasDifZ_krad hx _).difZ).const_smul 2

lemma hasDifZ_angleAt [ElemTheory] {x : KV 4} (hx : space x ≠ 0) (v) :
    HasDifZ angleAt x v
      (2 * ((dirAt x).1 ⬝ᵥ space v) / (1 + krad (space x) ^ 2)) := by
  refine ((hasDifZ_rhoAt hx v).comp ⟨_, hol_angle _⟩).congr_value ?_
  rw [(hasDifZ_angle _ _).difZ, rhoAt, mul_div_cancel_left₀ _ two_ne_zero]

variable {A C B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

omit [KmanTheory] in
lemma difZ_split {f : A × C → B} {a : A} {b : C} (hf : HolAt f (a,b)) (u v) :
    difZ f (a,b) (u,v) = difZ (fun x => f (x,b)) a u + difZ (fun y => f (a,y)) b v := by
  have l := (((HasDifZ.id (x:=a) (v:=u)).pair (.const b)).comp hf).difZ
  have r := (((HasDifZ.const a).pair (HasDifZ.id (x:=b) (v:=v))).comp hf).difZ
  rw [l, r, ← hf.difZ_dir_add, Prod.mk_add_mk, add_zero, zero_add]

variable {r : ℝ}

lemma hasDifZ_comp_pair {f : A → KS2 → B}
    {X : Type} [Add X] [SMul K X] {a : X → A} {b : X → KS2} {x v : X}
    (hf : Hol (Function.uncurry f) (kBall r (a x, b x)))
    {u w} (ha : HasDifZ a x v u) (hb : HasDifZ (fun z => (b z).1) x v w) :
    HasDifZ (fun z => f (a z) (b z)) x v
      (difZ (fun y => f y (b x)) (a x) u +
        ∑ i, cross3 (b x).1 w i • kRderiv i (f (a x)) (b x)) := by
  have hr := le_max_right r 0
  have he := exactPrice_ksph_val (b x)
  have m := (tightZ_toSph 2).mapsTo hr _ he
  rw [KSph.toSph_val_self] at m
  have h : HolAt (fun z : A × KV 3 => f z.1 (KSph.toSph z.2)) (a x, (b x).1) := by
    refine ⟨_, (hf.mono (kBall_anti (le_max_left r 0))).comp
      (U:=kBall (max r 0) (a x, (b x).1))
      (.pair (.fst .id) ((((tightZ_toSph 2).regularZ hr).hol _ he).comp (.snd .id)
        fun _ hz => (mem_kBall_prod.mp hz).2)) fun _ hz => ?_⟩
    exact mem_kBall_prod.mpr ⟨(mem_kBall_prod.mp hz).1, m (mem_kBall_prod.mp hz).2⟩
  have h₁ : Hol (f (a x)) (kBall r (b x)) :=
    hf.comp (.pair (.const _) .id) fun _ hz => mem_kBall_prod.mpr ⟨mem_kBall, hz⟩
  have d := (ha.pair hb).comp h
  simp only [KSph.toSph_val_self, difZ_split h, (hasDifZ_pull_ks2 h₁ w).difZ] at d
  exact d

variable [ElemTheory]

lemma hasDifZ_polar {x : KV 4} (hx : space x ≠ 0) {f : K → KS2 → B}
    (hf : Hol (Function.uncurry f) (kBall r (angleAt x, dirAt x))) (v) :
    HasDifZ (fun z => f (angleAt z) (dirAt z)) x v
      ((2 / (1 + krad (space x) ^ 2) * ((dirAt x).1 ⬝ᵥ space v)) •
        difZ (fun y => f y (dirAt x)) (angleAt x) 1 +
      (krad (space x))⁻¹ •
        ∑ i, cross3 (dirAt x).1 (space v) i • kRderiv i (f (angleAt x)) (dirAt x)) := by
  have h : HolAt (fun y => f y (dirAt x)) (angleAt x) :=
    ⟨r, hf.comp (.pair .id (.const _)) fun _ hy => mem_kBall_prod.mpr ⟨hy, mem_kBall⟩⟩
  refine (hasDifZ_comp_pair hf (hasDifZ_angleAt hx v) (hasDifZ_dirAt hx v)).congr_value ?_
  rw [h.difZ_eq_smul, mul_div_right_comm, Finset.smul_sum, kcross3_smul,
    kcross3_sub, kcross3_smul, kcross3_self, smul_zero, sub_zero]
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

omit [ElemTheory] [KmanTheory] [ArcTheory] in
lemma grad_dot (f : KS2 → K) (n : KS2) (w : KV 3) :
    KS2.grad f n ⬝ᵥ w = ∑ i, cross3 n.1 w i * kRderiv i f n := by
  rw [KS2.grad, kcross3_dot, dotProduct_comm]
  rfl

lemma hasDifZ_spatial {x : KV 4} (hx : space x ≠ 0) {f : K → KS2 → K}
    (hf : Hol (Function.uncurry f) (kBall r (angleAt x, dirAt x))) (i : Fin 3) :
    HasDifZ (fun z => f (angleAt z) (dirAt z)) x (Pi.single i.succ 1)
      (2 / (1 + krad (space x) ^ 2) * (dirAt x).1 i *
        difZ (fun y => f y (dirAt x)) (angleAt x) 1 +
      (krad (space x))⁻¹ * KS2.grad (f (angleAt x)) (dirAt x) i) := by
  refine (hasDifZ_polar hx hf _).congr_value ?_
  rw [show space (Pi.single i.succ (1 : K)) = Pi.single i 1 by
    funext; simp [space, Pi.single_apply]]
  simp only [smul_eq_mul, ← grad_dot, dotProduct_single, mul_one]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
