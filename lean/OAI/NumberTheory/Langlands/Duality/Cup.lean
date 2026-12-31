module

public import OAI.NumberTheory.Langlands.Duality.Lift
public import OAI.NumberTheory.Langlands.Duality.Pairing
public import OAI.GroupTheory.Langlands.GC.GMod.Pair.Cup
import OAI.GroupTheory.Langlands.GC.GMod.LowMap

/-!
# Rational Tate pairing via additive characters
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open GroupTheory.Langlands

open GC (GMod)
open scoped Space
open Function Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] {D : GMod G}

def Represents (z : D.H 2) (f : G → G → D) : Prop :=
  ∃ x, D.cx.d 2 x = 0 ∧ D.cx.cls x = z ∧ ∀ g h, D.eval2 x g h = f g h

theorem Represents.eq {z z' : D.H 2} {f f'} (h : Represents z f)
    (h' : Represents z' f') (e : ∀ g h, f g h = f' g h) : z = z' := by
  obtain ⟨x,_,rfl,h⟩ := h
  obtain ⟨y,_,rfl,h'⟩ := h'
  exact congrArg _ (D.eval2_inj (by ext; rw [h,h',e]))

theorem Represents.zero {z : D.H 2} {f} (h : Represents z f)
    (e : ∀ g h, f g h = 0) : z = 0 := by
  obtain ⟨x,_,rfl,h⟩ := h
  rw [show x = 0 from D.eval2_inj (by ext; rw [map_zero,h,e]; rfl), D.cx.cls_zero]

variable [IsTopologicalGroup G]

theorem Represents.of_primitive {z : D.H 2} {f} (h : Represents z f)
    {t : G → D} (ht : Continuous t)
    (e : ∀ g h, D.ρ g (t h) - (t (g*h) - t g) = f g h) :
    z = 0 := by
  obtain ⟨x,hx,rfl,h⟩ := h
  exact (D.cls2_eq_zero hx).mpr ⟨t,ht,fun g i => (e g i).trans (h g i).symm⟩

def cup11 {A B} (e : GMod.Pair A B D) : A.H 1 →+ B.H 1 →+ D.H 2 :=
  e.cup (show 1+1=2 from rfl)

theorem represents_cup {A B} (e : GMod.Pair A B D) (x y) :
    Represents (cup11 e (classOne A x) (classOne B y))
      (fun g h => e.mul (x.val g) (B.ρ g (y.val h))) := by
  obtain ⟨x,rfl⟩ := (cycleEquiv A).surjective x
  obtain ⟨y,rfl⟩ := (cycleEquiv B).surjective y
  rw [classOne_cycle,classOne_cycle]
  exact ⟨_,e.cxPair.cycle (show 1+1=2 from rfl) x.prop y.prop,
    (e.cxPair.cup_cls _ x.prop y.prop).symm, e.eval2_mul_11 _ _⟩

variable {χ : G → ℚ_[p]} {X Y : FRep ℚ_[p] G}

namespace Form

variable (P : Form χ X Y) (w : Phase χ D)
variable (hX : X.IsContinuous) (hY : Y.IsContinuous)

def cup (c : ℚ_[p]) : X.H1 →+ Y.H1 →+ D.H 2 :=
  GC.biadd (fun x y => cup11 (P.pair w hX hY c) (toOne hX x) (toOne hY y))
    (by simp) (by simp)

theorem represents (c) (x : X.Z1) (y : Y.Z1) :
    Represents (P.cup w hX hY c (X.mkH1 x) (Y.mkH1 y))
      (fun g h => w.f (c * P.b (x g) (Y.ρ g (y h)))) := by
  change Represents (cup11 _ (toOne hX _) (toOne hY _)) _
  rw [toOne_mk,toOne_mk]
  exact represents_cup ..

theorem cup_smul_left (c d : ℚ_[p]) (x : X.H1) (y) :
    P.cup w hX hY c (d • x) y = P.cup w hX hY (c*d) x y := by
  obtain ⟨x,rfl⟩ := X.mkH1_surjective x
  obtain ⟨y,rfl⟩ := Y.mkH1_surjective y
  rw [← map_smul]
  exact Represents.eq (P.represents ..) (P.represents ..)
    fun g h => by simp [mul_assoc]

theorem cup_smul_right (c d : ℚ_[p]) (x) (y : Y.H1) :
    P.cup w hX hY c x (d • y) = P.cup w hX hY (c*d) x y := by
  obtain ⟨x,rfl⟩ := X.mkH1_surjective x
  obtain ⟨y,rfl⟩ := Y.mkH1_surjective y
  rw [← map_smul]
  exact Represents.eq (P.represents ..) (P.represents ..)
    fun g h => by simp [mul_assoc]

theorem cup_add (c d : ℚ_[p]) (x y) :
    P.cup w hX hY (c+d) x y = P.cup w hX hY c x y + P.cup w hX hY d x y := by
  have h (a : ℚ_[p]) : P.cup w hX hY a x y = P.cup w hX hY 1 x (a • y) := by
    rw [cup_smul_right, one_mul]
  rw [h (c+d), h c, h d, add_smul, map_add]

omit [IsTopologicalGroup G] in
private theorem zCont (z : X.Z1) (hX : X.IsContinuous) : Continuous (⇑z : G → X) :=
  (solOne hX z).prop.1

variable [CompactSpace G]

theorem cup_small (x y) : ∀ᶠ c in 𝓝 0, P.cup w hX hY c x y = 0 := by
  obtain ⟨x,rfl⟩ := X.mkH1_surjective x
  obtain ⟨y,rfl⟩ := Y.mkH1_surjective y
  have hc : Continuous (fun z : G × G => ‖P.b (x z.1) (Y.ρ z.1 (y z.2))‖) :=
    (P.continuous.comp (((zCont x hX).comp continuous_fst).prodMk
      (hY.action.comp (continuous_fst.prodMk ((zCont y hY).comp continuous_snd))))).norm
  obtain ⟨M,hM⟩ := (isCompact_range hc).bddAbove
  have hm : Tendsto (fun c : ℚ_[p] => ‖c‖ * M) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm (E := ℚ_[p])).mul_const M).tendsto 0
  filter_upwards [hm.eventually (gt_mem_nhds zero_lt_one)] with c hc
  refine Represents.zero (P.represents ..) (fun g h => (w.ker _).mpr ?_)

  rw [norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (hM ⟨(g,h),rfl⟩) (norm_nonneg _)) hc.le

variable (inv : D.H 2 →+ QZ)

theorem exists_tate :
    ∃ t : X.H1 →ₗ[ℚ_[p]] Y.H1 →ₗ[ℚ_[p]] ℚ_[p], ∀ x y c,
      fract p (c * t x y) = inv (P.cup w hX hY c x y) := by
  have h (x y) : ∃ a, ∀ c, fract p (c * a) = inv (P.cup w hX hY c x y) := by
    let f := AddMonoidHom.mk' (fun c => P.cup w hX hY c x y) fun _ _ => P.cup_add ..
    refine (principal (inv.comp f) ?_).exists
    filter_upwards [P.cup_small w hX hY x y] with c hc
    change inv _ = _
    rw [show f c = _ from hc, map_zero]
  choose t ht using h
  refine ⟨LinearMap.mk₂ _ t ?_ ?_ ?_ ?_, ht⟩
  · exact fun _ _ _ => fract_inj fun _ => by simp [mul_add, ht]
  · exact fun _ _ _ => fract_inj fun _ => by
      rw [ht, smul_eq_mul, ← mul_assoc, ht, cup_smul_left]
  · exact fun _ _ _ => fract_inj fun _ => by simp [mul_add, ht]
  · exact fun _ _ _ => fract_inj fun _ => by
      rw [ht, smul_eq_mul, ← mul_assoc, ht, cup_smul_right]

/-- Pairing valued in ℚp. -/
@[no_expose] def tatePair : X.H1 →ₗ[ℚ_[p]] Y.H1 →ₗ[ℚ_[p]] ℚ_[p] :=
  (P.exists_tate w hX hY inv).choose

theorem tatePair_spec (x y c) :
    fract p (c * P.tatePair w hX hY inv x y) =
      inv (P.cup w hX hY c x y) :=
  (P.exists_tate w hX hY inv).choose_spec ..

/-- Coboundary criterion, before mapping to roots of unity. -/
def Primitive (x : X.Z1) (y : Y.Z1) : Prop :=
  ∃ t : G → ℚ_[p], Continuous t ∧
    ∀ g h, χ g * t h - (t (g*h) - t g) = P.b (x g) (Y.ρ g (y h))

theorem tatePair_zero {x y} (h : P.Primitive x y) :
    P.tatePair w hX hY inv (X.mkH1 x) (Y.mkH1 y) = 0 := by
  obtain ⟨t,ct,ht⟩ := h
  refine fract_inj fun c => ?_
  rw [tatePair_spec, mul_zero, map_zero]
  suffices P.cup w hX hY c (X.mkH1 x) (Y.mkH1 y) = 0 by rw [this, map_zero]
  refine Represents.of_primitive (P.represents ..)
    (t := fun g => w.f (c * t g)) (w.continuous.comp (continuous_const.mul ct)) ?_
  intro g h
  rw [← w.equiv, mul_left_comm, ← map_sub, ← map_sub, ← mul_sub, ← mul_sub, ht]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Primitive.flip {P : Form χ X Y}
    (hX : X.IsContinuous) (hY : Y.IsContinuous)
    {x y} (h : P.Primitive x y) : P.flip.Primitive y x := by
  obtain ⟨t,ct,ht⟩ := h
  refine ⟨fun g => -P.b (x g) (y g) - t g,
    (P.continuous.comp ((zCont x hX).prodMk (zCont y hY))).neg.sub ct, ?_⟩
  intro g h
  change _ = P.b (X.ρ g (x h)) (y g)
  beta_reduce
  rw [x.map_mul,y.map_mul,map_add]
  simp only [map_add,LinearMap.add_apply,P.equiv]
  rw [← ht g h, mul_sub, mul_neg]
  abel

end Form

section

variable {A B A₁ A₂ B₁ B₂ : GMod G}

private theorem repr_map
    (e : GMod.Pair A₁ B₁ D) (f : GMod.Hom A A₁) (r : GMod.Hom B B₁)
    (x y) :
    Represents (cup11 e (f.H 1 (classOne A x)) (r.H 1 (classOne B y)))
      (fun g h => e.mul (f.f (x.val g)) (r.f (B.ρ g (y.val h)))) := by
  rw [classOne_map f x ⟨_,cocEq.map_sol f x.prop⟩ (fun _ => rfl),
    classOne_map r y ⟨_,cocEq.map_sol r y.prop⟩ (fun _ => rfl)]
  simp_rw [r.comm]
  exact represents_cup ..

theorem cup11_compat
    (e₁ : GMod.Pair A₁ B₁ D) (e₂ : GMod.Pair A₂ B₂ D)
    (f₁ : GMod.Hom A A₁) (f₂ : GMod.Hom A A₂)
    (r₁ : GMod.Hom B B₁) (r₂ : GMod.Hom B B₂)
    (he : ∀ x y, e₁.mul (f₁.f x) (r₁.f y) = e₂.mul (f₂.f x) (r₂.f y)) (x y) :
    cup11 e₁ (f₁.H 1 x) (r₁.H 1 y) = cup11 e₂ (f₂.H 1 x) (r₂.H 1 y) := by
  obtain ⟨x,rfl⟩ := classOne_surj _ x
  obtain ⟨y,rfl⟩ := classOne_surj _ y
  exact Represents.eq (repr_map ..) (repr_map ..) fun _ _ => he ..

end

variable [CompactSpace G]

theorem Form.Dual.tate_injective {P : Form χ X Y}
    (w : Phase χ D) (inv : D.H 2 →+ QZ)
    {I : Type} [Finite I] {L : Lat X I} {M : Lat Y I}
    (H : P.Dual L M) (fin : ∀ n, Finite ((M.red n).H 1))
    (dual : ∀ n (e : GMod.Pair (L.red n) (M.red n) D),
      GC.Nondegenerate e.mul → GC.SeparatesLeft (GC.post inv (cup11 e))) :
    Injective (P.tatePair w L.cont M.cont inv) := by
  let t := P.tatePair w L.cont M.cont inv
  rw [injective_iff_map_eq_zero]
  intro x hx
  change t x = _ at hx
  obtain ⟨l,a,ha⟩ := L.lift_rational (toOne L.cont x)
  have zero (c) (y) :
      inv (cup11 (P.pair w L.cont M.cont c) (L.inclusion.H 1 a) y) = 0 := by
    obtain ⟨y,rfl⟩ := (toOne_bijective M.cont).2 y
    rw [ha, ← map_nsmul]
    change inv (P.cup w L.cont M.cont c (p ^ l • x) y) = _
    rw [← P.tatePair_spec]
    change fract p (c * t _ y) = 0
    rw [map_nsmul, hx, smul_zero, LinearMap.zero_apply, mul_zero, map_zero]

  obtain ⟨k,hk⟩ := M.lift_reduction fin
  have ka : p^k • a = 0 := by
    refine L.full_ext _ (fun n => ?_)
    obtain ⟨e,hnd,he⟩ := H.finite_pair w n
    apply dual n e hnd
    intro y
    obtain ⟨b,hb⟩ := hk n y
    let e' := P.pair w L.cont M.cont (gen p n)
    rw [GC.post_apply, map_nsmul, map_nsmul, AddMonoidHom.smul_apply, ← map_nsmul, ← hb]
    rw [cup11_compat e e' _ L.inclusion _ M.inclusion he a b]
    exact zero _ _
  have ex : (p^k * p^l) • x = 0 := by
    apply (toOne_bijective L.cont).1
    rw [map_zero, map_nsmul, mul_smul, ← ha, ← map_nsmul, ka, map_zero]
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p]] at ex
  exact (smul_eq_zero.mp ex).resolve_left (by simp [NeZero.ne p])

end OAI.NumberTheory.Langlands.Duality
