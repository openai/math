module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Scale

/-!
# Scalar semantics for fields along closed strata

We use the edge and reflection argument to extend a signed symbol
of units across the complement of an open. Compare the appendix to
Scholl, *An introduction to Kato’s Euler systems*.

The category Tint will let all face cancellations
be on the nose. A tint has support set and field validity predicate;
maps are scalars with nonincreasing support.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

variable {I : Type}

/-- Indicator as idempotent. -/
def mask (D : Set I) : I → ℂ := D.indicator (fun _ => 1)

@[simp] theorem mask_in {D : Set I} {x} (h : x ∈ D) : mask D x = 1 := Set.indicator_of_mem h _
@[simp] theorem mask_out {D : Set I} {x} (h : x ∉ D) : mask D x = 0 :=
  Set.indicator_of_notMem h _

theorem mask_mul {D E : Set I} (h : E ⊆ D) :
    mask D * mask E = mask E := by
  funext x
  by_cases hx : x ∈ E
  · simp [hx, h hx]
  · simp [hx]

@[simp] theorem mask_univ : mask (Set.univ : Set I) = 1 :=
  funext fun _ => mask_in (Set.mem_univ _)

/-- Field-validity on a scalar space, with prescribed support bound. -/
@[ext]
structure Tint (X : QP ℚ) where
  D : Set X.space.All
  Valid : (X.space.All → ℂ) → X.space.All → Prop
  event {v x} : Valid v x → ∀ᶠ y in 𝓝 x, Valid v y
  cong {v w x} : Valid v x → v =ᶠ[𝓝 x] w → Valid w x
  zero (x) : Valid 0 x
  add {v w x} : Valid v x → Valid w x → Valid (v + w) x
  mul {f v x} : AlgAt f x → Valid v x → Valid (f*v) x
  van {v x} : Valid v x → x ∉ D → v x = 0

variable {X : QP ℚ}

namespace Tint

@[instance_reducible] def fabric (A : Tint X) : Fabric X where
  fiber _ := ℂ
  Valid := A.Valid
  event := A.event
  cong := A.cong
  zero := A.zero
  add := A.add
  smul := A.mul

/-- Arrow has shrinking support, scalar supported on target. -/
@[ext] structure Hom (A B : Tint X) where
  val : X.space.All → ℂ
  sub : B.D ⊆ A.D
  van {x} : x ∉ B.D → val x = 0
  valid {v x} : A.Valid v x → B.Valid (val*v) x

instance : Category (Tint X) where
  Hom := Hom
  id A := ⟨mask A.D, Set.Subset.rfl, mask_out, by
    intro v x h
    refine A.cong h ?_
    filter_upwards [A.event h] with y hy
    by_cases k : y ∈ A.D
    · simp [k]
    · simp [k, A.van hy k]⟩
  comp f g := ⟨f.val * g.val, g.sub.trans f.sub,
    fun h => mul_eq_zero_of_right _ (g.van h),
    fun h => by rw [mul_comm f.val, mul_assoc]; exact g.valid (f.valid h)⟩
  id_comp {A B} f := Hom.ext <| funext fun x => by
    change mask _ _ * f.val x = _
    by_cases h : x ∈ B.D
    · rw [mask_in (f.sub h), one_mul]
    · rw [f.van h, mul_zero]
  comp_id {A B} f := Hom.ext <| funext fun x => by
    change f.val x * mask _ _ = _
    by_cases h : x ∈ B.D
    · rw [mask_in h, mul_one]
    · rw [f.van h, zero_mul]
  assoc f g h := Hom.ext (mul_assoc f.val g.val h.val)

variable {A B C : Tint X}

theorem hom_ext {f g : A ⟶ B} (e : f.val = g.val) : f = g := Hom.ext e

@[simp] theorem id_val : (𝟙 A : A ⟶ A).val = mask A.D := rfl
@[simp] theorem comp_val (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).val = f.val * g.val := rfl

open Classical in
def pad (f : A ⟶ B) (x : X.space.All) : ℂ :=
  if x ∈ A.D then f.val x else 1

variable {x : X.space.All} {v : X.space.All → ℂ}

theorem pad_act (f : A ⟶ B) (h : A.Valid v x) :
    pad f x * v x = f.val x * v x := by
  by_cases hx : x ∈ A.D
  · rw [pad, _root_.ite_eq_left hx]
  · simp [A.van h hx]

theorem pad_comp (f : A ⟶ B) (g : B ⟶ C) (x) :
    pad (f ≫ g) x = pad g x * pad f x := by
  by_cases h : x ∈ B.D
  · simp [pad, h, f.sub h, mul_comm]
  · by_cases k : x ∈ A.D
    · simp [pad, h, k, f.van h]
    · simp [pad, h, k]

def map (f : A ⟶ B) : A.fabric ⟶ B.fabric where
  atPt x := LinearMap.mulLeft ℂ (pad f x)
  valid' h := B.cong (f.valid h) ((A.event h).mono fun _ hy => (pad_act f hy).symm)

theorem map_apply (f : A ⟶ B) (x) (z : ℂ) :
    (map f).atPt x z = pad f x * z := rfl

theorem map_act (f : A ⟶ B) (h : A.Valid v x) :
    (map f).act v x = f.val x * v x := pad_act f h

def field : Tint X ⥤ Fabric X where
  obj := fabric
  map := map
  map_id A := Fabric.hom_ext fun x z => by
    change pad _ _ * (z:ℂ) = (z:ℂ)
    by_cases h : x ∈ A.D <;> simp [pad, h]
  map_comp f g := Fabric.hom_ext fun x z => by
    change pad _ _ * (z:ℂ) = pad _ _ * (pad _ _ * z)
    rw [pad_comp, mul_assoc]

/-- Short exact on valid germs, in scalars. -/
structure Short (a b c : Tint X) (r s : X.space.All → ℂ) : Prop where
  cancel : r * s = 0
  thin {v x : _} : a.Valid v x → r * v =ᶠ[𝓝 x] 0 → v =ᶠ[𝓝 x] 0
  thick {w x : _} : c.Valid w x → ∃ v, b.Valid v x ∧ s * v =ᶠ[𝓝 x] w
  lift {w x : _} : b.Valid w x → s * w =ᶠ[𝓝 x] 0 → ∃ v, a.Valid v x ∧ r * v =ᶠ[𝓝 x] w

theorem ev_act (f : A ⟶ B) (h : A.Valid v x) :
    (fun y => ((map f).act v y : ℂ)) =ᶠ[𝓝 x] f.val * v :=
  (A.event h).mono fun _ => map_act f

theorem Short.field {f : A ⟶ B} {g : B ⟶ C} (h : Short A B C f.val g.val) :
    Fabric.Short (field.map f) (field.map g) where
  thin _ _ hv he := h.thin hv ((ev_act f hv).symm.trans he)
  thick _ _ hw := by
    obtain ⟨v,hv,e⟩ := h.thick hw
    exact ⟨v,hv,(ev_act g hv).trans e⟩
  cancel _ _ hv := by
    rw [←Functor.map_comp]
    change ((map (f ≫ g)).act _ _ : ℂ) = 0
    rw [map_act _ hv, comp_val, h.cancel, Pi.zero_apply, zero_mul]
  lift _ _ hw he := by
    obtain ⟨v,hv,e⟩ := h.lift hw ((ev_act g hw).symm.trans he)
    exact ⟨v,hv,(ev_act f hv).trans e⟩

/-! ### Shading -/

/-- Tint of a scalar gauge on support D. -/
def shade (s : Scale X) (D : Set X.space.All) : Tint X where
  D := D
  Valid w x := ∃ f, s.Reg f x ∧ w =ᶠ[𝓝 x] mask D * f
  event := by
    rintro _ _ ⟨f,h,e⟩
    filter_upwards [h.eventually, e.eventually_nhds] with y hy ey
    exact ⟨f,hy,ey⟩
  cong := fun ⟨f,h,e⟩ k => ⟨f,h,k.symm.trans e⟩
  zero x := ⟨0, s.fabric.zero x, by simp⟩
  add := by
    rintro _ _ _ ⟨f,h,e⟩ ⟨g,i,d⟩
    exact ⟨f+g,s.fabric.add h i,by rw [mul_add]; exact e.add d⟩
  mul := by
    rintro r _ _ hr ⟨f,h,e⟩
    refine ⟨r*f,s.fabric.smul hr h,?_⟩
    rw [mul_left_comm (mask D)]
    exact EventuallyEq.rfl.mul e
  van := by
    rintro _ _ ⟨f,_,e⟩ hx
    rw [e.self_of_nhds, Pi.mul_apply, mask_out hx, zero_mul]

variable {s t : Scale X} {D E : Set X.space.All}

@[simp] theorem shade_D : (shade s D).D = D := rfl

theorem valid_shade :
    (shade s D).Valid v x ↔ ∃ f, s.Reg f x ∧ v =ᶠ[𝓝 x] mask D * f := Iff.rfl

theorem mask_valid (h : s.Reg v x) (D : Set X.space.All) :
    (shade s D).Valid (mask D * v) x := ⟨v,h,.rfl⟩

theorem shade_full :
    (shade s Set.univ).Valid v x ↔ s.Reg v x := by
  simp only [valid_shade, mask_univ, one_mul]
  exact ⟨fun ⟨_,h,e⟩ => s.fabric.cong h e.symm, fun h => ⟨v,h,.rfl⟩⟩

theorem shade_zero (h : Dᶜ ∈ 𝓝 x) :
    (shade s D).Valid v x ↔ v =ᶠ[𝓝 x] 0 := by
  constructor
  · rintro ⟨f,_,e⟩
    exact e.trans (mem_of_superset h fun _ hy => by
      simp only [_root_.Set.mem_ofPred_eq]
      rw [Pi.mul_apply, mask_out hy, zero_mul, Pi.zero_apply])
  · exact fun e => (shade s D).cong ((shade s D).zero _) e.symm

theorem shade_frame {u} (hu : s.Reg u x) (hx : u x ≠ 0) :
    (shade s D).Valid v x ↔ ∃ f, AlgAt f x ∧ v =ᶠ[𝓝 x] mask D * u * f := by
  constructor
  · rintro ⟨w,hw,e⟩
    refine ⟨u⁻¹ * w, hu.ratio hx hw, e.trans ?_⟩
    filter_upwards [hu.eventually_ne hx] with y hy
    simp [mul_assoc, hy]
  · rintro ⟨r,hr,e⟩
    exact ⟨r*u,s.fabric.smul hr hu,by rwa [mul_comm r, ← mul_assoc]⟩

/-- On a closed support, only the gauge *there* matters. -/
theorem shade_ext (hD : IsClosed D)
    (e : ∀ x ∈ D, ∀ y ∈ D, (s.frm x).val y = (t.frm x).val y) :
    shade s D = shade t D := by
  refine Tint.ext rfl ?_
  ext v x
  by_cases hx : x ∈ D
  · have m : mask D * (s.frm x).val = mask D * (t.frm x).val := by
      funext y
      by_cases hy : y ∈ D
      · simp [hy, e x hx y hy]
      · simp [hy]
    rw [shade_frame (s.reg_frm x) (unitField_ne _ _),
      shade_frame (t.reg_frm x) (unitField_ne _ _), m]
  · have := hD.isOpen_compl.mem_nhds hx
    rw [shade_zero this, shade_zero this]

theorem shade_co (s : Scale X) (D : Set X.space.All) :
    (shade s D).fabric.Co := by
  intro x
  refine ⟨Unit, inferInstance, fun _ => mask D * (s.frm x).val, ?_⟩
  filter_upwards [(s.reg_frm x).eventually] with y hy
  refine ⟨fun _ => mask_valid hy D, ?_⟩
  intro v hv
  obtain ⟨f,hf,e⟩ := (shade_frame hy (unitField_ne _ y)).mp hv
  refine ⟨fun _ => f, fun _ => hf, ?_⟩
  filter_upwards [e] with z hz
  rw [Fintype.sum_unique]
  change f z * _ = (v z : ℂ)
  exact (mul_comm _ _).trans hz.symm

def full (s : Scale X) : Tint X where
  D := Set.univ
  Valid := s.Reg
  event := s.fabric.event
  cong := s.fabric.cong
  zero := s.fabric.zero
  add := s.fabric.add
  mul := s.fabric.smul
  van := fun _ h => (h (Set.mem_univ _)).elim

theorem shade_univ : shade s Set.univ = full s :=
  Tint.ext rfl (funext₂ fun _ _ => propext shade_full)

theorem shade_pack (s : Scale X) : (shade s Set.univ).fabric.Pack := by
  rw [shade_univ]
  exact s.pack

/-- Shade arrow: multiply by a regular gauge ratio and restrict. -/
def shadeMap (f : X.space.All → ℂ) (h : E ⊆ D)
    (hf : ∀ x, Scale.Reg (t/s) f x) :
    shade s D ⟶ shade t E where
  val := mask E * f
  sub := h
  van hx := by rw [Pi.mul_apply, mask_out (show _ ∉ E from hx), zero_mul]
  valid := by
    rintro v x ⟨w,hw,e⟩
    have g := (hf x).mul hw
    rw [div_mul_cancel] at g
    refine ⟨_,g, (EventuallyEq.rfl.mul e).trans ?_⟩
    rw [mul_mul_mul_comm, mul_comm (mask E), mask_mul h]

/-- Local divisor criterion, in coordinates: on D, f cuts out
E schematically and its complement is dense. -/
structure Sears (s : Scale X) (f : X.space.All → ℂ) (D E : Set X.space.All) : Prop where
  reg (x : _) : s.Reg f x
  sub : E ⊆ D
  van : ∀ x ∈ E, f x = 0
  freq : ∀ x ∈ D, ∃ᶠ y in 𝓝 x, y ∈ D ∧ f y ≠ 0
  eqn : ∀ x ∈ D, ∃ u r, s.Reg u x ∧ u x ≠ 0 ∧ f =ᶠ[𝓝 x] u*r ∧
    ∀ a, AlgAt a x → (∀ᶠ y in 𝓝 x, y ∈ E → a y = 0) →
      ∃ b, AlgAt b x ∧ ∀ᶠ y in 𝓝 x, y ∈ D → a y = r y * b y

namespace Sears

variable {f : X.space.All → ℂ}

theorem mul_unit (h : Sears s f D E) {g : X.space.All → ℂ}
    (hg : ∀ x, t.Reg g x) (hne : ∀ x, g x ≠ 0) :
    Sears (s*t) (f*g) D E where
  reg x := (h.reg x).mul (hg x)
  sub := h.sub
  van x hx := by simp [h.van x hx]
  freq x hx := (h.freq x hx).mono fun _ ⟨hy,k⟩ => ⟨hy,mul_ne_zero k (hne _)⟩
  eqn x hx := by
    obtain ⟨u,r,hu,hux,e,k⟩ := h.eqn x hx
    exact ⟨u*g,r,hu.mul (hg x),mul_ne_zero hux (hne _),
      by rw [mul_right_comm]; exact e.mul .rfl, k⟩

theorem short (h : Sears (t/s) f D E) (hD : IsClosed D) :
    Short (shade s D) (shade t D) (shade t E) (mask D * f) (mask E) where
  cancel := by
    funext x
    by_cases hx : x ∈ E
    · simp [h.van x hx]
    · simp [hx]
  thin := by
    rintro v x ⟨w,hw,e⟩ k
    filter_upwards [hw.eventually,e,e.eventually_nhds,k.eventually_nhds] with y hy ey e' k'
    by_cases m : y ∈ D
    · suffices w y = 0 from by simp [ey, this]
      by_contra hw
      obtain ⟨z,⟨mz,fz⟩,wz,ez,kz⟩ :=
        ((h.freq y m).and_eventually ((hy.eventually_ne hw).and (e'.and k'))).exists
      simp [mz, ez, fz, wz] at kz
    · simp [ey, m]
  thick := by
    rintro v x ⟨w,hw,e⟩
    exact ⟨_, mask_valid hw D, by
      rw [←mul_assoc, mul_comm (mask E), mask_mul h.sub]
      exact e.symm⟩
  lift := by
    intro v x hv e
    by_cases hx : x ∈ D
    · obtain ⟨u,r,hu,hux,g,k⟩ := h.eqn x hx
      let z := (s.frm x).val
      have hz : s.Reg z x := s.reg_frm x
      have ht : t.Reg (u*z) x := by simpa using hu.mul hz
      have hx' : (u*z) x ≠ 0 := mul_ne_zero hux (unitField_ne _ _)
      obtain ⟨a,ha,ea⟩ := (shade_frame ht hx').mp hv
      obtain ⟨b,hb,eb⟩ := k a ha (by
        filter_upwards [ea,e,ht.eventually_ne hx'] with y ey ev hy m
        rw [Pi.mul_apply, mask_in m, one_mul, ey, Pi.mul_apply, Pi.mul_apply,
          mask_in (h.sub m), one_mul] at ev
        exact (mul_eq_zero.mp ev).resolve_left hy)
      refine ⟨mask D * z * b,
        (shade_frame hz (unitField_ne _ _)).mpr ⟨b,hb,.rfl⟩, ?_⟩
      filter_upwards [g,ea,eb] with y gy ey e'
      by_cases hy : y ∈ D
      · simp only [ey, Pi.mul_apply, gy, mask_in hy, one_mul, e' hy]
        ac_rfl
      · simp [ey, hy]
    · exact ⟨0, (shade s D).zero x, by
        rw [mul_zero]
        exact ((shade_zero (hD.isOpen_compl.mem_nhds hx)).mp hv).symm⟩

theorem short_exists (h : Sears (t/s) f D E) (hD : IsClosed D) :
    ∃ (u : (shade s D).fabric ⟶ (shade t D).fabric)
      (v : (shade t D).fabric ⟶ (shade t E).fabric), Fabric.Short u v := by
  let i := shadeMap f (Set.Subset.refl D) h.reg
  let p := shadeMap (s := t) (t := t) 1 h.sub (by
    simp [Scale.Reg.one_iff]; exact fun _ => .one)
  refine ⟨_, _, Short.field (f := i) (g := p) ?_⟩
  simpa only [i,p,shadeMap,mul_one] using h.short hD

end Sears
end Tint


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
