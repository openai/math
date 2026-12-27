module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Goals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Key

/-!
# The final length balance, in module-theoretic form
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

theorem en_add_left {a b c : ℕ∞} (h : c ≠ ⊤) : c+a = c+b ↔ a=b :=
  WithTop.add_left_inj h

open Function
open Module (length)
open Fintype (linearCombination)
open LinearMap (toSpanSingleton lsmul)

variable {R : Type} [CommRing R]
    {A P H : Type}
    [AddCommGroup A] [Module R A]
    [AddCommGroup P] [Module R P]
    [AddCommGroup H] [Module R H]

open IsLocalRing

theorem pow_kills [IsLocalRing R] (x : R) (hx : x ∈ maximalIdeal R)
    (h : length R A ≠ ⊤) : ∃ n : ℕ, ∀ y : A, x^n • y = 0 := by
  rw [Module.length_ne_top_iff] at h
  induction h with
  | of_subsingleton => exact ⟨0, fun _ => Subsingleton.elim ..⟩
  | @of_simple_quotient M _ _ N hn _ ih =>
    obtain ⟨m,hm,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hn
    obtain rfl := eq_maximalIdeal hm
    obtain ⟨n,hy⟩ := ih
    refine ⟨n+1, fun y => ?_⟩
    have hi : x • y ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← e.map_eq_zero_iff]
      change e (x • N.mkQ y) = 0
      rw [map_smul, Algebra.smul_def, show algebraMap R (R ⧸ maximalIdeal R) x = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul]
    rw [pow_succ, mul_smul]
    exact congrArg Subtype.val (hy ⟨_,hi⟩)

theorem lifts_linear (f : A →ₗ[R] H) (g : P →ₗ[R] H)
    (hg : Injective g) (hle : f.range ≤ g.range) :
    ∃ l : A →ₗ[R] P, f = g.comp l := by
  let e := LinearEquiv.ofInjective g hg
  exact ⟨e.symm.toLinearMap.comp (f.codRestrict _ (fun x => hle ⟨_,rfl⟩)), LinearMap.ext fun x =>
    (congrArg Subtype.val (e.apply_symm_apply ⟨f x, hle ⟨_,rfl⟩⟩)).symm⟩

variable (R) in
/-- One-column index. -/
abbrev colIndex (x : A) := idx (toSpanSingleton R _ x)

variable (R) in
/-- One-column independence. -/
abbrev Firm (x : A) := Injective (toSpanSingleton R _ x)

theorem Firm.of_scale {x : A} {a : R} (h : Firm R (a • x)) : Firm R x := by
  intro b c e
  apply h
  change b • (a • x) = c • (a • x)
  rw [smul_comm b, smul_comm c]
  exact congrArg (a • ·) e

theorem Firm.scalar [Nontrivial R] {x : A} {a : R} (h : Firm R (a • x)) : a ≠ 0 := by
  rintro rfl
  apply one_ne_zero (α := R)
  exact h (by simp)

theorem colIndex_equiv (e : A ≃ₗ[R] H) (x : A) : colIndex R (e x) = colIndex R x := by
  unfold colIndex
  rw [← idx_post _ e]
  congr 1
  exact LinearMap.ext (fun _ => (map_smul e _ _).symm)

/-- Cancel a boundary column after projection. -/
theorem drop_column (y z : P) (s : P →ₗ[R] H)
    (he : Exact (toSpanSingleton R _ y) s)
    (hi : Injective (linearCombination R ![y,z])) :
    Injective (toSpanSingleton R _ (s z)) ∧
    idx (linearCombination R ![y,z]) + idx s = idx (toSpanSingleton R _ (s z)) := by
  let f := linearCombination R ![y,z]
  let g := toSpanSingleton R _ (s z)
  have form (v : Fin 2 → R) : f v = v 0 • y + v 1 • z := by
    simp [f, Fintype.linearCombination_apply, Fin.sum_univ_two]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b,hb⟩ := (he (a • z)).mp (by rw [map_smul]; exact ha)
    change b • y = _ at hb
    have : ![0,a] = ![b,0] := hi (show f _ = f _ by rw [form,form]; simp [hb])
    exact congrFun this 1
  · refine (idx_subquot f g s (Cok.mk s) (fun x => ?_) (fun x => ?_) (Cok.onto s)).symm
    · constructor
      · rintro ⟨a,ha⟩
        change a • s z = s x at ha
        obtain ⟨b,hb⟩ := (he (x - a • z)).mp (by rw [map_sub,map_smul,ha,sub_self])
        exact ⟨![b,a], (form _).trans (eq_sub_iff_add_eq.mp hb)⟩
      · rintro ⟨v,rfl⟩
        refine ⟨v 1, ?_⟩
        rw [form, map_add, show s (v 0 • y) = 0 from he.apply_apply_eq_zero (v 0), zero_add, map_smul]
        rfl
    · rw [Cok.zero_iff]
      constructor
      · rintro ⟨b,rfl⟩
        exact ⟨b,0,by simp⟩
      · rintro ⟨b,a,rfl⟩
        exact ⟨b + a • z, by rw [map_add,map_smul]; rfl⟩

def Plain (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H] :=
  ∀ (r : R), r ≠ 0 → ∀ x : H, r • x = 0 → x = 0

theorem plain_drop (y : P) (s : P →ₗ[R] H)
    (es : Exact (toSpanSingleton R _ y) s) (hs : Surjective s)
    (re : P →ₗ[R] R) (hr : re y = 1) (hp : Plain R P) :
    Plain R H := by
  intro r hn x hx
  obtain ⟨p,rfl⟩ := hs x
  obtain ⟨a,ha⟩ := (es (r • p)).mp (by rw [map_smul,hx])
  change a • y = _ at ha
  have ea := congrArg re ha
  rw [map_smul,map_smul,hr,smul_eq_mul,mul_one,smul_eq_mul] at ea
  apply (es p).mpr
  refine ⟨re p, sub_eq_zero.mp (hp r hn (re p • y - p) ?_)⟩
  rw [smul_sub, ← mul_smul, ← ea,ha,sub_self]

open IsDiscreteValuationRing
variable [IsDomain R] [IsDiscreteValuationRing R]

theorem idx_covers (f : P →ₗ[R] H) (h : idx f ≠ ⊤) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : H, r • x ∈ f.range := by
  obtain ⟨x,hx⟩ := exists_irreducible R
  obtain ⟨n,hn⟩ := pow_kills x hx.not_isUnit (show length R (Cok f) ≠ ⊤ from h)
  refine ⟨x^n,pow_ne_zero _ hx.ne_zero,fun y => ?_⟩
  rw [← Cok.zero_iff, map_smul, hn]

theorem line_of_embeds (f : H →ₗ[R] R) (hi : Injective f) (hn : ∃ x, f x ≠ 0) :
    Nonempty (H ≃ₗ[R] R) := by
  obtain ⟨r,hr⟩ := Submodule.IsPrincipal.principal f.range
  have dne : r ≠ 0 := by
    intro h
    rw [h,Submodule.span_zero_singleton] at hr
    obtain ⟨x,hx⟩ := hn
    exact hx (show f x ∈ (⊥ : Submodule R R) from hr ▸ f.mem_range_self x)
  let g := toSpanSingleton R R r
  have inj : Injective g := fun _ _ h => mul_right_cancel₀ dne h
  have eq : f.range = g.range := by rw [show g = toSpanSingleton R R r from rfl, hr,LinearMap.range_toSpanSingleton]
  exact ⟨(LinearEquiv.ofInjective f hi).trans ((LinearEquiv.ofEq _ _ eq).trans
    (LinearEquiv.ofInjective g inj).symm)⟩

theorem line_of_column (f : R →ₗ[R] H) (hi : Injective f) (hd : idx f ≠ ⊤)
    (hp : Plain R H) : Nonempty (H ≃ₗ[R] R) := by
  obtain ⟨r,hr,hle⟩ := idx_covers f hd
  obtain ⟨l,hl⟩ := lifts_linear (lsmul R H r) f hi (by rintro _ ⟨x,rfl⟩; exact hle x)
  have inj : Injective l := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply hp r hr
    change lsmul R H r x = 0
    rw [hl, LinearMap.comp_apply,hx,map_zero]
  exact line_of_embeds l inj
    ⟨f 1, (map_ne_zero_iff _ inj).mpr ((map_ne_zero_iff _ hi).mpr one_ne_zero)⟩

variable {V : Type} {C : Type} [AddCommGroup C] [Module R C]

theorem colIndex_smul {x : A} (hx : Firm R x) (a : R) :
    colIndex R (a • x) = colIndex R x + addVal R a := by
  unfold colIndex
  rw [add_comm, ← idx_scalar, ← idx_comp _ _ hx]
  congr 1
  exact LinearMap.ext fun _ => (mul_smul ..).symm

/-- Settlement from the one-column index formula. -/
theorem balance (hp : Plain R H)
    {z : H} (fz : Firm R z) {b : R} (hb : b ≠ 0)
    (cost : colIndex R z = length R C + addVal R b)
    (hc : length R C ≠ ⊤)
    (r : V → R) (prim : ∃ v, r v = 1) :
    Settled LinearMap.id z b r C := by
  have vb : addVal R b ≠ ⊤ := mt addVal_eq_top_iff.mp hb
  have short : colIndex R z ≠ ⊤ := by
    rw [cost]
    exact WithTop.add_ne_top.mpr ⟨hc,vb⟩
  obtain ⟨e⟩ := line_of_column _ fz short hp
  have value : addVal R (e z) = addVal R b + length R C :=
    (idx_line e z).symm.trans (cost.trans (add_comm ..))
  obtain ⟨t,ht⟩ := addVal_le_iff_dvd.mp (value.symm ▸ le_self_add)
  refine ⟨⟨e⟩,hc,fun v => r v • (e.symm t),fun v x => ?_,?_⟩
  · rw [LinearMap.id_apply, ← e.injective.eq_iff, map_smul,map_smul,ht,
      smul_eq_mul,smul_eq_mul,mul_left_comm _ b, mul_right_inj' hb,
      ← e.injective.eq_iff (a := x), map_smul,e.apply_symm_apply,smul_eq_mul]
  · have span : Submodule.span R (Set.range (fun v => r v • (e.symm t))) =
          (toSpanSingleton R _ (e.symm t)).range := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨v,rfl⟩
        exact ⟨r v,rfl⟩
      · obtain ⟨v,hv⟩ := prim
        rw [LinearMap.range_toSpanSingleton]
        exact Submodule.span_mono <| Set.singleton_subset_iff.mpr ⟨v, by beta_reduce; rw [hv,one_smul]⟩
    rw [span, ← idx, idx_line e, e.apply_symm_apply]
    rw [ht,AddValuation.map_mul] at value
    exact (en_add_left vb).mp value

end BSD.P6.Length
namespace BSD.P6.Length

open Function Module

/-! ## Transport to a changed lattice -/

variable {R : Type} [CommRing R] [IsDomain R]
    {A B C X Y : Type}
    [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]

private theorem inject_line (a : A ≃ₗ[R] R) (b : B ≃ₗ[R] R)
    (f : A →ₗ[R] B) (x : A) (h : b (f x) ≠ 0) :
    Injective f := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have e : a y • x = a x • y := a.injective (by rw [map_smul,map_smul]; exact mul_comm ..)
  have : a y • b (f x) = 0 := by
    rw [← map_smul, ← map_smul,e, map_smul,hy, smul_zero,map_zero]
  exact a.map_eq_zero_iff.mp ((smul_eq_zero.mp this).resolve_right h)

variable {V W : Type}

/-- Transport zeta lengths between two choices of standard curve.
Here A,B are localized H¹ at the source and target curve; C is localized
H¹ for a changed lattice in the source. f induced by the isogeny.
V, W lattices of inputs; u and g the equivalences on input and H¹ from
identifying the changed lattice with the standard lattice at the target.
X and Y minimal H². -/
theorem transport
    (s : C →ₗ[R] A)
    (z : A) (b : R) (r : V → R)
    (line : Nonempty (A ≃ₗ[R] R)) (cost : length R X = length R Y)
    (f : A →ₗ[R] B) (u : V ≃ W) (g : C ≃ₗ[R] B)
    (k n : R) (hk : k ≠ 0) (hn : n ≠ 0)
    (h : ∀ x, f (s x) = n • g x)
    (t : W → R) (eq : ∀ v, n * t (u v) = k * r v)
    (std : Settled LinearMap.id (f z) (k*b) t Y) :
    Settled s z b r X := by
  obtain ⟨a⟩ := line
  obtain ⟨⟨y⟩,fin,w,hw,len⟩ := std
  have inj : Injective f := by
    apply inject_line a y f (s (g.symm (y.symm 1)))
    rwa [h,g.apply_symm_apply,map_smul,y.apply_symm_apply,smul_eq_mul,mul_one]
  have cancel {l : R} (hl : l ≠ 0) : Injective (l • · : B → B) := by
    intro x x' e
    apply y.injective
    apply mul_left_cancel₀ hl
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul]
    exact congrArg y e
  let Z v := g.symm (w (u v))
  refine ⟨⟨g.trans y⟩,cost.trans_ne fin,Z,fun v x => ?_,?_⟩
  · rw [← inj.eq_iff,map_smul,map_smul,h, ← (cancel hk).eq_iff]
    rw [← mul_smul, ← mul_smul k (r v), ← eq, mul_smul n,smul_comm (k*b) n]
    refine (cancel hn).eq_iff.trans ((hw (u v) (g x)).trans ?_)
    exact g.eq_symm_apply.symm
  · rw [cost, ← len]
    refine (Submodule.Quotient.equiv _ _ g ?_).length_eq
    rw [Submodule.map_span, ← Set.range_comp]
    have e : g.toLinearMap ∘ Z = w ∘ u := funext fun _ => g.apply_symm_apply _
    rw [e,Set.range_comp,u.surjective.range_eq, Set.image_univ]

end BSD.P6.Length

end OAI.NumberTheory.BirchSwinnertonDyer
