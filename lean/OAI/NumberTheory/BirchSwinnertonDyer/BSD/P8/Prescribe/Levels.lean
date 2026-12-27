module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilCores

/-!
# The cyclic levels and splitting

Keep track of splitting in the prescribed cyclic extension, including
for multiples of the trace fibers and under products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe

open BSD.Common _root_.CategoryTheory CategoryTheory Function

variable {N n d : ℕ} {G H : Type} [AddCommGroup G] [AddCommGroup H]

abbrev FieldOf := IntermediateField ℚ (AlgebraicClosure ℚ)
abbrev Zm (n : ℕ) := Multiplicative (ZMod n)

structure Tower (N : ℕ) where
  χ : GalAbs ℚ →ₜ* Zm N
  surj : Surjective χ

attribute [local instance 2000] IntermediateField.algebra'

namespace Tower

variable [NeZero N] (T : Tower N)

def K : FieldOf := IntermediateField.fixedField T.χ.ker

omit [NeZero N] in
lemma fixing : T.K.fixingSubgroup = T.χ.ker :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨T.χ.ker,isClosed_singleton.preimage T.χ.continuous⟩

instance finite : FiniteDimensional ℚ T.K := by
  rw [← InfiniteGalois.isOpen_iff_finite, fixing]
  exact (isOpen_discrete _).preimage T.χ.continuous

instance galois : IsGalois ℚ T.K := by
  refine (InfiniteGalois.normal_iff_isGalois T.K).mp ?_
  rw [fixing]
  infer_instance

lemma card : Nat.card (Zm N) = N := by simp [Zm]

lemma finrank : Module.finrank ℚ T.K = N := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixing, Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective T.χ.toMonoidHom T.surj).toEquiv,
    card]

theorem of_field (L : FieldOf) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [IsCyclic Gal(L/ℚ)] (e : Module.finrank ℚ L = N) :
    ∃ T : Tower N, T.K = L := by
  let κ : Gal(L/ℚ) ≃* Zm N :=
    mulEquivOfCyclicCardEq ((IsGalois.card_aut_eq_finrank ..).trans (e.trans card.symm))
  let T : Tower N := ⟨Wheel.char κ L.val, Wheel.char_surjective κ L.val⟩
  have h : T.χ.ker = L.fixingSubgroup := by
    rw [← GalAbs.quotient_ker_val]
    ext σ
    change κ _ = 1 ↔ GalAbs.quotient L.val σ = 1
    simp
  exact ⟨T, by rw [K,h,InfiniteGalois.fixedField_fixingSubgroup]⟩

theorem wheels (E : AV ℚ) : ∃ W : Wheel E N, W.χ = T.χ := by
  let i := T.K.val
  let q := (GalAbs.quotient i).toMonoidHom
  let u := QuotientGroup.liftEquiv T.χ.ker (φ := q) (GalAbs.quotient_surjective i)
    ((GalAbs.quotient_ker_val _).trans T.fixing).symm
  let v := QuotientGroup.liftEquiv T.χ.ker (φ := T.χ.toMonoidHom) T.surj rfl
  refine ⟨Wheel.res E (u.symm.trans v) i, ?_⟩
  ext σ
  have h : q σ = u σ := rfl
  change v (u.symm (q σ)) = _
  rw [h, MulEquiv.symm_apply_apply]
  rfl

def wheel (E : AV ℚ) : Wheel E N := (T.wheels E).choose

lemma wheel_char (E : AV ℚ) : (T.wheel E).χ = T.χ := (T.wheels E).choose_spec

def digit : GalAbs ℚ → ZMod N := fun σ => (T.χ σ).toAdd

omit [NeZero N] in
lemma digit_surj : Surjective T.digit := Multiplicative.toAdd.surjective.comp T.surj

lemma coherent (E : AV ℚ) : (T.wheel E).χm = T.digit := by
  funext σ; rw [Wheel.χm, wheel_char]; rfl

def level (e : n ∣ N) : Tower n where
  χ := .comp ⟨(ZMod.castHom e (ZMod n)).toAddMonoidHom.toMultiplicative,
    continuous_of_discreteTopology⟩ T.χ
  surj := (ZMod.castHom_surjective e).comp T.surj

omit [NeZero N]
lemma digit_level (e : n ∣ N) (σ) :
    (T.level e).digit σ = ZMod.castHom e (ZMod n) (T.digit σ) := rfl

lemma lower (k : d ∣ n) (e : n ∣ N) (σ) :
    ZMod.castHom k (ZMod d) ((T.level e).digit σ) = (T.level (k.trans e)).digit σ := by
  rw [digit_level,digit_level,← RingHom.comp_apply,ZMod.castHom_comp]

def step [NeZero d] [NeZero n] (E : AV ℚ) (k : d ∣ n) (e : n ∣ N) :
    ((T.level e).wheel E).Step ((T.level (k.trans e)).wheel E) :=
  .ofLower k (by rw [coherent,coherent]; exact T.lower k e)

lemma subfield (e : n ∣ N) : (T.level e).K ≤ T.K := by
  apply (IntermediateField.le_iff_le _ _).mpr
  rw [fixing]
  intro σ h
  change (T.level e).digit σ = 0
  rw [digit_level, show T.digit σ = 0 from h,map_zero]

lemma ker_antitone (k : d ∣ n) (e : n ∣ N) :
    (T.level e).χ.ker ≤ (T.level (k.trans e)).χ.ker := by
  intro σ h
  change (T.level (k.trans e)).digit σ = 0
  rw [← lower T k e, show (T.level e).digit σ = 0 from h,map_zero]

end Tower

open CRep

variable {A B : AV ℚ}
/-- Splitting in the sense that restriction to U is zero. -/
def Split (x : A.Sha) (U : Subgroup (GalAbs ℚ)) : Prop :=
  ∃ z, H1.mk z = x.val ∧ ∀ σ ∈ U, z σ = 0

namespace Split

variable {x y : A.Sha} {U V : Subgroup (GalAbs ℚ)}

lemma zero : Split (0 : A.Sha) U := ⟨0, map_zero _, fun _ _ => rfl⟩

lemma mono (h : Split x U) (e : V ≤ U) : Split x V := by
  obtain ⟨z,m,h⟩ := h
  exact ⟨z,m,fun σ k => h σ (e k)⟩

lemma add (h : Split x U) (g : Split y U) : Split (x + y) U := by
  obtain ⟨z,m,h⟩ := h
  obtain ⟨w,t,g⟩ := g
  exact ⟨z+w, by rw [map_add,m,t]; rfl, fun σ k => by simp [h σ k, g σ k]⟩

lemma map (u : A.toGS ⟶ B.toGS) (h : Split x U) : Split (u.onSha x) U := by
  obtain ⟨z,m,h⟩ := h
  refine ⟨u.onGalPts.Z1 z, by rw [← Hom.H1_mk,m]; rfl, fun σ k => ?_⟩
  change u.onGalPts (z σ) = 0
  rw [h σ k,map_zero]

lemma period (h : Split x U) (o : IsOpen (U : Set (GalAbs ℚ))) :
    addOrderOf x ∣ U.index := by
  let f : U →ₜ* GalAbs ℚ := ⟨U.subtype, continuous_subtype_val⟩
  have g : Topology.IsOpenEmbedding f := o.isOpenEmbedding_subtypeVal
  let M := A.galPts
  have r : M.restH1 f x.val = 0 := by
    obtain ⟨z,m,h⟩ := h
    rw [← m,restH1_mk,show M.restZ1 f z = 0 by ext σ; exact h _ σ.prop,map_zero]
  obtain ⟨c,e⟩ := M.h1Equiv.surjective x.val
  have h' : M.restH f 1 c = 0 := (M.res f).h1Equiv.injective (by rw [h1Equiv_rest,e,r,map_zero])
  have s : f.range = U := Subgroup.range_subtype _
  rw [← s,addOrderOf_dvd_iff_nsmul_eq_zero]
  apply Subtype.ext
  change _ • x.val = 0
  rw [← e,← map_nsmul,← cores_restH M f g,h',map_zero,map_zero]

lemma period_dvd (L : FieldOf) [FiniteDimensional ℚ L] (h : Split x L.fixingSubgroup) :
    addOrderOf x ∣ Module.finrank ℚ L := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index]
  exact h.period L.fixingSubgroup_isOpen

end Split

variable (T : Tower N)

/-- An entire subgroup with its multiples splitting at the appropriate levels.
Even before we know that f is injective we can formulate this property. -/
def Quick (f : G →+ A.Sha) : Prop :=
  ∀ (x : G) {d : ℕ} (e : d ∣ N), d • x = 0 → Split (f x) (T.level e).χ.ker

namespace Quick

variable {T} {f g : G →+ A.Sha}

lemma zero : Quick T (0 : G →+ A.Sha) := fun _ {_} _ _ => Split.zero

lemma add (h : Quick T f) (k : Quick T g) : Quick T (f + g) :=
  fun x {_} e m => (h x e m).add (k x e m)

lemma map (u : A.toGS ⟶ B.toGS) (h : Quick T f) : Quick T (u.onSha.comp f) :=
  fun x {_} e m => (h x e m).map u

lemma comp (h : Quick T f) (φ : H →+ G) : Quick T (f.comp φ) :=
  fun x {_} e m => h (φ x) e (by rw [← map_nsmul,m,map_zero])

lemma optimal (h : Quick T f) (i : Injective f) (x : G) (e : addOrderOf x ∣ N)
    [NeZero N] :
    ∃ L : FieldOf, L ≤ T.K ∧ Module.finrank ℚ L = addOrderOf (f x) ∧
      Split (f x) L.fixingSubgroup := by
  have : NeZero (addOrderOf x) := ⟨(Nat.pos_of_dvd_of_pos e (NeZero.pos N)).ne'⟩
  exact ⟨_, T.subfield e, by rw [Tower.finrank,addOrderOf_injective f i],
    by rw [Tower.fixing]; exact h x e (addOrderOf_nsmul_eq_zero _)⟩

end Quick

local notation "Ω" => AlgebraicClosure ℚ

/-- Over the degree-d field the trace hits (n/d)y:
take a point supported in a slot downstairs and repeat it. -/
lemma step_split [NeZero n] [NeZero d] {W : Wheel A n} {V : Wheel A d} (L : W.Step V)
    (y : A.pts ℚ) (hy : W.absolute.IsLocal y) :
    Split ((n / d) • W.absolute.shaTau y hy) V.χ.ker := by
  rw [← W.absolute.shaTau_nsmul]
  let x := V.slot (.id _ _) 0 (A.extend ℚ Ω y)
  have lifts : W.aug.onPts Ω (L.Δ.onPts Ω x) = A.extend ℚ Ω ((n/d) • y) := by
    have m : L.tr.onPts Ω (L.Δ.onPts Ω x) = (n/d) • x :=
      congrArg (fun f => f.onPts Ω x) L.Δ_tr
    have ax := V.aug_slot (.id _ _) 0 (A.extend ℚ Ω y)
    rw [← L.tr_aug]
    change V.aug.onPts Ω (L.tr.onPts Ω _) = _
    rw [m,map_nsmul,map_nsmul,ax]
  obtain ⟨z,m,g⟩ := W.absolute.tr_exact.exists_boundary_cocycle ((n/d) • y)
    (y := L.Δ.onPts Ω x) lifts
  refine ⟨z,m.symm,fun σ h => ?_⟩
  have hx : σ • x = x := by
    dsimp only [x]
    rw [V.smul_slot,GS.smul_extend,show V.χm σ = 0 from h,add_zero]
  apply W.absolute.i_injective (R := Ω)
  refine (g σ).trans (Eq.trans ?_ (map_zero (W.absolute.i.onPts Ω)).symm)
  change σ • L.Δ.onPts Ω x - L.Δ.onPts Ω x = 0
  rw [← L.Δ.onPts_smul,hx,sub_self]

lemma Split.nsmul {x : A.Sha} {U} (h : Split x U) (m : ℕ) : Split (m • x) U := by
  induction m with
  | zero => rw [zero_smul]; exact Split.zero
  | succ m ih => rw [succ_nsmul]; exact ih.add h

def cyclic (x : G) (h : n • x = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom G x, by simpa⟩

@[simp] lemma cyclic_one (x : G) (h : n • x = 0) : cyclic x h 1 = x := by
  rw [← Int.cast_one, cyclic, ZMod.lift_coe]
  simp

variable [NeZero n]

lemma quick_of_split (e : n ∣ N) (f : ZMod n →+ A.Sha)
    (h : ∀ d (k : d ∣ n),
      Split ((n / d) • f 1) (T.level (k.trans e)).χ.ker) :
    Quick T f := by
  intro x d g t
  let m := addOrderOf x
  have a : m ∣ n := by simpa using addOrderOf_dvd_natCard x
  have b : m ∣ d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr t
  have vx : n / m ∣ x.val := by
    rw [Nat.div_dvd_iff_dvd_mul a (addOrderOf_pos x),
        ← ZMod.natCast_eq_zero_iff, Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]
    exact addOrderOf_nsmul_eq_zero x
  obtain ⟨k,u⟩ := vx
  have ex : x = k • (n/m) • (1 : ZMod n) := by
    rw [← mul_smul,mul_comm,← u]; simp
  rw [ex,map_nsmul,map_nsmul]
  exact ((h m a).mono (T.ker_antitone b g)).nsmul _

def traceCyclic (W : Wheel A n) (y : A.pts ℚ) (hy : W.absolute.IsLocal y) :
    ZMod n →+ W.absolute.A.Sha :=
  cyclic (W.absolute.shaTau y hy) (by simpa using W.absolute.nsmul_shaTau hy)

@[simp] lemma traceCyclic_one (W : Wheel A n) (y) (hy : W.absolute.IsLocal y) :
    traceCyclic W y hy 1 = W.absolute.shaTau y hy := cyclic_one ..

lemma quick_trace (e : n ∣ N) (y : A.pts ℚ)
    (hy : ((T.level e).wheel A).absolute.IsLocal y) :
    Quick T (traceCyclic _ y hy) := by
  refine quick_of_split T e _ (fun d k => ?_)
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos k (NeZero.pos n)).ne'⟩
  rw [traceCyclic_one,← Tower.wheel_char _ A]
  exact step_split (T.step A k e) y hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe
