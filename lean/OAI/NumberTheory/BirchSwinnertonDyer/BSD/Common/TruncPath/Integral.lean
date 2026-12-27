module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Finite
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# From finite levels to ℓ-adic integers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath
open scoped Analytic
open Filter Topology

section

variable {X : Type} [TopologicalSpace X] {a b : X} {d : ℕ}
  {ι : Type*} (B : Module.Basis ι ℤ (P ℤ d a b))
  {R : Type*} [CommRing R] (S : Type*) [CommRing S]

def coordsBasis : Module.Basis ι S (P S d a b) :=
  (isBaseChange ℤ d S a b).basis B


lemma coordsBasis_apply (i : ι) : coordsBasis B S i = extend S (B i) :=
  IsBaseChange.basis_apply ..

lemma coordsBasis_self : coordsBasis B ℤ = B := by
  ext; rw [coordsBasis_apply,extend_id]

lemma repr_extend [Algebra R S] (x : P R d a b) (i : ι) :
    (coordsBasis B S).repr (extend S x) i = algebraMap R S ((coordsBasis B R).repr x i) := by
  let h := isBaseChange R d S a b
  have eq : h.basis (coordsBasis B R) = coordsBasis B S := by
    ext; rw [h.basis_apply,coordsBasis_apply,coordsBasis_apply,extend_extend]
  rw [← eq]
  exact h.basis_repr_comp_apply _ _ _

def coords [Finite ι] : P S d a b ≃ₗ[S] (ι → S) := (coordsBasis B S).equivFun

lemma coords_extend [Algebra R S] [Finite ι] (x : P R d a b) (i : ι) :
    coords B S (extend S x) i = algebraMap R S (coords B R x i) :=
  repr_extend B S x i

variable [Module.Free ℤ (P ℤ d a b)]

lemma extend_injective [Algebra R S] (h : Function.Injective (algebraMap R S)) :
    Function.Injective (extend (R:=R) (d:=d) (a:=a) (b:=b) S) := by
  let b' := Module.Free.chooseBasis ℤ (P ℤ d a b)
  refine fun x y hx => (coordsBasis b' R).repr.injective (Finsupp.ext fun i => h ?_)
  rw [← repr_extend,← repr_extend,hx]

end

namespace Spool
variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev B (n : ℕ) := ZMod (ℓ^n)

def cast (m n : ℕ) (h : m ≤ n) : B ℓ n →+* B ℓ m := ZMod.castHom (pow_dvd_pow _ h) _

abbrev mod (n : ℕ) : ℤ_[ℓ] →+* B ℓ n := PadicInt.toZModPow _
variable {ℓ}

open Polynomial in
lemma lift (x : ∀ n, B ℓ n) (h : ∀ m n hm, cast ℓ m n hm (x n) = x m) :
    ∃ y, ∀ n, mod ℓ n y = x n := by
  let f (n : ℕ) : ℤ[X] →+* B ℓ n := eval₂RingHom (Int.castRingHom _) (x n)
  have hf (m n : ℕ) (le : m ≤ n) : (cast ℓ m n le).comp (f n) = f m := by
    ext <;> simp [f,h]
  refine ⟨PadicInt.lift hf X, fun n => ?_⟩
  exact (RingHom.congr_fun (PadicInt.lift_spec hf n) X).trans (by simp [f])

lemma tendsto {ι : Type*} {l : Filter ι} {x : ι → ℤ_[ℓ]} {y}
    (h : ∀ n, ∀ᶠ i in l, mod ℓ n (x i) = mod ℓ n y) : Tendsto x l (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (↑(ℓ:ℕ):ℝ)⁻¹ < 1 by exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt))
  filter_upwards [h n] with i hi
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hn
  rw [inv_pow,← zpow_natCast,← zpow_neg, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub]
  exact sub_eq_zero.mpr hi


scoped instance alg (n : ℕ) : Algebra ℤ_[ℓ] (ZMod (ℓ^n)) := (mod ℓ n).toAlgebra

section
variable {X : Type} [TopologicalSpace X] {a b : X} {d : ℕ}

def down (m n : ℕ) (h : m ≤ n) : P (B ℓ n) d a b → P (B ℓ m) d a b :=
  letI := (cast ℓ m n h).toAlgebra
  extend (B ℓ m)

lemma down_extend (m n : ℕ) (h : m ≤ n) (x : P ℤ_[ℓ] d a b) :
    down m n h (extend (B ℓ n) x) = extend (B ℓ m) x := by
  let := (cast ℓ m n h).toAlgebra
  have : IsScalarTower ℤ_[ℓ] (B ℓ n) (B ℓ m) :=
    IsScalarTower.of_algebraMap_eq' (PadicInt.zmod_cast_comp_toZModPow m n h).symm
  exact extend_extend (B ℓ n) (B ℓ m) x

variable [Module.Free ℤ (P ℤ d a b)]

lemma ext_mod {x y : P ℤ_[ℓ] d a b}
    (h : ∀ n, extend (B ℓ n) x = extend (B ℓ n) y) : x = y := by
  let c := Module.Free.chooseBasis ℤ (P ℤ d a b)
  refine (coordsBasis c _).repr.injective (Finsupp.ext fun i =>
    PadicInt.ext_of_toZModPow.mp fun n => ?_)
  change algebraMap ℤ_[ℓ] (B ℓ n) _ = algebraMap ℤ_[ℓ] (B ℓ n) _
  rw [← repr_extend,← repr_extend,h]

variable [Module.Finite ℤ (P ℤ d a b)]

lemma exists_lift (x : ∀ n, P (B ℓ n) d a b) (h : ∀ m n hm, down m n hm (x n) = x m) :
    ∃ y : P ℤ_[ℓ] d a b, ∀ n, extend (B ℓ n) y = x n := by
  let c := Module.Free.chooseBasis ℤ (P ℤ d a b)
  have hi (i) : ∃ y, ∀ n, mod ℓ n y = coords c (B ℓ n) (x n) i := by
    refine Spool.lift _ fun m n hm => ?_
    let := (cast ℓ m n hm).toAlgebra
    rw [← h m n hm]
    exact (coords_extend c (B ℓ m) (x n) i).symm
  choose y hy using hi
  refine ⟨(coords c _).symm y,fun n => (coords c _).injective (funext fun i => ?_)⟩
  rw [coords_extend,LinearEquiv.apply_symm_apply]
  exact hy i n


lemma tendsto_dual {ι : Type*} {l : Filter ι} {x : ι → P ℤ_[ℓ] d a b} {y : P ℤ_[ℓ] d a b}
    (h : ∀ n, ∀ᶠ i in l, extend (B ℓ n) (x i) = extend (B ℓ n) y)
    (L : Module.Dual ℚ_[ℓ] (P ℚ_[ℓ] d a b)) :
    Tendsto (fun i => L (extend ℚ_[ℓ] (x i))) l (𝓝 (L (extend ℚ_[ℓ] y))) := by
  let c := Module.Free.chooseBasis ℤ (P ℤ d a b)
  let c' := coordsBasis c ℤ_[ℓ]
  have ht (i) : Tendsto (fun j => c'.repr (x j) i) l (𝓝 (c'.repr y i)) := by
    refine tendsto fun n => ?_
    filter_upwards [h n] with j hj
    change algebraMap ℤ_[ℓ] (B ℓ n) _ = algebraMap ℤ_[ℓ] (B ℓ n) _
    unfold c'; rw [← repr_extend, ← repr_extend,hj]
  let LL := (L.restrictScalars ℤ_[ℓ]).comp (extend ℚ_[ℓ])
  have eq (v) : LL v = ∑ i, c'.repr v i • LL (c' i) := by
    simp only [← map_smul,← map_sum,c'.sum_repr]
  change Tendsto (fun j => LL (x j)) _ (𝓝 (LL y))
  simp only [eq (x _),eq y]
  have hc : Isometry (algebraMap ℤ_[ℓ] ℚ_[ℓ]) := fun _ _ => rfl
  simp only [Algebra.smul_def]
  exact tendsto_finsetSum _ (fun i _ =>
    ((hc.continuous.tendsto _).comp (ht i)).mul tendsto_const_nhds)

end
end Spool


open Spool

variable {K : Type} [Field K] [IsAlgClosed K]
  {X : Sch K} [X.IsAffineCurve] {d : ℕ}
  {a b c : X.pts K} {ℓ : ℕ} [Fact ℓ.Prime] {e f g : K →+* ℂ}

namespace galZ

lemma exists_val (x : SectP X ℤ_[ℓ] d a b e) (f : K →+* ℂ) :
    ∃ y : SectP X ℤ_[ℓ] d a b f, ∀ n, extend (B ℓ n) y =
      galM X d (ℓ^n) a b e f (extend (B ℓ n) x) := by
  refine exists_lift _ fun m n h => ?_
  let := (Spool.cast ℓ m n h).toAlgebra
  rw [← down_extend m n h x]
  exact (galM.extend_eq f _ (extend (B ℓ n) x)).symm

def val (f : K →+* ℂ) (x : SectP X ℤ_[ℓ] d a b e) := (exists_val x f).choose

lemma extend_val (f : K →+* ℂ) (x : SectP X ℤ_[ℓ] d a b e) (n : ℕ) :
    extend (B ℓ n) (val f x) = galM X d (ℓ^n) a b e f (extend (B ℓ n) x) :=
  (exists_val x f).choose_spec n

end galZ

variable (X d a b ℓ e f) in
def galZ : SectP X ℤ_[ℓ] d a b e →ₗ[ℤ_[ℓ]] SectP X ℤ_[ℓ] d a b f where
  toFun := galZ.val f
  map_add' x y := ext_mod (fun _ => by simp [galZ.extend_val])
  map_smul' r x := ext_mod (fun _ => by simp [galZ.extend_val])



namespace galZ

lemma mod_eq (f : K →+* ℂ) (x : SectP X ℤ_[ℓ] d a b e) (n : ℕ) :
    extend (B ℓ n) (galZ X d a b ℓ e f x) = galM X d (ℓ^n) a b e f (extend (B ℓ n) x) :=
  extend_val f x n

lemma spec : IsGalIntegral (galZ X d a b ℓ e f) :=
  fun n => ⟨_,galM_spec _ _ _ _ _ _ _, fun x => mod_eq _ x n⟩

lemma unique {u : SectP X ℤ_[ℓ] d a b e →ₗ[ℤ_[ℓ]] SectP X ℤ_[ℓ] d a b f}
    (h : IsGalIntegral u) : u = galZ X d a b ℓ e f := by
  refine LinearMap.ext (fun x => ext_mod fun n => ?_)
  obtain ⟨v,hv,hcompat⟩ := h n
  obtain rfl := hv.unique (galM_spec _ _ _ _ _ _ _)
  rw [mod_eq]
  exact hcompat x

lemma refl (x : SectP X ℤ_[ℓ] d a b e) : galZ X d a b ℓ e e x = x :=
  ext_mod fun _ => by rw [mod_eq,galM.refl]

lemma trans (f g : K →+* ℂ) (x : SectP X ℤ_[ℓ] d a b e) :
    galZ X d a b ℓ f g (galZ X d a b ℓ e f x) = galZ X d a b ℓ e g x :=
  ext_mod fun _ => by rw [mod_eq,mod_eq,galM.trans,mod_eq]

lemma one : galZ X d a a ℓ e f 1 = 1 :=
  ext_mod fun _ => by rw [mod_eq,extend_one,extend_one,galM.one]

lemma aug_eq (f : K →+* ℂ) (x : SectP X ℤ_[ℓ] d a b e) :
    aug (galZ X d a b ℓ e f x) = aug x := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  change algebraMap ℤ_[ℓ] (B ℓ n) _ = algebraMap ℤ_[ℓ] (B ℓ n) _
  rw [← aug_extend,mod_eq,galM.aug_eq,aug_extend]


lemma comp_eq (f : K →+* ℂ) (x : SectP X ℤ_[ℓ] d a b e) (y : SectP X ℤ_[ℓ] d b c e) :
    galZ X d a c ℓ e f (comp x y) =
      comp (galZ X d a b ℓ e f x) (galZ X d b c ℓ e f y) :=
  ext_mod fun _ => by rw [mod_eq,extend_comp,extend_comp,mod_eq,mod_eq,galM.comp_eq]

lemma extend_trunc {W : Type} [TopologicalSpace W] {a b : W} {R : Type*} [CommRing R]
    (S : Type*) [CommRing S] [Algebra R S] {d'} (h : d' ≤ d) (x : P R d a b) :
    extend S (trunc h x) = trunc h (extend S x) := by induction x <;> simp_all

lemma trunc_eq (f : K →+* ℂ) {d'} (h : d' ≤ d) (x : SectP X ℤ_[ℓ] d a b e) :
    galZ X d' a b ℓ e f (trunc h x) = trunc h (galZ X d a b ℓ e f x) :=
  ext_mod fun _ => by rw [mod_eq,extend_trunc,extend_trunc,mod_eq,galM.trunc_eq]

lemma map_eq {Y : Sch K} [Y.IsAffineCurve] (i : X ⟶ Y)
    {a' b' : Y.pts K} (ha : i.onPts _ a = a') (hb : i.onPts _ b = b')
    (j : C(X.pt e, Y.pt e)) (hj : ∀ x, j x = i.app e x)
    (k : C(X.pt f, Y.pt f)) (hk : ∀ x, k x = i.app f x)
    {hja hjb hka hkb} (x : SectP X ℤ_[ℓ] d a b e) :
    galZ Y d a' b' ℓ e f (mapTo j hja hjb x) =
      mapTo k hka hkb (galZ X d a b ℓ e f x) :=
  ext_mod fun _ => by
    rw [mod_eq,extend_mapTo,extend_mapTo,mod_eq]
    exact galM.map_eq i ha hb j hj k hk _

end galZ


namespace gal

lemma spec : IsGal (gal X d a b ℓ e f) := by
  apply Classical.epsilon_spec
  exact ⟨(isBaseChange ℤ_[ℓ] d ℚ_[ℓ] _ _).lift ((extend _).comp (galZ X d a b ℓ e f)),
    _,galZ.spec,IsBaseChange.lift_eq _ _⟩

variable {u : SectP X ℚ_[ℓ] d a b e →ₗ[ℚ_[ℓ]] SectP X ℚ_[ℓ] d a b f}

lemma of_spec (h : IsGal u) (x : SectP X ℤ_[ℓ] d a b e) :
    u (extend ℚ_[ℓ] x) = extend ℚ_[ℓ] (galZ X d a b ℓ e f x) := by
  obtain ⟨v,hv,e⟩ := h
  obtain rfl := galZ.unique hv
  exact e x

lemma integral (f : K →+* ℂ) (x : SectP X ℤ_[ℓ] d a b e) :
    gal X d a b ℓ e f (extend ℚ_[ℓ] x) = extend ℚ_[ℓ] (galZ X d a b ℓ e f x) :=
  of_spec spec x

lemma unique (h : IsGal u) : u = gal X d a b ℓ e f :=
  ext fun p => by rw [← extend_cls (R:=ℤ_[ℓ]), of_spec h, integral]

@[elab_as_elim]
lemma ind {W : Type} [TopologicalSpace W] {a b : W}
    {motive : P ℚ_[ℓ] d a b → Prop} (x)
    (ext : ∀ y : P ℤ_[ℓ] d a b, motive (extend ℚ_[ℓ] y))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : ℚ_[ℓ]) x, motive x → motive (r • x)) : motive x :=
  P.inductionOn x (fun _ => by rw [← extend_cls (R:=ℤ_[ℓ])]; exact ext _)
    (by simpa using ext 0) add smul

lemma refl (x : SectP X ℚ_[ℓ] d a b e) : gal X d a b ℓ e e x = x := by
  induction x using ind with
  | ext => rw [integral,galZ.refl]
  | _ => simp_all

lemma trans (f g : K →+* ℂ) (x : SectP X ℚ_[ℓ] d a b e) :
    gal X d a b ℓ f g (gal X d a b ℓ e f x) = gal X d a b ℓ e g x := by
  induction x using ind with
  | ext => rw [integral,integral,galZ.trans,integral]
  | _ => simp_all

lemma aug_eq (f : K →+* ℂ) (x : SectP X ℚ_[ℓ] d a b e) :
    aug (gal X d a b ℓ e f x) = aug x := by
  induction x using ind with
  | ext => rw [integral,aug_extend,galZ.aug_eq,aug_extend]
  | _ => simp_all

lemma comp_eq (f : K →+* ℂ) (x : SectP X ℚ_[ℓ] d a b e) (y : SectP X ℚ_[ℓ] d b c e) :
    gal X d a c ℓ e f (comp x y) = comp (gal X d a b ℓ e f x) (gal X d b c ℓ e f y) := by
  induction x using ind with
  | ext =>
    induction y using ind with
    | ext => rw [← extend_comp,integral,integral,integral,galZ.comp_eq,extend_comp]
    | _ => simp_all
  | _ => simp_all

lemma one : gal X d a a ℓ e f 1 = 1 := by
  rw [← extend_one (R:=ℤ_[ℓ]),integral,galZ.one,extend_one]

lemma trunc_eq (f : K →+* ℂ) {d'} (h : d' ≤ d) (x : SectP X ℚ_[ℓ] d a b e) :
    gal X d' a b ℓ e f (trunc h x) = trunc h (gal X d a b ℓ e f x) := by
  induction x using ind with
  | ext => rw [← galZ.extend_trunc,integral,integral,galZ.trunc_eq,galZ.extend_trunc]
  | _ => simp_all

lemma map_eq {Y : Sch K} [Y.IsAffineCurve] (i : X ⟶ Y)
    {a' b' : Y.pts K} (ha : i.onPts _ a = a') (hb : i.onPts _ b = b')
    (j : C(X.pt e, Y.pt e)) (hj : ∀ x, j x = i.app e x)
    (k : C(X.pt f, Y.pt f)) (hk : ∀ x, k x = i.app f x)
    {hja hjb hka hkb} (x : SectP X ℚ_[ℓ] d a b e) :
    gal Y d a' b' ℓ e f (mapTo j hja hjb x) = mapTo k hka hkb (gal X d a b ℓ e f x) := by
  induction x using ind with
  | ext =>
    rw [← extend_mapTo,integral,integral,← extend_mapTo]
    exact congrArg _ (galZ.map_eq i ha hb j hj k hk _)
  | _ => simp_all


lemma approx (f : K →+* ℂ) (p : SectArc X a b e) :
    ∃ q : ℕ → SectArc X a b f,
      ∀ l : Module.Dual ℚ_[ℓ] (SectP X ℚ_[ℓ] d a b f),
        Tendsto (fun n => l (cls _ _ (q n))) atTop (𝓝 (l (gal X d a b ℓ e f (cls _ _ p)))) := by
  let y := galZ X d a b ℓ e f (cls _ _ p)
  have h (n : ℕ) : ∃ q : SectArc X a b f,
      extend (B ℓ n) (cls ℤ_[ℓ] d q) = extend (B ℓ n) y := by
    obtain ⟨q,-,hq⟩ := galM_spec X d (ℓ^n) a b e f p []
    exact ⟨q,by rw [extend_cls,galZ.mod_eq,extend_cls,hq]⟩
  choose q hq using h
  refine ⟨q,fun l => ?_⟩
  simp only [← extend_cls (R:=ℤ_[ℓ]) ℚ_[ℓ], integral]
  refine tendsto_dual (y:=y) (fun m => ?_) l
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← down_extend m n hn, hq, down_extend]

end gal

end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
