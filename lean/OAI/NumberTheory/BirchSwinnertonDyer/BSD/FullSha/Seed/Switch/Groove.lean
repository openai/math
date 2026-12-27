module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Bind

/-!
# Jet conditions for high vanishing

The marked tube includes all bounded cone vectors (not just norm one),
so the condition behaves well under pullback by addition laws.

We impose jet conditions after elementary shears, only in the variables
of an independent coordinate projection. Use as pivot a projected coordinate
of maximal norm (it needn't be a unit). Even when the whole projection
vanishes at the mark there is no problem; in that case we can use no shear.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Switch

open MvPolynomial

variable {p : Nat.Primes} {u : Above p} {X : Surface} {x y : X.Pt}

def radius (p : Nat.Primes) : ℝ := (p : ℝ)⁻¹

lemma radius_pos (p : Nat.Primes) : 0 < radius p := by
  unfold radius
  have hp := p.property.pos
  positivity

lemma radius_lt (p : Nat.Primes) : radius p < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)

structure Near (u : Above p) (x : X.Pt) (z : X.I → Qbar) : Prop where
  small i : u.abs (z i) ≤ 1
  cone : z = 0 ∨ ∃ y, X.Close u (radius p) x y ∧ X.Coords y z

def Groove (u : Above p) (x : X.Pt) (k : ℕ) (f : Poly X.I) : Prop :=
  ∀ z z', Near u x z → Near u x z' →
    ∀ t : ℝ, 0 ≤ t → (∀ i, u.abs (z i - z' i) ≤ radius p * t) →
      PairBound u t (radius p ^ k) (f.eval z) (f.eval z')

lemma abs_act (σ : GQ) (u : Above p) (a : Qbar) :
    Above.abs (σ • u) (σ a) = u.abs a :=
  AbsPlace.abs_smul_apply _ _ _

variable {z : X.I → Qbar} {f : Poly X.I} {k : ℕ}

lemma Near.act (hz : Near u x z) (σ : Gal X.K) :
    Near (σ.val • u) (X.act σ x) (fun i => σ.val (z i)) := by
  refine ⟨fun i => by simpa [abs_act] using hz.small i, ?_⟩
  rcases hz.cone with rfl | ⟨y, h, hy⟩
  · left; ext; simp
  · exact .inr ⟨_, h.act σ, hy.act σ⟩

lemma pair_act {t R} {a b} (h : PairBound u t R a b) (σ : GQ) :
    PairBound (σ • u) t R (σ a) (σ b) where
  left := by rw [abs_act]; exact h.left
  right := by rw [abs_act]; exact h.right
  sub := by rw [← map_sub, abs_act]; exact h.sub

lemma Groove.act (hf : Groove u x k f) (σ : Gal X.K) :
    Groove (σ.val • u) (X.act σ x) k (map σ.val.toRingHom f) := by
  intro z z' hz hz' t ht h
  have ha (w : X.I → Qbar) :
      σ.val (f.eval (fun i => (σ.val⁻¹) (w i))) = (map σ.val.toRingHom f).eval w := by
    change σ.val.toRingHom _ = _
    rw [map_eval]
    congr 2
    ext
    simp
  rw [← ha, ← ha]
  refine pair_act (hf _ _ (by simpa using hz.act σ⁻¹)
    (by simpa using hz'.act σ⁻¹) t ht fun i => ?_) _
  rw [← abs_act σ.val, map_sub]
  simpa using h i

lemma near_law (L : Laws X) (good : X.Good p)
    {w} (hw : X.Normal u y w) {x'} (hz : X.Normal u x' z)
    (hx : X.Close u (radius p) x x') (j) :
    Near u (x+y) (fun i => (L.poly j w i).eval z) := by
  refine ⟨fun i => (law_bound L hw.small j i).eval hz.small, ?_⟩
  rcases L.law hz.coords hw.coords j with h | h
  · exact .inl h
  · exact .inr ⟨_, good.add hx (.refl _ hx.nonneg), h⟩

lemma pull_tubeZero (L : Laws X) (good : X.Good p)
    {d} (hf : f.IsHomogeneous d) (hg : Groove u (x+y) k f)
    {w a H} (hb : Box y w a (L.e*d) H) (j) :
    TubeZero u x k (pull L f w a j) := by
  intro x' x'' hx hx' z z' hz hz' t ht _ h
  obtain ⟨v,b,hv,rfl,hab⟩ := hb.above u
  rw [pull_smul L hf, eval_pull, eval_pull]
  rw [← one_mul ((p:ℝ)⁻¹ ^ k)]
  refine (PairBound.diag ht.le hab).mul
    (hg _ _ (near_law L good hv hz hx _) (near_law L good hv hz' hx' _) t ht.le fun i => ?_)
  have hp := (law_bound L hv.small j i).pair_eval (mul_nonneg (radius_pos p).le ht.le)
    (fun i => ⟨hz.small i, hz'.small i, by rw [one_mul]; exact h i⟩)
  simpa only [one_mul] using hp.sub

lemma Near.cross (hz : Near u x z) {w} (hw : X.Normal u x w) (i j) :
    u.abs (w i * z j - w j * z i) ≤ radius p := by
  rcases hz.cone with rfl | ⟨y,h,hy⟩
  · simpa using (radius_pos p).le
  obtain ⟨v,hv⟩ := X.exists_normal u y
  obtain ⟨a,_,rfl⟩ := hv.coords.exists_smul hy
  obtain ⟨l,hl⟩ := hv.some
  have ha := hz.small l
  rw [Pi.smul_apply, smul_eq_mul, map_mul, hl, mul_one] at ha
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show _ - _ = (w i * v j - w j * v i) * a by ring]
  exact u.mul_le (h hw hv i j) ha

variable {ι : Type}

/-- Shear, using one distinguished variable. -/
def shear (j : ι) (c : ι → Qbar) : Poly ι →ₐ[Qbar] Poly ι :=
  bind₁ (fun i => MvPolynomial.X i + C (c i) * MvPolynomial.X j)

def unshear (j : ι) (c w : ι → Qbar) (i : ι) : Qbar :=
  w i - c i * w j

lemma eval_unshear (j : ι) {c} (hc : c j = 0) (f : Poly ι) (w) :
    (shear j c f).eval (unshear j c w) = f.eval w := by
  rw [shear, eval_bind]
  simp [unshear, hc]

lemma hom_shear {d} {f : Poly ι} (hf : f.IsHomogeneous d) (j c) :
    (shear j c f).IsHomogeneous d := by
  unfold shear
  rw [← one_mul d]
  exact hom_bind hf fun i => (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X ..)

lemma bound_shear {f : Poly ι} (hf : CoeffBound u 1 f)
    (j) {c} (hc : ∀ i, u.abs (c i) ≤ 1) :
    CoeffBound u 1 (shear j c f) := by
  apply coeff_bound_bind hf
  intro i
  exact .add (.X i) (by simpa using (CoeffBound.C (hc i)).mul (.X j))

lemma map_shear (σ : GQ) (f : Poly ι) (j c) :
    map σ.toRingHom (shear j c f) =
      shear j (fun i => σ (c i)) (map σ.toRingHom f) := by
  simp [shear, map_bind₁]

def ratio (x : X.Pt) (i j : X.I) :=
  X.coords x i / X.coords x j

lemma ratio_eq (hz : X.Coords x z) (i j) : ratio x i j = z i / z j := by
  obtain ⟨a,ha,rfl⟩ := (X.coords_spec x).exists_smul hz
  simp [ratio, mul_div_mul_left _ _ ha]

lemma ratio_act (σ : Gal X.K) (x : X.Pt) (i j) :
    ratio (X.act σ x) i j = σ.val (ratio x i j) := by
  rw [ratio_eq ((X.coords_spec x).act σ), ratio, map_div₀]

variable [DecidableEq ι] (b : ι → X.I)

def slope (u : Above p) (x : X.Pt) (j i : ι) : Qbar :=
  if i ≠ j ∧ u.abs (ratio x (b i) (b j)) ≤ 1 then ratio x (b i) (b j) else 0

lemma slope_act (σ : Gal X.K) (u : Above p) (x : X.Pt) (j) :
    slope b (σ.val • u) (X.act σ x) j = (fun i => σ.val (slope b u x j i)) := by
  ext i
  simp only [slope, ratio_act, abs_act]
  split <;> simp

lemma slope_diag (u : Above p) (x : X.Pt) (j) : slope b u x j j = 0 := by simp [slope]

lemma slope_bound (u : Above p) (x : X.Pt) (j i) : u.abs (slope b u x j i) ≤ 1 := by
  unfold slope
  split
  · exact ‹_ ∧ _›.2
  · simp

lemma slope_exact {w} (hw : X.Normal u x w) {i j}
    (h : u.abs (w (b i)) ≤ u.abs (w (b j))) (hne : i ≠ j) :
    slope b u x j i * w (b j) = w (b i) := by
  by_cases he : w (b j) = 0
  · rw [he, map_zero, AbsoluteValue.nonpos_iff] at h
    rw [he, mul_zero, h]
  · unfold slope
    rw [ratio_eq hw.coords, _root_.ite_eq_left, div_mul_cancel₀ _ he]
    exact ⟨hne, by rw [map_div₀, div_le_one (u.abs.pos_iff.mpr he)]; exact h⟩

def wt (j i : ι) : ℕ := if i = j then 0 else 1

lemma le_pow_wt (p : Nat.Primes) (j i : ι) : radius p ≤ radius p ^ wt j i := by
  unfold wt
  split
  · simpa using (radius_lt p).le
  · simp

lemma Near.unshear_bound (hz : Near u x z) {w} (hw : X.Normal u x w)
    {l} (hl : w l = 1) {j} (hj : ∀ i, u.abs (w (b i)) ≤ u.abs (w (b j))) (i) :
    u.abs (unshear j (slope b u x j) (z ∘ b) i) ≤ radius p ^ wt j i := by
  by_cases he : i = j
  · subst i
    simpa [unshear, wt, slope_diag] using hz.small (b j)
  let c := slope b u x j i
  have hc : c * w (b j) = w (b i) := slope_exact b hw (hj i) he
  rw [wt, _root_.ite_eq_right he, pow_one]
  change u.abs (z (b i) - c * z (b j)) ≤ _
  rw [show _ - _ =
    (w l * z (b i) - w (b i) * z l) -
    (w l * z (b j) - w (b j) * z l) * c by rw [hl, ← hc]; ring]
  exact u.sub_le (hz.cross hw ..) (u.mul_le (hz.cross hw ..) (slope_bound ..))

lemma pivot [Finite ι] [Nonempty ι] {z'} (hz : Near u x z) (hz' : Near u x z')
    {t} (ht : 0 ≤ t) (h : ∀ i, u.abs (z i - z' i) ≤ radius p * t) :
    ∃ j, ∀ i, PairBound u t (radius p ^ wt j i)
      (unshear j (slope b u x j) (z ∘ b) i) (unshear j (slope b u x j) (z' ∘ b) i) := by
  obtain ⟨w,l,hw,hl⟩ := X.exists_unit u x
  obtain ⟨j,hj⟩ := Finite.exists_max (fun i => u.abs (w (b i)))
  refine ⟨j, fun i =>
    ⟨hz.unshear_bound b hw hl hj i, hz'.unshear_bound b hw hl hj i, ?_⟩⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_pow_wt ..) ht)
  simp only [unshear, Function.comp_apply]
  rw [show _ - _ = (z (b i) - z' (b i)) -
    (z (b j) - z' (b j)) * slope b u x j i by ring]
  exact u.sub_le (h _) (u.mul_le (h _) (slope_bound ..))

def vorder (j : ι) (m : ι →₀ ℕ) : ℕ :=
  ∑ i ∈ m.support, wt j i * m i

lemma weighted_eval {f : Poly ι} (hf : CoeffBound u 1 f)
    {j} (hc : ∀ m ∈ f.support, vorder j m < k → u.abs (f.coeff m) ≤ radius p ^ k)
    {t} (ht : 0 ≤ t) {v w} (hv : ∀ i, PairBound u t (radius p ^ wt j i) (v i) (w i)) :
    PairBound u t (radius p ^ k) (f.eval v) (f.eval w) := by
  rw [eval_eq, eval_eq]
  have hp := (radius_pos p).le
  have hr := (radius_lt p).le
  apply PairBound.sum ht (by positivity)
  intro m hm
  have hprod := PairBound.prod (s := m.support) ht fun i _ => (hv i).pow (m i) ht
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum] at hprod
  rcases lt_or_ge (vorder j m) k with h|h
  · exact ((PairBound.diag ht (hc m hm h)).mul hprod).mono ht
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp hr))
  · exact ((PairBound.diag ht (hf m)).mul hprod).mono ht
      (by rw [one_mul]; exact pow_le_pow_of_le_one hp hr h)


/-- Low-order monomials after shearing at j. -/
def Low (j : ι) (d k : ℕ) :=
  {m : Index ι d // vorder j m.1 < k}

instance [Finite ι] (j : ι) (d k : ℕ) : Fintype (Low j d k) := by
  unfold Low
  infer_instance

lemma groove_of_low [Finite ι] [Nonempty ι] {d} {f : Poly ι}
    (hh : f.IsHomogeneous d) (hf : CoeffBound u 1 f)
    (hc : ∀ j (m : Low j d k),
      u.abs ((shear j (slope b u x j) f).coeff m.1.1) ≤ radius p ^ k) :
    Groove u x k (bind₁ (MvPolynomial.X ∘ b) f) := by
  intro z z' hz hz' t ht h
  obtain ⟨j,hj⟩ := pivot b hz hz' ht h
  simp only [eval_bind, Function.comp_apply, eval_X]
  change PairBound u t _ (f.eval (z ∘ b)) (f.eval (z' ∘ b))
  rw [← eval_unshear j (slope_diag b u x j) f (z ∘ b),
    ← eval_unshear j (slope_diag b u x j) f (z' ∘ b)]
  refine weighted_eval (bound_shear hf j (slope_bound b u x j)) ?_ ht hj
  intro m hm hv
  exact hc j ⟨⟨m, hom_iff.mp (hom_shear hh j _) m (mem_support_iff.mp hm)⟩, hv⟩

variable [Fintype ι] (j : ι)

lemma off_card : Fintype.card {i // i ≠ j} = Fintype.card ι - 1 := by
  simp

lemma degree_eq (m : ι →₀ ℕ) :
    m.degree = m j + ∑ i : {i // i ≠ j}, m i :=
  (Finsupp.sum_fintype m (fun _ n => n) (fun _ => rfl)).trans
    (Fintype.sum_eq_add_sum_subtype_ne _ j)

lemma vorder_eq (m : ι →₀ ℕ) :
    vorder j m = ∑ i : {i // i ≠ j}, m i := by
  refine (Finsupp.sum_fintype m (fun i n => wt j i * n) (by simp)).trans ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
  simp [wt, (·.property : ∀ i : {i // i ≠ j}, i.val ≠ j)]

lemma index_ext {d} {m n : Index ι d} (h : ∀ i : {i // i ≠ j}, m.1 i = n.1 i) :
    m = n := by
  apply Subtype.ext
  ext i
  by_cases he : i = j
  · subst i
    have he := m.2.trans n.2.symm
    simpa only [degree_eq j, h, add_left_inj] using he
  · exact h ⟨_,he⟩

lemma low_card (d k : ℕ) :
    Fintype.card (Low j d k) ≤ k ^ (Fintype.card ι - 1) := by
  have ht (m : Low j d k) (i : {i // i ≠ j}) : m.1.1 i < k := by
    apply lt_of_le_of_lt _ m.2
    rw [vorder_eq]
    exact Finset.single_le_sum (f := fun i : {i // i ≠ j} => m.1.1 i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let f : Low j d k → {i // i ≠ j} → Fin k := fun m i => ⟨_, ht m i⟩
  have hi : Function.Injective f := fun _ _ h =>
    Subtype.ext (index_ext j fun i => congrArg Fin.val (congrFun h i))
  simpa [off_card] using Fintype.card_le_of_injective _ hi

lemma index_mk {d} (v : {i // i ≠ j} → ℕ) (hv : ∑ i, v i ≤ d) :
    ∃ m : Index ι d, ∀ i : {i // i ≠ j}, m.1 i = v i := by
  let m := Finsupp.equivFunOnFinite.symm
    (fun i => if h : i ≠ j then v ⟨i,h⟩ else d - ∑ t, v t)
  have he (i : {i // i ≠ j}) : m i = v i := by simp [m, i.property]
  refine ⟨⟨m,?_⟩,he⟩
  rw [degree_eq j]
  simp_rw [he]
  simpa [m] using Nat.sub_add_cancel hv

include j in
lemma index_card_lower (d : ℕ) :
    d ^ (Fintype.card ι - 1) ≤
      Fintype.card (Index ι d) * Fintype.card ι ^ (Fintype.card ι - 1) := by
  let n := d / Fintype.card ι
  have hs (v : {i // i ≠ j} → Fin (n+1)) : ∑ i, (v i).val ≤ d :=
    calc
      _ ≤ ∑ _ : {i // i ≠ j}, n :=
        Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (v i).isLt
      _ ≤ Fintype.card ι * n := by
        simp only [Finset.sum_const, Finset.card_univ, off_card, smul_eq_mul]
        exact Nat.mul_le_mul_right n (Nat.sub_le ..)
      _ ≤ d := Nat.mul_div_le _ _
  choose f hf using fun v => index_mk j _ (hs v)
  have hi : Function.Injective f := fun _ _ h =>
    funext fun i => Fin.ext (by rw [← hf, ← hf, h])
  have : Nonempty ι := ⟨j⟩
  calc
    _ ≤ ((n+1) * Fintype.card ι) ^ (Fintype.card ι - 1) :=
      Nat.pow_le_pow_left ((Nat.div_lt_iff_lt_mul Fintype.card_pos).mp
        (Nat.lt_succ_self n)).le _
    _ ≤ _ := by
      rw [mul_pow]
      gcongr
      simpa [off_card] using Fintype.card_le_of_injective _ hi

end Seed.Switch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
