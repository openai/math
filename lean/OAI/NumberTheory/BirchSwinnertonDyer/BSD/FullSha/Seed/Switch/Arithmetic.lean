module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.CRT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Height

/-!
# Arithmetic input to fullness

Pigeonhole in the independent variables: vary all degree-l coefficients
in a box wrt a small integral basis (here "basis" only over ℚ).
For each low monomial of each sheared expansion on marked tubes, code its
coefficient modulo p^k, at cost (p^k)^[F:ℚ]. Getting the same code vector
allows subtraction to yield a nontrivial vanishing form.

For pulling back, scalar Minkowski applied to coordinates of torsion points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Switch

open MvPolynomial

variable {F : Level} {p : Nat.Primes} {X : Surface} {m l k : ℕ}
  {x : Fin m → Above p → X.Pt}

def load (F : Level) :=
  1 + Real.log (Module.finrank ℚ F) + F.logRootDisc

def BasisBound (C : ℝ) : Prop :=
  ∀ F : Level, ∃ b : Module.Basis (Fin (Module.finrank ℚ F)) ℚ F,
    ∀ i, House (C * load F) (b i : Qbar)


lemma log_degree_nonneg (F : Level) : 0 ≤ Real.log (Module.finrank ℚ F) :=
  Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))

lemma load_nonneg (F : Level) : 0 ≤ load F :=
  add_nonneg (add_nonneg zero_le_one (log_degree_nonneg F)) F.logRootDisc_nonneg

lemma basis_bound : ∃ C, 0 ≤ C ∧ BasisBound C := by
  obtain ⟨C,hC⟩ := small_basis
  refine ⟨max C 0, le_max_right .., fun F => ?_⟩
  obtain ⟨b,hb⟩ := basis_of_span (hC F)
  exact ⟨b,fun i => House.mono (hb i) (mul_le_mul_of_nonneg_right (le_max_left ..)
    (load_nonneg F))⟩

variable {C A : ℝ}

abbrev Pack (F : Level) (A : ℝ) :=
  Fin (Module.finrank ℚ F) → Fin ⌈Real.exp A⌉₊

lemma pack (hb : BasisBound C) (F : Level) (A : ℝ) :
    ∃ v : Pack F A → Qbar, Function.Injective v ∧
      (∀ a, v a ∈ F.toIntermediateField) ∧
      ∀ a, House (A + C * load F + Real.log (Module.finrank ℚ F)) (v a) := by
  obtain ⟨b,hb⟩ := hb F
  let t (a : Pack F A) := ∑ i, ((a i).val : ℚ) • b i
  refine ⟨fun a => (t a : Qbar), ?_, fun a => (t a).property, fun a => ?_⟩
  · intro a b' he
    have he' : t a = t b' := Subtype.ext he
    have e (a : Pack F A) (i) : b.repr (t a) i = (a i).val :=
      congrFun (b.repr_sum_self (fun j => ((a j).val : ℚ))) i
    funext i
    apply Fin.ext
    apply Nat.cast_injective (R := ℚ)
    rw [← e, ← e, he']
  · have hd (n : Fin ⌈Real.exp A⌉₊) : House A (n.val : Qbar) := by
      rcases eq_or_ne n.val 0 with h|h
      · rw [h, Nat.cast_zero]; exact .zero
      · exact (House.natCast _).mono ((Real.log_le_iff_le_exp (by positivity)).mpr
          (Nat.lt_ceil.mp n.isLt).le)
    have h := House.sum (s := Finset.univ) fun i _ => (hd (a i)).mul (hb i)
    simpa [t, Rat.smul_def] using h

variable {ι : Type} [Finite ι]

lemma pack_forms (hb : BasisBound C) (F : Level) (A : ℝ) (l : ℕ) :
    ∃ f : (Index ι l → Pack F A) → Poly ι, Function.Injective f ∧
      (∀ a, (f a).IsHomogeneous l) ∧
      (∀ a, Based F.toIntermediateField (f a)) ∧
      ∀ a, Small (A + C * load F + Real.log (Module.finrank ℚ F)) (f a) := by
  obtain ⟨v,hi,hb,hs⟩ := pack hb F A
  refine ⟨fun a => form (v ∘ a), ?_, fun a => hom_form _, ?_, ?_⟩
  · intro a b h
    funext i
    exact hi (by simpa using congrArg (AddMonoidAlgebra.coeff · i.1) h)
  · intro a
    simp only [form_apply]
    exact Based.sum fun i _ => .monomial (hb _) _
  · intro a
    exact Small.of_coeff (hom_form _) fun i => by rw [coeff_form]; exact hs _

abbrev Jet (g m l k : ℕ) :=
  Fin m × (Σ j : Fin (g+1), Low j l k)

lemma jet_card (g m l k : ℕ) :
    Fintype.card (Jet g m l k) ≤ m * ((g+1) * k^g) := by
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  gcongr
  calc
    _ ≤ ∑ _ : Fin (g+1), k^g := Finset.sum_le_sum fun j _ => by
      simpa using low_card j l k
    _ = _ := by simp

abbrev Packed (F : Level) (A : ℝ) (g l : ℕ) :=
  Index (Fin (g+1)) l → Pack F A

abbrev Encoded (F : Level) (p : Nat.Primes) (g m l k : ℕ) :=
  Jet g m l k → Fin ((p.val ^ k) ^ Module.finrank ℚ F)

def Threshold (p : Nat.Primes) (A : ℝ) (g m l k : ℕ) : Prop :=
  Real.log p * k * (m * ((g+1 : ℝ) * (k : ℝ)^g)) * (g+1 : ℝ)^g < A * (l : ℝ)^g

open scoped Classical in
lemma cardinal_gap (F : Level) {g : ℕ} (hA : 0 ≤ A) (h : Threshold p A g m l k) :
    Fintype.card (Encoded F p g m l k) < Fintype.card (Packed F A g l) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast p.property.one_lt
  have hlog := Real.log_nonneg hp.le
  let J := Fintype.card (Jet g m l k)
  let N := Fintype.card (Index (Fin (g+1)) l)
  have hlo : (l:ℝ)^g ≤ N * (g+1 : ℝ)^g := by
    exact_mod_cast show l^g ≤ N * (g+1)^g from by
      simpa using index_card_lower (0 : Fin (g+1)) l
  have h₁ : Real.log p * k * J < A * N := by
    rw [← mul_lt_mul_iff_left₀ (show 0 < (g+1 : ℝ)^g by positivity), mul_assoc A]
    refine lt_of_le_of_lt ?_ (h.trans_le (mul_le_mul_of_nonneg_left hlo hA))
    gcongr
    exact_mod_cast jet_card g m l k
  let n := Module.finrank ℚ F
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have h₂ : (((p:ℝ)^k) ^ n) ^ J < ((Real.exp A) ^ n)^N := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
    simp only [Real.log_pow, Real.log_exp]
    convert! mul_lt_mul_of_pos_left h₁ hn using 1 <;> ring
  unfold Encoded Packed Pack
  simp only [Fintype.card_fun, Fintype.card_fin]
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  apply h₂.trans_le
  gcongr
  exact Nat.le_ceil _

def Equivariant (F : Level) (x : Fin m → Above p → X.Pt) : Prop :=
  ∀ σ : Gal X.K, σ.val ∈ Gal F → ∀ i u, x i (σ.val • u) = X.act σ (x i u)

variable {g : ℕ}

lemma encode (b : Fin (g+1) → X.I)
    (hF : X.K ≤ F) (h : Equivariant F x)
    {α : Type} {f : α → Poly (Fin (g+1))}
    (hb : ∀ a, Based F.toIntermediateField (f a))
    (hs : ∀ a, Small A (f a)) (l k : ℕ) :
    ∃ code : α → Encoded F p g m l k, ∀ a a', code a = code a' →
      ∀ i u j (r : Low j l k),
        Above.abs u ((shear j (slope b u (x i u) j) (f a - f a')).coeff r.1.1) ≤ radius p ^ k := by
  let v (t : α × Jet g m l k) (u) :=
    (shear t.2.2.1 (slope b u (x t.2.1 u) t.2.2.1) (f t.1)).coeff t.2.2.2.1.1
  have h₁ (t) (u : Above p) : u.abs (v t u) ≤ 1 :=
    bound_shear ((hs t.1).coeffBound u) _ (slope_bound b u _ _) _
  have h₂ (t u) (σ : Gal X.K) (hσ : σ.val ∈ Gal F) :
      σ.val (v t u) = v t (σ.val • u) := by
    unfold v
    have he : map σ.val.toRingHom (f t.1) = f t.1 := (hb t.1).fixed ⟨_,hσ⟩
    change σ.val.toRingHom _ = _
    rw [← coeff_map, map_shear, he, h σ hσ, slope_act]
  obtain ⟨c,hc⟩ := residue_code F.toIntermediateField p k v h₁
    (fun t u σ hσ => h₂ t u ⟨σ,Gal.antitone hF hσ⟩ hσ)
  refine ⟨fun a t => c (a,t),fun a a' he i u j r => ?_⟩
  rw [map_sub, coeff_sub, radius, inv_pow]
  exact hc (a,i,⟨j,r⟩) (a',i,⟨j,r⟩) (congrFun he _) u

def initialFee (F : Level) (C A : ℝ) (g l : ℕ) :=
  A + C * load F + Real.log (Module.finrank ℚ F) + Real.log 2 + l * (g+1 : ℝ)

/-- One small form via pigeonhole. -/
theorem initial (I : Independent X) (hb : BasisBound C)
    (hF : X.K ≤ F) (he : Equivariant F x)
    (hA : 0 ≤ A) (h : Threshold p A X.g m l k) :
    Initial F x l k (initialFee F C A X.g l) := by
  classical
  obtain ⟨f,hi,hh,hb',hs⟩ := pack_forms (ι := Fin (X.g+1)) hb F A l
  obtain ⟨c,hc⟩ := encode I.b hF he hb' hs l k
  obtain ⟨a,a',hne,hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt c (cardinal_gap F hA h)
  let f' := f a - f a'
  have hn : f' ≠ 0 := sub_ne_zero.mpr (hi.ne hne)
  have hom : f'.IsHomogeneous l := (hh a).sub (hh a')
  have based : Based F.toIntermediateField f' := fun m => by
    unfold f'; rw [coeff_sub]
    exact sub_mem (hb' a m) (hb' a' m)
  have small : Small (A + C * load F + Real.log (Module.finrank ℚ F) + Real.log 2) f' :=
    fun m => by unfold f'; rw [coeff_sub]; exact (hs a m).sub (hs a' m)
  refine ⟨bind₁ (MvPolynomial.X ∘ I.b) f',?_,?_,?_,?_,?_⟩
  · rw [← one_mul l]
    exact hom_bind hom fun i => isHomogeneous_X ..
  · exact based.bind fun i => Based.mk (by simp)
  · simpa [initialFee] using small_include I.b small hom
  · intro i u
    exact groove_of_low I.b hom (small.coeffBound u) (hc a a' hcode i u)
  · simpa [eval_bind] using I.independent hom hn

lemma box_of_growth {y : X.Pt} {w} (hw : X.Coords y w)
    {a : Qbar} {n : ℕ} (ha : a ≠ 0)
    (h : Pole.growth a + n • Pole.vecGrowth w ≤ A • Pole.H) :
    Box y w a n A := by
  intro u
  obtain ⟨v,hv⟩ := X.exists_normal u y
  obtain ⟨b,_,he⟩ := hv.coords.exists_smul hw
  obtain ⟨i,hi⟩ := hv.some
  refine ⟨_,_,hv,he,?_⟩
  have hb := Pole.VectorGrowth.vecGrowth_fits w i u
  have hi' : u.abs (w i) = u.abs b := by
    rw [← he, Pi.smul_apply, smul_eq_mul, map_mul, hi, mul_one]
  rw [hi'] at hb
  rw [map_mul, map_pow]
  apply le_trans _ (Real.exp_le_exp.mpr (h (.inl u)))
  rw [Pole.add_apply, Pole.nsmul_apply, nsmul_eq_mul, Pole.growth_inl, Real.exp_add,
    Real.exp_nat_mul, Real.exp_log (u.abs.pos_iff.mpr ha)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (u.abs.nonneg _) hb _) (u.abs.nonneg _)

def ScaleBound (X : Surface) (C : ℝ) : Prop :=
  ∀ F : Level, X.K ≤ F → ∀ y, X.Over F.toIntermediateField y → X.ht y = 0 →
    ∀ n : ℕ, Scaled F y n (C * (load F + n))

theorem scale_bound (X : Surface) : ∃ C, 0 ≤ C ∧ ScaleBound X C := by
  obtain ⟨B,hB⟩ := scalar
  obtain ⟨D,hD⟩ := X.ht_cmp
  let C := max (max B D) 0
  refine ⟨C,le_max_right ..,fun F hF y hy ht n => ?_⟩
  obtain ⟨u⟩ := (inferInstance : Nonempty AbsPlace)
  obtain ⟨w,i,hw,hi⟩ := X.exists_unit u y
  have hb := hw.coords.mem hi (Level.le_iff.mp hF) hy
  obtain ⟨a,ha,hn,h⟩ := hB F _ w hw.coords.ne_zero hb n
  refine ⟨w,a,hw.coords,hb,hn,ha,box_of_growth hw.coords hn (h.trans
    (smul_le_smul_of_nonneg_right ?_ Pole.H_nonneg))⟩
  change B * load F + _ ≤ C * (load F + n)
  have hw' : (Pole.vecGrowth w).width ≤ D := by
    simpa [ht] using (neg_le_abs (X.ht y - (Pole.vecGrowth w).width)).trans (hD y w hw.coords)
  rw [mul_add, mul_comm C (n : ℝ)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left ..)) (load_nonneg F))
    (mul_le_mul_of_nonneg_left (hw'.trans (le_max_of_le_left (le_max_right ..))) (by positivity))

end Seed.Switch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
