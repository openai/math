module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Str.Ladder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace

/-!
# Strings on the letters

From weight bounds on invariants in degree 1, get full strings centered on
weight 1 by also using the polarization.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Str

open Module
open scoped TensorProduct

section

variable {G : Type} [Group G] {F t : G} {V : Rho G}
    {q : ℕ} [Fact (1 < q)] {z : ℂ} {K : Multiset ℂ}

structure Letter (q : ℕ) (F t : G) (V : Rho G) (K : Multiset ℂ)
    extends Raise q F t V where
  ker : KerRoots F t V K
  weight : Weights q 1 K
  rat : RationalSpectrum K
  pol : (V.roots F).map (fun z => (q:ℂ) / z) = V.roots F

lemma mk_letter (k : KerRoots F t V K) (w : Weights q 1 K) (rat : RationalSpectrum K)
    (nilp : IsNilpotent (V.ρ t - 1)) (pw : V.ρ (t*F) = V.ρ (F*t^q))
    (pol : (V.roots F).map (fun z => (q:ℂ) / z) = V.roots F) :
    Nonempty (Letter q F t V K) := by
  obtain ⟨N,hN⟩ := exists_log nilp
  rw [map_mul,map_mul,map_pow] at pw
  have shift (x : V) : N (V.ρ F x) = V.ρ F ((q:ℂ) • N x) := by
    apply (hN _).unique (((hN x).scale q).map _)
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', End.mul_apply, ih, ← End.mul_apply, pw, End.mul_apply,
          ← End.mul_apply (V.ρ t ^ q), ← pow_add, Nat.mul_succ, Nat.add_comm q]
  refine ⟨⟨⟨N,hN,?_⟩,k,w,rat,pol⟩⟩
  intro z x hx
  refine walk (P := fun x => N x ∈ space V F (z/q)) hx (by simp) ?_
  intro x _ ih
  apply back
  rw [map_sub, map_smul, shift, map_smul] at ih
  convert (space V F (z/q)).smul_mem (q:ℂ)⁻¹ ih using 1
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (qc q), one_smul,
    ← div_eq_inv_mul]

namespace Letter
variable (l : Letter q F t V K)
include l

lemma base (hz : z ∈ K) : wt q z = 0 ∨ wt q z = 1 := by
  obtain ⟨_,h,hh,hw⟩ := l.weight z hz
  have e : wt q z = h := wt_of_norm (hw (RingHom.id ℂ))
  interval_cases h <;> simp [e]

omit [Fact (1 < q)] in
lemma count_le (hz : z ∉ K) : (V.roots F).count z ≤ (V.roots F).count (z/q) := by
  rw [← l.rk_add l.ker, Multiset.count_eq_zero.mpr hz, add_zero]
  exact l.rk_le z

lemma nonneg (hz : z ∈ V.roots F) : 0 ≤ wt q z := by
  by_contra! h
  refine descend (wt q) (fun z => wt q z < 0) hz h ?_
  intro z hz w
  have a : z ∉ K := by intro e; rcases l.base e with e|e <;> linarith
  have b := Multiset.count_pos.mpr hz
  have e : wt q (z/q) = wt q z - 2 := by rw [wt_div _ (nz hz) (qc q), wt_q]
  exact ⟨z/q, Multiset.count_pos.mp (b.trans_le (l.count_le a)), by linarith, by linarith⟩

lemma below_empty (hz : wt q z ≤ 1) : z/q ∉ V.roots F := by
  intro h
  have he : z ≠ 0 := by rintro rfl; simp at h
  have := l.nonneg h
  rw [wt_div _ he (qc q), wt_q] at this
  linarith

lemma low (hz : wt q z ≤ 1) : (V.roots F).count z = K.count z := by
  have e := l.rk_le z
  rw [Multiset.count_eq_zero.mpr (l.below_empty hz), Nat.le_zero] at e
  rw [← l.rk_add l.ker, e, zero_add]

lemma dual (z : ℂ) : (V.roots F).count z = (V.roots F).count (q/z) := by
  have i : Function.Injective (fun z => (q:ℂ)/z) := by
    intro a b e
    dsimp at e
    rw [div_eq_mul_inv, div_eq_mul_inv] at e
    exact inv_injective (mul_left_cancel₀ (qc q) e)
  simpa [l.pol] using (Multiset.count_map_eq_count' _ (V.roots F) i z).symm

lemma high (hz : 1 < wt q z) : (V.roots F).count z = K.count (q/z) := by
  have ne : z ≠ 0 := by rintro rfl; norm_num [wt] at hz
  rw [l.dual]
  apply l.low
  rw [wt_div _ (qc q) ne, wt_q]; linarith

lemma in_K (hz : wt q z ≤ 1) (hm : z ∈ V.roots F) : z ∈ K := by
  rwa [← Multiset.count_pos, ← l.low hz, Multiset.count_pos]

lemma not_K (hz : 1 < wt q z) : z ∉ K := by
  intro e; rcases l.base e with e|e <;> linarith

lemma two (hz : 1 < wt q z) (hm : z ∈ V.roots F) : wt q z = 2 := by
  have hc : q/z ∈ K := by rwa [← Multiset.count_pos, ← l.high hz, Multiset.count_pos]
  have := wt_div q (qc q) (nz hm)
  rw [wt_q] at this
  rcases l.base hc with e|e <;> linarith

omit [Fact (1 < q)] in
lemma good_K (hz : z ∈ K) : Good q z := by
  obtain ⟨i,h,_,w⟩ := l.weight z hz
  exact ⟨i,h,w⟩

lemma good (z : ℂ) (hm : z ∈ V.roots F) : Good q z := by
  rcases le_or_gt (wt q z) 1 with h | h
  · exact l.good_K (l.in_K h hm)
  · have hm' := Multiset.count_pos.mp ((Multiset.count_pos.mpr hm).trans_le
      (l.count_le (l.not_K h)))
    have hw : wt q (z/q) ≤ 1 := by
      rw [wt_div _ (nz hm) (qc q), wt_q, l.two h hm]; norm_num
    rw [← div_mul_cancel₀ z (qc q)]
    apply (l.good_K (l.in_K hw hm')).mul
    exact ⟨isIntegral_natCast (R := ℤ) _, 2, by intro; norm_num⟩

lemma rational : RationalSpectrum (V.roots F) := by
  apply rat_of_count
  intro σ z hm
  obtain ⟨_,h,w⟩ := l.good z hm
  have e : wt q (σ z) = wt q z :=
    (wt_of_norm (w σ)).trans (wt_of_norm (w (RingHom.id ℂ))).symm
  rcases le_or_gt (wt q z) 1 with h | h
  · rw [l.low (e.trans_le h), l.low h, count_sigma l.rat]
  · rw [l.high (h.trans_eq e.symm), l.high h, show q / σ z = σ (q / z) by simp,
      count_sigma l.rat]

lemma unique {G' : Type} [Group G'] {F' t' : G'} {V' : Rho G'}
    (l' : Letter q F' t' V' K) : V.roots F = V'.roots F' := by
  ext z
  rcases le_or_gt (wt q z) 1 with h | h
  · rw [l.low h, l'.low h]
  · rw [l.high h, l'.high h]

lemma inj (hz : 1 < wt q z) : Function.Injective (l.arrow z) :=
  (l.zero_iff l.ker z).mp (Multiset.count_eq_zero.mpr (l.not_K hz))

lemma bij (hz : wt q z = 2) : Function.Bijective (l.arrow z) := by
  have ne : z ≠ 0 := by rintro rfl; norm_num [wt] at hz
  have h : 1 < wt q z := by linarith
  refine ⟨l.inj h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (l.inj h)⟩
  rw [dim_eq,dim_eq]
  refine le_antisymm (l.count_le (l.not_K h)) ?_
  rw [l.dual (z/q), l.dual z]
  have w : 1 < wt q (q/(z/q)) := by
    rw [wt_div _ (qc q) (div_ne_zero ne (qc q)), wt_div _ ne (qc q), wt_q, hz]; norm_num
  have e : q/(z/q)/q = q/z := by field_simp [qc q]
  simpa only [e] using l.count_le (l.not_K w)

lemma inverse (a b : ℂ) (e : a = b/q) (hb : wt q b = 2) :
    ∃ g : space V F a →ₗ[ℂ] space V F b, ∀ x, l.N (g x) = x.val := by
  subst a
  let e := LinearEquiv.ofBijective _ (l.bij hb)
  exact ⟨e.symm, fun x => congrArg Subtype.val (e.apply_symm_apply x)⟩

lemma ladder : Nonempty (Ladder q 1 F t V) := by
  have aux (z : ℂ) : ∃ g : space V F z →ₗ[ℂ] space V F (z*q),
      (z ≠ 0 → wt q z = 0 → ∀ x, l.N (g x) = x.val) ∧
      (wt q z ≠ 0 → ∀ x, (g x).val = 0) := by
    by_cases h : z ≠ 0 ∧ wt q z = 0
    · obtain ⟨g,hg⟩ := l.inverse z (z*q) (mul_div_cancel_right₀ _ (qc q)).symm
        (by rw [wt_mul _ h.1 (qc q), h.2, wt_q, zero_add])
      exact ⟨g, fun _ _ => hg, fun e => (e h.2).elim⟩
    · exact ⟨0, fun e e' => (h ⟨e,e'⟩).elim, fun _ _ => rfl⟩
  choose g hg using aux
  obtain ⟨M,hM⟩ := glue (fun z => (space V F (z*q)).subtype.comp (g z))
  have down {z : ℂ} {x : V} (hx : x ∈ space V F z) : M x ∈ space V F (z*q) := by
    rw [hM z x hx]
    exact (g z ⟨x,hx⟩).property
  have inv {z : ℂ} {x : V} (hx : x ∈ space V F z) (ne : z ≠ 0) (h : wt q z = 0) :
      l.N (M x) = x := by rw [hM z x hx]; exact (hg z).1 ne h _
  refine ⟨⟨l.toRaise,M,down,?_,l.good⟩⟩
  intro z x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  have hm := alive hx hx0
  have ne := nz hm
  have trivialM (h : wt q z ≠ 0) : M x = 0 := by rw [hM z x hx]; exact (hg z).2 h _
  rcases le_or_gt (wt q z) 1 with h | h
  · have he : l.N x = 0 := by
      by_contra he
      exact l.below_empty h (alive (l.up hx) he)
    rw [he, map_zero, sub_zero]
    rcases l.base (l.in_K h hm) with e | e
    · simp [inv hx ne e, e]
    · simp [trivialM (by rw [e]; exact one_ne_zero), e]
  · have e := l.two h hm
    have hy := down (l.up hx)
    rw [div_mul_cancel₀ _ (qc q)] at hy
    have eq : M (l.N x) = x := by
      apply congrArg Subtype.val (l.inj h (a₁ := ⟨_,hy⟩) (a₂ := ⟨_,hx⟩) _)
      apply Subtype.ext
      exact inv (l.up hx) (div_ne_zero ne (qc q))
        (by rw [wt_div _ ne (qc q), wt_q, e, sub_self])
    rw [eq, trivialM (by linarith), e]
    norm_num

end Letter

end

/-!
# String class closure and character comparisons

Our formulation on generalized eigenspaces is well adapted to tensor products.
Also, for a retract we can project an auxiliary lowering operator, whether
or not it's compatible with the chosen splitting.
-/

variable {G : Type} [Group G] {F t : G} {V W : Rho G} {q d e : ℕ}

lemma dir_iff (N : End ℂ V) : IsLog (V.ρ t) N ↔ ∀ x, Dir (fun n => V.ρ (t^n) x) (N x) := by
  simp only [map_pow, IsLog]

lemma summand (l : Ladder q d F t V)
    (i : W →ₗ[ℂ] V) (p : V →ₗ[ℂ] W)
    (hi : ∀ g x, V.ρ g (i x) = i (W.ρ g x)) (hp : ∀ g x, W.ρ g (p x) = p (V.ρ g x))
    (he : ∀ x, p (i x) = x) :
    Nonempty (Ladder q d F t W) := by
  let n := p.comp (l.N.comp i)
  let m := p.comp (l.M.comp i)
  have dN := (dir_iff _).mp l.log
  have dn (x : W) : Dir (fun k => W.ρ (t^k) x) (n x) := by
    simpa only [hi, he, n, LinearMap.comp_apply] using (dN (i x)).map p
  refine ⟨⟨⟨n,(dir_iff _).mpr dn,?_⟩,m,?_,?_,?_⟩⟩
  · intro z x hx
    exact eig_map p (hp F) (l.up (eig_map i (hi F) hx))
  · intro z x hx
    exact eig_map p (hp F) (l.down (eig_map i (hi F) hx))
  · intro z x hx
    have np (y : V) : n (p y) = p (l.N y) := (dn _).unique ((dN y).map p) (fun _ => hp _ y)
    have ni : i (n x) = l.N (i x) :=
      ((dn x).map i).unique (dN _) (fun _ => (hi _ x).symm)
    change n (p (l.M (i x))) - p (l.M (i (n x))) = _
    rw [np, ni, ← map_sub, l.bracket (eig_map i (hi F) hx), map_smul, he]
  · intro z hz
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (live.mp hz)
    apply l.good z
    refine alive (eig_map i (hi F) hx) ?_
    exact fun e => hx' (by rw [← he x, e, map_zero])

lemma pair_mem (x : V × W) (F : G) (z : ℂ) :
    x ∈ space (V.prod W) F z ↔ x.1 ∈ space V F z ∧ x.2 ∈ space W F z := by
  constructor
  · intro h
    exact ⟨eig_map (LinearMap.fst ℂ V W) (fun _ => rfl) h,
      eig_map (LinearMap.snd ℂ V W) (fun _ => rfl) h⟩
  · rintro ⟨ha,hb⟩
    rw [show x = (x.1, 0) + (0, x.2) by simp]
    apply Submodule.add_mem
    · refine eig_map (LinearMap.inl ℂ V W) (fun y => ?_) ha
      exact Prod.ext rfl (map_zero (W.ρ F))
    · refine eig_map (LinearMap.inr ℂ V W) (fun y => ?_) hb
      exact Prod.ext (map_zero (V.ρ F)) rfl

lemma pair (l : Ladder q d F t V) (r : Ladder q d F t W) :
    Nonempty (Ladder q d F t (V.prod W)) := by
  refine ⟨⟨⟨l.N.prodMap r.N,(dir_iff _).mpr ?_,?_⟩,l.M.prodMap r.M,?_,?_,?_⟩⟩
  · rintro ⟨x,y⟩
    have a := ((dir_iff _).mp l.log x).map (LinearMap.inl ℂ V W)
    have b := ((dir_iff _).mp r.log y).map (LinearMap.inr ℂ V W)
    change Dir (fun k => (V.ρ (t^k) x, W.ρ (t^k) y)) (l.N x, r.N y)
    simpa using a.add b
  · intro z x hx
    obtain ⟨a,b⟩ := (pair_mem ..).mp hx
    exact (pair_mem ..).mpr ⟨l.up a, r.up b⟩
  · intro z x hx
    obtain ⟨a,b⟩ := (pair_mem ..).mp hx
    exact (pair_mem ..).mpr ⟨l.down a, r.down b⟩
  · intro z x hx
    obtain ⟨a,b⟩ := (pair_mem ..).mp hx
    exact Prod.ext (l.bracket a) (r.bracket b)
  · intro z hz
    rw [Rho.roots_prod, Multiset.mem_add] at hz
    exact hz.elim (l.good z) (r.good z)

open TensorProduct

def box (A : End ℂ V) (B : End ℂ W) : End ℂ (V ⊗[ℂ] W) :=
  map A LinearMap.id + map LinearMap.id B

lemma box_tmul (A : End ℂ V) (B : End ℂ W) (x : V) (y : W) :
    box A B (x ⊗ₜ y) = A x ⊗ₜ y + x ⊗ₜ B y := by simp [box]

lemma box_shift {A : End ℂ V} {B : End ℂ W} (f : ℂ → ℂ)
    (ha : ∀ z x, x ∈ space V F z → A x ∈ space V F (f z))
    (hb : ∀ z x, x ∈ space W F z → B x ∈ space W F (f z))
    (hf : ∀ a b, f (a*b) = f a * b ∧ f (a*b) = a * f b)
    {z : ℂ} {x : V ⊗[ℂ] W} (hx : x ∈ space (V.tprod W) F z) :
    box A B x ∈ space (V.tprod W) F (f z) := by
  refine t_induction (fun x => box A B x ∈ space (V.tprod W) F (f z)) hx (by simp) ?_ ?_
  · intro x y a b
    rw [map_add]; exact Submodule.add_mem _ a b
  · rintro a b u v hu hv rfl
    rw [box_tmul]
    apply Submodule.add_mem
    · rw [(hf _ _).1]; exact eig_tmul (ha _ _ hu) hv
    · rw [(hf _ _).2]; exact eig_tmul hu (hb _ _ hv)

lemma box_bracket (l : Ladder q d F t V) (r : Ladder q e F t W)
    {z : ℂ} {x : V ⊗[ℂ] W} (hx : x ∈ space (V.tprod W) F z) :
    box l.N r.N (box l.M r.M x) - box l.M r.M (box l.N r.N x) =
      (((d+e : ℕ) - wt q z : ℝ) : ℂ) • x := by
  refine t_induction (fun x => box l.N r.N (box l.M r.M x) - box l.M r.M (box l.N r.N x) =
    (((d+e : ℕ) - wt q z : ℝ) : ℂ) • x) hx (by simp) ?_ ?_
  · intro x y a b
    rw [map_add, map_add, map_add, map_add, smul_add, ← a, ← b]
    abel
  rintro a b u v hu hv rfl
  by_cases u0 : u = 0
  · simp [u0]
  by_cases v0 : v = 0
  · simp [v0]
  rw [wt_mul _ (nz (alive hu u0)) (nz (alive hv v0)), Nat.cast_add, add_sub_add_comm,
    Complex.ofReal_add, add_smul, smul_tmul', ← tmul_smul,
    ← l.bracket hu, ← r.bracket hv]
  simp only [box_tmul, map_add, sub_tmul, tmul_sub]
  abel

lemma tensor [Fact (1 < q)] (l : Ladder q d F t V) (r : Ladder q e F t W) :
    Nonempty (Ladder q (d+e) F t (V.tprod W)) := by
  refine ⟨⟨⟨box l.N r.N,(dir_iff _).mpr ?_,?_⟩,box l.M r.M,?_,box_bracket l r,?_⟩⟩
  · intro x
    change V ⊗[ℂ] W at x
    change Dir (fun n => map (V.ρ (t^n)) (W.ρ (t^n)) x) (box l.N r.N x)
    induction x with
    | add _ _ i j => simpa only [map_add] using i.add j
    | tmul u v =>
        simpa [box_tmul] using (((dir_iff _).mp l.log u).tprod ((dir_iff _).mp r.log v))
  · intro z x hx
    exact box_shift (· / q) (fun _ _ => l.up) (fun _ _ => r.up)
      (fun a b => by constructor <;> ring) hx
  · intro z x hx
    exact box_shift (· * q) (fun _ _ => l.down) (fun _ _ => r.down)
      (fun a b => by constructor <;> ring) hx
  · intro z hz
    rw [Rho.roots_tprod, Multiset.mem_bind] at hz
    obtain ⟨a,ha,h⟩ := hz
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
    exact (l.good _ ha).mul (r.good _ hb)

lemma trivial_ladder (act : ∀ g x, V.ρ g x = x)
    (h : ∀ z ∈ V.roots F, z = 1 ∧ d = 0) :
    Nonempty (Ladder q d F t V) := by
  refine ⟨⟨⟨0,(dir_iff _).mpr ?_,by simp⟩,0,by simp,?_,?_⟩⟩
  · intro x
    simpa only [act, LinearMap.zero_apply] using Dir.const x
  · intro z x hx
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨rfl,rfl⟩ := h z (alive hx x0)
    simp [wt]
  · intro z hz
    rw [(h z hz).1]
    exact ⟨isIntegral_one, 0, by simp⟩

variable {ι : Type} {X : ι → Rho G}

lemma word [Fact (1 < q)] (letters : ∀ i, Nonempty (Ladder q 1 F t (X i)))
    (w : Word X d W) : Nonempty (Ladder q d F t W) := by
  induction w with
  | zero => exact trivial_ladder (fun _ _ => rfl) (by simp [Rho.roots_zero])
  | triv => exact trivial_ladder (fun _ _ => rfl) (by simp [Rho.roots_triv])
  | letter i => exact letters i
  | prod _ _ i j => exact pair i.some j.some
  | tprod _ _ i j => exact tensor i.some j.some
  | summand _ i p h ih =>
      exact summand ih.some i.toLinearMap p.toLinearMap
        (fun g x => (i.isIntertwining _ _ g x).symm) (fun g x => (p.isIntertwining _ _ g x).symm) h

/-! ## Characters determine full spectra -/

lemma power_map (σ : ℂ →+* ℂ) (V : Rho G) (F : G) (n : ℕ) :
    (((V.roots F).map σ).map (· ^ n)).sum = σ (V.char (F^n)) := by
  rw [← Rho.sum_roots_pow, map_multiset_sum]
  simp

lemma recipe {G' : Type} [Group G'] {F' : G'} {X' : ι → Rho G'} {W' : Rho G'}
    {r : Recipe ι} (σ : ℂ →+* ℂ)
    (h : ∀ g, W.char g = r.trace (fun i n => (X i).char (g ^ n)))
    (h' : ∀ g, W'.char g = r.trace (fun i n => (X' i).char (g ^ n)))
    (s : ∀ i, ((X i).roots F).map σ = (X' i).roots F') :
    (W.roots F).map σ = W'.roots F' := by
  apply BSD.Common.eq_of_power_sums
  intro n
  rw [power_map, Rho.sum_roots_pow, h, h', ← r.equivariant]
  congr 1
  funext i m
  rw [← pow_mul, ← power_map, s, Rho.sum_roots_pow, pow_mul]

lemma unpack [Fact (1 < q)] {K : ι → Multiset ℂ} {Λ : Multiset ℂ} {r : Recipe ι}
    (h : StringInput r d q F K Λ) :
    ∃ (t : G) (V : ι → Rho G) (W : Rho G),
      Nonempty (∀ i, Letter q F t (V i) (K i)) ∧
      Nonempty (Ladder q d F t W) ∧
      (∀ g, W.char g = r.trace (fun i n => (V i).char (g ^ n))) ∧
      KerRoots F t W Λ := by
  obtain ⟨t,V,W,L,w,tr,k⟩ := h
  have ls (i) : Nonempty (Letter q F t (V i) (K i)) := by
    obtain ⟨a,b,c,d,e,f⟩ := L i
    exact mk_letter a b c d e f
  exact ⟨t, V, W, ⟨fun i => (ls i).some⟩, word (fun i => (ls i).some.ladder) w, tr, k⟩

theorem strings {G ι : Type} [Group G]
    {r : Recipe ι} {d Q : ℕ} {F : G} {K : ι → Multiset ℂ} {Λ : Multiset ℂ}
    (hq : 1 < Q) (h : StringInput r d Q F K Λ) :
    Weights Q d Λ ∧ RationalSpectrum Λ ∧
      ∀ {G' : Type} [Group G'] {F' : G'} (Λ' : Multiset ℂ),
        StringInput r d Q F' K Λ' → Λ = Λ' := by
  let : Fact (1 < Q) := ⟨hq⟩
  obtain ⟨t,V,W,⟨L⟩,⟨l⟩,tr,k⟩ := unpack h
  refine ⟨l.weights k, l.rational k (fun σ => recipe σ tr tr (fun i => (L i).rational σ)), ?_⟩
  intro G' _ F' Λ' h'
  obtain ⟨t',V',W',⟨L'⟩,⟨l'⟩,tr',k'⟩ := unpack h'
  have e : W.roots F = W'.roots F' := by
    simpa using recipe (F := F) (F' := F') (RingHom.id ℂ) tr tr'
      (fun i => by simpa using (L i).unique (L' i))
  ext z
  rw [l.kernel_formula k, l'.kernel_formula k', e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Str
