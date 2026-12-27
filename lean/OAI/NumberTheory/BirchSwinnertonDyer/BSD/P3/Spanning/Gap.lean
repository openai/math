module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Results


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open _root_.CategoryTheory CategoryTheory Limits Common Sequences
open Function Filter

variable {p : Nat.Primes} {A T : Type} [AddCommGroup A] [AddCommGroup T]
    {s : Sequences p A T} {C : Type*} [Category* C] [Abelian C]

lemma eventually_early [Module.Finite ℤ A] : ∀ᶠ m in atTop, Early p A m :=
  (stable_ntors A p).mono fun _ h => Early.of_le h.le

namespace Screen

variable (D : Screen s C) {d : ℕ} (x : Fin d → A)

section Rank
variable [Module.Finite ℤ A]

/-- Relations and marks through level one certify a lower bound on missing rank.
Here and below one can read `torsDimension` from the sections using
`Recovery.degree_zero_weight`. -/
def Lower (q : ℕ) : Prop :=
  ∃ (r : ℕ), Relations x r ∧ ∃ (k : ℕ) (y : Fin k → A),
    ((r + q : ℕ) + (torsDimension A p : ℝ)) * Real.log p.val ≤ D.len (D.J 1 y)

lemma lower_iff (q : ℕ) : D.Lower x q ↔ q ≤ Module.finrank ℤ (gap x) := by
  simp_rw [Lower, relations_iff, D.len_J]
  have hr : Module.finrank ℤ (gap x) + Module.finrank ℤ (generated x) =
      Module.finrank ℤ A := quotient_add _
  have he (r : ℕ) :
      ((r + q : ℕ) + (torsDimension A p : ℝ)) * Real.log p.val ≤
        Real.log (Nat.card (ModPow p 1 A)) ↔ r + q ≤ Module.finrank ℤ A := by
    rw [card_one, Nat.cast_pow, Real.log_pow]
    simp [Nat.cast_add, mul_le_mul_iff_left₀ (logp_pos p)]
    norm_cast
  constructor
  · rintro ⟨r, hd, k, y, hy⟩
    have := (he r).mp (hy.trans <| Real.log_le_log (by exact_mod_cast Nat.card_pos)
      (by exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective))
    omega
  · intro h
    obtain ⟨k, y, hy⟩ := exists_marks_full (A := A) p 1
    refine ⟨_, le_rfl, k, y, ?_⟩
    rw [hy, AddSubgroup.card_top, he]
    omega

def Report (q m : ℕ) : Prop :=
  D.Lower x q ∧ D.b (m + 1) x - D.b m x = q

theorem report_iff (q m : ℕ) :
    D.Report x q m ↔
      q = Module.finrank ℤ (gap x) ∧ Early p (gap x) m ∧ Early p T m := by
  have := finite_gap x
  have fg (j : ℕ) : Finite (layer p (gap x) j) :=
    finite_ntors _ _ (pow_ne_zero j p.prop.ne_zero)
  have := s.finite_t m
  have := s.finite_t (m + 1)
  rw [Report, lower_iff, b_formula, b_formula, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨a, b⟩
    have a' := Nat.cast_le (α := ℝ) |>.mpr a
    have := wt_layer_le p (gap x) m
    have := wt_layer_le p T m
    refine ⟨Nat.cast_injective (R := ℝ) ?_, Early.of_wt_le ?_, Early.of_wt_le ?_⟩ <;> linarith
  · rintro ⟨rfl, a, b⟩
    refine ⟨le_rfl, ?_⟩
    rw [← a.eq, ← (a.mono (Nat.le_succ m)).eq, ← b.eq, ← (b.mono (Nat.le_succ m)).eq]
    ring

theorem reports [Finite T] :
    ∀ᶠ m in atTop, D.Report x (Module.finrank ℤ (gap x)) m := by
  have := finite_gap x
  have : Module.Finite ℤ T := Module.Finite.of_finite
  filter_upwards [eventually_early (p := p) (A := gap x), eventually_early (p := p) (A := T)] with
    m a b using (D.report_iff x _ m).mpr ⟨rfl, a, b⟩

lemma plateau_iff (m : ℕ) :
    D.b (m + 1) x = D.b m x ↔
      Module.finrank ℤ (gap x) = 0 ∧ Early p (gap x) m ∧ Early p T m := by
  rw [eq_comm (b := 0), ← D.report_iff, Report, lower_iff]
  simp [sub_eq_zero]

end Rank

end Screen

abbrev core (p : Nat.Primes) (A : Type) [AddCommGroup A] (m : ℕ) :
    ModuleCat.of ℤ (body p A) ⟶ boxMod p A m := arrow (bodyMk p A m)

abbrev strip (p : Nat.Primes) (A : Type) [AddCommGroup A] (m : ℕ) :
    boxMod p A m ⟶ boxMod p (A ⧸ Submodule.torsion ℤ A) m :=
  arrow (right p m (Submodule.torsion ℤ A))

private lemma core_ses [Module.Finite ℤ A] {m : ℕ} (h : Early p A m) :
    IsSES (core p A m) (strip p A m) := by
  let P := Submodule.torsion ℤ A
  refine IsSES.of_module h.bodyMk_injective ?_
    (ModPow.map_surjective p m _ P.mkQ_surjective)
  have : Finite P := finite_tors A
  have : Module.Finite ℤ P := Module.Finite.of_finite
  have le (j : ℕ) (x : P) (hx : p.val ^ j • x = 0) : x.1 ∈ body p A :=
    ⟨j, congrArg Subtype.val hx⟩
  have hp : Early p P m := by
    rintro x ⟨j, hj⟩
    exact ntors.mem_iff.mpr (Subtype.ext (h (le j x hj)))
  have hr : Module.finrank ℤ P = 0 := by
    have h₁ : Module.finrank ℤ (A ⧸ P) = Module.finrank ℤ A :=
      finrank_quotient_eq_of_le_torsion (le_refl P)
    have := quotient_add P
    omega
  have surj := (hp.bodyMk_bijective hr).surjective
  intro z
  change right p m P z = 0 ↔ _
  rw [exact p m P z]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨x, j, hj⟩, rfl⟩ := surj x
    exact ⟨⟨x.1, le j x hj⟩, rfl⟩
  · rintro ⟨⟨x, j, hj⟩, rfl⟩
    exact ⟨ModPow.mk p m ((ntors_equiv A _ (pow_ne_zero j p.prop.ne_zero)) ⟨x, hj⟩).1, rfl⟩

private lemma core_exact {m n : ℕ} (mn : m ≤ n) (h : Early p A (n - m)) :
    ExactPair (core p A m) (ptUp p A mn) := by
  apply ExactPair.of_module
  intro z
  change asc p A mn z = 0 ↔ z ∈ (bodyMk p A m).range
  constructor
  · induction z using ModPow.induction_on with | _ x =>
    rw [asc_mk, ModPow.mk_eq_zero]
    rintro ⟨y, hy⟩
    have : x - p.val ^ m • y ∈ body p A :=
      ⟨n - m, by
        rw [smul_sub, ← mul_smul, ← pow_add, Nat.sub_add_cancel mn, hy, sub_self]⟩
    refine ⟨⟨_, this⟩, ?_⟩
    change ModPow.mk p m (x - p.val ^ m • y) = _
    rw [map_sub, map_nsmul, ModPow.nsmul_eq_zero, sub_zero]
  · rintro ⟨x, rfl⟩
    change asc p A mn (ModPow.mk p m x.1) = _
    rw [asc_mk, ntors.mem_iff.mp (h x.prop), map_zero]

namespace Screen

variable (D : Screen s C) (g : s.Steps) {d : ℕ} (x : Fin d → A)
variable {m n : ℕ}

/-- The triangle giving pro identification. Holds at **any** level m
if we jump at least the Sha exponent (as exponent of p);
the latter exists under finiteness (`eventually_early`). -/
theorem triangle (mn : m ≤ n) (h : Early p T (n - m)) :
    ∃ r : D.B n x ⟶ D.W.obj (boxMod p (gap x) m),
      r ≫ D.pt x m = D.down x g mn ∧
      D.pt x n ≫ r = D.W.map (ptDown p (gap x) mn) := by
  have z : (g.fall mn).right = 0 :=
    ConcreteCategory.hom_ext _ _ fun y =>
      Subtype.ext (h (layer_le_body _ _ _ y.prop))
  have a : D.down x g mn ≫ D.obs x m = 0 := by
    rw [D.push_right, z, D.W.map_zero, comp_zero]
  refine ⟨(D.ses x m).lift _ a, IsSES.lift_f .., ?_⟩
  rw [← cancel_mono (D.pt x m), Category.assoc, IsSES.lift_f]
  exact D.push_left ..

/-- Thus pt as subobject is the image of descent. -/
theorem read_down (mn : m ≤ n) (h : Early p T (n - m)) :
    ∃ r, Epi r ∧ r ≫ D.pt x m = D.down x g mn := by
  obtain ⟨r, a, b⟩ := D.triangle g x mn h
  have : Epi (D.pt x n ≫ r) := b.symm ▸ inferInstanceAs (Epi (D.W.map _))
  exact ⟨r, epi_of_epi (D.pt x n) _, a⟩

theorem read_up_core (mn : m ≤ n) (h : Early p (gap x) (n - m)) :
    ExactPair (D.W.map (core p (gap x) m) ≫ D.pt x m) (D.up x g mn) :=
  D.kernel_up x g mn ((core_exact mn h).map D.W)

variable [Module.Finite ℤ A]

theorem read_up (mn : m ≤ n) (h : Early p (gap x) (n - m))
    (hm : Early p (gap x) m) (rank : Module.finrank ℤ (gap x) = 0) :
    ExactPair (D.pt x m) (D.up x g mn) :=
  have := finite_gap x
  have : Epi (core p (gap x) m) :=
    (ModuleCat.epi_iff_surjective _).mpr (hm.bodyMk_bijective rank).surjective
  (exactPair_epi_comp_iff _).mp (D.read_up_core g x mn h)

/-- Three-step filtration, by the very maps displaying its factors.
Combine with `report_iff`: in particular layer(T,m)=body(T). -/
theorem filtration {q : ℕ} (h : D.Report x q m) :
    IsSES (D.W.map (core p (gap x) m)) (D.W.map (strip p (gap x) m)) ∧
    IsSES (D.pt x m) (D.obs x m) ∧
    ExactPair (D.W.map (core p (gap x) m) ≫ D.pt x m)
      (D.up x g (Nat.le_add_right m m)) ∧
    ∃ r, Epi r ∧ r ≫ D.pt x m = D.down x g (Nat.le_add_right m m) := by
  obtain ⟨_, u, v⟩ := (D.report_iff x _ _).mp h
  have := finite_gap x
  exact ⟨(core_ses u).map D.W, D.ses ..,
    D.read_up_core g x _ (by simpa using u), D.read_down g x _ (by simpa using v)⟩

/-- Canonical splitting at doubled precision in the plateau case:
a section of obs with subobject precisely the image of ascent. -/
theorem complement {m : ℕ} (h : D.b (m + 1) x = D.b m x) :
    ∃ k, k ≫ D.obs x (m + m) = 𝟙 _ ∧
      ∃ r, Epi r ∧ r ≫ k = D.up x g (Nat.le_add_right m m) := by
  have e := D.settled x h
  let h₂ := Nat.le_add_right m m
  let q := obsUp p T h₂
  have : IsIso q := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨Set.inclusion_injective (mono_ntors T p h₂), fun y => ⟨⟨y.1, e.sha (layer_le_body _ _ _ y.prop)⟩, rfl⟩⟩
  let k := inv (D.W.map q) ≫ (D.ses x m).desc _ (D.pivot_pt x g e).zero
  have f : (D.obs x m ≫ D.W.map q) ≫ k = D.up x g h₂ := by
    unfold k
    rw [Category.assoc, IsIso.hom_inv_id_assoc, IsSES.g_desc]
  refine ⟨k, ?_, _, inferInstance, f⟩
  rw [← cancel_epi (D.obs x m ≫ D.W.map q), ← Category.assoc, f, Category.comp_id]
  exact D.push_right ..

end Screen

/-! Exponents and arranging examples. -/

lemma Elementary.early_iff {l : Multiset ℕ} (e : Elementary p A l) (m : ℕ) :
    Early p A m ↔ l.sup ≤ m := by
  obtain ⟨ι, _, d, _, ⟨f⟩, rfl⟩ := e
  simp only [Multiset.sup_le, Multiset.mem_map, forall_exists_index, and_imp,
    Finset.mem_val, Finset.mem_univ, true_imp_iff, forall_comm (α := ℕ) (β := ι),
    forall_eq']
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := f.surjective (fun _ => 1)
    have : p.val ^ m • f x = 0 := by
      rw [← map_nsmul, show p.val ^ m • x = 0 from Subtype.ext (h x.prop), map_zero]
    rw [hx] at this
    apply (Nat.pow_dvd_pow_iff_le_right p.prop.one_lt).mp
    apply (ZMod.natCast_eq_zero_iff ..).mp
    simpa [nsmul_eq_mul] using congrFun this i
  · intro h x hx
    have : p.val ^ m • (⟨x, hx⟩ : body p A) = 0 := by
      apply f.injective
      rw [map_nsmul, map_zero]
      funext i
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).mpr
        (pow_dvd_pow _ (h i)), zero_mul]
    exact congrArg Subtype.val this

/-- Arrange point lists giving arbitrary cyclic gap, by free coordinate #1. -/
lemma cyclic_gap (k : ℕ) [Module.Finite ℤ A] (pos : 0 < Module.finrank ℤ A) :
    ∃ (d : ℕ) (x : Fin d → A), Nonempty (gap x ≃+ ZMod k) := by
  let P := Submodule.torsion ℤ A
  have := finite_quotient A P
  have : Module.IsTorsionFree ℤ (A ⧸ P) := Submodule.QuotientTorsion.instIsTorsionFree
  have r := finrank_quotient_eq_of_le_torsion (le_refl P)
  let e := (Module.finBasis ℤ (A ⧸ P)).equivFun
  let i : Fin (Module.finrank ℤ (A ⧸ P)) := ⟨0, pos.trans_eq r.symm⟩
  let f : A →ₗ[ℤ] ZMod k := LinearMap.toSpanSingleton ℤ _ 1 ∘ₗ
    LinearMap.proj i ∘ₗ e.toLinearMap ∘ₗ P.mkQ
  have s : Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨w, hw⟩ := e.surjective (fun _ => z)
    obtain ⟨x, rfl⟩ := P.mkQ_surjective w
    exact ⟨x, by change e (P.mkQ x) i • (1 : ZMod k) = _; rw [hw, zsmul_eq_mul, mul_one]⟩
  obtain ⟨d, x, h⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian f.ker)
  refine ⟨d, x, ?_⟩
  unfold gap generated
  rw [h]
  exact ⟨(f.quotKerEquivOfSurjective s).toAddEquiv⟩

lemma of_cyclic {n : ℕ} (e : A ≃+ ZMod (p.val ^ n)) :
    Module.finrank ℤ A = 0 ∧ ∀ m, (Early p A m ↔ n ≤ m) := by
  have zero (x : A) : p.val ^ n • x = 0 := by
    apply e.injective
    rw [map_zero, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have : Finite A := Finite.of_equiv _ e.symm.toEquiv
  have : Module.Finite ℤ A := Module.Finite.of_finite
  have t : Early p A n := fun x _ => zero x
  refine ⟨Module.finrank_eq_zero_iff.mpr (fun x => ?_), fun m => ⟨?_, t.mono⟩⟩
  · exact ⟨(p.val ^ n : ℕ), Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero),
      by rw [natCast_zsmul]; exact zero x⟩
  · intro h
    obtain ⟨x, hx⟩ := e.surjective 1
    apply (Nat.pow_dvd_pow_iff_le_right p.prop.one_lt).mp
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [← mul_one ((p.val ^ m : ℕ) : ZMod (p.val ^ n)), ← hx, ← nsmul_eq_mul, ← map_nsmul,
      show p.val ^ m • x = 0 from h ⟨n, zero x⟩, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
