module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Gap


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open _root_.CategoryTheory CategoryTheory Limits Common Sequences
open Function Filter

variable {p : Nat.Primes} {A T : Type} [AddCommGroup A] [AddCommGroup T]
    {s : Sequences p A T} {C : Type*} [Category* C] [Abelian C]


/-- Compatible section of obs pre-wire, before removing the marks. -/
structure Sequences.Steps.Split (g : s.Steps) where
  k (j : ℕ) : boxT p T j ⟶ s.sel j
  obs (j : ℕ) : k j ≫ s.last j = 𝟙 _
  up {i j} (a : i ≤ j) : k i ≫ g.up a = obsUp p T a ≫ k j
  down {i j} (a : i ≤ j) : k j ≫ g.down a = obsDown p T a ≫ k i

namespace Screen

variable (D : Screen s C) {d : ℕ} (x : Fin d → A)
variable {g : s.Steps} (k : g.Split)

def secn (j : ℕ) : D.W.obj (boxT p T j) ⟶ D.B j x :=
  D.W.map (k.k j) ≫ D.sk x j

@[reassoc]
lemma section_obs (j : ℕ) : D.secn x k j ≫ D.obs x j = 𝟙 _ := by
  rw [secn, Category.assoc, sk_obs, ← Functor.map_comp, k.obs, D.W.map_id]

def back (j : ℕ) : D.B j x ⟶ D.W.obj (boxMod p (gap x) j) :=
  (D.ses x j).lift (𝟙 _ - D.obs x j ≫ D.secn x k j)
    (by rw [Preadditive.sub_comp, Category.assoc, section_obs]; simp)

lemma back_pt (j : ℕ) : D.back x k j ≫ D.pt x j = 𝟙 _ - D.obs x j ≫ D.secn x k j :=
  IsSES.lift_f ..

@[reassoc]
lemma pt_back (j : ℕ) : D.pt x j ≫ D.back x k j = 𝟙 _ := by
  rw [← cancel_mono (D.pt x j), Category.assoc, back_pt, Preadditive.comp_sub,
    ← Category.assoc, (D.ses x j).zero]
  simp

@[reassoc]
lemma section_back (j : ℕ) : D.secn x k j ≫ D.back x k j = 0 := by
  rw [← cancel_mono (D.pt x j), Category.assoc, back_pt, Preadditive.comp_sub,
    section_obs_assoc]
  simp

variable {i j : ℕ}

lemma split_ext {Z : C} {f f' : D.B j x ⟶ Z}
    (u : D.pt x j ≫ f = D.pt x j ≫ f')
    (v : D.secn x k j ≫ f = D.secn x k j ≫ f') : f = f' := by
  have e := eq_sub_iff_add_eq.mp (D.back_pt x k j)
  rw [← Category.id_comp f, ← Category.id_comp f', ← e]
  simp only [Preadditive.add_comp, Category.assoc, u, v]

variable (b : s.Pass i j) (h : k.k i ≫ b.mid = b.right ≫ k.k j)
include h

@[reassoc]
lemma section_push :
    D.secn x k i ≫ D.push x b = D.W.map b.right ≫ D.secn x k j := by
  rw [secn, Category.assoc, sk_push, ← Category.assoc,
    ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  rfl

@[reassoc]
lemma push_back :
    D.push x b ≫ D.back x k j = D.back x k i ≫ D.W.map (b.left _) := by
  apply D.split_ext x k
  · rw [pt_back_assoc, ← Category.assoc, push_left, Category.assoc, pt_back, Category.comp_id]
  · rw [section_back_assoc, section_push_assoc _ _ _ b h, section_back, comp_zero, zero_comp]

end Screen

lemma pd_comp {i j l : ℕ} (a : i ≤ j) (b : j ≤ l) :
    ptDown p A b ≫ ptDown p A a = ptDown p A (a.trans b) := by
  apply ConcreteCategory.hom_ext
  intro z; induction z using ModPow.induction_on with | _ => rfl

lemma od_comp {i j l : ℕ} (a : i ≤ j) (b : j ≤ l) :
    obsDown p T b ≫ obsDown p T a = obsDown p T (a.trans b) := by
  apply ConcreteCategory.hom_ext
  intro z; apply Subtype.ext
  change p.val ^ (j - i) • (p.val ^ (l - j) • z.1) = p.val ^ (l - i) • z.1
  rw [← mul_smul, ← pow_add, show j - i + (l - j) = l - i by omega]

namespace Screen

variable (D : Screen s C) {d : ℕ} (x : Fin d → A)
variable {g : s.Steps} (k : g.Split) {i j : ℕ}

@[reassoc] lemma pt_down (a : i ≤ j) :
    D.pt x j ≫ D.down x g a = D.W.map (ptDown p (gap x) a) ≫ D.pt x i :=
  D.push_left ..

@[reassoc] lemma section_down (a : i ≤ j) :
    D.secn x k j ≫ D.down x g a = D.W.map (obsDown p T a) ≫ D.secn x k i :=
  D.section_push x k _ (k.down a)

lemma pd_id : ptDown p A (le_refl i) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro z; induction z using ModPow.induction_on with | _ => rfl

lemma od_id : obsDown p T (le_refl i) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro z; apply Subtype.ext
  change p.val ^ (i - i) • z.1 = z.1
  simp

include k in
theorem down_id : D.down x g (le_refl i) = 𝟙 _ := by
  apply D.split_ext x k
  · rw [pt_down, pd_id]; simp
  · rw [section_down, od_id]; simp

include k in
theorem down_comp {l : ℕ} (a : i ≤ j) (b : j ≤ l) :
    D.down x g b ≫ D.down x g a = D.down x g (a.trans b) := by
  apply D.split_ext x k
  · rw [pt_down_assoc, pt_down, ← Category.assoc, ← Functor.map_comp, pd_comp, pt_down]
  · rw [section_down_assoc, section_down, ← Category.assoc, ← Functor.map_comp, od_comp, section_down]

section Shear

def twist (f : boxMod p (gap x) i ⟶ boxT p T i) :=
  D.back x k i ≫ D.W.map f ≫ D.secn x k i

variable (f : boxMod p (gap x) i ⟶ boxT p T i)

lemma twist_sq : D.twist x k f ≫ D.twist x k f = 0 := by
  rw [twist, Category.assoc, Category.assoc, section_back_assoc]
  simp

def shear : D.B i x ≅ D.B i x where
  hom := 𝟙 _ + D.twist x k f
  inv := 𝟙 _ - D.twist x k f
  hom_inv_id := by simp [Preadditive.add_comp, Preadditive.comp_sub, twist_sq]
  inv_hom_id := by simp [Preadditive.comp_add, Preadditive.sub_comp, twist_sq]

lemma shear_obs :
    D.pt x i ≫ (D.shear x k f).hom ≫ D.obs x i = D.W.map f := by
  simp only [shear, twist]
  rw [Preadditive.add_comp, Category.id_comp, Preadditive.comp_add,
    (D.ses x i).zero, zero_add, Category.assoc, pt_back_assoc, Category.assoc,
    section_obs, Category.comp_id]

lemma shear_natural (f' : boxMod p (gap x) j ⟶ boxT p T j) (b : s.Pass i j)
    (hk : k.k i ≫ b.mid = b.right ≫ k.k j)
    (hf : f ≫ b.right = b.left _ ≫ f') :
    (D.shear x k f).hom ≫ D.push x b = D.push x b ≫ (D.shear x k f').hom := by
  simp only [shear, twist]
  rw [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
    D.push_back_assoc x k b hk, Category.assoc, Category.assoc,
    D.section_push x k b hk, ← Category.assoc (D.W.map f), ← Functor.map_comp,
    hf, Functor.map_comp, Category.assoc]

end Shear

open scoped ZeroObject in
lemma reflects_zero (M : ModuleCat.{0} ℤ) [Finite M] (h : IsZero (D.W.obj M)) :
    IsZero M := by
  let Z : ModuleCat.{0} ℤ := 0
  have z : IsZero Z := isZero_zero _
  have := ModuleCat.isZero_iff_subsingleton.mp z
  have hz := D.norm _ (h.iso (D.W.map_isZero z))
  rw [D.norm _ (Iso.refl _), show Nat.card Z = 1 from Nat.card_unique, Nat.cast_one, Real.log_one] at hz
  have e : (Nat.card M : ℝ) = 1 := by
    by_contra a
    exact Real.log_ne_zero_of_pos_of_ne_one (Nat.cast_pos.mpr Nat.card_pos) a hz
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (Nat.card_eq_one_iff_unique.mp (by exact_mod_cast e)).1

lemma map_ne_zero {M N : ModuleCat.{0} ℤ} [Finite N] {f : M ⟶ N} (h : f ≠ 0) :
    D.W.map f ≠ 0 := by
  intro z
  have : Finite ↥(image f) := Finite.of_injective _
    ((ModuleCat.mono_iff_injective (image.ι f)).mp inferInstance)
  have i : IsZero (D.W.obj (image f)) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (D.W.map (factorThruImage f)),
      Category.comp_id, comp_zero, ← cancel_mono (D.W.map (image.ι f)),
      ← Functor.map_comp, image.fac, z, zero_comp]
  apply h
  rw [← image.fac f, (D.reflects_zero _ i).eq_of_tgt (factorThruImage f) 0, zero_comp]

end Screen

private lemma shear_data [Module.Finite ℤ A] {m N : ℕ} (h : Screen.Settled p A T m)
    (mn : m ≤ N) (a : ¬ Early p A (N - m)) (b : ¬ Early p T (N - m)) :
    ∃ f : A →+ T, (∀ x, p.val ^ N • f x = 0) ∧
      ∃ x, p.val ^ (N - m) • f x ≠ 0 := by
  obtain ⟨y, kill, not⟩ :
      ∃ y : T, p.val ^ (N - m + 1) • y = 0 ∧ p.val ^ (N - m) • y ≠ 0 := by
    by_contra! u
    exact b (Early.of_le u)
  have := finite_body p A
  obtain ⟨l, el⟩ := elementary_exists p A
  rw [el.early_iff, Multiset.sup_le] at a
  obtain ⟨ι, _, d, _, ⟨v⟩, rfl⟩ := el
  push Not at a
  obtain ⟨_, w, hi⟩ := a
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp w
  let bmk := AddEquiv.ofBijective (bodyMk p A m) (h.pt.bodyMk_bijective h.rk)
  let e := (bmk.symm.trans v).toAddMonoidHom.comp (ModPow.mk p m)
  let iota : ℤ →+ T := AddMonoidHom.mk' (fun z => z • y) (fun _ _ => add_smul _ _ _)
  have kill' : iota ↑(p.val ^ d i) = 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    rw [hj, add_comm _ j]
    change (_ : ℤ) • y = 0
    rw [natCast_zsmul, pow_add, mul_smul, kill, smul_zero]
  let q := ZMod.lift _ ⟨iota, kill'⟩
  let r := q.comp ((Pi.evalAddMonoidHom _ i).comp (bmk.symm.trans v).toAddMonoidHom)
  refine ⟨r.comp (ModPow.mk p m), fun x => ?_, ?_⟩
  · change p.val ^ N • r _ = 0
    rw [← map_nsmul, ModPow.nsmul_eq_zero_of_le _ mn, map_zero]
  · have s : Surjective e := (bmk.symm.trans v).surjective.comp (ModPow.mk_surjective p m)
    obtain ⟨x, hx⟩ := s (fun _ => ↑(1 : ℤ))
    refine ⟨x, ?_⟩
    change p.val ^ (N - m) • ZMod.lift _ ⟨iota, kill'⟩ (e x i) ≠ 0
    rw [hx, ZMod.lift_coe]
    change p.val ^ (N - m) • (1 : ℤ) • y ≠ 0
    rwa [one_smul]

private def arm {N i : ℕ} (f : A →+ T)
    (kill : ∀ x, p.val ^ N • f x = 0) (hi : i ≤ N) :
    boxMod p A i ⟶ boxT p T i :=
  let t := (p.val ^ (N - i) • f).codRestrict (layer p T i)
    (fun x => ntors.mem_iff.mpr (by
      rw [AddMonoidHom.smul_apply, ← mul_smul, ← pow_add, Nat.add_sub_of_le hi, kill]))
  arrow (ModPow.lift p i t (fun x => ntors.smul (t x)))

section
variable {N i j : ℕ} (f : A →+ T)
    (kill : ∀ x, p.val ^ N • f x = 0) (a : i ≤ j) (b : j ≤ N)

private lemma arm_val (x : A) :
    (arm f kill b (ModPow.mk p j x)).val = p.val ^ (N - j) • f x := rfl

private lemma arm_up :
    arm f kill (a.trans b) ≫ obsUp p T a = ptUp p A a ≫ arm f kill b := by
  apply ConcreteCategory.hom_ext
  intro z; induction z using ModPow.induction_on with | _ x =>
  apply Subtype.ext
  change (arm f kill (a.trans b) (ModPow.mk p i x)).val =
    (arm f kill b (asc p A a (ModPow.mk p i x))).val
  rw [asc_mk, arm_val, arm_val, map_nsmul, ← mul_smul, ← pow_add,
    show N - j + (j - i) = N - i by omega]

private lemma arm_down :
    arm f kill b ≫ obsDown p T a = ptDown p A a ≫ arm f kill (a.trans b) := by
  apply ConcreteCategory.hom_ext
  intro z; induction z using ModPow.induction_on with | _ x =>
  apply Subtype.ext
  change p.val ^ (j - i) • (arm f kill b (ModPow.mk p j x)).val =
    (arm f kill (a.trans b) (ModPow.mk p i x)).val
  rw [arm_val, arm_val, ← mul_smul, ← pow_add, show j - i + (N - j) = N - i by omega]

end

namespace Screen
variable (D : Screen s C) {d : ℕ} (x : Fin d → A)
variable (g : s.Steps) {m N : ℕ}

/-- An ambiguity witness: automorphism through level N moving
the candidate point subobject at m. -/
def Ambiguous (mn : m ≤ N) : Prop :=
  ∃ e : ∀ i ≤ N, D.B i x ≅ D.B i x,
    (∀ i j (a : i ≤ j) (b : j ≤ N),
      (e i (a.trans b)).hom ≫ D.up x g a = D.up x g a ≫ (e j b).hom) ∧
    (∀ i j (a : i ≤ j) (b : j ≤ N),
      (e j b).hom ≫ D.down x g a = D.down x g a ≫ (e i (a.trans b)).hom) ∧
    D.pt x m ≫ (e m mn).hom ≫ D.obs x m ≠ 0

theorem not_ambiguous_of_up (mn : m ≤ N) (u : ExactPair (D.pt x m) (D.up x g mn)) :
    ¬ D.Ambiguous x g mn := by
  rintro ⟨e, a, _, h⟩; apply h
  rw [← Category.assoc]
  refine u.comp_eq_zero ?_ (D.ses x m).zero
  rw [Category.assoc, a _ _ mn le_rfl, ← Category.assoc, u.zero, zero_comp]

theorem not_ambiguous_of_down (mn : m ≤ N)
    (v : ∃ r, Epi r ∧ r ≫ D.pt x m = D.down x g mn) :
    ¬ D.Ambiguous x g mn := by
  obtain ⟨r, hr, w⟩ := v
  rintro ⟨e, _, b, h⟩; apply h
  rw [← cancel_epi r, ← Category.assoc, w, ← Category.assoc,
    ← b _ _ mn le_rfl, ← w, Category.assoc, Category.assoc, (D.ses x m).zero]
  simp

variable [Module.Finite ℤ A]

theorem ambiguous_iff (k : g.Split) (h : D.b (m + 1) x = D.b m x) (mn : m ≤ N) :
    D.Ambiguous x g mn ↔ ¬ Early p (gap x) (N - m) ∧ ¬ Early p T (N - m) := by
  have u := D.settled x h
  constructor
  · intro w
    exact ⟨fun a => D.not_ambiguous_of_up x g mn (D.read_up g x mn a u.pt u.rk) w,
      fun b => D.not_ambiguous_of_down x g mn (D.read_down g x mn b) w⟩
  · rintro ⟨a, b⟩
    have := finite_gap x
    obtain ⟨f, kill, z, w⟩ := shear_data u mn a b
    refine ⟨(fun i hi => D.shear x k (arm f kill hi)),
      (fun i j ij jn =>
        D.shear_natural x k _ _ (g.rise ij) (k.up ij) (arm_up f kill ij jn)),
      (fun i j ij jn =>
        D.shear_natural x k _ _ (g.fall ij) (k.down ij) (arm_down f kill ij jn)), ?_⟩
    rw [shear_obs]
    have := s.finite_t m
    refine D.map_ne_zero (fun e => w ?_)
    rw [← arm_val f kill mn, e]; rfl

/-- Through level N ≥ m:
* if at or past m+pt-exponent, pt is the kernel of ascent;
* if at or past m+obs-exponent, pt is the image of descent;
* below both: the two-way B-diagram admits an automorphism
  moving pt, so it cannot be recognized in this diagram.
Here exponents are written **additively**, i.e., a,b for exponent
p^a, p^b respectively, or `l.sup`, `r.sup` if reading from the
elementary divisors. -/
def Sharp : Prop :=
  ∀ {d : ℕ} (x : Fin d → A) {l r}, Elementary p (gap x) l → Elementary p T r →
  ∀ {m N : ℕ}, D.b (m + 1) x = D.b m x → ∀ mn : m ≤ N,
    (m + l.sup ≤ N → ExactPair (D.pt x m) (D.up x g mn)) ∧
    (m + r.sup ≤ N → ∃ s, Epi s ∧ s ≫ D.pt x m = D.down x g mn) ∧
    (D.Ambiguous x g mn ↔ N < m + min l.sup r.sup)

theorem sharp (k : g.Split) : D.Sharp g := by
  intro d x l r hl hr m N e mn
  have u := D.settled x e
  refine ⟨fun a => D.read_up g x mn ((hl.early_iff _).mpr (by omega)) u.pt u.rk,
    fun b => D.read_down g x mn ((hr.early_iff _).mpr (by omega)), ?_⟩
  rw [D.ambiguous_iff x g k e, hl.early_iff, hr.early_iff]
  omega

/-- Doubling sharpness example. -/
def Twice (m : ℕ) : Prop :=
  (∀ j : ℕ, D.b (j + 1) x = D.b j x ↔ m ≤ j) ∧
  (∀ (N) (mn : m ≤ N), D.Ambiguous x g mn ↔ N < m + m)

end Screen

/-- If Sha has an element of order p^t, arrange a
doubling sharpness instance at some m ≥ t, working on any screen. -/
theorem arrange [Module.Finite ℤ A] [Finite T]
    (pos : 0 < Module.finrank ℤ A) (y : T) {t : ℕ} (hy : addOrderOf y = p.val ^ t) :
    ∃ m ≥ t, ∃ (d : ℕ) (x : Fin d → A),
      Nonempty (gap x ≃+ ZMod (p.val ^ m)) ∧
      (∀ j, Early p T j ↔ m ≤ j) := by
  obtain ⟨l, hl⟩ := elementary_exists p T
  have ht : y ∈ body p T := ⟨t, by rw [← hy]; exact addOrderOf_nsmul_eq_zero y⟩
  obtain ⟨d, x, e⟩ := cyclic_gap (p.val ^ l.sup) pos
  refine ⟨l.sup, (Nat.pow_dvd_pow_iff_le_right p.prop.one_lt).mp ?_, d, x, e, hl.early_iff⟩
  rw [← hy, addOrderOf_dvd_iff_nsmul_eq_zero]
  exact (hl.early_iff _).mpr le_rfl ht

theorem Screen.twice [Module.Finite ℤ A] (D : Screen s C) (g : s.Steps) (k : g.Split)
    {d m : ℕ} (x : Fin d → A) (e : Nonempty (gap x ≃+ ZMod (p.val ^ m)))
    (b : ∀ j, Early p T j ↔ m ≤ j) : D.Twice x g m := by
  obtain ⟨r, a⟩ := of_cyclic e.some
  have h (j) : D.b (j + 1) x = D.b j x ↔ m ≤ j := by
    rw [D.plateau_iff, a, b, r]; simp
  refine ⟨h, fun N mn => ?_⟩
  rw [D.ambiguous_iff x g k ((h _).mpr le_rfl), a, b]
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
