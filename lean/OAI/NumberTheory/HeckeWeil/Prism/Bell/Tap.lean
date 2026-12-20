module

public import OAI.NumberTheory.HeckeWeil.Prism.Bell.Extra
public import OAI.NumberTheory.HeckeWeil.Prism.Mask

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [SaleAPI]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

namespace Bell

lemma atom_select (a : Site) {I J : Type}
    {s : I → ℝ} {t : J → ℝ} {f : I → A} {g : J → A} (h : J → I)
    (val : ∀ j, f (h j) = g j)
    (le : ∀ j, t j ≤ s (h j)) :
    bell P (.atom a t g) ≤ bell P (.atom a s f) := by
  classical
  cases isEmpty_or_nonempty J
  · exact select h (fun _ x => isEmptyElim x) (fun x _ k => isEmptyElim (k a).choose)
      val (fun j _ => le j)
  refine gate_zero a (Equiv.punitProd _) (Equiv.punitProd _)
    (fun i j => if i = h j then 1 else 0)
    (fun _ _ _ _ _ _ _ _ e => e) (fun _ _ _ _ e => e rfl)
    (fun _ j => (Set.finite_singleton (h j)).subset (by simp [Set.subset_def]))
    ?_ ?_
  · intro _ j
    change g j = ∑ᶠ i, (if i = h j then (1 : K) else 0) • f i
    rw [finsum_eq_single _ (h j)]
    · simp [val]
    · intro i ne; simp [ne]
  · intro _ i j e _
    obtain rfl : i = h j := by simpa using e
    simpa using le j

lemma atom_mul (a : Site) {I J : Type}
    (s : I → ℝ) (t : J → ℝ) (f : I → A) (g : J → A) :
    bell P (.atom a s f) * bell P (.atom a t g) =
    bell P (.atom a (fun p : I × J => s p.1 + t p.2) (fun p => f p.1 * g p.2)) := by
  rw [← bell_mul]
  exact eq_congr id Function.surjective_id
    (fun _ _ _ => ⟨fun h e => Prod.ext (h.1 e) (h.2 e),
      fun h => ⟨fun e => congrArg Prod.fst (h e), fun e => congrArg Prod.snd (h e)⟩⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- Zero-one leg for single insertion. -/
def letter (y : A) (a : Pair Site) : Feat A :=
  .atom a.site (fun i : Bool => if i then a.b else 0) (fun i => if i then y else 1)

/-- Already reading this letter (adding doesn't raise the bell). -/
def Has (x : Bell P A) (y : A) (a : Pair Site) : Prop :=
  x * bell P (letter y a) ≤ x

variable {x : Bell P A} {y z : A} {a : Pair Site}

namespace Has

lemma of_atom {I : Type} {s : I → ℝ} {f : I → A}
    (h : x * bell P (.atom a.site s f) ≤ x)
    (i : I) (hi : f i = 1) (hs : 0 ≤ s i)
    (j : I) (hj : f j = y) (le : a.b ≤ s j) : x.Has y a :=
  le_trans (mul_le_mul_right (atom_select a.site (fun t => if t then j else i)
    (Bool.forall_bool.mpr ⟨hi, hj⟩) (Bool.forall_bool.mpr ⟨hs, le⟩)) _) h

lemma stay (h : x.Has y a) (w : Bell P A) : (x * w).Has y a := by
  unfold Has
  rw [mul_right_comm]
  exact mul_le_mul_left h w

lemma lower (h : x.Has y a) {b : Pair Site} (site : b.site = a.site) (le : b.b ≤ a.b) :
    x.Has y b := by
  rcases b with ⟨v, r⟩; dsimp at site; subst v
  exact of_atom h false rfl le_rfl true rfl le

lemma of_scalar {c : K} (h : c ≠ 0 → a.b ≤ shade T c) : x.Has (algebraMap K A c) a := by
  have e : sale P (letter c a) ≤ 0 := by
    rw [letter, sale_atom]
    apply iSup_le; rintro ⟨_ | _, hne⟩
    · simp
    · exact EReal.coe_le_coe (sub_nonpos.mpr (h hne))
  have le : bell P (letter c a) ≤ 1 :=
    (scalar_le (G := 1)).mpr (e.trans_eq sale_one.symm)
  unfold Has
  suffices bell P (letter (algebraMap K A c) a) ≤ 1 from
    (mul_le_mul_right this _).trans (mul_one x).le
  have := send_mono (Algebra.ofId K A) le
  rw [send_bell, send_one] at this
  refine le_trans ?_ this
  apply le_of_eq
  refine eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl) (fun _ => rfl) ?_
  rintro (_ | _)
  · exact (map_one (Algebra.ofId K A)).symm
  · rfl

lemma zero : x.Has 0 a := by simpa using (of_scalar (x := x) (a := a) (c := 0) (by simp))

lemma one (ha : a.b ≤ 0) : x.Has 1 a := by
  simpa using (of_scalar (x := x) (a := a) (c := 1) (by simpa))

private lemma combine {s : Site} {I J : Type} {t : I → ℝ} {u : J → ℝ} {f : I → A} {g : J → A}
    (h : x * bell P (.atom s t f) ≤ x)
    (k : x * bell P (.atom s u g) ≤ x) :
    x * bell P (.atom s (fun p : I × J => t p.1 + u p.2) (fun p => f p.1 * g p.2)) ≤ x := by
  rw [← atom_mul, ← mul_assoc]
  exact (mul_le_mul_left h _).trans k

lemma mul (h : x.Has y a) {b : Pair Site} (k : x.Has z b) (site : a.site = b.site) :
    x.Has (y * z) ⟨a.site, a.b + b.b⟩ := by
  rcases b with ⟨v, r⟩; dsimp at site; subst v
  exact of_atom (combine h k)
    (false, false) (one_mul _) (add_zero _).ge (true, true) rfl le_rfl

lemma smul (h : x.Has y a) {c : K} {r} (hc : c ≠ 0 → r ≤ shade T c) :
    x.Has (c • y) ⟨a.site, a.b + r⟩ := by
  rw [Algebra.smul_def, mul_comm]
  exact h.mul (b := ⟨a.site, r⟩) (of_scalar (a := ⟨a.site, r⟩) hc) rfl

lemma neg (h : x.Has y a) : x.Has (-y) a := by
  simpa using h.smul (c := -1) (r := 0) (by simp [shade])

private lemma finiteAtom {I : Type} {s : Site} {t : I → ℝ} {f : I → A}
    (h : ∀ i, x.Has (f i) ⟨s, t i⟩) (u : Finset I) :
    x * bell P (.atom s (fun i : Option ↥u => i.elim 0 (t ∘ Subtype.val))
      (fun i => i.elim 1 (f ∘ Subtype.val))) ≤ x := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    have k := (one (x := x) (a := ⟨s, 0⟩) le_rfl)
    unfold Has at k
    refine le_trans ?_ k
    apply mul_le_mul_right
    exact atom_select _ (fun _ => false)
      (Option.forall.mpr ⟨rfl, isEmptyElim⟩)
      (Option.forall.mpr ⟨le_rfl, isEmptyElim⟩)
  | insert i u _ ih =>
    refine le_trans ?_ (combine ih (h i))
    apply mul_le_mul_right
    have sub {j} (hj : j ∈ insert i u) (hne : j ≠ i) :=
      (Finset.mem_insert.mp hj).resolve_left hne
    refine atom_select _ (fun p => p.elim (none, false) fun j =>
      if e : j.1 = i then (none, true) else (some ⟨j.1, sub j.2 e⟩, false)) ?_ ?_
    · rintro (_ | ⟨j, hj⟩)
      · exact mul_one _
      · by_cases e : j = i <;> simp [e]
    · rintro (_ | ⟨j, hj⟩)
      · exact (add_zero _).ge
      · by_cases e : j = i <;> simp [e]

end Has

lemma eval_fin (F : Feat A) (L : Feat (A →ₗ[K] K)) :
    (bell P F).eval L = ⨆ t : F.boxes, (bell P (F.fin t)).eval L := by
  apply le_antisymm _ (iSup_le fun t => cut_le F t.2 L)
  change sale P (L.onF F) ≤ _
  refine iSup_le fun s => ?_
  obtain ⟨t, ht⟩ := F.exists_box (Set.finite_range fun i : s.val => i.1.2)
  change costEmb _ ≤ _
  rw [← sale_finite]
  apply le_iSup_of_le t
  change _ ≤ sale P (L.onF (F.fin t))
  rw [← scalar_le]
  refine select (fun i => (i.1.1, ⟨i.1.2, ht ⟨i, rfl⟩⟩))
    (fun _ _ _ => id) ?_ (fun _ => rfl) (fun _ _ => le_rfl)
  exact fun x _ h => ⟨⟨(x.1, x.2.1), s.2 _ fun b =>
    let ⟨i, e⟩ := h b; ⟨i.1, i.2, e⟩⟩, rfl⟩

lemma eval_mul_fin (x : Bell P A) (F : Feat A) (L : Feat (A →ₗ[K] K)) :
    (x * bell P F).eval L = ⨆ t : F.boxes, (x * bell P (F.fin t)).eval L := by
  cases x; rename_i G
  simp only [← bell_mul]
  let R := G.map (LinearMap.mul K A)
  change (R.onF F).run P L = ⨆ t, (R.onF (F.fin t)).run P L
  simp_rw [run_onF]
  exact eval_fin _ _

namespace Has

lemma atom {I : Type} {s : Site} {t : I → ℝ} {f : I → A}
    (h : ∀ i, x.Has (f i) ⟨s, t i⟩) :
    x * bell P (.atom s t f) ≤ x := by
  apply le_def.mpr; intro L; rw [eval_mul_fin]
  refine iSup_le fun u => ?_
  suffices g : x * bell P ((Feature.atom s t f).fin u) ≤ x from g _
  refine le_trans ?_ (finiteAtom h u.1)
  apply mul_le_mul_right
  exact select some
    (fun b i j e h' => Subtype.mk.inj (Option.some.inj (e h'))) (fun y _ e =>
      let ⟨j, ej⟩ := e s; ⟨j, (ej rfl).symm⟩) (fun _ => rfl) (fun _ _ => le_rfl)

lemma pow (h : x.Has y a) (n : ℕ) : x.Has (y ^ n) ⟨a.site, n * a.b⟩ := by
  induction n with
  | zero => rw [pow_zero]; apply one; simp
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul h rfl

lemma tap (h : x.Has y a) : x * tap P y a ≤ x := atom h.pow

lemma of_tap (h : x * Prism.tap P y a ≤ x) : x.Has y a :=
  of_atom h 0 (pow_zero _) (by simp) 1 (pow_one _) (by simp)

lemma add (h : x.Has y a) (k : x.Has z a) : x.Has (y + z) a := by
  let f : Option Bool → A := fun i => i.elim 1 (fun b => if b then y else z)
  let t : Option Bool → ℝ := fun i => i.elim 0 (fun _ => a.b)
  have all : x * bell P (.atom a.site t f) ≤ x := by
    apply atom
    rintro (_ | (_ | _))
    · exact one le_rfl
    · exact k
    · exact h
  unfold Has
  refine le_trans ?_ all
  apply mul_le_mul_right
  refine gate_zero (J := Bool) a.site (Equiv.punitProd _) (Equiv.punitProd _)
    (fun i b => if i.isSome = b then 1 else 0)
    (fun _ _ _ _ _ _ _ _ e => e) (fun _ _ _ _ e => e rfl) (fun _ _ => Set.toFinite _)
    ?_ ?_
  · intro _ b
    change (if b then y + z else 1) =
      ∑ᶠ i : Option Bool, (if i.isSome = b then (1 : K) else 0) • f i
    cases b <;> simp [finsum_eq_sum_of_fintype, Fintype.sum_option, f]
  · intro _ i b hc _
    obtain rfl : i.isSome = b := by simpa using hc
    change (if i.isSome then a.b else 0) ≤ t i + _
    cases i <;> simp [t]

lemma sub (h : x.Has y a) (k : x.Has z a) : x.Has (y - z) a := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma sum {ι : Type*} (s : Finset ι) (f : ι → A) (h : ∀ i ∈ s, x.Has (f i) a) :
    x.Has (∑ i ∈ s, f i) a :=
  Finset.sum_induction f (fun y => x.Has y a) (fun _ _ => add) zero h

lemma send (h : x.Has y a) (f : A →ₐ[K] B) : (x.send f).Has (f y) a := by
  have le := send_mono f h
  rw [send_mul, send_bell] at le
  unfold Has
  refine le_trans ?_ le
  apply mul_le_mul_right
  apply le_of_eq
  exact eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl)
    (fun _ => rfl) (Bool.forall_bool.mpr ⟨(map_one _).symm, rfl⟩)

lemma right (h : x.Has y a) (w : Bell P A) : (w * x).Has y a := by
  rw [mul_comm]; exact h.stay w

lemma self (y : A) (a : Pair Site) : (Prism.tap P y a).Has y a := by
  apply of_tap
  unfold Prism.tap tapFeat
  rw [atom_mul]
  exact atom_select _ (fun q => q.1 + q.2) (fun q => pow_add ..)
    (fun q => by rw [Nat.cast_add, add_mul])

lemma tap_ge (y : A) (a : Pair Site) : 1 ≤ Prism.tap P y a :=
  select (fun _ => (0 : ℕ)) (fun _ _ _ _ => trivial)
    (fun x _ h => let ⟨_, e⟩ := h a.site; ⟨(), (e rfl).symm⟩)
    (fun _ => pow_zero _) (fun _ _ => show 0 ≤ ((0 : ℕ) : ℝ) * a.b by simp)

lemma tap_eq (h : x.Has y a) : x * Prism.tap P y a = x :=
  le_antisymm h.tap (by simpa using mul_le_mul_right (tap_ge y a) x)

end Has

lemma tap_send (f : A →ₐ[K] B) (y : A) (a : Pair Site) :
    send f (tap P y a) = tap P (f y) a := by
  rw [tap, tap, send_bell]
  exact eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl) (fun _ => rfl)
    (fun _ => map_pow f _ _)

attribute [irreducible] Has

end Bell

end OAI.NumberTheory.HeckeWeil.Prism
