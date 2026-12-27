module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Read
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion

/-!
# Square-class descent characters at roots

And the concrete group of pairs locally in the images (a Selmer
group, given two distinct roots).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Root
open Common Common.Cubic

variable {K L M : Type} [Field K] [Field L] [Field M]
variable {V : WeierstrassCurve K} [V.IsElliptic] (r s : Root V)

section
variable [CharZero K]

/-- Evaluation in square classes. Trivial at zero; the derivative
class at this root if x equals this root; class of x minus the root
otherwise. -/
def eval : Point V →+ Sq K where
  toFun P := sc (r.value P)
  map_zero' := by simp
  map_add' := r.descent_add

lemma eval_eq (P) : r.eval P = sc (r.value P) := rfl

@[simp] lemma eval_point : r.eval r.point = sc r.d := by simp [eval_eq]

lemma eval_of_x_eq {P} (hP : P ≠ 0) (h : x P = r.a) :
    r.eval P = sc r.d := by
  rw [(r.x_eq hP).mp h, eval_point]

lemma eval_of_x_ne {P} (hP : P ≠ 0) (h : x P ≠ r.a) :
    r.eval P = sc (x P - r.a) := by
  simp [eval_eq, value, hP, h]

lemma eval_off {P} (h : 2 • P ≠ 0) :
    r.eval P = sc (x P - r.a) :=
  r.eval_of_x_ne (ne_zero_of_dup h) (r.x_ne h)

def pair : Point V →+ Sq K × Sq K := r.eval.prod s.eval

lemma pair_apply (P) : r.pair s P = (r.eval P, s.eval P) := rfl

lemma pair_off {P} (h : 2 • P ≠ 0) :
    r.pair s P = (sc (x P - r.a), sc (x P - s.a)) := by
  rw [pair_apply, eval_off r h, eval_off s h]

/-- Image of the pairing of evaluations. -/
def image : AddSubgroup (Sq K × Sq K) := (r.pair s).range

lemma mem_image (z) : z ∈ r.image s ↔ ∃ P : Point V, r.pair s P = z := Iff.rfl

lemma pair_mem_image (P) : r.pair s P ∈ r.image s := ⟨_, rfl⟩

lemma map_eval_aux [CharZero L] {U : WeierstrassCurve L} [U.IsElliptic]
    (i : K →+* L) (e : V.map i = U)
    (t : Root U) (h : i r.a = t.a) (P) :
    Sq.map i (r.eval P) = t.eval (push i e P) := by
  rw [eval_eq, eval_eq, Sq.map_sc, map_value r t i e h]

lemma map_eval [CharZero L] (i : K →+* L) (P) :
    Sq.map i (r.eval P) = (r.map i).eval (push i rfl P) :=
  map_eval_aux r i rfl _ rfl _

lemma map_pair [CharZero L] (i : K →+* L) (P) :
    Sq.pairMap i (r.pair s P) = (r.map i).pair (s.map i) (push i rfl P) :=
  Prod.ext (r.map_eval i P) (s.map_eval i P)

end

section
variable [CharZero L]

/-- Pairs whose pushforward is in the image. -/
def condition (i : K →+* L) : AddSubgroup (Sq K × Sq K) :=
  ((r.map i).image (s.map i)).comap (Sq.pairMap i)

lemma mem_condition (i : K →+* L) (z) :
    z ∈ r.condition s i ↔ Sq.pairMap i z ∈ (r.map i).image (s.map i) :=
  Iff.rfl

lemma image_le_condition [CharZero K] (i : K →+* L) :
    r.image s ≤ r.condition s i := by
  rintro _ ⟨P, rfl⟩
  rw [mem_condition, map_pair]
  exact pair_mem_image ..

lemma condition_mono [CharZero M] (i : K →+* L) (j : L →+* M) (k : K →+* M)
    (h : ∀ a, j (i a) = k a) :
    r.condition s i ≤ r.condition s k := by
  obtain rfl : j.comp i = k := RingHom.ext h
  intro z hz
  obtain ⟨P, hP⟩ := (mem_condition ..).mp hz
  rw [mem_condition, ← Sq.pairMap_pairMap, ← hP, map_pair]
  exact pair_mem_image ..

end

section
variable [NumberField K] [Places K]

/-- Pairs locally in the images. -/
def sel : AddSubgroup (Sq K × Sq K) :=
  ⨅ v : Place K, r.condition s (algebraMap K v.Completion)

lemma mem_sel (z) :
    z ∈ r.sel s ↔ ∀ v : Place K, z ∈ r.condition s (algebraMap K v.Completion) :=
  AddSubgroup.mem_iInf

lemma image_le_sel : r.image s ≤ r.sel s :=
  le_iInf fun _ => image_le_condition ..

lemma pair_mem_sel (P) : r.pair s P ∈ r.sel s := r.image_le_sel s (r.pair_mem_image s P)

lemma sel_atFinite (v : FPlace K) :
    r.sel s ≤ r.condition s (algebraMap K v.Completion) :=
  fun _ h => (r.mem_sel s _).mp h (.finite v)

lemma sel_real (i : K →+* ℝ) :
    r.sel s ≤ r.condition s i := by
  let v : IPlace K := IPlace.equivInfinite.symm
    (NumberField.InfinitePlace.mk ((algebraMap ℝ ℂ).comp i))
  obtain ⟨j, -, hj⟩ := exists_extend_norm _ v.dense i (fun x => by
    rw [v.norm_eq, IPlace.toInfinite, show IPlace.equivInfinite v = _ from
      IPlace.equivInfinite.apply_symm_apply _]
    exact (norm_algebraMap' ℂ (i x)).symm)
  intro z hz
  exact r.condition_mono s _ j _ hj ((r.mem_sel s z).mp hz (.infinite v))

end

lemma mem_sel_rat {W : WeierstrassCurve ℚ} [W.IsElliptic] (a b : Root W) (z) :
    z ∈ a.sel b ↔ (∀ p : Nat.Primes, z ∈ a.condition b (algebraMap ℚ ℚ_[p])) ∧
      z ∈ a.condition b (algebraMap ℚ ℝ) := by
  rw [mem_sel]
  constructor
  · exact fun h => ⟨fun p => h (.finite p), h (.infinite ratInf)⟩
  · rintro ⟨hf, h⟩ (v|v)
    · exact hf v
    · exact h

/-! ## Arbitrary fields -/

section
variable [CharZero K]

theorem pair_kummer (P) :
    r.pair s P = r.readPair s (curveKummer V P) :=
  (Prod.ext (r.read_kummer P) (s.read_kummer P)).symm

/-- Vanishing of both evaluations means a double. -/
theorem pair_eq_zero (h : r.a ≠ s.a) (P : Point V) :
    r.pair s P = 0 ↔ ∃ Q, 2 • Q = P := by
  rw [pair_kummer, (map_eq_zero_iff _ (r.readPair_bijective s h).injective)]
  exact (grp V).kummerMod_eq_zero_iff 2 P

theorem card_ntors (h : r.a ≠ s.a) :
    Nat.card (ntors (Point V) 2) = 4 := by
  exact r.split_card_ntors s h

theorem read_mem (h : r.a ≠ s.a) (c) :
    c ∈ (curveKummer V).range ↔ r.readPair s c ∈ r.image s := by
  rw [mem_image]
  simp_rw [pair_kummer, (r.readPair_bijective s h).injective.eq_iff]
  rfl

theorem card_image_eq (h : r.a ≠ s.a) :
    Nat.card (r.image s) = Nat.card ((ec V).kummerMod 2).range :=
  (Nat.card_congr ((Equiv.ofBijective _ (r.readPair_bijective s h)).subtypeEquiv
    (r.read_mem s h))).symm

end

/-! ## Local fields -/

theorem exists_off {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {W : WeierstrassCurve F} [W.IsElliptic] (a b : Root W) {z} (hz : z ∈ a.image b) :
    ∃ P : Point W, 2 • P ≠ 0 ∧ a.pair b P = z := by
  obtain ⟨P, rfl⟩ := hz
  have := Classes.infinite_points (ec W).toAV (Cubic.dim W)
  obtain ⟨Q, h, he⟩ := Classes.off_two (ec W).toAV (curveKummer W P)
    ((Classes.obs_eq_zero ..).mpr ⟨P,rfl⟩)
  exact ⟨Q, h, by rw [pair_kummer, pair_kummer]; exact congrArg _ he⟩

theorem mem_image_local {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {W : WeierstrassCurve F} [W.IsElliptic] (a b : Root W) (z) :
    z ∈ a.image b ↔ ∃ u v, v^2 = rhs W u ∧ v ≠ 0 ∧ z = (sc (u-a.a), sc (u-b.a)) := by
  constructor
  · intro hz
    obtain ⟨P,h,rfl⟩ := exists_off a b hz
    exact ⟨_,_, ordinate_sq (ne_zero_of_dup h), ordinate_ne h, pair_off a b h⟩
  · rintro ⟨u, v, e, hv, rfl⟩
    let P : Point W := .affine u (v - shear W u)
      (by rwa [equation_iff, sub_add_cancel])
    have h : 2 • P ≠ 0 := by
      have hp : P ≠ 0 := by rw [Point.zero_eq_origin]; exact Point.affine_ne_origin _ _ _
      rw [Ne, dup_eq_zero hp]
      simpa [ordinate, P]
    exact ⟨P, by simpa [P] using pair_off a b h⟩

/-- Open up a local condition, obtaining an actual point. This works
on e.g. `r.sel_real s i hz`, `r.sel_atFinite s v hz`, or the conditions
in `mem_sel_rat`. -/
theorem witness {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {i : K →+* F} {z} (hz : z ∈ r.condition s i) :
    ∃ P : Point (V.map i), 2 • P ≠ 0 ∧
      sc (x P - i r.a) = Sq.map i z.1 ∧
      sc (x P - i s.a) = Sq.map i z.2 := by
  obtain ⟨P,h,he⟩ := exists_off _ _ ((r.mem_condition s i z).mp hz)
  rw [pair_off _ _ h, Sq.pairMap_apply] at he
  exact ⟨P, h, Prod.mk.inj he⟩

theorem card_image_padic (p : Nat.Primes)
    {W : WeierstrassCurve ℚ_[p]} [W.IsElliptic] (a b : Root W) (h : a.a ≠ b.a) :
    Nat.card (a.image b) = if p.val = 2 then 8 else 4 := by
  rw [card_image_eq a b h, Classes.card_kummer_padic p (ec W).toAV (Cubic.dim W)]
  change _ * Nat.card (ntors (Point W) 2) = _
  rw [card_ntors a b h]
  split <;> decide

/-! ## Global fields -/

variable [NumberField K]

theorem card_image (h : r.a ≠ s.a) :
    Nat.card (r.image s) = 2^(ec V).rank * 4 := by
  rw [card_image_eq r s h, Classes.card_kummer]
  exact congrArg (_ * ·) (r.card_ntors s h)

variable [Places K]

theorem read_mem_sel (h : r.a ≠ s.a) (c) :
    c ∈ Classes.sel (ec V).toAV ↔ r.readPair s c ∈ r.sel s := by
  rw [Classes.mem_sel, mem_sel]
  refine forall_congr' fun v => ?_
  rw [mem_condition, ← r.readPair_restrict s v.prolong]
  let i := algebraMap K v.Completion
  exact read_mem (r.map i) (s.map i) (i.injective.ne h) (Classes.restrict (ec V).toAV v.prolong c)

/-- Reading both characters identifies cohomological two-Selmer with
the concrete pair formulation. -/
def readSel (h : r.a ≠ s.a) :
    Classes.sel (ec V).toAV ≃+ r.sel s where
  __ := (Equiv.ofBijective _ (r.readPair_bijective s h)).subtypeEquiv (r.read_mem_sel s h)
  map_add' _ _ := Subtype.ext (map_add (r.readPair s) _ _)

theorem readSel_val (h : r.a ≠ s.a) (c) :
    (r.readSel s h c).val = r.readPair s c.val :=
  rfl

/-- The concrete pairs map to two-torsion in Sha, by inverting
`readSel` and using the standard obstruction map. -/
def toSha (h : r.a ≠ s.a) :
    r.sel s →+ ntors (ec V).Sha 2 :=
  (Classes.obstruction (ec V).toAV).comp (r.readSel s h).symm.toAddMonoidHom

theorem toSha_surjective (h : r.a ≠ s.a) : Function.Surjective (r.toSha s h) :=
  (Classes.obstruction_surjective (ec V).toAV).comp (r.readSel s h).symm.surjective

theorem toSha_eq_zero (h : r.a ≠ s.a) (z) :
    r.toSha s h z = 0 ↔ z.val ∈ r.image s := by
  obtain ⟨c, rfl⟩ := (r.readSel s h).surjective z
  rw [toSha, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, Classes.obstruction_eq_zero, readSel_val]
  exact r.read_mem s h _

theorem card_sel_eq (h : r.a ≠ s.a) :
    Nat.card (r.sel s) = Nat.card (Classes.sel (ec V).toAV) :=
  (Nat.card_congr (r.readSel s h).toEquiv).symm

theorem card_sel (h : r.a ≠ s.a) :
    Nat.card (r.sel s) = Nat.card (r.image s) * Nat.card (ntors (ec V).Sha 2) := by
  rw [card_image_eq r s h, card_sel_eq r s h]
  exact Classes.card_sel _

theorem finite_sel (h : r.a ≠ s.a) : Finite (r.sel s) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_sel_eq r s h]
  have := Classes.finite_sel (ec V).toAV
  exact Nat.card_pos.ne'

theorem image_eq_sel_iff (h : r.a ≠ s.a) :
    r.image s = r.sel s ↔ ∀ c : (ec V).Sha, 2 • c = 0 → c = 0 := by
  have := r.finite_sel s h
  have hi : Nat.card (r.image s) ≠ 0 := by rw [card_image r s h]; positivity
  rw [show _ ↔ Nat.card (r.sel s) = Nat.card (r.image s) from
    ⟨fun he => by rw [he], fun he => AddSubgroup.eq_of_le_of_card_ge (image_le_sel ..) he.le⟩,
    card_sel r s h, mul_eq_left₀ hi, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨ht,-⟩ c hc
    exact congrArg Subtype.val (ht.elim ⟨c,hc⟩ 0)
  · intro hc
    exact ⟨⟨fun x y => Subtype.ext ((hc x x.2).trans (hc y y.2).symm)⟩, ⟨0⟩⟩

theorem rank_le (h : r.a ≠ s.a) (n : ℕ) (hs : Nat.card (r.sel s) ≤ 2^n * 4) :
    (ec V).rank ≤ n := by
  have := r.finite_sel s h
  have hi := (AddSubgroup.card_le_of_le (r.image_le_sel s)).trans hs
  rw [card_image r s h, mul_le_mul_iff_of_pos_right (by decide)] at hi
  exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp hi

/-- If the upper bound given by the explicit Selmer group is
achieved by the Mordell–Weil rank, then in particular the
two-torsion in Sha vanishes. -/
theorem tight (h : r.a ≠ s.a) (n : ℕ) (hs : Nat.card (r.sel s) ≤ 2^n * 4)
    (hn : n ≤ (ec V).rank) :
    (ec V).rank = n ∧ ∀ c : (ec V).Sha, 2 • c = 0 → c = 0 := by
  have he := (r.rank_le s h n hs).antisymm hn
  have := r.finite_sel s h
  refine ⟨he, (r.image_eq_sel_iff s h).mp
    (AddSubgroup.eq_of_le_of_card_ge (image_le_sel ..) ?_)⟩
  rwa [card_image r s h, he]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Root
