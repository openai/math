module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-!
# Coordinates and local congruence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Above
variable {q : Nat.Primes} (u : Above q)

abbrev abs := u.val.abs

lemma not_isArch : ¬u.val.IsArch := by simp [AbsPlace.IsArch, u.property]

lemma nonarch : IsNonarchimedean u.abs := AbsPlace.nonarch u.not_isArch

lemma add_le {a b : Qbar} {c : ℝ} (ha : u.abs a ≤ c) (hb : u.abs b ≤ c) :
    u.abs (a + b) ≤ c :=
  (u.nonarch a b).trans (max_le ha hb)

lemma sub_le {a b : Qbar} {c : ℝ} (ha : u.abs a ≤ c) (hb : u.abs b ≤ c) :
    u.abs (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact u.add_le ha (by simpa)

lemma mul_le {a b : Qbar} {c : ℝ} (ha : u.abs a ≤ c) (hb : u.abs b ≤ 1) :
    u.abs (a * b) ≤ c := by
  rw [map_mul]
  exact (mul_le_of_le_one_right (u.abs.nonneg _) hb).trans ha

end Above

lemma Gal.commutes {K : Level} (σ : Gal K) :
    σ.val.toRingHom.comp (algebraMap K Qbar) = algebraMap K Qbar :=
  RingHom.ext fun x =>
    (IntermediateField.mem_fixingSubgroup_iff ..).mp σ.property x x.property

lemma Gal.antitone : Antitone Gal := by
  intro K L h σ hσ
  exact (IntermediateField.fixingSubgroup_antitone
    (Level.le_iff.mp h)) hσ

namespace Surface

variable (X : Surface)

@[simp] lemma act_one (x : X.Pt) : X.act 1 x = x :=
  X.A.map_id x

lemma act_mul (σ τ : Gal X.K) (x : X.Pt) :
    X.act (σ * τ) x = X.act σ (X.act τ x) :=
  by unfold act; rw [GS.map_map]; rfl

@[simp] lemma act_inv_act (σ : Gal X.K) (x : X.Pt) : X.act σ⁻¹ (X.act σ x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] lemma act_act_inv (σ : Gal X.K) (x : X.Pt) : X.act σ (X.act σ⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma image_injective : Function.Injective X.image := by
  have : AlgebraicGeometry.IsClosedImmersion X.emb.scheme.left := X.closed
  exact X.emb.app_injective_of_mono _

variable {X} {x y : X.Pt} {z w : X.I → Qbar} {u : AbsPlace} {r : ℝ}

namespace Coords

lemma inj (hx : X.Coords x z) (hy : X.Coords y z) : x = y :=
  X.image_injective (hx.unique hy)

lemma act (h : X.Coords x z) (σ : Gal X.K) :
    X.Coords (X.act σ x) (fun i => σ.val (z i)) := by
  unfold Surface.act Coords image
  change (X.emb.app (algebraMap X.K Qbar) (X.A.space.map _ (Gal.commutes σ) x)).Coords _
  rw [X.emb.naturality]
  exact h.map σ.val.toRingHom

lemma ne_zero (h : X.Coords x z) : z ≠ 0 := by
  obtain ⟨i,hi⟩ := (X.image x).exists_inChart
  rintro rfl
  simpa using (h.inChart_iff i).mp hi

lemma smul (h : X.Coords x z) {a : Qbar} (ha : a ≠ 0) : X.Coords x (a • z) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.trans (LinearEquiv.smulOfUnit (.mk0 a ha)), fun i => congrArg (a • ·) (he i)⟩

lemma exists_smul (hz : X.Coords x z) (hw : X.Coords x w) :
    ∃ a : Qbar, a ≠ 0 ∧ a • z = w := by
  obtain ⟨i,hi⟩ := (X.image x).exists_inChart
  have h := ((hz.inChart_iff i).mp hi).ne_zero
  refine ⟨w i / z i, div_ne_zero ((hw.inChart_iff i).mp hi).ne_zero h, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff h]
  exact hw.cross hz i j

lemma eq (hz : X.Coords x z) (hw : X.Coords x w) {i : X.I}
    (hi : z i = 1) (hj : w i = 1) : z = w :=
  funext fun j => by simpa [hi, hj] using hz.cross hw j i

lemma coord_fixed (hz : X.Coords x z) {i : X.I} (hi : z i = 1) (σ : Gal X.K)
    (h : X.act σ x = x) (j) : σ.val (z j) = z j := by
  exact congrFun ((h ▸ hz.act σ : X.Coords x _).eq hz (by simp [hi]) hi) j

lemma mem (hz : X.Coords x z) {i} (hi : z i = 1)
    {E : IntermediateField ℚ Qbar} (hle : X.K.toIntermediateField ≤ E)
    (h : X.Over E x) (j) : z j ∈ E := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup E]
  exact fun σ => hz.coord_fixed hi
    ⟨σ.val, IntermediateField.fixingSubgroup_antitone hle σ.property⟩
    (h _ σ.property) _
end Coords

lemma exists_unit (X : Surface) (u : AbsPlace) (x : X.Pt) :
    ∃ z i, X.Normal u x z ∧ z i = 1 := by
  obtain ⟨w,hw⟩ := X.exists_coords x
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw.ne_zero
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => u.abs (w i))
  have hp := ((u.abs.pos_iff).mpr hj).trans_le (hi j)
  have hn := u.abs.pos_iff.mp hp
  have he : ((w i)⁻¹ • w) i = 1 := by simp [hn]
  refine ⟨_, _, ⟨hw.smul (inv_ne_zero hn), fun k => ?_, ⟨i, by rw [he, map_one]⟩⟩, he⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ hp, mul_one]
  exact hi _

lemma exists_normal (X : Surface) (u : AbsPlace) (x : X.Pt) :
    ∃ z, X.Normal u x z :=
  let ⟨z,_,h,_⟩ := X.exists_unit u x
  ⟨z,h⟩

namespace Normal

lemma exists_smul (hz : X.Normal u x z) (hw : X.Normal u x w) :
    ∃ a : Qbar, u.abs a = 1 ∧ a • z = w := by
  obtain ⟨a, _, rfl⟩ := hz.coords.exists_smul hw.coords
  obtain ⟨i,hi⟩ := hz.some
  obtain ⟨j,hj⟩ := hw.some
  rw [Pi.smul_apply, smul_eq_mul, map_mul] at hj
  refine ⟨_, le_antisymm ?_ ?_, rfl⟩
  · simpa [hi] using hw.small i
  · exact hj ▸ mul_le_of_le_one_right (u.abs.nonneg _) (hz.small j)

lemma smul (h : X.Normal u x z) {a : Qbar} (ha : u.abs a = 1) :
    X.Normal u x (a • z) := by
  refine ⟨h.coords.smul (u.abs.pos_iff.mp (ha.symm ▸ zero_lt_one)), ?_, ?_⟩
  · simpa [ha] using h.small
  · simpa [ha] using h.some

lemma normalize (h : X.Normal u x z) {i} (hi : u.abs (z i) = 1) :
    ∃ w, X.Normal u x w ∧ w i = 1 :=
  ⟨_, h.smul (a := (z i)⁻¹) (by simp [hi]),
    inv_mul_cancel₀ (u.abs.pos_iff.mp (hi.symm ▸ zero_lt_one))⟩

lemma act (h : X.Normal u x z) (σ : Gal X.K) :
    X.Normal (σ.val • u) (X.act σ x) (fun i => σ.val (z i)) where
  coords := h.coords.act _
  small := by simpa only [AbsPlace.abs_smul_apply] using h.small
  some := by simpa only [AbsPlace.abs_smul_apply] using h.some
end Normal

namespace Close

lemma mono (h : X.Close u r x y) {s : ℝ} (hrs : r ≤ s) : X.Close u s x y :=
  fun _ _ hz hw i j => (h hz hw i j).trans hrs

lemma refl (x : X.Pt) (hr : 0 ≤ r) : X.Close u r x x := by
  intro _ _ hz hw i j
  rw [hz.coords.cross hw.coords i j, sub_self, map_zero]
  exact hr

lemma nonneg (h : X.Close u r x y) : 0 ≤ r :=
  let ⟨_,hz⟩ := X.exists_normal u x
  let ⟨_,hw⟩ := X.exists_normal u y
  (u.abs.nonneg _).trans (h hz hw 0 0)

lemma symm (h : X.Close u r x y) : X.Close u r y x := by
  intro z w hz hw i j
  rw [mul_comm, mul_comm (z j)]
  exact h hw hz j i

lemma mk (hz : X.Normal u x z) (hw : X.Normal u y w)
    (h : ∀ i j, u.abs (z i * w j - z j * w i) ≤ r) : X.Close u r x y := by
  intro _ _ hz' hw' i j
  obtain ⟨a, ha, rfl⟩ := hz.exists_smul hz'
  obtain ⟨b, hb, rfl⟩ := hw.exists_smul hw'
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show _ - _ = a*b*(z i*w j-z j*w i) by ring, map_mul, map_mul, ha, hb,
    one_mul, one_mul]
  exact h i j

lemma act (h : X.Close u r x y) (σ : Gal X.K) :
    X.Close (σ.val • u) r (X.act σ x) (X.act σ y) := by
  obtain ⟨_,hz⟩ := X.exists_normal u x
  obtain ⟨_,hw⟩ := X.exists_normal u y
  apply mk (hz.act σ) (hw.act σ)
  intro i j
  rw [← map_mul, ← map_mul, ← map_sub, AbsPlace.abs_smul_apply]
  exact h hz hw i j

lemma sub_le (h : X.Close u r x y) (hz : X.Normal u x z) (hw : X.Normal u y w)
    {i} (hi : z i = 1) (hj : w i = 1) (k) : u.abs (z k - w k) ≤ r := by
  simpa [hi, hj] using h hz hw k i
end Close

variable {q : Nat.Primes} {u : Above q}

namespace Close

lemma one : X.Close u 1 x y :=
  fun _ _ hz hw _ _ => u.sub_le (u.mul_le (hz.small _) (hw.small _))
    (u.mul_le (hz.small _) (hw.small _))

lemma of_sub (hz : X.Normal u x z) (hw : X.Normal u y w)
    (h : ∀ i, u.abs (z i - w i) ≤ r) : X.Close u r x y := by
  apply mk hz hw
  intro i j
  rw [show _ - _ = (z i - w i) * w j - (z j - w j) * w i by ring]
  exact u.sub_le (u.mul_le (h _) (hw.small _)) (u.mul_le (h _) (hw.small _))

lemma unit (h : X.Close u r x y) (hr : r < 1)
    (hz : X.Normal u x z) (hw : X.Normal u y w)
    {i} (hi : u.abs (z i) = 1) : u.abs (w i) = 1 := by
  obtain ⟨j,hj⟩ := hw.some
  have hle := u.add_le
    ((h hz hw i j).trans (le_max_left r (u.abs (w i))))
    (show u.abs (z j * w i) ≤ _ by
      rw [mul_comm]; exact u.mul_le (le_max_right ..) (hz.small _))
  rw [sub_add_cancel, map_mul, hi, hj, one_mul, le_max_iff] at hle
  exact le_antisymm (hw.small _) (hle.resolve_left hr.not_ge)

lemma normalize (h : X.Close u r x y) (hr : r < 1)
    (hz : X.Normal u x z) {i} (hi : z i = 1) :
    ∃ w, X.Normal u y w ∧ w i = 1 :=
  let ⟨_,hw⟩ := X.exists_normal u y
  hw.normalize (h.unit hr hz hw (by rw [hi, map_one]))

lemma trans {t : X.Pt} (h : X.Close u r x y) (h' : X.Close u r y t) : X.Close u r x t := by
  rcases lt_or_ge r 1 with hr|hr
  · obtain ⟨z,i,hz,hzi⟩ := X.exists_unit u x
    obtain ⟨w,hw,hwi⟩ := h.normalize hr hz hzi
    obtain ⟨v,hv,hvi⟩ := h'.normalize hr hw hwi
    apply of_sub hz hv
    intro j
    rw [← sub_add_sub_cancel (z j) (w j)]
    exact u.add_le (h.sub_le hz hw hzi hwi _) (h'.sub_le hw hv hwi hvi _)
  · exact one.mono hr
end Close

lemma close_act (σ : Gal X.K) :
    X.Close ((σ.val • u : Above q) : AbsPlace) r (X.act σ x) (X.act σ y) ↔
      X.Close u r x y := by
  change X.Close (σ.val • u.val) _ _ _ ↔ _
  refine ⟨fun h => ?_, fun h => h.act σ⟩
  simpa using h.act σ⁻¹

namespace Good
variable (g : X.Good q)
include g

lemma neg (h : X.Close u r x y) : X.Close u r (-x) (-y) := by
  simpa using g.sub (.refl 0 h.nonneg) h

lemma add {t t' : X.Pt} (h : X.Close u r x y) (h' : X.Close u r t t') :
    X.Close u r (x+t) (y+t') := by
  simpa using g.sub h (g.neg h')

lemma nsmul (n : ℕ) (h : X.Close u r x y) : X.Close u r (n • x) (n • y) := by
  induction n with
  | zero => simpa using Close.refl (u := u.val) (0 : X.Pt) h.nonneg
  | succ _ ih => simpa only [succ_nsmul] using g.add ih h

lemma zsmul (n : ℤ) (h : X.Close u r x y) : X.Close u r (n • x) (n • y) := by
  cases n with
  | ofNat n => simpa using g.nsmul n h
  | negSucc n => simpa [negSucc_zsmul] using g.neg (g.nsmul (n+1) h)

lemma sum {ι : Type*} {s : Finset ι} {f f' : ι → X.Pt} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, X.Close u r (f i) (f' i)) :
    X.Close u r (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .refl _ hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact g.add (h _ (by simp)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma tors_eq {m : ℕ} (hm : ¬ q.val ∣ m) (hr : r < 1) (h : X.Close u r x y)
    (hxy : m • x = m • y) : x = y :=
  sub_eq_zero.mp (g.tors (u := u) hr (by simpa using g.sub h (.refl y h.nonneg))
    (by rw [smul_sub, hxy, sub_self]) hm)
end Good

namespace Over
variable {E F : IntermediateField ℚ Qbar}

lemma mono (hx : X.Over E x) (h : E ≤ F) : X.Over F x :=
  fun σ hσ => hx σ (IntermediateField.fixingSubgroup_antitone h hσ)

lemma zero : X.Over E 0 := fun _ _ => map_zero _

lemma add (hx : X.Over E x) (hy : X.Over E y) : X.Over E (x + y) := by
  intro σ h
  rw [map_add, hx σ h, hy σ h]

lemma neg (hx : X.Over E x) : X.Over E (-x) := by
  intro σ h
  rw [map_neg, hx σ h]

lemma sub (hx : X.Over E x) (hy : X.Over E y) : X.Over E (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma nsmul (hx : X.Over E x) (n : ℕ) : X.Over E (n • x) := by
  intro σ h
  rw [map_nsmul, hx σ h]

lemma zsmul (hx : X.Over E x) (n : ℤ) : X.Over E (n • x) := by
  intro σ h
  rw [map_zsmul, hx σ h]

lemma sum {ι : Type*} {s : Finset ι} {f : ι → X.Pt} (h : ∀ i ∈ s, X.Over E (f i)) :
    X.Over E (∑ i ∈ s, f i) := by
  intro σ hσ
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi σ hσ

lemma of_coords (hx : X.Coords x z) (hz : ∀ i, z i ∈ E) : X.Over E x := by
  intro σ hσ
  have he : (fun i => σ.val (z i)) = z := funext fun i =>
    (IntermediateField.mem_fixingSubgroup_iff ..).mp hσ _ (hz _)
  exact (he ▸ hx.act σ : X.Coords (X.act σ x) z).inj hx

lemma act {L : Level} (hx : X.Over L.toIntermediateField x) (σ : Gal X.K) :
    X.Over L.toIntermediateField (X.act σ x) := by
  intro τ hτ
  rw [← act_mul, show τ * σ = σ * (σ⁻¹ * τ * σ) by group, act_mul, hx]
  rw [mem_gal_iff] at hτ ⊢
  simp [hτ]

end Over

open Filter

lemma eventually_over (X : Surface) (x : X.Pt) :
    ∀ᶠ K : Level in atTop, X.Over K.toIntermediateField x := by
  obtain ⟨z,hz⟩ := X.exists_coords x
  have h : ∀ᶠ K : Level in atTop, ∀ i, z i ∈ K.toIntermediateField := by
    rw [eventually_all]
    intro i
    obtain ⟨F,hF⟩ := Level.exists_mem (z i)
    exact (eventually_ge_atTop F).mono fun _ h => Level.le_iff.mp h hF
  exact h.mono fun _ h => .of_coords hz h

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
