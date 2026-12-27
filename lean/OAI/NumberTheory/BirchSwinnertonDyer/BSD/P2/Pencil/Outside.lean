module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Bertini
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Chord

/-!
# Stability of separated simple zeros

And properties at all sufficiently good places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil}

def outside := comap AbsPlace.base cofinite

namespace outside

lemma iff {p : AbsPlace → Prop} : (∀ᶠ v in outside, p v) ↔
    ∀ᶠ w in cofinite, ∀ v : AbsPlace, v.base = w → p v := by
  exact eventually_comap

lemma pole (p : Pole) : ∀ᶠ v in outside, p (.inl v) = 0 := by
  rw [iff]
  filter_upwards [p.finite_baseSupport.eventually_cofinite_notMem] with w hw
  rintro v rfl
  exact by_contra fun hn ↦ hw ⟨v,hn,rfl⟩

lemma nonarch : ∀ᶠ v in outside, ¬ v.IsArch := by
  rw [iff]
  filter_upwards [eventually_cofinite_ne (.infinite ratInf)] with w hw
  rintro v rfl
  exact hw

lemma abs_eq {a : Qbar} (ha : a ≠ 0) : ∀ᶠ v in outside, v.abs a = 1 := by
  filter_upwards [pole (Pole.growth a)] with v hv
  rw [Pole.growth_inl] at hv
  rw [← Real.exp_log (v.abs.pos ha),hv,Real.exp_zero]

lemma abs_le (a : Qbar) : ∀ᶠ v in outside, v.abs a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  exact (abs_eq ha).mono fun _ h ↦ h.le

lemma whole (s : P.USec) : ∀ᶠ v in outside, P.WholeAt v s := by
  have : ∀ᶠ v in outside, ∀ m ∈ s.uni.support, v.abs (s.uni m) ≤ 1 :=
    s.uni.support.finite_toSet.eventually_all.mpr (fun m _ ↦ abs_le _)
  filter_upwards [this] with v hv m
  by_cases hm : s.uni m = 0
  · simp [hm]
  exact hv m (Finsupp.mem_support_iff.mpr hm)

lemma primitive {s : P.USec} {k} (hs : P.At k s) (hne : s ≠ 0) :
    ∀ᶠ v in outside, P.Primitive v k s := by
  obtain ⟨m,hm⟩ : s.uni.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt s.uni_eq_zero.mp hne)
  filter_upwards [whole s, abs_eq (Finsupp.mem_support_iff.mp hm)] with v hw he
  exact primitive_of_coeff hs hw m he

lemma unit (x : P.Point) (k : ℕ) (s : P.USec) (hne : P.uVal x s ≠ 0) :
    ∀ᶠ v in outside, v.abs (P.nVal v k x s) = 1 := by
  filter_upwards [abs_eq hne, abs_le (P.x0 x)] with v ha hx
  simpa [nVal_eq,normalizer,not_lt.mpr hx]

lemma apart {x y : P.Point} (hne : x ≠ y) :
    ∀ᶠ v in outside, P.chord v x y = 1 := by
  filter_upwards [pole (P.depth x y)] with v hv
  simp [chord,hne,contact,hv]

end outside

structure Spread (P : Pencil) (v : AbsPlace) (k : ℕ) (s : P.USec) : Prop where
  simple : P.Simple k s
  primitive : P.Primitive v k s
  uniq {x y} (hx : x ∈ s.zeros.support) (hy : y ∈ s.zeros.support)
    (h : P.chord v x y < 1) : x = y

variable {v : AbsPlace} {k : ℕ} {s t : P.USec}

lemma outside.spread (h : P.Simple k s) :
    ∀ᶠ v in outside, P.Spread v k s := by
  have : ∀ᶠ v in outside, ∀ x ∈ s.zeros.support, ∀ y ∈ s.zeros.support, x ≠ y → P.chord v x y = 1 := by
    refine s.zeros.support.finite_toSet.eventually_all.mpr fun x _ ↦
      s.zeros.support.finite_toSet.eventually_all.mpr fun y _ ↦ ?_
    by_cases hn : x = y
    · exact .of_forall fun _ he ↦ (he hn).elim
    exact (apart hn).mono fun _ he _ ↦ he
  filter_upwards [primitive h.at_ h.ne, this] with v hp ha
  exact ⟨h,hp,fun hx hy he ↦ by_contra fun hn ↦ he.ne (ha _ hx _ hy hn)⟩

lemma MetricLaws.near_chain (h : P.MetricLaws v) {x y z}
    (hxy : P.chord v x y < 1) (hyz : P.chord v y z < 1) :
    P.chord v x z < 1 :=
  (h.ultra x y z).trans_lt (max_lt hxy hyz)

lemma Spread.persist (h : P.Spread v k s) (m : P.MetricLaws v) (e : P.Endpoint v)
    (ht : P.Primitive v k t)
    (hs : ∀ x ∈ s.zeros.support, v.abs (P.nVal v k x t) < 1) :
    P.Spread v k t := by
  have one (x : s.zeros.support) : ∃ y : t.zeros.support, P.chord v y x < 1 := by
    by_contra! bad
    specialize hs x x.property
    rw [e ht,rootProd,Finsupp.prod,Finset.prod_eq_one] at hs
    · exact lt_irrefl _ hs
    · intro y hy
      rw [le_antisymm (P.chord_le_one ..) (bad ⟨y,hy⟩), one_pow]
  choose f hf using one
  have key (x y : s.zeros.support) (hc : P.chord v (f x) (f y) < 1) : x = y := by
    apply Subtype.ext
    exact h.uniq x.property y.property (m.near_chain
      (by rw [chord_symm]; exact hf x) (m.near_chain hc (hf y)))
  have inj : Function.Injective f := fun x y he ↦ key x y (by simp [he])
  have lo := Fintype.card_le_of_injective _ inj
  have simp : P.Simple k t :=
    At.simple ht.pure ht.ne (by simpa [h.simple.card] using lo)
  refine ⟨simp,ht,?_⟩
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [h.simple.card,simp.card]⟩).2
  intro x y hx hy hc
  obtain ⟨a,ha⟩ := surj ⟨x,hx⟩
  obtain ⟨b,hb⟩ := surj ⟨y,hy⟩
  obtain rfl := key a b (by rw [ha,hb]; exact hc)
  exact congrArg Subtype.val (ha.symm.trans hb)

lemma Primitive.tilt (hv : ¬v.IsArch) (pr : P.Primitive v k s)
    (at_t : P.At k t) (wt : P.WholeAt v t)
    {z : Qbar} (tiny : v.abs z < 1) :
    P.Primitive v k (s - z • t) := by
  obtain ⟨i,hi⟩ := pr.coeff
  refine primitive_of_coeff (pr.pure.sub (at_t.smul _))
    (pr.wholeAt.sub hv (wt.smul tiny.le)) i ?_
  rw [Sec.uni_sub,Sec.uni_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,
    NA.sub_eq hv,hi]
  rw [map_mul,hi]
  exact (mul_le_of_le_one_right (v.abs.nonneg _) (wt i)).trans_lt tiny

lemma Spread.tilt (h : P.Spread v k s) (m : P.MetricLaws v) (e : P.Endpoint v)
    (ht : P.At k t) (hw : P.WholeAt v t) {a : Qbar} (ha : v.abs a < 1) :
    P.Spread v k (s - a • t) := by
  apply h.persist m e
  · exact h.primitive.tilt m.nonarch ht hw ha
  · intro x hx
    rw [map_sub,map_smul,smul_eq_mul,(P.nVal_eq_zero ..).mpr ((h.simple.mem _).mp hx),
      zero_sub,AbsoluteValue.map_neg,map_mul]
    exact (mul_le_of_le_one_right (v.abs.nonneg _) (m.whole ht hw x)).trans_lt ha

lemma Mirror.tilt {F : Level} {S : Finset P.Point} (g : P.Mirror F S)
    (m : P.MetricLaws v) (e : P.Endpoint v) (hw : P.WholeAt v g.t)
    {z u : Qbar} (h : P.Spread v P.very (g.form z)) (hu : v.abs (u - z) < 1) :
    P.Spread v P.very (g.form u) := by
  have he : g.form u = g.form z - (u-z) • g.t := by unfold form; rw [sub_smul]; abel
  rw [he]
  exact h.tilt m e g.clear.right hw hu

instance : outside.NeBot := by
  let : Infinite (Place ℚ) :=
    Infinite.of_injective (fun q : Nat.Primes ↦ Place.finite (ratPlace q))
      (fun _ _ h ↦ Place.finite.inj h)
  refine Filter.comap_neBot fun _ h ↦ ?_
  obtain ⟨w,hw⟩ := nonempty_of_mem h
  obtain ⟨v,rfl⟩ := AbsPlace.surjective_base w
  exact ⟨v,hw⟩

lemma outside.contact (x y : P.Point) :
    ∀ᶠ v in outside, P.contact v x y = 0 := outside.pole _

lemma outside.contacts (s t : Finset P.Point) :
    ∀ᶠ v in outside, ∀ x ∈ s, ∀ y ∈ t, P.contact v x y = 0 :=
  (eventually_all_finset _).mpr fun x _ ↦
    (eventually_all_finset _).mpr fun y _ ↦ outside.contact x y

open Finset Real

abbrev Ban := Finset (Place ℚ)

lemma exclude {p : AbsPlace → Prop} (h : ∀ᶠ v in outside, p v) :
    ∀ᶠ E : Ban in atTop, ∀ v : AbsPlace, v.base ∉ E → p v := by
  have fin := eventually_cofinite.mp (outside.iff.mp h)
  filter_upwards [eventually_ge_atTop fin.toFinset] with E hE v hv
  exact by_contra fun hn ↦ hv (hE (fin.mem_toFinset.mpr (fun g ↦ hn (g v rfl))))

def wall (E : Ban) := ∑ w ∈ E, Pole.atBase w

lemma wall_inl (E : Ban) (v : AbsPlace) :
    wall E (.inl v) = if v.base ∈ E then 1 else 0 := by simp [wall,Pole.atBase_inl]

lemma wall_pin (E : Ban) : (wall E).IsPin := Pole.IsPin.sum fun _ _ ↦ Pole.isPin_atBase _

def crop (P : Pencil) (E : Ban) (y x : P.Point) : Pole :=
  P.depth x y - wall E * P.depth x y

lemma crop_inl (E y x) (v : AbsPlace) :
    P.crop E y x (.inl v) = if v.base ∈ E then 0 else P.contact v x y := by
  rw [crop,Pole.sub_apply,Pole.mul_apply,wall_inl,contact]
  split <;> simp

lemma crop_pin (E y x) : (P.crop E y x).IsPin :=
  (P.pin_depth _ _).sub ((wall_pin _).mul (P.pin_depth _ _))


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
