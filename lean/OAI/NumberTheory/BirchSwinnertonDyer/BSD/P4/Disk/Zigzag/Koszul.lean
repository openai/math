module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Adic
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Completion and regular pairs
-/

@[expose] public noncomputable section

/-!
## A completion tool
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

namespace BSD.P4.Disk.Zigzag

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Completion for I mapping inside J. -/
structure Finish (I : Ideal R) (J : Ideal S) (f : R →+* S) : Prop where
  complete : IsAdicComplete J S
  strict : ∀ (n : ℕ) (a b : R), f a ≡ f b [SMOD J ^ n] ↔ a ≡ b [SMOD I ^ n]
  dense : ∀ (n : ℕ) (s : S), ∃ a, f a ≡ s [SMOD J ^ n]

theorem finish (I : Ideal R) (fg : I.FG) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S), Finish I (I.map f) f := by
  let f := algebraMap R (AdicCompletion I R)
  have h (n : ℕ) (x y) : x ≡ y [SMOD I.map f ^ n] ↔
      AdicCompletion.eval I R n x = AdicCompletion.eval I R n y := by
    rw [SModEq.sub_mem, ← Ideal.map_pow, ← Submodule.restrictScalars_mem R,
      ← Ideal.smul_top_eq_map, AdicCompletion.pow_smul_top_eq_ker_eval fg,
      LinearMap.mem_ker, map_sub, sub_eq_zero]
  have hf (n : ℕ) (a) : AdicCompletion.eval I R n (f a) = Submodule.Quotient.mk a :=
    AdicCompletion.eval_of I R n a
  refine ⟨_, _, f, ?_, ?_, ?_⟩
  · rw [IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete fg
  · intro n a b
    rw [h, hf, hf, Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
  · intro n x
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I R n x)
    exact ⟨a, (h n _ _).mpr ((hf n a).trans ha)⟩

lemma separated (I : Ideal R) [IsHausdorff I R] {x y : R}
    (h : ∀ n : ℕ, x ≡ y [SMOD I ^ n]) : x = y :=
  sub_eq_zero.mp <| IsHausdorff.haus' (I := I) _ fun n => by
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_zero]
    exact SModEq.sub_mem.mp (h n)

lemma lim (I : Ideal R) [IsPrecomplete I R] (f : ℕ → R)
    (h : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD I ^ m]) :
    ∃ L, ∀ n : ℕ, f n ≡ L [SMOD I ^ n] := by
  simpa only [smul_eq_mul, Ideal.mul_top] using IsPrecomplete.prec' (I := I) f (fun le => by
    rw [smul_eq_mul, Ideal.mul_top]; exact h le)

/-- Congruence to all orders. -/
def Respects (I : Ideal R) (J : Ideal S) (g : R → S) : Prop :=
  ∀ (n : ℕ) {a b}, a ≡ b [SMOD I ^ n] → g a ≡ g b [SMOD J ^ n]

lemma respects {I : Ideal R} {J : Ideal S} {g : R →+* S} (h : I.map g ≤ J) :
    Respects I J g := by
  intro n a b eq
  rw [SModEq.sub_mem, ← map_sub]
  refine Ideal.pow_right_mono h _ ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (SModEq.sub_mem.mp eq)

namespace Finish

variable {I : Ideal R} {J : Ideal S} {K : Ideal T} {f : R →+* S} (hf : Finish I J f)
include hf

lemma ext [IsHausdorff K T] {g h : S → T} (hg : Respects J K g) (hh : Respects J K h)
    (eq : ∀ a, g (f a) = h (f a)) (s : S) : g s = h s := by
  refine separated K fun n => ?_
  obtain ⟨a, ha⟩ := hf.dense n s
  refine (hg n ha.symm).trans ?_
  rw [eq]
  exact hh n ha

lemma extend [IsAdicComplete K T] {g : R → T} (hg : Respects I K g) :
    ∃ h, Respects J K h ∧ ∀ a, h (f a) = g a := by
  choose b hb using hf.dense
  have lims (s) := lim K (fun n => g (b n s)) (fun {m n} le => hg m <|
    (hf.strict ..).mp <| (hb m s).trans ((hb n s).symm.mono (Ideal.pow_le_pow_right le)))
  choose h hh using lims
  refine ⟨h, ?_, fun a => separated K fun n =>
    (hh _ n).symm.trans (hg n ((hf.strict ..).mp (hb n _)))⟩
  intro n x y hxy
  refine (hh _ n).symm.trans (SModEq.trans (hg n ?_) (hh _ n))
  exact (hf.strict ..).mp ((hb n x).trans (hxy.trans (hb n y).symm))

lemma add_extend [IsAdicComplete K T] {g : R →+ T} (hg : Respects I K g) :
    ∃ h : S →+ T, Respects J K h ∧ ∀ a, h (f a) = g a := by
  obtain ⟨h, hh, e⟩ := hf.extend hg
  refine ⟨⟨⟨h, by rw [← map_zero f, e, map_zero]⟩, ?_⟩, hh, e⟩
  change ∀ x y, h (x+y) = h x + h y
  intro x y
  refine separated K fun n => ?_
  obtain ⟨a, ha⟩ := hf.dense n x
  obtain ⟨b, hb⟩ := hf.dense n y
  refine (hh n (ha.add hb).symm).trans ?_
  rw [← map_add, e, map_add, ← e, ← e]
  exact (hh n ha).add (hh n hb)

lemma ring_extend [IsAdicComplete K T] {g : R →+* T} (hg : I.map g ≤ K) :
    ∃ h : S →+* T, h.comp f = g := by
  obtain ⟨h, hh, e⟩ := hf.add_extend (g := g.toAddMonoidHom) (respects hg)
  change ∀ a, h (f a) = g a at e
  have one : h 1 = 1 := by rw [← map_one f, e, map_one]
  refine ⟨{ h with map_one' := one, map_mul' := ?_ }, RingHom.ext e⟩
  change ∀ x y, h (x*y) = h x * h y
  intro x y
  refine separated K fun n => ?_
  obtain ⟨a, ha⟩ := hf.dense n x
  obtain ⟨b, hb⟩ := hf.dense n y
  refine (hh n (ha.mul hb).symm).trans ?_
  rw [← map_mul, e, map_mul, ← e, ← e]
  exact (hh n ha).mul (hh n hb)

end Finish

lemma smod_one_pow {x a b : R} {n : ℕ} :
    a ≡ b [SMOD Ideal.span {x} ^ n] ↔ x ^ n ∣ a-b := by
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

lemma Finish.regular {x : R} {f : R →+* S}
    (hf : Finish (Ideal.span {x}) (Ideal.span {f x}) f) (hx : IsRegular x) :
    IsRegular (f x) := by
  have := hf.complete
  apply isLeftRegular_iff_isRegular.mp
  intro s t h
  refine separated (Ideal.span {f x}) fun n => ?_
  obtain ⟨a, ha⟩ := hf.dense (n+1) s
  obtain ⟨b, hb⟩ := hf.dense (n+1) t
  have h' : x*a ≡ x*b [SMOD Ideal.span {x} ^ (n+1)] := by
    rw [← hf.strict, map_mul, map_mul]
    refine ((SModEq.refl _).mul ha).trans ?_
    dsimp only at h; rw [h]
    exact (SModEq.refl _).mul hb.symm
  rw [smod_one_pow, pow_succ', ← mul_sub, Common.Hodge.regular_cancel hx,
    ← smod_one_pow, ← hf.strict] at h'
  exact (ha.symm.mono (Ideal.pow_le_pow_right n.le_succ)).trans
    (h'.trans (hb.mono (Ideal.pow_le_pow_right n.le_succ)))

open Common.Hodge

lemma complete_elem (I : Ideal R) [IsAdicComplete I R] {x : R} (hx : x ∈ I.radical) :
    IsAdicComplete (Ideal.span {x}) R := by
  obtain ⟨d, hd⟩ := hx
  have mem {a : R} (n : ℕ) (ha : x^(d*n) ∣ a) : a ∈ I^n := by
    rw [pow_mul] at ha
    exact Ideal.mem_of_dvd _ ha (Ideal.pow_mem_pow hd _)
  rw [isAdicComplete_iff, isHausdorff_span_iff, isPrecomplete_span_iff]
  refine ⟨fun a h => separated I fun n => SModEq.sub_mem.mpr <|
    mem n (by rw [sub_zero]; exact h _), ?_⟩
  intro f hf
  choose b hb using hf
  let s (i n : ℕ) := ∑ j ∈ Finset.range n, x^j * b (i+j)
  have h (i n : ℕ) {l m} (le : d*n ≤ l) (le' : l ≤ m) :
      s i l ≡ s i m [SMOD I^n] := by
    induction m, le' using Nat.le_induction with
    | base => exact SModEq.refl _
    | succ m lm ih =>
      refine ih.trans (SModEq.symm (SModEq.sub_mem.mpr ?_))
      simp only [s, Finset.sum_range_succ, add_sub_cancel_left]
      exact mem _ (dvd_mul_of_dvd_left (pow_dvd_pow _ (le.trans lm)) _)
  choose y hy using fun i => lim I (fun n => s i (d*n)) (fun le =>
    h _ _ le_rfl (Nat.mul_le_mul_left _ le))
  have step (i) : y i = b i + x * y (i+1) := by
    refine separated I fun n =>
      (hy _ n).symm.trans ((h _ _ le_rfl (Nat.le_succ _)).trans ?_)
    have r : s i (d*n+1) = b i + x * s (i+1) (d*n) := by
      simp only [s, Finset.sum_range_succ', pow_zero, Nat.add_zero, one_mul, Finset.mul_sum,
        pow_succ', mul_assoc, Nat.add_assoc, Nat.add_comm 1]
      exact add_comm _ _
    rw [r]
    exact (SModEq.refl _).add ((SModEq.refl _).mul (hy _ n))
  refine ⟨f 0 + y 0, fun n => ⟨y n, ?_⟩⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← sub_sub_sub_cancel_right (f 0 + y 0) _ (f n), ih, step n, hb, pow_succ]
    ring

end BSD.P4.Disk.Zigzag

end

/-!
## Preserving a regular pair

Complete a quotient by relations regular modulo a pair.
-/

section

open BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

variable {R S : Type} [CommRing R] [CommRing S]

abbrev both (a b : R) := Ideal.span {a, b}

lemma map_both (a b : R) (f : R →+* S) : (both a b).map f = both (f a) (f b) := by
  simp [both, Ideal.map_span, Set.image_insert_eq]

lemma fg_both (a b : R) : (both a b).FG := Submodule.fg_span (by simp)

def Kosz (a b : R) : Prop :=
  ∀ x y, a*x = b*y → ∃ z, x = b*z ∧ y = a*z

def KoszMod (a b : R) (I : Ideal R) : Prop :=
  ∀ x y, a*x ≡ b*y [SMOD I] → ∃ z, x ≡ b*z [SMOD I] ∧ y ≡ a*z [SMOD I]

def RegularMod (t : R) (I : Ideal R) : Prop :=
  ∀ x, t*x ∈ I → x ∈ I

variable {a b : R} {I : Ideal R}

lemma kosz (h : Pair a b) : Kosz a b := by
  intro x y e
  obtain ⟨z, rfl⟩ := h.mod y ⟨x, e.symm⟩
  exact ⟨z, h.regular.left (e.trans (mul_left_comm ..)), rfl⟩

lemma koszMod_bot (h : Kosz a b) : KoszMod a b ⊥ := by
  simpa only [Kosz, KoszMod, SModEq.sub_mem, Submodule.mem_bot, sub_eq_zero] using h

lemma left_mem (a b : R) : a ∈ both a b := Ideal.subset_span (by simp)
lemma right_mem (a b : R) : b ∈ both a b := Ideal.subset_span (by simp)

lemma KoszMod.step (h : KoszMod a b I) {t : R} (ht : RegularMod t (I ⊔ both a b)) :
    KoszMod a b (I ⊔ Ideal.span {t}) := by
  intro x y eq
  obtain ⟨i, hi, s, hs, e⟩ := Submodule.mem_sup.mp (SModEq.sub_mem.mp eq)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
  have hc : c ∈ I ⊔ both a b := ht c (Submodule.mem_sup.mpr ⟨-i, I.neg_mem hi,
    a*x-b*y, Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (left_mem a b))
      (Ideal.mul_mem_right _ _ (right_mem a b)), by rw [← e, neg_add_cancel_left]⟩)
  obtain ⟨j, hj, d, hd, rfl⟩ := Submodule.mem_sup.mp hc
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hd
  obtain ⟨z, hx, hy⟩ := h (x-t*u) (y+t*v) (SModEq.sub_mem.mpr <| by
    have : a*(x-t*u)-b*(y+t*v)=i+t*j := by linear_combination -e
    rw [this]
    exact I.add_mem hi (I.mul_mem_left _ hj))
  refine ⟨z, SModEq.trans ?_ (hx.mono le_sup_left), SModEq.trans ?_ (hy.mono le_sup_left)⟩
  · refine SModEq.mono le_sup_right ?_
    simp [SModEq.sub_mem, Ideal.mem_span_singleton]
  · refine SModEq.mono le_sup_right ?_
    simp [SModEq.sub_mem, Ideal.mem_span_singleton]

abbrev relations (r : ℕ → R) := Ideal.span (Set.range r)
def before (r : ℕ → R) (n : ℕ) := Ideal.span (r '' Set.Iio n)

lemma before_succ (r : ℕ → R) (n : ℕ) :
    before r (n+1) = before r n ⊔ Ideal.span {r n} := by
  rw [before, before, ← Ideal.span_union, ← Set.image_singleton, ← Set.image_union]
  congr 2
  ext; simp

lemma before_mono (r : ℕ → R) : Monotone (before r) :=
  monotone_nat_of_le_succ fun n => by rw [before_succ]; exact le_sup_left

lemma rel_before (r : ℕ → R) {m n : ℕ} (lt : m < n) : r m ∈ before r n :=
  Ideal.subset_span ⟨m, lt, rfl⟩

lemma before_zero (r : ℕ → R) : before r 0 = ⊥ := by simp [before]

lemma Kosz.relations (h : Kosz a b) {r : ℕ → R}
    (hr : ∀ n, RegularMod (r n) (before r n ⊔ both a b)) : KoszMod a b (relations r) := by
  have k (n : ℕ) : KoszMod a b (before r n) := by
    induction n with
    | zero => rw [before_zero]; exact koszMod_bot h
    | succ n ih => rw [before_succ]; exact ih.step (hr n)
  have hle : Zigzag.relations r ≤ ⨆ n, before r n := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact le_iSup (before r) (n+1) (rel_before r (Nat.lt_succ_self _))
  intro x y eq
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (before_mono r).directed_le).mp
    (hle (SModEq.sub_mem.mp eq))
  obtain ⟨z, hx, hy⟩ := k n x y (SModEq.sub_mem.mpr hn)
  have le : before r n ≤ Zigzag.relations r := Ideal.span_mono (Set.image_subset_range _ _)
  exact ⟨z, hx.mono le, hy.mono le⟩

lemma KoszMod.quotient (h : KoszMod a b I) :
    Kosz (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) := by
  intro x y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_mul]
  intro eq
  obtain ⟨z, hx, hy⟩ := h x y eq
  refine ⟨Ideal.Quotient.mk I z, ?_⟩
  rw [← map_mul, ← map_mul]
  exact ⟨hx, hy⟩

def AlmostKosz (a b : R) : Prop :=
  ∀ (n : ℕ) (x y), a*x ≡ b*y [SMOD (both a b)^(n+1)] →
    ∃ z, x ≡ b*z [SMOD (both a b)^n] ∧ y ≡ a*z [SMOD (both a b)^n]

lemma Kosz.almost (h : Kosz a b) : AlmostKosz a b := by
  intro n x y eq
  have e := SModEq.sub_mem.mp eq
  have span : both a b = Ideal.span {a} ⊔ Ideal.span {b} := by
    rw [← Ideal.span_union, Set.singleton_union]
  rw [pow_succ, congrArg ((both a b)^n * ·) span,
    Ideal.mul_sup] at e
  obtain ⟨s, hs, t, ht, eq'⟩ := Submodule.mem_sup.mp e
  obtain ⟨u, hu, rfl⟩ := Ideal.mem_mul_span_singleton.mp hs
  obtain ⟨v, hv, rfl⟩ := Ideal.mem_mul_span_singleton.mp ht
  obtain ⟨z, hx, hy⟩ := h (x-u) (y+v) (by linear_combination -eq')
  refine ⟨z, ?_, ?_⟩
  · rwa [← hx, SModEq.sub_mem, sub_sub_cancel]
  · simpa [← hy, SModEq.sub_mem] using hv

namespace AlmostKosz

lemma finish (h : AlmostKosz a b) {f : R →+* S}
    (hf : Finish (both a b) (both (f a) (f b)) f) : AlmostKosz (f a) (f b) := by
  intro n x y eq
  obtain ⟨u, hu⟩ := hf.dense (n+1) x
  obtain ⟨v, hv⟩ := hf.dense (n+1) y
  obtain ⟨z, hx, hy⟩ := h n u v (by
    rw [← hf.strict, map_mul, map_mul]
    exact ((SModEq.refl _).mul hu).trans (eq.trans ((SModEq.refl _).mul hv.symm)))
  refine ⟨f z, ?_, ?_⟩
  · refine (hu.symm.mono (Ideal.pow_le_pow_right n.le_succ)).trans ?_
    rwa [← map_mul, hf.strict]
  · refine (hv.symm.mono (Ideal.pow_le_pow_right n.le_succ)).trans ?_
    rwa [← map_mul, hf.strict]

lemma cancel (h : AlmostKosz a b) (n : ℕ) (x y)
    (e : a*x ≡ a*y [SMOD (both a b)^(n+1)]) :
    x ≡ y [SMOD (both a b)^n] := by
  induction n generalizing x y with
  | zero => simp [SModEq.sub_mem]
  | succ n ih =>
    obtain ⟨z, hx, hz⟩ := h (n+1) (x-y) 0 (by
      rw [SModEq.sub_mem, mul_zero, sub_zero, mul_sub]
      exact SModEq.sub_mem.mp e)
    have e0 := ih z 0 (by rw [mul_zero]; exact hz.symm)
    rw [SModEq.sub_mem, sub_zero] at e0
    rw [SModEq.sub_mem]
    suffices x-y ≡ 0 [SMOD (both a b)^(n+1)] by
      rwa [SModEq.sub_mem, sub_zero] at this
    refine hx.trans ?_
    rw [SModEq.sub_mem, sub_zero, pow_succ']
    exact Ideal.mul_mem_mul (right_mem a b) e0

lemma pair (h : AlmostKosz a b) [IsAdicComplete (both a b) R] :
    Pair a b where
  regular := isLeftRegular_iff_isRegular.mp fun _ _ e =>
    separated (both a b) fun n => h.cancel n _ _ (by dsimp only at e; rw [e])
  mod y := by
    rintro ⟨x, e⟩
    choose z _ hz using fun n => h (n+1) x y (by rw [e])
    obtain ⟨c, hc⟩ := lim (both a b) z (fun {m n} le =>
      h.cancel m _ _ ((hz m).symm.trans ((hz n).mono
        (Ideal.pow_le_pow_right (Nat.succ_le_succ le)))))
    exact ⟨c, separated (both a b) fun n =>
      ((hz n).mono (Ideal.pow_le_pow_right n.le_succ)).trans ((SModEq.refl _).mul (hc n))⟩

end AlmostKosz

end BSD.P4.Disk.Zigzag

end

end OAI.NumberTheory.BirchSwinnertonDyer
