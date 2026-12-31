module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.DeskPb
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Apportion

/-!
# Restoring commutation after division

A strict quotient needn't itself be observable, as the denominator may
present zero divisors in other models. But one more multiplication restores
commutation, by an algebraic identity.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open Shadow

private lemma mul_commute_aux {A : Type} [Ring A] {a b d t : A}
    (h : a*b=d) (h' : b*a=d) (ha : Commute a t) (hd : Commute d t) :
    Commute (d*b) t := by
  show d*b*t=t*(d*b)
  rw [← mul_assoc, ← hd.eq, ← h', mul_assoc b a t, mul_assoc b a b, h,
    mul_assoc, hd.eq, mul_assoc, ha.eq, mul_assoc, h]

variable {k : Type} [Field k] (X : Desk k) [X.Geared]

/-- Restoration identity. -/
lemma restore {d a : X.R} (hd : X.strict d) {b : X.D.R} (hb : X.s.Strict b)
    (h : X.act a*b=X.act d) (h' : b*X.act a=X.act d) :
    ∃ y ∈ X.base, X.act y = X.act d*b := by
  classical
  obtain ⟨I,hdI,haI⟩ := cover_pair d a
  obtain ⟨J,hbJ⟩ := X.D.cover b
  obtain ⟨w,hw,he⟩ := X.gear.background.fromStrict
    (X.D.mono (show J ≤ I ⊔ J from le_sup_right) hbJ) hb
  have ha' : X.B.Obs (I ⊔ J) (X.B.values a) := X.B.word_mono le_sup_left haI
  have hd' : X.B.Obs (I ⊔ J) (X.B.values d) := X.B.word_mono le_sup_left hdI
  subst b
  have hw₁ := X.gear.background.inj (mul_mem ha'.bg hw) hd'.bg h
  have hw₂ := X.gear.background.inj (mul_mem hw ha'.bg) hd'.bg h'
  have ho : X.B.Obs (I ⊔ J) (X.B.values d * w) := by
    refine ⟨mul_mem hd'.bg hw, fun i s t ht => ?_⟩
    exact mul_commute_aux (congrFun hw₁ i) (congrFun hw₂ i) (ha'.accept i s t ht) (hd'.accept i s t ht)
  exact ⟨ho.chart, hd.mul hb, rfl⟩

lemma eval_injective : Function.Injective X.eval := by
  refine (injective_iff_map_eq_zero X.eval).mpr (fun x hx => ?_)
  obtain ⟨a,b,hb,he⟩ := X.probe.surj x
  have : a = 0 := X.gear.act_injective (by
    erw [← X.probe.eval_inc a, ← he, map_mul, hx, zero_mul, map_zero])
  exact ((X.probe.unit_inc _).mpr hb).mul_left_inj.mp (by rw [he, this, zero_mul, map_zero])

namespace Window

variable [Points k] {X} (V : X.Window)

lemma restore {d a : V.S} (hd : d ∈ V.base) (ha : a ∈ V.base)
    {b} (hb : X.s.Strict b) (h : V.act a*b=V.act d) (h' : b*V.act a=V.act d) :
    ∃ y ∈ V.base, V.act y = V.act d*b := by
  obtain ⟨d,hd,rfl⟩ := hd
  obtain ⟨a,_,rfl⟩ := ha
  erw [V.act_map a, V.act_map d] at h h'
  obtain ⟨y,hy,he⟩ := X.restore hd hb h h'
  exact ⟨_, ⟨_,hy,rfl⟩, by erw [V.act_map y, V.act_map d, he]⟩

lemma base_inverse {x : V.S} (hx : x ∈ V.base) (hc : X.s.Clear (V.act x))
    (hu : IsUnit (V.act x)) : ∃ y ∈ V.base, x*y=1 := by
  obtain ⟨u,he⟩ := hu
  rw [← he] at hc
  obtain ⟨y,hy,hy'⟩ := V.restore (one_mem _) hx ((X.s.unit u).clear hc).strict
    (by rw [← he]; simp) (by rw [← he]; simp)
  exact ⟨y,hy,V.injective (by rw [map_mul, hy', ← he]; simp)⟩

lemma into_injective : Function.Injective V.into :=
  fun _ _ h => V.injective (congrArg X.eval h)

lemma restore_total {d a} (hd : d ∈ V.base) (ha : a ∈ V.base)
    {b} (hb : X.s.Strict (X.eval b)) (h : V.into a*b = V.into d) :
    ∃ y ∈ V.base, V.into y = V.into d*b := by
  obtain ⟨y,hy,he⟩ := V.restore hd ha hb
    (show X.eval (V.into a) * _ = _ by rw [← map_mul, h]; rfl)
    (show _ * X.eval (V.into a) = _ by rw [← map_mul, mul_comm, h]; rfl)
  exact ⟨y,hy,X.eval_injective (by rw [map_mul]; exact he)⟩

lemma pb_inverse {x g t} (hg : V.Key g) (hx : ∀ m : ℕ, g*x^m ∈ V.base)
    (ht : V.into x*t = 1)
    (h : ∀ m : ℕ, X.s.Strict (X.eval (V.into g*t^m))) :
    ∃ y ∈ V.dec.pb, x*y=1 := by
  have hb (m : ℕ) : ∃ y ∈ V.base, V.into y = V.into (g^3)*t^m := by
    obtain ⟨y,hy,he⟩ := V.restore_total (hg.pow 2).mem (hx m) (h m) (by
      rw [map_mul, map_pow, map_pow, mul_mul_mul_comm, ← mul_pow, ht, one_pow, mul_one, sq])
    exact ⟨y,hy,by rw [he, ← mul_assoc, ← map_mul, ← pow_succ]⟩
  obtain ⟨y,_,hy⟩ := hb 1
  rw [pow_one] at hy
  obtain ⟨w,rfl'⟩ := (hg.unit.pow 3).dvd (a := y)
  subst y
  have hw : V.into w = t := ((hg.unit.pow 3).map V.into.hom).mul_right_inj.mp
    (by rw [← hy]; exact (map_mul V.into.hom _ _).symm)
  refine ⟨w, V.pb_of_powers (hg.pow 3) (fun m => ?_),
    V.into_injective (by rw [map_mul, hw, ht, map_one])⟩
  obtain ⟨z,hz,he⟩ := hb m
  rwa [show g^3*w^m=z from V.into_injective (by rw [he, map_mul, map_pow _ w, hw])]

end Window

@[expose] def poly {R : Type} [Semiring R] {d : ℕ} (u : Fin d → R) (x : R) : R :=
  ∑ i, x^i.val * u i

lemma map_poly {R S : Type} [Semiring R] [Semiring S] {d} {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (f : F) (u : Fin d → R) (x : R) :
    f (poly u x) = poly (fun i => f (u i)) (f x) := by simp [poly]

namespace Window

variable [Points k] {X} (V : X.Window)

/-- For a primitive polynomial with shelf coefficients and a separated
family of parameters, suppose values are physically invertible. Bound
the exceptional set where inversion fails in the power-bounded subring. -/
lemma reciprocals {ι : Type} {d : ℕ} {A : Subalgebra k V.S} {g : V.S}
    (hg : V.Key g) (hA : ∀ x ∈ A, g*x ∈ V.base)
    (u : Fin d → A) (hu : Ideal.span (Set.range u) = ⊤)
    (x : ι → A) (hx : Pairwise fun i j => IsUnit (x i - x j))
    (z : ι → V.S) (hz : ∀ i, (poly u (x i)).val = z i)
    (hi : ∀ i, IsUnit (V.act (z i))) :
    (V.dec.unitBills → {i | ¬∃ y ∈ V.dec.pb, z i*y=1}.Countable) ∧
    (Infinite ι → ∀ i, (∀ j, ∃ p, X.D.move p (V.act g) = V.act g ∧
      X.D.move p (V.act (z i)) = V.act (z j)) → ∃ y ∈ V.dec.pb, z i*y=1) := by
  obtain ⟨J,δ,hJ,hδ,hd,hm,hr⟩ := X.gear.audit
  have hy i : ∃ y, V.into (z i)*y=1 :=
    isUnit_iff_exists_inv.mp ((X.probe.unit_eval _).mp (hi i))
  choose y hy using hy
  let b (m : ℕ) i := V.into g * y i ^ m
  let t p m i := δ p (X.eval (b m i))
  have rat a : X.s.rat (X.eval a) := X.probe.rational_eval X.rat a
  have hlim p m n (hn : d ≤ n) (s : Fin n → ι) (hs : Function.Injective s) :
      ∑ i, t p m (s i) ≤ d := by
    obtain ⟨U,V',h⟩ := diagonal_low_rank (V.into.hom.comp A.val).toRingHom u hu hn
      (fun i => x (s i)) (fun _ _ h => hx (hs.ne h)) m (fun i => b m (s i)) (V.into g)
      (fun i => by
        rw [map_pow]
        change V.into g * _ * V.into (poly u (x (s i))).val ^ _ = _
        rw [hz, mul_assoc, mul_comm (y _ ^ m), ← mul_pow, hy, one_pow, mul_one])
    refine hr _ _ (fun i j => X.eval (U i j)) (fun j i => X.eval (V' j i))
      (fun _ => rat _) (fun _ _ => rat _) (fun _ _ => rat _) (fun i j => ?_)
    obtain ⟨r,he⟩ := h i j
    have he' := congrArg X.eval he
    simp only [map_sub, apply_ite X.eval, map_zero, map_sum] at he'
    simp only [map_mul] at he'
    rw [he']
    obtain ⟨w,hw,e⟩ := hA _ r.2
    change X.s.Strict (V.act g * V.act r)
    change V.map w = _ at e
    rw [← map_mul, ← e, V.act_map]
    exact hw
  have good i (h : ∀ p m, t p m i ≤ 0) : ∃ y ∈ V.dec.pb, z i*y=1 := by
    have hz' : z i ∈ A := by rw [← hz]; exact Subtype.property _
    exact V.pb_inverse hg (fun m => hA _ (pow_mem hz' _)) (hy i) fun m =>
      hd _ (rat _) fun p => le_antisymm (h p m) (hδ _ _ (rat _))
  constructor
  · intro hub
    have := hJ (V.bills ▸ hub)
    refine (Set.countable_iUnion fun p => Set.countable_iUnion fun m =>
      sparse_positive d (t p m) (hlim p m)).mono ?_
    intro i he
    have he' := mt (good i) he
    push Not at he'
    obtain ⟨p,m,h⟩ := he'
    exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨m,h⟩⟩
  intro _ i hor
  apply good
  intro p m
  apply nonpos_of_const d _ (hlim p m)
  intro j
  obtain ⟨r,rg,rz⟩ := hor j
  have hz' i : V.act (z i)*X.eval (y i)=1 := by
    change X.eval (V.into _) * _ = _
    rw [← map_mul, hy, map_one]
  have ry : X.D.move r (X.eval (y i)) = X.eval (y j) :=
    (hi j).mul_right_inj.mp (by rw [hz', ← rz, ← map_mul, hz', map_one])
  have hb l : X.eval (b m l) = V.act g * X.eval (y l)^m := by
    unfold b; rw [map_mul, map_pow]; rfl
  unfold t
  rw [← hm p r _ (rat _), hb, hb, map_mul, map_pow, rg, ry]
