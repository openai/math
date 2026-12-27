module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Rent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

open Category BSD.SharedCat

variable {σ : Speed} {F : Level} {a b : ℕ → F} {r : Rate} {M N : Family F r}
  {A : Arith.{u}} {p q : Pole}

def widen (M : Family F r) : Box r :=
  fun n => (M n).map (fun x => (x : Qbar))

lemma widen_inj {n : ℕ} (h : widen M n = widen N n) : M n = N n := by
  ext i j
  exact congrArg (fun m => m i j) h

lemma widen_mul (M N : Family F r) : widen (M*N) = widen M * widen N := by
  ext n i j
  simp [widen, Matrix.mul_apply]

lemma widen_add (M N : Family F r) : widen (M+N) = widen M + widen N := rfl

lemma widen_one : widen (1 : Family F r) = 1 := by
  ext n i j
  by_cases h : i = j
  · subst j; simp [widen]
  · simp [widen, Matrix.one_apply_ne h]

def narrow (F : Level) (M : Box r) : Family F r :=
  fun n => (M n).map (Count.toLevel F)

/-- Cost for F-valued matrices and scalars, at the chosen speed only. -/
structure MB (σ : Speed) (p : Pole) (M : Family F r) : Prop where
  valid : p.Valid F
  bound : Count.MatBound σ.scale F p (widen M)

structure SB (σ : Speed) (p : Pole) (a : ℕ → F) : Prop where
  valid : p.Valid F
  bound : Count.ScalarBound σ.scale F p (fun n => a n)

lemma MB.mul (h : MB σ p M) (k : MB σ q N) : MB σ (p+q) (M*N) :=
  ⟨h.valid.add k.valid, by rw [widen_mul]; exact h.bound.mul k.bound (r.slow _)⟩

lemma SB.times (h : SB σ p a) (r : Rate) : MB σ p (times r a) := by
  refine ⟨h.valid, h.bound.of_range ?_⟩
  apply Eventually.of_forall
  rintro n ⟨i,j⟩
  by_cases e : i = j <;> simp [widen,e]

lemma SB.mono (h : SB σ p a) (k : q.Valid F) (le : p ≤ q) :
    SB σ q a :=
  ⟨k,h.bound.mono le⟩

lemma SB.mul (h : SB σ p a) (k : SB σ q b) : SB σ (p+q) (a*b) :=
  ⟨h.valid.add k.valid,h.bound.mul k.bound⟩

lemma MB.vanish (h : MB σ p M) (k : p.width < 0) :
    ∀ᶠ n in σ.u.toFilter, M n = 0 := by
  refine (Count.Bound.eventually_zero h.bound h.valid k).mono ?_
  intro n e
  ext i j
  exact congrFun e (i,j)

lemma MB.arch (h : MB σ p M) {t : ℝ}
    (k : ∀ v : IPlace F, p.down F (.infinite v) < t) :
    ∀ᶠ n in σ.u.toFilter,
      ∀ v : NumberField.InfinitePlace F, ∀ i j, v (M n i j) ≤ radial n t := by
  rw [eventually_all]
  intro v
  obtain ⟨w,rfl⟩ := IPlace.equivInfinite.surjective v
  refine (Count.Bound.loc h.bound (.infinite w) _ (sub_pos.mpr (k w))).mono ?_
  intro n hn i j
  specialize hn (i,j)
  dsimp only [widen,Matrix.map_apply] at hn
  rw [Count.localize_coe,add_sub_cancel] at hn
  exact (w.norm_eq _).ge.trans hn

lemma MB.eligible (h : MB σ p M)
    (k : ∀ᶠ n in σ.u.toFilter, ∀ i j, IsIntegral ℤ (M n i j)) :
    Eligible σ M := by
  obtain ⟨t,ht⟩ := (Set.finite_range (fun v : IPlace F => p.down F (.infinite v))).bddAbove
  refine ⟨t+1, ?_⟩
  have l (v : IPlace F) : p.down F (.infinite v) < t+1 :=
    (ht ⟨v,rfl⟩).trans_lt (by linarith)
  filter_upwards [k,h.arch l] with n hn en i j
  exact ⟨hn i j,fun v => en v i j⟩

lemma SB.tag (h : SB σ p a) (k : ∀ n, IsIntegral ℤ (a n)) :
    Tag σ a := by
  apply (h.times 1).eligible
  apply Eventually.of_forall
  intro n i j
  rw [times_apply]; split
  · exact k _
  · exact isIntegral_zero

lemma SB.deep (h : SB σ p a) {v : FPlace F} {t : ℝ}
    (k : p.down F (.finite v) < -t) :
    Deep σ a v t := by
  refine (Count.Bound.loc h.bound (.finite v) _ (sub_pos.mpr k)).mono ?_
  intro n hn
  specialize hn ()
  dsimp only at hn
  rw [Count.localize_coe,add_sub_cancel] at hn
  exact hn

lemma times_mul_apply (a : ℕ → F) (M : Family F r) (n i j) :
    (times r a * M) n i j = a n * M n i j := by
  change (Matrix.scalar (Fin (r.dim n)) (a n) * M n) i j = _
  simp [Matrix.scalar]

def pocket (F : Level) (d : ℕ → ℕ) (n : ℕ) : F := d n

lemma sb_pocket {d : ℕ → ℕ} (hp : p.Valid F)
    (k : Count.ScalarBound σ.scale F p (fun n => d n)) :
    SB σ p (pocket F d) := by
  refine ⟨hp,?_⟩
  simpa [pocket]

lemma SB.den {d : ℕ → ℕ} (h : SB σ p (pocket F d)) (k : ∀ n, 0 < d n) :
    Den σ (pocket F d) :=
  ⟨h.tag fun _ => isIntegral_natCast (R := ℤ) _, fun n => ⟨_,k n,rfl⟩⟩

lemma integral_coe (x : F) : IsIntegral ℤ (x : Qbar) ↔ IsIntegral ℤ x :=
  isIntegral_algHom_iff (F.toIntermediateField.val.restrictScalars ℤ) Subtype.val_injective

private lemma clear_pocket {d : ℕ → ℕ} (hd : MB σ p (times r (pocket F d) * M))
    (hi : ∀ᶠ n in σ.scale.f, ∀ ij : Fin (r.dim n) × Fin (r.dim n),
      IsIntegral ℤ ((d n : Qbar) * widen M n ij.1 ij.2)) :
    Eligible σ (times r (pocket F d) * M) := by
  apply hd.eligible
  exact hi.mono fun n hn i j => (integral_coe _).mp (by
    simpa [times_mul_apply,pocket,widen] using hn (i,j))

lemma MB.paid (h : MB σ p M) : Paid σ M := by
  obtain ⟨w,d,hd,sb,_,hi⟩ := Count.Bound.clear_large h.bound h.valid
  have hb := sb_pocket (σ := σ) (.smul .H w) sb
  exact ⟨pocket F d,hb.den hd,clear_pocket ((hb.times r).mul h) hi⟩

lemma MB.small {w : ℝ} (h : MB σ (w • Pole.H) M) :
    ∃ a, SB σ 0 a ∧ Den σ a ∧ Eligible σ (times r a * M) := by
  obtain ⟨d,hd,_,sb,_,hi⟩ := Count.Bound.clear_small h.bound
  have hb := sb_pocket (σ := σ) .zero sb
  exact ⟨pocket F d,hb,hb.den hd,clear_pocket ((hb.times r).mul h) hi⟩

structure Balanced (σ : Speed) (p : Pole) (a b : ℕ → F) : Prop where
  fore : SB σ p a
  back : SB σ (-p) b
  cancel : a * b = 1

lemma exists_balanced (σ : Speed) (hp : p.Valid F) (w : p.width = 0) :
    ∃ a b : ℕ → F, Balanced σ p a b ∧
      ∀ t : ℝ, p ≤ t • Pole.H → Tag σ a := by
  have h := Count.balance_spec hp w
  let a (n) : F := ⟨Count.balance F p (n+1),h.mem _⟩
  have sb : SB σ p a := ⟨hp,h.scalarBound σ.scale⟩
  refine ⟨a,a⁻¹,⟨sb,⟨hp.neg,?_⟩,?_⟩,fun t ht =>
    sb.tag fun _ => (integral_coe _).mp (h.integral ht _)⟩
  · exact h.scalarBound_inv σ.scale
  · funext n
    exact mul_inv_cancel₀ (fun e => h.nonzero _ (congrArg Subtype.val e))

lemma Balanced.rent_cancel (i : Input A F) (h : Balanced i.speed p a b) (r : Rate) :
    i.rent (times r b) ≫ i.rent (times r a) = 𝟙 _ ∧
    i.rent (times r a) ≫ i.rent (times r b) = 𝟙 _ := by
  rw [← i.rent_mul (h.fore.times r).paid (h.back.times r).paid,
    ← i.rent_mul (h.back.times r).paid (h.fore.times r).paid,
    ← map_mul,← map_mul,mul_comm b,h.cancel,map_one,i.rent_one]
  exact ⟨rfl,rfl⟩

private lemma sb_narrow {x : ℕ → Unit → Qbar}
    (hp : p.Valid F) (h : Count.Bound σ.scale F p x) :
    SB σ p (fun n => Count.toLevel F (x n ())) := by
  refine ⟨hp,h.congr (h.mem.mono ?_)⟩
  intro n hn; funext u
  exact (Count.coe_toLevel F (hn u)).symm

lemma split_one (σ : Speed) (hp : p.Valid F) (hq : q.Valid F)
    (le : 0 ≤ p ⊔ q) (w : 0 ≤ (p ⊓ q).width) :
    ∃ a b : ℕ → F, SB σ p a ∧ SB σ q b ∧ a + b = 1 := by
  have h : Count.Bound σ.scale (I := fun _ => Unit) F (p ⊔ q) 1 :=
    Count.Bound.one.mono le
  obtain ⟨x,y,hx,hy,e⟩ := h.split_sup hp hq w
  refine ⟨_,_,sb_narrow hp hx,sb_narrow hq hy,?_⟩
  funext n
  rw [Pi.add_apply, ← map_add, show x n () + y n () = 1 from congrFun (congrFun e n) ()]
  exact Count.toLevel_coe F 1

lemma widen_narrow {M : Box r} (h : Count.MatBound σ.scale F p M) :
    ∀ᶠ n in σ.u.toFilter, widen (narrow F M) n = M n := by
  refine h.mem.mono ?_
  intro n hn
  ext i j; exact Count.coe_toLevel F (hn (i,j))

lemma mb_narrow {M : Box r} (σ : Speed) (h : Budget F p M) (hp : p.Valid F) :
    MB σ p (narrow F M) :=
  ⟨hp,(h σ).congr ((widen_narrow (h σ)).mono fun _ e => e.symm)⟩

lemma Allowed.widen_narrow {M : Box r} (h : Allowed F M) (σ : Speed) :
    ∀ᶠ n in σ.u.toFilter, widen (narrow F M) n = M n :=
  let ⟨_,_,k⟩ := h; Mat.widen_narrow (k σ)

lemma Allowed.paid {M : Box r} (h : Allowed F M) (σ : Speed) : Paid σ (narrow F M) :=
  let ⟨_,hp,k⟩ := h; (mb_narrow σ k hp).paid

namespace Input

variable (i : Input A F)

/-- Desired cost test at this Speed. -/
def CostLaw (d : Pole → Depth A) : Prop :=
  ∀ {p q}, Effective F p → Effective F q → ∀ {r} {M : Family F r},
    MB i.speed (p-q) M → Carries (d p) (d q) (i.rent M)

theorem action_of_costLaw {d : Pole → Depth A} (h : i.CostLaw d) (r : Rate) :
    Nonempty (Action d F r) :=
  ⟨{ obj := i.obj r
     rank := i.rank r
     act M := i.rent (narrow F M)
     one := by
       rw [← i.rent_one]
       apply i.rent_congr (Allowed.one.paid _)
       filter_upwards [(Allowed.one (F := F) (r := r)).widen_narrow i.speed] with n hn
       exact widen_inj (by rw [hn,widen_one])
     zero := by
       rw [← i.rent_zero]
       congr 1
       ext n i j
       simp [narrow]
     congr h eq := i.rent_congr (h.paid _) (by
       filter_upwards [eq.filter_mono i.speed.cofinal] with n e
       simp [narrow,e])
     add h k := by
       rw [← i.rent_add (h.paid _) (k.paid _)]
       congr 1
       ext n i j
       simp [narrow]
     mul h k := by
       rw [← i.rent_mul (h.paid _) (k.paid _)]
       apply i.rent_congr ((h.mul k).paid _)
       filter_upwards [(h.mul k).widen_narrow i.speed,
         h.widen_narrow i.speed,k.widen_narrow i.speed] with n en hn kn
       exact widen_inj (by rw [widen_mul,en,Pi.mul_apply,Pi.mul_apply,hn,kn])
     carries hp hq b := h hp hq (mb_narrow _ b (hp.valid.sub hq.valid)) }⟩

end Input

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
