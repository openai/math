module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Good

/-! # Maps rationally zero/invertible; stability under good pushforward -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic

open CategoryTheory Function

variable {ℓ : ℕ} {S : Site} {X Y : Spc} [Fact ℓ.Prime]
variable {A B C : Adic ℓ S X} {f g : A.Hom B}

def QZero (A : Adic ℓ S X) := ∀ p, Subsingleton (A.pt p).Q

def Hom.QIso (f : A.Hom B) := ∀ p, Function.Bijective (f.pt p).Q

structure GoodPush (ℓ : ℕ) [Fact ℓ.Prime] (S : Site) (u : X ⟶ Y) : Prop where
  good : ∀ ⦃A : Adic ℓ S X⦄, A.Good → ∀ i, (A.image u i).Good
  zero : ∀ ⦃A : Adic ℓ S X⦄, A.Good → A.QZero → ∀ i, (A.image u i).QZero

lemma Exact.Q {g : B.Hom C} (e : Exact f g) (a : A.Good) (p) :
    Function.Exact (f.pt p).Q (g.pt p).Q :=
  (e.at_pt p).Q (a.finite p)

lemma Hom.Injective.Q (i : f.Injective) (p) : Function.Injective (f.pt p).Q :=
  Tower.Hom.Injective.Q (fun n => i n p)

lemma Hom.Surjective.Q (j : f.Surjective) (a : A.Good) (p) : Function.Surjective (f.pt p).Q :=
  Tower.Hom.Surjective.Q (fun n => j n p) (a.finite p)

lemma Hom.Bijective.Q (h : f.Bijective) : f.QIso :=
  fun p => Tower.Hom.Bijective.Q (fun n => h n p)

lemma Hom.comp_pt_Q (g : B.Hom C) (f : A.Hom B) (p) :
    ((g.comp f).pt p).Q = (g.pt p).Q.comp (f.pt p).Q :=
  Tower.Hom.comp_Q (g.pt p) (f.pt p)

lemma Hom.QIso.comp {g : B.Hom C} (j : g.QIso) (i : f.QIso) : (g.comp f).QIso := by
  intro p
  rw [comp_pt_Q]
  exact (j p).comp (i p)

lemma Exact.QZero {g : B.Hom C} (e : Exact f g) (a : A.Good) (h : A.QZero) (k : C.QZero) :
    B.QZero := by
  intro p
  constructor
  intro x y
  rw [← sub_eq_zero]
  obtain ⟨z,t⟩ := (e.Q a p (x-y)).mp ((k p).allEq ..)
  rw [← t, (h p).allEq z 0,map_zero]

lemma Exact.inj_Q {g : B.Hom C} (e : Exact f g) (a : A.Good) (h : A.QZero) (p) :
    Injective (g.pt p).Q := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := (e.Q a p x).mp hx
  rw [(h p).allEq z 0,map_zero]

lemma Exact.surj_Q {g : B.Hom C} (e : Exact f g) (a : A.Good) (k : C.QZero) (p) :
    Surjective (f.pt p).Q :=
  fun x => (e.Q a p x).mp ((k p).allEq ..)

lemma injective_Q_iff (a : A.Good) (b : B.Good) (f : A.Hom B) :
    (∀ p, Injective (f.pt p).Q) ↔ f.ker.obj.QZero := by
  constructor
  · intro i p
    constructor
    intro x y
    apply f.ker.injective.Q p
    apply i p
    have e := f.exact_ker.Q (a.ker b f) p
    exact ((e _).mpr ⟨_,rfl⟩).trans ((e _).mpr ⟨_,rfl⟩).symm
  · exact f.exact_ker.inj_Q (a.ker b f)

lemma surjective_Q_iff (a : A.Good) (b : B.Good) (f : A.Hom B) :
    (∀ p, Surjective (f.pt p).Q) ↔ f.range.quot.QZero := by
  constructor
  · intro j p
    constructor
    intro x y
    rw [← sub_eq_zero]
    obtain ⟨z,t⟩ := f.range.surjective.Q b p (x-y)
    exact t.symm.trans ((f.exact_quot.Q a p z).mpr (j p z))
  · exact f.exact_quot.surj_Q a

lemma zero_Q_iff (a : A.Good) (f : A.Hom B) :
    (∀ p, (f.pt p).Q = 0) ↔ f.range.obj.QZero := by
  have w p x : (f.range.ι.pt p).Q ((f.factor.pt p).Q x) = (f.pt p).Q x := by
    rw [← LinearMap.comp_apply, ← Hom.comp_pt_Q,f.comp_factor]
  constructor
  · intro h p
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := f.factor_surjective.Q a p x
    obtain ⟨y,rfl⟩ := f.factor_surjective.Q a p y
    apply f.range.injective.Q p
    rw [w,w,h]
    rfl
  · intro h p
    apply LinearMap.ext
    intro x
    rw [← w, (h p).allEq ((f.factor.pt p).Q x) 0,map_zero,LinearMap.zero_apply]

namespace GoodPush

variable {u : X ⟶ Y} (t : GoodPush ℓ S u)
include t

lemma iso_left {g : B.Hom C} (s : SES f g) (a : A.Good) (c : C.Good) (z : C.QZero) (i) :
    (f.image u i).QIso := by
  intro p
  refine ⟨?_,(s.image_exact_middle u i).surj_Q (t.good a _) (t.zero c z _) p⟩
  cases i with
  | zero => exact (s.image_injective u).Q p
  | succ i => exact (s.image_exact_left u i).inj_Q (t.good c _) (t.zero c z _) p

lemma iso_right {g : B.Hom C} (s : SES f g) (a : A.Good) (b : B.Good) (z : A.QZero) (i) :
    (g.image u i).QIso :=
  fun p => ⟨(s.image_exact_middle u i).inj_Q (t.good a _) (t.zero a z _) p,
    (s.image_exact_right u i).surj_Q (t.good b _) (t.zero a z _) p⟩

lemma iso (a : A.Good) (b : B.Good) (h : f.QIso) (i) : (f.image u i).QIso := by
  rw [← f.comp_factor,Hom.comp_image]
  exact (t.iso_left f.range.ses (a.range b _) (a.coker b _)
    ((surjective_Q_iff a b f).mp fun p => (h p).2) i).comp
      (t.iso_right f.ses_factor (a.ker b _) a ((injective_Q_iff a b f).mp fun p => (h p).1) i)

lemma map_zero_Q (a : A.Good) (b : B.Good) (h : ∀ p, (f.pt p).Q = 0) (i q) :
    ((f.image u i).pt q).Q = 0 := by
  have z := t.zero (a.range b f) ((zero_Q_iff a f).mp h) i q
  rw [← f.comp_factor, Hom.comp_image, Hom.comp_pt_Q]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,z.allEq (((f.factor.image u i).pt q).Q x) 0,map_zero,LinearMap.zero_apply]

end GoodPush

def ptQ (A B : Adic ℓ S X) (p) :
    A.Hom B →+ ((A.pt p).Q →ₗ[ℚ_[ℓ]] (B.pt p).Q) :=
  .mk' (fun f => (f.pt p).Q) (fun f g => Tower.Hom.add_Q (f.pt p) (g.pt p))

def imageAdd (A B : Adic ℓ S X) (u : X ⟶ Y) (i) :
    A.Hom B →+ (A.image u i).Hom (B.image u i) :=
  .mk' (fun f => f.image u i) (fun f g => Hom.add_image u f g i)

lemma GoodPush.map_eq_Q {u : X ⟶ Y} (t : GoodPush ℓ S u)
    (a : A.Good) (b : B.Good) (h : ∀ p, (f.pt p).Q = (g.pt p).Q) (i q) :
    ((f.image u i).pt q).Q = ((g.image u i).pt q).Q := by
  change ptQ _ _ q (imageAdd A B u i f) = ptQ _ _ q (imageAdd A B u i g)
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact t.map_zero_Q a b (f := f - g) (fun p =>
    (map_sub (ptQ A B p) f g).trans (sub_eq_zero.mpr (h p))) i q

lemma goodPush_of (u : X ⟶ Y)
    (d : ∀ ⦃A : Adic ℓ S X⦄, A.Good → ∀ q, A.PushData u q)
    (c : ∀ ⦃A : Adic ℓ S X⦄, A.Good → ∀ i, Sh.Controlled ℓ (A.image u i).obj) :
    GoodPush ℓ S u where
  good _ a i := ⟨c a i,fun q => (d a q).images i,fun q =>
    (d a q).fg_image _ rfl (d (a.ker a _) q) (d (a.range a _) q) (d (a.coker a _) q) i⟩
  zero _ a z i q := (d a q).zero_image z i

lemma Ladder.zero {row : ℕ → ℕ → Adic ℓ S X} {total : ℕ → Adic ℓ S X} (t : Ladder row total)
    (h : ∀ i j, (row i j).Good) (n)
    (z : ∀ i j, i+j=n → (row i j).QZero) :
    (total n).QZero :=
  t.diagonal_in five_good h n QZero (fun _ _ _ _ _ e a _ _ => e.QZero a) z

lemma GoodPush.comp {Z : Spc} {u : X ⟶ Y} {v : Y ⟶ Z}
    (s : GoodPush ℓ S u) (t : GoodPush ℓ S v) :
    GoodPush ℓ S (u ≫ v) where
  good {A} a i := by
    obtain ⟨r⟩ := A.exists_ladder u v
    exact r.five_total five_good (fun _ => t.good (s.good a _)) i
  zero {A} a z i := by
    obtain ⟨r⟩ := A.exists_ladder u v
    exact r.zero (fun _ => t.good (s.good a _)) i (fun _ _ _ =>
      t.zero (s.good a _) (s.zero a z _) _)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic
