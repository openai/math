module

public import OAI.GroupTheory.Langlands.GC.Cx.Chi
public import OAI.GroupTheory.Langlands.GC.Four
public import OAI.GroupTheory.Langlands.GC.DM
public import OAI.GroupTheory.Langlands.GC.Kills
public import OAI.GroupTheory.Langlands.GC.GMod.Hom.Inverse
public import OAI.GroupTheory.Langlands.GC.Cx.ExactPair
public import OAI.GroupTheory.Langlands.GC.GMod.SES
public import OAI.GroupTheory.Langlands.GC.GMod.Pair.CompactCup
public import OAI.GroupTheory.Langlands.GC.Inflation
public import OAI.GroupTheory.Langlands.GC.Cover
public import OAI.GroupTheory.Langlands.GC.Stable

/-!
# Devissage for low-degree duality

Formalize the bit of duality needed for devissage through H¹. Pair ordinary
cohomology H with a second theory C (ordinary or compact-support) in total
degree `2+k`, where `k` is zero or one respectively.

The property we propagate is a pair of injections:
* H²(A) → dual Cᵏ(B)
* Cᵏ⁺¹(B) → dual H¹(A)
whenever B is the dual of A. For a short exact sequence, these injections
chase the connecting homomorphisms against each other via a paired four
lemma. This also controls an Euler discrepancy through degree one.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.GroupTheory.Langlands.GC

variable {G : Type} [Group G] [TopologicalSpace G] {D : GMod G} {p : ℕ}

theorem DM.kills (X : DM p D) {n} (h : Kills n X.A) : Kills n X.B :=
  fun _ ↦ X.dual.right _ (fun x ↦ by
    rw [map_nsmul, ← AddMonoidHom.smul_apply, ← map_nsmul, h, AddMonoidHom.map_one₂])

variable [Fact p.Prime] in
theorem GMod.FiniteP.card_H {A : GMod G} (h : A.FiniteP p) (i) [Finite (A.H i)] :
    Nat.card (A.H i) = p ^ len p (A.H i) :=
  card_eq_len p (let ⟨n,h⟩ := h.killed; ⟨n, Kills.H h i⟩)

/-- Setting to test low-degree duality. -/
structure Test (p : ℕ) (D : GMod G) where
  C : GMod G → Cx
  map {A B : GMod G} : GMod.Hom A B → Cx.Hom (C A) (C B)
  ses {A B E : GMod G} [DiscreteTopology B] [DiscreteTopology E]
    (f : GMod.Hom A B) (g : GMod.Hom B E) :
    SES f.f g.f → Cx.Exact (map f) (map g)
  retract {A B} (f : GMod.Hom A B) (g : GMod.Hom B A) :
    Function.LeftInverse g.f f.f → ∀ i, Function.LeftInverse ((map g).h i) ((map f).h i)
  kills {A : GMod G} {n} : Kills n A → ∀ i, Kills n ((C A).H i)
  pair (X : DM p D) : Cx.Pair X.A.cx (C X.B) (C D)
  adj (X Y : DM p D) (f : GMod.Hom X.A Y.A) :
    Cx.Adj (pair X) (pair Y) f.map (map (X.adjoint Y f))
  k : ℕ
  le : k ≤ 1
  trace : (C D).H (2+k) →+ QZ

namespace Test

variable (T : Test p D) (X Y Z : DM p D)

abbrev first := post T.trace ((T.pair X).cup (show 2+T.k=_ from rfl))
abbrev second := post T.trace ((T.pair X).cup (show 1+(T.k+1)=2+T.k by omega))

structure Quality : Prop where
  hA : X.A.cx.FiniteLow
  hB : (T.C X.B).FiniteLow
  first : SeparatesLeft (T.first X)
  second : SeparatesRight (T.second X)

/-- Euler discrepancy, with weight w. -/
def defect (w : ℤ) : ℤ :=
  X.A.cx.chi p 1 - (T.C X.B).chi p T.k - w * len p X.A

theorem first_ad (f : GMod.Hom X.A Y.A) :
    AD (T.first X) (T.first Y) (f.H 2) ((T.map (X.adjoint Y f)).h _) :=
  fun _ _ ↦ congrArg T.trace (Cx.Adj.cup (T.adj X Y f) _ _ _)

theorem second_ad (f : GMod.Hom X.A Y.A) :
    AD (T.second X) (T.second Y) (f.H 1) ((T.map (X.adjoint Y f)).h _) :=
  fun _ _ ↦ congrArg T.trace (Cx.Adj.cup (T.adj X Y f) _ _ _)

theorem quality_zero [Subsingleton X.A] : T.Quality X := by
  have h : Kills 1 X.A := .of_subsingleton
  have a i := (h.H i).subsingleton
  have b i := (T.kills (X.kills h) i).subsingleton
  exact ⟨Cx.finiteLow_of (fun _ _ ↦ inferInstance), Cx.finiteLow_of (fun _ _ ↦ inferInstance),
    fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

variable (f : GMod.Hom X.A Y.A) (g : GMod.Hom Y.A Z.A)

theorem quality_retract (r : GMod.Hom Y.A X.A) (h : Function.LeftInverse r.f f.f)
    (q : T.Quality Y) : T.Quality X :=
  let u i := (f.retract_H r h i).injective
  let v i := (T.retract _ _ (X.adjoint_retract Y f r h) i).injective
  ⟨q.hA.inj u, q.hB.inj v,
    (T.first_ad X Y f).inj q.first (u 2),
    (T.second_ad Y X r).flip.inj q.second.flip (v _)⟩

theorem quality_iso (h : Function.Bijective f.f) (q : T.Quality Y) : T.Quality X :=
  let ⟨r,hr,_⟩ := f.exists_inv h
  T.quality_retract X Y f r hr q

theorem defect_iso (h : Function.Bijective f.f) (w : ℤ) :
    T.defect X w = T.defect Y w := by
  obtain ⟨r,hr,hr'⟩ := f.exists_inv h
  unfold defect
  rw [len_eq p (Nat.card_eq_of_bijective _ h),
    Cx.chi_eq p (fun i ↦ Nat.card_eq_of_bijective _ (f.bijective_H h i))]
  rw [Cx.chi_eq p (A := T.C X.B) (B := T.C Y.B) (fun i ↦ Nat.card_eq_of_bijective _
      ⟨(T.retract _ _ (X.adjoint_retract Y f r hr) i).injective,
       (T.retract _ _ (Y.adjoint_retract X r f hr') i).surjective⟩)]

theorem connect
    (a : Cx.Exact f.map g.map)
    (b : Cx.Exact (T.map (Y.adjoint Z g)) (T.map (X.adjoint Y f))) :
    AD (T.second Z) (T.first X) (a.δ 1) (b.δ T.k) := by
  intro x y
  apply congrArg T.trace
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact a.cup_δ b (T.adj X Y f) (T.adj Y Z g) _ _ _ _

variable [IsTopologicalGroup G]

theorem quality_ses (s : SES f.f g.f)
    (x : T.Quality X) (z : T.Quality Z) :
    T.Quality Y := by
  have a := GMod.exact_map_discrete f g s.inj s.exact s.surj
  have b := T.ses _ _ (X.ses_adjoint Y Z s)
  refine ⟨a.finiteLow x.hA z.hA, b.finiteLow z.hB x.hB, ?_, ?_⟩
  · have := z.hA.one
    exact four (T.connect X Y Z f g a b)
      (T.first_ad X Y f) (T.first_ad Y Z g)
      (a.exact_left 1) (a.exact_mid 2) (b.exact_right _)
      z.second x.first z.first
  · have := x.hB.finite _ (le_trans T.le (by decide))
    exact four (T.connect X Y Z f g a b).flip
      (T.second_ad Y Z g).flip (T.second_ad X Y f).flip
      (b.exact_left _) (b.exact_mid _) (a.exact_right 1)
      x.first.flip z.second.flip x.second.flip

theorem defect_add (s : SES f.f g.f)
    (x : T.Quality X) (z : T.Quality Z) (w : ℤ) :
    T.defect Y w = T.defect X w + T.defect Z w := by
  have a := GMod.exact_map_discrete f g s.inj s.exact s.surj
  have b := T.ses _ _ (X.ses_adjoint Y Z s)
  have := x.hA.two
  have := z.hB.finite _ (Nat.succ_le_succ T.le)
  have d := len_eq p ((T.connect X Y Z f g a b).card x.first z.second)
  have h := a.chi_add p x.hA z.hA 1 (by decide)
  have k := b.chi_add p z.hB x.hB _ (le_trans T.le (by decide))
  rw [defect, defect, defect, s.len_add p, Int.natCast_add, mul_add]
  erw [d] at h
  omega

end Test

end OAI.GroupTheory.Langlands.GC

/-!
## Residual devissage
-/

namespace OAI.GroupTheory.Langlands.GC

variable {G Δ : Type} [Group G] [TopologicalSpace G] [Group Δ]
  {D : GMod G} {p : ℕ} {c : Cover G Δ}

/-- The pairing lands in D[p]. -/
theorem DM.kills_mul (X : DM p D) (k : Kills p X.A) (x y) :
    p • X.e.mul x y = 0 := by
  rw [← AddMonoidHom.smul_apply,← map_nsmul,k,AddMonoidHom.map_one₂]

theorem DM.split (X : DM p D) (d : c.Split (D.tor p)) (k : Kills p X.A)
    (h : c.Split X.A) :
    c.Split X.B := by
  intro g hg y
  refine X.ext_right fun x ↦ ?_
  have := X.e.comm g x y
  rw [h g hg] at this
  rw [this]
  exact congrArg Subtype.val (d g hg ⟨_, X.kills_mul k x y⟩)

variable [IsTopologicalGroup G]

/-- Extension-closed properties of paired modules. -/
theorem residual_induction (P : DM p D → Prop)
    (base : ∀ X : DM p D, Kills p X.A → c.Split X.A → P X)
    (step : ∀ (X Y Z : DM p D) (f : GMod.Hom X.A Y.A) (g : GMod.Hom Y.A Z.A),
      SES f.f g.f → P X → P Z → P Y)
    (Y : DM p D) (h : c.Residual p Y.A) : P Y := by
  obtain ⟨n,k⟩ := Y.hA.killed
  induction n generalizing Y with
  | zero =>
    rw [pow_zero] at k
    have := Kills.subsingleton k
    exact base Y .of_subsingleton (h.split .of_subsingleton)
  | succ n ih =>
    let f := Y.A.times p
    let X := DM.left Y.d _ (f.range.finiteP_sub Y.hA)
    let Z := DM.left Y.d _ (f.range.finiteP_quot Y.hA)
    exact step X Y Z f.range.incl f.range.proj f.range.ses
      (ih X (h.surj f.rangeRestrict f.range_surj) (Y.A.kills_range p k))
      (base Z (Y.A.kills_mod p)
        ((h.surj _ f.range.ses.surj).split (Y.A.kills_mod p)))

namespace Test

variable (T : Test p D) (c)

/-- Core residual base case. -/
def Core : Prop :=
  ∀ X : DM p D, Kills p X.A → c.Split X.A → T.Quality X

/-- Euler residual base case. -/
def Euler (w : ℤ) : Prop :=
  ∀ X : DM p D, Kills p X.A → c.Split X.A → T.defect X w = 0

variable {T c}

theorem Core.quality (b : T.Core c)
    (X : DM p D) (h : c.Residual p X.A) :
    T.Quality X :=
  residual_induction _ b (fun _ _ _ _ _ ↦ T.quality_ses _ _ _ _ _) X h

theorem Core.zero {w} (b : T.Core c) (e : T.Euler c w)
    (X : DM p D) (h : c.Residual p X.A) :
    T.defect X w = 0 :=
  (residual_induction (fun X ↦ T.Quality X ∧ T.defect X w = 0)
    (fun X k s ↦ ⟨b X k s,e X k s⟩)
    (fun X Y Z f g s x z ↦
      ⟨T.quality_ses X Y Z f g s x.1 z.1,
       by rw [T.defect_add X Y Z f g s x.1 z.1, x.2, z.2, zero_add]⟩)
    X h).2

theorem Core.finiteLow (b : T.Core c) (d : Dualizing p D)
    {A : GMod G} (h : A.FiniteP p) (s : c.Residual p A) :
    A.cx.FiniteLow :=
  (b.quality (DM.left d A h) s).hA

end Test

end OAI.GroupTheory.Langlands.GC

/-!
## Both duality settings
-/

namespace OAI.GroupTheory.Langlands.GC

variable {G : Type} [Group G] [TopologicalSpace G]
  (L : Loc G) (A : GMod G) {D : GMod G} (p : ℕ)

variable {A} in
theorem Kills.Hc {n} (h : Kills n A) (i) : Kills n (L.Hc A i) := by
  refine Cx.kills fun _ ↦ Prod.ext (h.C _ _) ?_
  cases i with
  | zero => rfl
  | succ => exact funext fun v ↦ (show Kills n (A.res (L.r v)) from h).C _ _

theorem Loc.surjective_bd (i) (h : Function.Injective (L.locH A (i+1))) :
    Function.Surjective (L.bd A i) :=
  fun x ↦ (L.exact_forget A i x).mp (h (by
    rw [(L.exact_loc A _).apply_apply_eq_zero,map_zero]))

theorem Loc.finiteLow [Finite L.I] (h : A.cx.FiniteLow)
    (k : ∀ v, (A.res (L.r v)).cx.FiniteLow) :
    (L.compact A).FiniteLow := by
  apply Cx.finiteLow_of
  intro i hi
  have := h.finite i hi
  cases i with
  | zero => exact Finite.of_injective _ (L.injective_forget_zero A)
  | succ i =>
    have hv v := (k v).finite i (by omega)
    exact finite_exact (L.exact_forget A i)

variable [IsTopologicalGroup G]

theorem GMod.finite_H_zero [Finite A] : Finite (A.H 0) :=
  Finite.of_injective _ A.h0Equiv.injective

omit [IsTopologicalGroup G] in
theorem Loc.injective_locH_zero [Nonempty L.I] : Function.Injective (L.locH A 0) :=
  fun _ _ h ↦ A.resH_injective_zero (L.r _) (congrFun h (Classical.arbitrary L.I))

omit [IsTopologicalGroup G] in
theorem Loc.subsingleton_Hc_zero [Nonempty L.I] : Subsingleton (L.Hc A 0) :=
  ⟨fun _ _ ↦ L.injective_forget_zero A (L.injective_locH_zero A (by
    rw [(L.exact_loc A 0).apply_apply_eq_zero,(L.exact_loc A 0).apply_apply_eq_zero]))⟩

omit [IsTopologicalGroup G] in
theorem Loc.len_Hc_one [Nonempty L.I] [Finite L.I] [Finite A]
    (h : Function.Injective (L.locH A 1)) :
    len p (L.P A 0) = len p (A.H 0) + len p (L.Hc A 1) :=
  letI _ v := (A.res (L.r v)).finite_H_zero
  SES.len_add p ⟨L.injective_locH_zero A, L.exact_bd A 0, L.surjective_bd A 0 h⟩

namespace Test

abbrev ordinary (inv : D.H 2 →+ QZ) : Test p D where
  C B := B.cx
  map f := f.map
  ses f g s := GMod.exact_map_discrete f g s.inj s.exact s.surj
  retract f g := f.retract_H g
  kills h := h.H
  pair X := X.e.cxPair
  adj X Y f := X.e.mul_adj _ _ _ (fun _ _ ↦ (X.mul_adjoint Y f _ _).symm)
  k := 0
  le := Nat.zero_le 1
  trace := inv

abbrev compact (trace : L.Hc D 3 →+ QZ) : Test p D where
  C := L.compact
  map f := f.mapCompact L
  ses f g s := GMod.exact_mapCompact_discrete L f g s.inj s.exact s.surj
  retract {A} _ f g h i x := by
    change g.Hc L i (f.Hc L i x) = _
    rw [← GMod.Hom.comp_Hc, GMod.Hom.ext (g.comp f) (.id A) h, GMod.Hom.id_Hc]
  kills h := h.Hc L
  pair X := X.e.compactPair L
  adj X Y f := X.e.compact_mul_adj L _ _ _ (fun _ _ ↦ (X.mul_adjoint Y f _ _).symm)
  k := 1
  le := le_rfl
  trace := trace

variable {p} (X : DM p D)
  (inv : D.H 2 →+ QZ) (trace : L.Hc D 3 →+ QZ)

theorem defect_ordinary (w : ℤ) :
    (ordinary p inv).defect X w =
      len p (X.A.H 1) - len p (X.A.H 0) - len p (X.B.H 0) - w * len p X.A := rfl

theorem defect_compact [Nonempty L.I] :
    (compact L p trace).defect X 0 =
      len p (X.A.H 1) - len p (X.A.H 0) - len p (L.Hc X.B 1) := by
  have := L.subsingleton_Hc_zero X.B
  rw [defect, zero_mul, sub_zero]
  change _ - (len p (L.Hc X.B 1) - (len p (L.Hc X.B 0) : ℤ)) = _
  rw [len_unique p (L.Hc X.B 0), Int.natCast_zero, sub_zero]
  rfl

variable {L X inv trace}

theorem Quality.nondegenerate (h : (ordinary p inv).Quality X)
    (k : (ordinary p inv).Quality X.flip) :
    Nondegenerate ((ordinary p inv).second X) :=
  letI := h.hA.one
  letI := k.hA.one
  (h.second.flip.nondegenerate_of_card k.second.card_le).flip

variable [Fact p.Prime]

theorem Quality.ordinary_card (h : (ordinary p inv).Quality X)
    {n : ℕ} (d : (ordinary p inv).defect X n = 0) :
    Nat.card (X.A.H 1) = Nat.card (X.A.H 0) * Nat.card (X.B.H 0) * Nat.card X.A ^ n := by
  rw [defect_ordinary, ← Int.natCast_mul, Nat.mul_comm] at d
  have := h.hA.one
  have := h.hA.zero
  have := h.hB.zero
  rw [X.hA.card_H 1, X.hA.card_H 0, X.hB.card_H 0,
    card_eq_len p X.hA.killed, ← pow_mul, ← pow_add, ← pow_add]
  exact congrArg _ (by omega)

theorem Quality.compact_card [Nonempty L.I] (h : (compact L p trace).Quality X)
    (d : (compact L p trace).defect X 0 = 0) :
    Nat.card (X.A.H 1) = Nat.card (X.A.H 0) * Nat.card (L.Hc X.B 1) := by
  rw [defect_compact] at d
  have := h.hA.one
  have := h.hA.zero
  have := h.hB.one
  obtain ⟨n,hk⟩ := X.hB.killed
  rw [X.hA.card_H 1, X.hA.card_H 0, card_eq_len p ⟨n,Kills.Hc L hk 1⟩, ← pow_add]
  exact congrArg _ (by omega)

end Test

end OAI.GroupTheory.Langlands.GC
