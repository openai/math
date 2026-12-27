module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Hypotheses
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PMor.Absorb
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Brutal


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Telescope

open SharedCat _root_.CochainComplex CochainComplex CochainComplex.HomComplex

variable {C : Type*} [Category* C] [Preadditive C]
variable {k n : ℤ} {X Y : CochainComplex C ℤ}

/-- `k`: range of partial maps. `n`: sparse starting here. -/
public structure Series (m : Meter C) (n k : ℤ) (X Y : CochainComplex C ℤ) where
  D : ℕ → ℝ
  rate : ∃ d Δ : ℝ, 0 ≤ d ∧ 0 < Δ ∧ D = fun j : ℕ => d + Δ * j
  f : ℕ → PMor k X Y
  g : ∀ a b : ℤ, a + -1 = b → ℕ → (X.X a ⟶ Y.X b)
  eqn (a b c : ℤ) (p : a + -1 = b) (q : c + -1 = a) (ha : a ≤ k) (j : ℕ) :
    g _ _ p j ≫ Y.d _ a + X.d a _ ≫ g _ _ q j = (f j).f a - (f (j+1)).f a
  high (a : ℤ) (ha : n ≤ a) : m.Sparse D id (fun j => (f j).f a)
  high_g (a b p) (ha : n ≤ a) : m.Sparse D id (g a b p)

section Telescope

variable [FDel C] {m : Meter C} (T : Summation m)

private lemma summing {u v : C} {f g : ℕ → (u ⟶ v)} {w}
    (h : T.sums f w) (e : ∀ j, f j = g j) : T.sums g w :=
  (funext e) ▸ h

private lemma telescope {a b : ℤ}
    {f : ℕ → (X.X k ⟶ Y.X k)} {v} (hf : T.sums f v)
    {g : ℕ → (X.X k ⟶ Y.X a)} {l} (hg : T.sums g l)
    {h : ℕ → (X.X b ⟶ Y.X k)} {r} (hh : T.sums h r)
    (eq : ∀ j, g j ≫ Y.d _ k + X.d k _ ≫ h j = f j - f (j+1)) :
    l ≫ Y.d _ k + X.d k _ ≫ r = f 0 := by
  have a := T.sub hf (T.tail hf)
  rw [sub_sub_cancel] at a
  exact T.unique (summing T (T.add (T.post _ hg) (T.pre _ hh)) eq) a

end Telescope

namespace Series

variable {m : Meter C} (S : Series m n k X Y)
variable (P : PMor k X X)

private def weight (i : ℤ) (j : ℕ) : X.X i ⟶ X.X i :=
  let p : End (X.X i) := P.f i
  (p ^ j : End (X.X i))

private lemma weight_zero (i) : weight P i 0 = 𝟙 _ := rfl

private lemma weight_succ (i j) : weight P i (j+1) = weight P i j ≫ P.f i :=
  pow_succ' (M := End (X.X i)) _ _

@[reassoc]
private lemma d_weight (a b j) (ha : a ≤ k) :
    X.d a b ≫ weight P b j = weight P a j ≫ X.d a b := by
  induction j with
  | zero => simp [weight_zero]
  | succ j ih =>
    rw [weight_succ,← Category.assoc, ih, Category.assoc,
      ← P.comm _ _ ha,weight_succ,Category.assoc]

open Preadditive

-- Pieces of a telescope with outer power stripped off.
private lemma eqn_aux (a b c : ℤ) (p : a + -1 = b) (q : c + -1 = a) (ha : a ≤ k) (j)
    (l : X.X a ⟶ X.X b) (r : X.X c ⟶ X.X a)
    (h : l ≫ X.d _ a + X.d a _ ≫ r = P.f a - (P.comp P).f a) :
    (l ≫ (S.f j).f b + (P.comp P).f a ≫ S.g _ _ p j) ≫ Y.d _ a +
      X.d a _ ≫ (r ≫ (S.f j).f a + (P.comp P).f c ≫ S.g _ _ q j) =
    P.f a ≫ (S.f j).f a - (P.comp P).f a ≫ (S.f (j+1)).f a := by
  rw [add_comp, comp_add, add_add_add_comm]
  rw [Category.assoc, (S.f j).comm _ _ (by omega),
    ← Category.assoc, ← Category.assoc (X.d ..), ← add_comp, h]
  rw [← Category.assoc (X.d ..), ← (P.comp P).comm _ _ ha,
    Category.assoc,Category.assoc, ← comp_add, S.eqn _ _ _ p q ha, sub_comp, comp_sub]
  abel

variable [FDel C] (T : Summation m)

private lemma null {d Δ : ℝ} (hd : 0 ≤ d) (hΔ : 0 < Δ)
    (eq : S.D = fun j : ℕ => d + Δ * j)
    (hp : P.Delayed (T.cost Δ))
    (idem : P.classOf ≫ P.classOf = P.classOf) :
    ∃ H : Cochain X Y (-1),
      ∀ a, n < a → a ≤ k →
        (δ (-1) 0 H).v a a (add_zero _) = (P.comp (S.f 0)).f a := by
  obtain ⟨i⟩ := (P.class_eq_iff (P.comp P)).mp idem.symm
  have sum {u v : C} {f : ℕ → (u ⟶ v)} {a} (g : X.X a ⟶ u)
      (hf : m.Sparse S.D id f) : ∃ L, T.sums (fun j => weight P a j ≫ g ≫ f j) L :=
    T.sparse hd hΔ (hp a) g (eq ▸ hf)
  have left (a b : ℤ) (p : a + -1 = b) :
      ∃ L, n < a → T.sums (fun j =>
        weight P a j ≫ i.h.v _ _ p ≫ (S.f j).f b +
        weight P a j ≫ (P.comp P).f a ≫ S.g _ _ p j) L := by
    by_cases ha : n < a
    · obtain ⟨_,l⟩ := sum (i.h.v _ _ p) (S.high b (by omega))
      obtain ⟨_,r⟩ := sum ((P.comp P).f a) (S.high_g a b p ha.le)
      exact ⟨_, fun _ => T.add l r⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose H hH using left
  refine ⟨.mk H, fun a ha hk => ?_⟩
  obtain ⟨_,x⟩ := sum (P.f a) (S.high a ha.le)
  rw [δ_v _ _ (by decide) _ _ _ _ _ _ rfl rfl, Int.negOnePow_zero, one_smul]
  have q : a + 1 + -1 = a := by omega
  refine (telescope T x (hH _ _ rfl ha) (hH _ _ q (by omega)) ?_).trans ?_
  · intro j
    rw [← comp_add,Category.assoc,← comp_add,d_weight_assoc _ _ _ _ hk,
      ← comp_add,S.eqn_aux P _ _ _ rfl q hk j _ _ (i.comm _ _ _ _ q hk),
      comp_sub,PMor.comp_f,weight_succ,Category.assoc,Category.assoc]
  rw [weight_zero,Category.id_comp, PMor.comp_f]

end Series

variable [HasZeroObject C]

private lemma cut (hk : n < k) (F : PMor k X Y)
    (H : Cochain X Y (-1)) (null : ∀ a, n < a → a ≤ k →
      (δ (-1) 0 H).v a a (add_zero _) = F.f a) :
    ∃ f' : X.brutalLT (n+1) ⟶ Y,
      (HPartial.of k).map (X.πBrutalLT _ ≫ f') = F.classOf := by
  let G := F - PMor.mk (δ (-1) 0 H) (EqLE.of_eq (δ_δ ..))
  let f (a) := X.bin (· < n+1) a ≫ G.f a
  let q := X.πBrutalLT (n+1)
  -- We only need equality through input degree k.
  have qf (a) (ha : a ≤ k) : q.f a ≫ f a = G.f a := by
    unfold q f
    by_cases h : a < n+1
    · rw [πBrutalLT_f,← Category.assoc, bout_bin _ (· < n+1) _ h,Category.id_comp]
    · have z : G.f a = 0 := by
        rw [PMor.sub_f]; exact sub_eq_zero.mpr (null a (by omega) ha).symm
      simp [z]
  have comm (a b : ℤ) (e : a + 1 = b) :
      f a ≫ Y.d a b = (X.brutalLT (n+1)).d a b ≫ f b := by
    by_cases h : a < n+1
    · rw [← cancel_epi (q.f a), ← Category.assoc, qf a (by omega),
        G.comm _ _ (by omega), q.comm_assoc, qf b (by omega)]
    · exact (X.isZero_brutal (· < n+1) a h).eq_of_src _ _
  let f' : X.brutalLT (n+1) ⟶ Y := ⟨f,comm⟩
  refine ⟨f', ?_⟩
  refine (PMor.class_eq (g := PMor.ofHom _ (q ≫ f')) (f := F) ⟨H,?_⟩).symm
  intro a b e ha
  obtain rfl : a = b := by omega
  rw [Cochain.sub_v]
  change _ = F.f a - (PMor.ofHom k (q ≫ f')).f a
  rw [PMor.ofHom_f, HomologicalComplex.comp_f]
  change _ = F.f a - q.f a ≫ f a
  rw [qf _ ha, PMor.sub_f, sub_sub_cancel]
  rfl

variable [FDel C] {m : Meter C}

/-- Factor transfer (with projector) through the bounded quotient. -/
public theorem Series.factor (S : Series m n k X Y) (hk : n < k)
    (T : Summation m)
    (e : (HPartial.of k).obj X ⟶ (HPartial.of k).obj X)
    (idem : e ≫ e = e)
    (delay : ∀ a, ∃ P : PMor k X X, P.classOf = e ∧ P.Delayed a) :
    ∃ f' : X.brutalLT (n+1) ⟶ Y,
      (HPartial.of k).map (X.πBrutalLT _ ≫ f') = e ≫ (S.f 0).classOf := by
  obtain ⟨d,Δ,hd,hΔ,eq⟩ := S.rate
  obtain ⟨P,rfl,hp⟩ := delay (T.cost Δ)
  obtain ⟨H,null⟩ := S.null P T hd hΔ eq hp idem
  exact cut hk (P.comp (S.f 0)) H null

end BSD.P3.Telescope

end OAI.NumberTheory.BirchSwinnertonDyer
