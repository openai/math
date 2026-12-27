module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tables
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Finite-pattern approximation of arbitrary factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Filter
open scoped Classical

/-- A representative of a factor. -/
structure Leaf (P K Λ : Type) where
  col : Type
  [ne : Nonempty col]
  L : Layout P col
  a : Matrix Λ col K

attribute [instance] Leaf.ne

namespace Leaf

variable {P Q K Λ Γ : Type} [Field K]

def fac (x : Leaf P K Λ) : Factor P K Λ := Factor.of x.L x.a

theorem exists_leaf {A : Factor P K Λ} {s} (h : A.On s) :
    ∃ x : Leaf P K Λ, x.L.fmt.On s ∧ x.fac = A := by
  obtain ⟨C,L,a,hL,rfl⟩ := h.exists_of
  cases isEmpty_or_nonempty C
  · refine ⟨⟨Unit,.tiny P Unit 0,0⟩,fun p _ _ _ => ?_,?_⟩
    · trivial
    · refine Factor.of_eq.mpr ⟨fun _ _ => False,?_,?_,?_,?_,?_⟩
      · exact fun h => (h rfl).elim
      · exact fun {_ i} => isEmptyElim i
      all_goals exact fun h => h.elim
  · exact ⟨⟨C,L,Matrix.of a⟩,hL,rfl⟩


@[instance_reducible] def map (x : Leaf P K Λ) (f : P → Q) : Leaf Q K Λ :=
  ⟨_, x.L.map f, x.a⟩

@[instance_reducible] def shift (x : Leaf P K Λ) (r : ℝ) : Leaf P K Λ :=
  ⟨_, x.L.shift r, x.a⟩

@[instance_reducible] def scale (x : Leaf P K Λ) (r : ℝ) : Leaf P K Λ :=
  ⟨_, x.L.scale r, x.a⟩

@[instance_reducible] def act [Fintype Λ] (x : Leaf P K Λ) (m : Matrix Γ Λ K) : Leaf P K Γ :=
  ⟨_, x.L, m * x.a⟩

@[instance_reducible] def pull (x : Leaf P K Λ) (f : Γ → Λ) : Leaf P K Γ :=
  ⟨_, x.L, Matrix.of (fun g => x.a (f g))⟩

@[instance_reducible] def prod (x y : Leaf P K Λ) : Leaf P K Λ :=
  ⟨_, x.L.prod y.L, Matrix.of (fun l i => x.a l i.1 * y.a l i.2)⟩

@[instance_reducible] def tensor (x : Leaf P K Λ) (y : Leaf P K Γ) : Leaf P K (Λ × Γ) :=
  (x.pull Prod.fst).prod (y.pull Prod.snd)

@[simp] theorem fac_map (x : Leaf P K Λ) (f : P → Q) :
    (x.map f).fac = Factor.map f x.fac := rfl

@[simp] theorem fac_shift (x : Leaf P K Λ) (r : ℝ) :
    (x.shift r).fac = x.fac * Factor.cash r := by rw [fac,fac,Factor.of_mul_cash]; rfl


@[simp] theorem fac_scale (x : Leaf P K Λ) (r : ℝ) :
    (x.scale r).fac = Factor.scale r x.fac := rfl

@[simp] theorem fac_act [Fintype Λ] (x : Leaf P K Λ) (m : Matrix Γ Λ K) :
    (x.act m).fac = Factor.matmul m x.fac := rfl

@[simp] theorem fac_pull (x : Leaf P K Λ) (f : Γ → Λ) :
    (x.pull f).fac = Factor.pull f x.fac := rfl

@[simp] theorem fac_prod (x y : Leaf P K Λ) :
    (x.prod y).fac = x.fac * y.fac := rfl

@[simp] theorem fac_tensor (x : Leaf P K Λ) (y : Leaf P K Γ) :
    (x.tensor y).fac = Factor.pull Prod.fst x.fac * Factor.pull Prod.snd y.fac := rfl

/-- Same pattern on corresponding tuples of columns. -/
structure Same (x y : Leaf P K Λ) {I : Type} (f : I → x.col) (g : I → y.col) : Prop where
  agrees (p i j) : x.L.fmt.agrees p (f i) (f j) ↔ y.L.fmt.agrees p (g i) (g j)
  score (i) : x.L.score (f i) = y.L.score (g i)
  coeff (l i) : x.a l (f i) = y.a l (g i)

variable {x y : Leaf P K Λ} {I J : Type} {f : I → x.col} {g : I → y.col}

omit [Field K] in
theorem Same.refl (x : Leaf P K Λ) (f : I → x.col) : Same x x f f :=
  ⟨fun _ _ _ => Iff.rfl,fun _ => rfl,fun _ _ => rfl⟩

omit [Field K] in
theorem Same.comp (h : Same x y f g) (u : J → I) :
    Same x y (f ∘ u) (g ∘ u) :=
  ⟨fun _ _ _ => h.agrees .., fun _ => h.score _, fun _ _ => h.coeff ..⟩

omit [Field K] in
theorem Same.map (h : Same x y f g) (u : P → Q) :
    Same (x.map u) (y.map u) f g :=
  ⟨fun _ _ _ => forall₂_congr fun _ _ => h.agrees ..,h.score,h.coeff⟩

omit [Field K] in
theorem Same.shift (h : Same x y f g) (r : ℝ) :
    Same (x.shift r) (y.shift r) f g :=
  ⟨h.agrees,fun i => congrArg (· + r) (h.score i),h.coeff⟩

theorem Same.act [Fintype Λ] (h : Same x y f g) (m : Matrix Γ Λ K) :
    Same (x.act m) (y.act m) f g :=
  ⟨h.agrees,h.score,fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (_ * ·) (h.coeff ..)⟩

omit [Field K] in
theorem Same.pull (h : Same x y f g) (u : Γ → Λ) :
    Same (x.pull u) (y.pull u) f g :=
  ⟨h.agrees,h.score,fun _ _ => h.coeff ..⟩

theorem Same.prod (h : Same x y f g) {x' y' : Leaf P K Λ} {f' : I → x'.col} {g'}
    (k : Same x' y' f' g') :
    Same (x.prod x') (y.prod y') (fun i => (f i, f' i)) (fun i => (g i,g' i)) :=
  ⟨fun _ _ _ => and_congr (h.agrees ..) (k.agrees ..),
   fun _ => congrArg₂ _ (h.score _) (k.score _),
   fun _ _ => congrArg₂ _ (h.coeff ..) (k.coeff ..)⟩


variable {T : Type}

/-- A finite-pattern net approximating a leaf. -/
structure Captures (l : Filter T) (x : Leaf P K Λ) (X : T → Leaf P K Λ) : Prop where
  finite (t) : Finite (X t).col
  fits (t) : ∃ g, Same (X t) x id g
  catches {I : Type} [Finite I] (f : I → x.col) : ∀ᶠ t in l, ∃ g, Same x (X t) f g

namespace Captures

variable {l : Filter T} {X Y : T → Leaf P K Λ}

omit [Field K] in
theorem refl (x : Leaf P K Λ) [Finite x.col] : Captures l x (fun _ => x) :=
  ⟨fun _ => inferInstance, fun _ => ⟨_,.refl _ _⟩,
   fun _ => .of_forall fun _ => ⟨_,.refl _ _⟩⟩

omit [Field K] in
theorem on (h : Captures l x X) {s} (i : x.L.fmt.On s) (t) : (X t).L.fmt.On s := by
  obtain ⟨_,e⟩ := h.fits t
  exact fun p hp a b => (e.agrees p a b).mpr (i _ hp ..)


omit [Field K] in
theorem map (h : Captures l x X) (u : P → Q) :
    Captures l (x.map u) (fun t => (X t).map u) :=
  ⟨h.finite, fun t => (h.fits t).imp fun _ e => e.map u,
   fun f => (h.catches f).mono fun _ p => p.imp fun _ e => e.map u⟩

omit [Field K] in
theorem shift (h : Captures l x X) (u : ℝ) :
    Captures l (x.shift u) (fun t => (X t).shift u) :=
  ⟨h.finite, fun t => (h.fits t).imp fun _ e => e.shift u,
   fun f => (h.catches f).mono fun _ p => p.imp fun _ e => e.shift u⟩

theorem act [Fintype Λ] (h : Captures l x X) (u : Matrix Γ Λ K) :
    Captures l (x.act u) (fun t => (X t).act u) :=
  ⟨h.finite, fun t => (h.fits t).imp fun _ e => e.act u,
   fun f => (h.catches f).mono fun _ p => p.imp fun _ e => e.act u⟩

omit [Field K] in
theorem pull (h : Captures l x X) (u : Γ → Λ) :
    Captures l (x.pull u) (fun t => (X t).pull u) :=
  ⟨h.finite, fun t => (h.fits t).imp fun _ e => e.pull u,
   fun f => (h.catches f).mono fun _ p => p.imp fun _ e => e.pull u⟩

theorem prod (h : Captures l x X) (k : Captures l y Y) :
    Captures l (x.prod y) (fun t => (X t).prod (Y t)) where
  finite t := by
    have hx := h.finite t
    have := k.finite t
    exact inferInstanceAs (Finite ((X t).col × (Y t).col))
  fits t := by
    obtain ⟨_,a⟩ := h.fits t
    obtain ⟨_,b⟩ := k.fits t
    exact ⟨_,(a.comp Prod.fst).prod (b.comp Prod.snd)⟩
  catches f := by
    filter_upwards [h.catches (Prod.fst ∘ f), k.catches (Prod.snd ∘ f)]
    rintro t ⟨_,a⟩ ⟨_,b⟩
    exact ⟨_,a.prod b⟩

theorem tensor (h : Captures l x X) {z : Leaf P K Γ} {Z} (k : Captures l z Z) :
    Captures l (x.tensor z) (fun t => (X t).tensor (Z t)) :=
  (h.pull _).prod (k.pull _)


open Topology

theorem price [Finite Λ] (h : Captures l x X) (p : TF P K) :
    Tendsto (fun t => (X t).fac.price p) l (𝓝 (x.fac.price p)) := by
  simp only [fac, Factor.price_of]
  apply tendsto_order.2
  constructor
  · intro z hz
    simp only [TF.price,lt_iSup_iff] at hz
    obtain ⟨s,F,hs,hz⟩ := hz
    rw [← TF.price_eq_eval] at hz
    filter_upwards [h.catches (fun i : s => (i : x.col))]
    rintro t ⟨g,e⟩
    exact hz.trans_le (p.price_select g (fun p a b hp => (e.agrees p a b).mp hp)
      (fun a => congrArg (∑ᶠ l, · l) (funext fun l => e.coeff l a))
      (fun a _ => (e.score a).le))
  · intro z hz
    refine .of_forall fun t => ?_
    obtain ⟨g,e⟩ := h.fits t
    exact lt_of_le_of_lt (p.price_select g (fun p a b hp => (e.agrees p a b).mp hp)
      (fun a => congrArg (∑ᶠ l, · l) (funext fun l => e.coeff l a))
      (fun a _ => (e.score a).le)) hz

end Captures


/-- Small code for a finite pattern. Labels are coded into ℕ. -/
abbrev Trace (P K : Type) (n : ℕ) :=
  (P → Fin n → Fin n → Prop) × (Fin n → ℝ) × (Fin n → ℕ → K)

abbrev Sample (P K : Type) := Finset (Σ n, Trace P K n)

def net (P K : Type) : Ultrafilter (Sample P K) := Ultrafilter.of atTop

private def trace (x : Leaf P K Λ) (e : Λ ↪ ℕ) {n} (f : Fin n → x.col) :
    Trace P K n :=
  (fun p i j => x.L.fmt.agrees p (f i) (f j), x.L.score ∘ f,
    fun i => Function.extend e (fun l => x.a l (f i)) 0)

private theorem request (x : Leaf P K Λ) (e : Λ ↪ ℕ) (t : Sample P K) :
    ∃ y : Leaf P K Λ, Finite y.col ∧ (∃ g, Same y x id g) ∧
      ∀ {n} (f : Fin n → x.col), (⟨n,trace x e f⟩ : Σ n, Trace P K n) ∈ t →
        ∃ g, Same x y f g := by
  let R := {q : t // ∃ f, trace x e f = q.val.2}
  choose w hw using fun r : R => r.2
  let i := Classical.choice x.ne
  let S := insert i (⋃ r, Set.range (w r))
  have hS : S.Finite := (Set.finite_iUnion fun _ => Set.finite_range _).insert i
  let H := x.L.fmt.hull S

  have : Nonempty H := ⟨⟨i,x.L.fmt.subset_hull S (.inl rfl)⟩⟩
  let y : Leaf P K Λ := ⟨H,x.L.sub (x.L.fmt.rect_hull S), Matrix.of (fun l a => x.a l a)⟩
  refine ⟨y,(x.L.fmt.finite_hull hS).to_subtype,⟨Subtype.val,
    fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩,?_⟩
  intro n f hf
  let r : R := ⟨⟨_,hf⟩,f,rfl⟩
  have he : trace x e f = trace x e (w r) := (hw r).symm
  refine ⟨fun a => ⟨w r a, x.L.fmt.subset_hull S <|
    .inr (Set.mem_iUnion.mpr ⟨r,a,rfl⟩)⟩, ?_,?_,?_⟩
  · exact fun p i j => Iff.of_eq (congrArg (·.1 p i j) he)
  · exact fun i => congrArg (·.2.1 i) he
  · intro l i
    simpa [trace, e.injective.extend_apply] using! congrArg (·.2.2 i (e l)) he


theorem exists_capture [Finite Λ] (x : Leaf P K Λ) :
    ∃ X, Captures (net P K).toFilter x X := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat Λ
  let e : Λ ↪ ℕ := ⟨e,he⟩
  choose X hX hf h using request x e
  refine ⟨X,hX,hf,?_⟩
  intro I _ f
  obtain ⟨n,⟨r⟩⟩ := Finite.exists_equiv_fin I
  apply Ultrafilter.of_le
  filter_upwards [eventually_ge_atTop
    ({⟨n,trace x e (f ∘ r.symm)⟩} : Sample P K)] with t ht
  obtain ⟨_,k⟩ := h t (f ∘ r.symm) (ht <| Finset.mem_singleton_self _)
  simpa [Function.comp_assoc] using Exists.intro _ (k.comp r)


/-- Payment for scores. -/
structure Fund (v : LogVal K) (x : Leaf P K Λ) (r : x.col → K) : Prop where
  sep : x.L.fmt.Sep r
  score (i) : v (r i) = ↑(x.L.score i)

theorem exists_fund (x : Leaf P K Λ) [Finite x.col] (v : LogVal K)
    (issue : ℝ → K) (hi : ∀ c, v (issue c) = ↑c) : ∃ r, Fund v x r := by
  let b := Classical.choice x.ne
  let s := x.L.fmt.finite_support.toFinset
  let w (p) (i) := -x.L.score b + x.L.score (x.L.fmt.mix {p} i b)
  refine ⟨fun i => issue (x.L.score b) * ∏ p ∈ s, issue (w p i),
    (.mul (.const _) (.prod (fun p _ => Format.Local.sep (p:=p) ?_))),?_⟩
  · intro i j e
    unfold w
    exact congrArg (fun k => issue (-_ + x.L.score k)) (x.L.fmt.local_shot _ _ e)
  · intro i
    conv_rhs =>
      rw [x.L.sep.factor b s i (fun p hp => x.L.fmt.on_support _ (by simpa [s] using hp) ..)]
    rw [v.map_mul,hi,WithBot.coe_add]
    congr 1
    change _ = (↑(∑ p ∈ s, w p i) : WithBot ℝ)
    generalize s = t
    induction t using Finset.induction_on with
    | empty => simp
    | insert p t hp ih => rw [Finset.prod_insert hp,v.map_mul,hi,ih,Finset.sum_insert hp,← WithBot.coe_add]


variable {v : LogVal K} {r : x.col → K}

theorem Fund.map (h : Fund v x r) (f : P → Q) : Fund v (x.map f) r :=
  ⟨h.sep.map f,h.score⟩

theorem Fund.shift (h : Fund v x r) {c : ℝ} {k} (hk : v k = ↑c) :
    Fund v (x.shift c) (fun i => r i * k) :=
  ⟨h.sep.mul (.const k), fun i => by rw [v.map_mul,h.score,hk,← WithBot.coe_add]; rfl⟩

theorem Fund.act [Fintype Λ] (h : Fund v x r) (m : Matrix Γ Λ K) : Fund v (x.act m) r :=
  ⟨h.sep,h.score⟩

theorem Fund.pull (h : Fund v x r) (f : Γ → Λ) : Fund v (x.pull f) r :=
  ⟨h.sep,h.score⟩

theorem Fund.prod (h : Fund v x r) {s} (g : Fund v y s) :
    Fund v (x.prod y) (fun i => r i.1 * s i.2) :=
  ⟨h.sep.fst.mul g.sep.snd,fun i => by rw [v.map_mul,h.score,g.score,← WithBot.coe_add]; rfl⟩

theorem Fund.tensor (h : Fund v x r) {z : Leaf P K Γ} {s} (g : Fund v z s) :
    Fund v (x.tensor z) (fun i => r i.1 * s i.2) :=
  (h.pull Prod.fst).prod (g.pull Prod.snd)


theorem Fund.nz (h : Fund v x r) (i) : r i ≠ 0 := by
  rw [ne_eq, ← v.eq_bot_iff,h.score]
  simp

private theorem reprice [Finite I] (p : TF P K) (L M : Layout P I)
    (e : M.fmt = L.fmt) (u : I → K) (hu : L.fmt.Sep u)
    (h : ∀ i, p.logVal (u i) = ↑(L.score i - M.score i))
    (a b : I → K) (hb : ∀ i, b i = a i * u i) :
    p.eval M b ≤ p.eval L a := by
  rw [← add_zero (p.eval L a)]
  apply p.eval_kernel (δ:=0) (fun i j => u i * if i = j then 1 else 0)
  · rw [e]
    exact hu.fst.mul (.delta _ _ Format.morph_fst Format.morph_snd)
  · intro i j
    split
    · subst j
      rw [mul_one,h,zero_add]
    · simp
  · intro j
    let := Fintype.ofFinite I
    simp [finsum_eq_sum_of_fintype,hb]

theorem Fund.price [Finite x.col] [Fintype Λ] {p : TF P K}
    (h : Fund p.logVal x r) :
    x.fac.price p = wbIncl (p.on x.L.fmt fun i => (∑ l, x.a l i) * r i) := by
  rw [fac,Factor.price_of,p.price_eq_eval]
  simp only [finsum_eq_sum_of_fintype]
  congr 1
  rw [← add_zero (p.on ..), ← WithBot.coe_zero,← TF.eval_const]
  refine le_antisymm (reprice p (x.L.fmt.layout 0) x.L rfl (fun i => (r i)⁻¹) ?_ ?_ _ _ ?_)
    (reprice p x.L (x.L.fmt.layout 0) rfl r h.sep (by simpa using h.score) _ _ (fun _ => rfl))

  · intro s i j
    rw [← mul_inv,← mul_inv]
    exact congrArg Inv.inv (h.sep s i j)
  · intro i
    change _ = (↑(0 - x.L.score i) : WithBot ℝ)
    apply WithBot.add_left_cancel (x:=p.logVal (r i)) (by simpa using h.nz i)
    rw [← p.logVal.map_mul,mul_inv_cancel₀ (h.nz _),h.score,← WithBot.coe_add]
    simp
  · intro i; rw [mul_inv_cancel_right₀ (h.nz _)]

end Leaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
