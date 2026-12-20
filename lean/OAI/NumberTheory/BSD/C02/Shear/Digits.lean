module
public import OAI.NumberTheory.BSD.C02.Mark.Canvas
public import OAI.NumberTheory.BSD.C02.Shear.Portable
import OAI.NumberTheory.BSD.C02.Shear.Bruhat

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Digits

open Format
open HeckeWeil.T (Price Tariff WidthRules)
open scoped Classical

variable {K : Type} [Field K] {D : Catalog Arena2} {R : Rack D}

/-! ## Supported subgroups and the digit for peeling one leg -/

@[expose] public def Inside (s : Finset R.Pos) (g : R.Aut) : Prop :=
  ∀ i, i ∉ s → g.pos i = i

namespace Inside
variable {s t : Finset R.Pos} {g h : R.Aut}

theorem mono (hg : Inside s g) (h : s ⊆ t) : Inside t g :=
  fun i hi => hg i (mt (@h i) hi)

theorem mul (hg : Inside s g) (hh : Inside s h) : Inside s (g*h) := by
  intro i hi
  change g.pos (h.pos i) = i
  rw [hh i hi, hg i hi]

theorem inv (hg : Inside s g) : Inside s g⁻¹ := by
  intro i hi
  change g.pos.symm i = i
  exact g.pos.injective ((g.pos.apply_symm_apply _).trans (hg i hi).symm)

theorem mem (hg : Inside s g) {i} (hi : i ∈ s) : g.pos i ∈ s := by
  by_contra hn
  have e : g.pos i = i := g.pos.injective (hg _ hn)
  exact hn (e.symm ▸ hi)

theorem twisted (hg : Inside s g) (h : R.Aut) :
    Inside (s.image h.pos.symm) (h⁻¹ * g * h) := by
  intro i hi
  have hn : h.pos i ∉ s :=
    fun H => hi (Finset.mem_image.mpr ⟨_,H,h.pos.symm_apply_apply i⟩)
  change h.pos.symm (g.pos (h.pos i)) = i
  rw [hg _ hn, Equiv.symm_apply_apply]

end Inside

abbrev syms (s : Finset R.Pos) : Slot where
  carrier := {g : R.Aut // Inside s g}
  ne := ⟨⟨1,fun _ _ => rfl⟩⟩

local instance : Subsingleton (syms (R := R) ∅) where
  allEq g h := Subtype.ext (Rack.Iso.ext (fun i =>
    (g.property i (Finset.notMem_empty i)).trans (h.property i (Finset.notMem_empty i)).symm))

section Peel
variable {s : Finset R.Pos} {p : R.Pos} (hp : p ∈ s)

abbrev digit : Slot where
  carrier := {q : R.Pos // q ∈ s ∧ R.kind q = R.kind p}
  ne := ⟨⟨p,hp,rfl⟩⟩

def twist (q : digit hp) : R.Aut :=
  .ofPos (Equiv.swap p q.val) (by
    intro i
    by_cases h : i = p
    · rw [h, Equiv.swap_apply_left]; exact q.property.2
    by_cases h' : i = q.val
    · rw [h', Equiv.swap_apply_right]; exact q.property.2.symm
    rw [Equiv.swap_apply_of_ne_of_ne h h'])

theorem twist_p (q : digit hp) : (twist hp q).pos p = q.val :=
  Equiv.swap_apply_left ..

theorem twist_in (q : digit hp) {t : Finset R.Pos} (pIn : p ∈ t) (qIn : q.val ∈ t) :
    Inside t (twist hp q) :=
  fun _ hn => Equiv.swap_apply_of_ne_of_ne (fun e => hn (e.symm ▸ pIn)) (fun e => hn (e.symm ▸ qIn))

def combine (q : digit hp) (g : syms (s.erase p)) : syms s :=
  ⟨twist hp q * g.val, (twist_in hp q hp q.property.1).mul (g.property.mono
    (Finset.erase_subset ..))⟩

theorem target (q : digit hp) (g : syms (s.erase p)) :
    (combine hp q g).val.pos p = q.val := by
  change (twist hp q).pos (g.val.pos p) = q.val
  rw [g.property p (Finset.notMem_erase _ _), twist_p]

def peel : (digit hp × syms (s.erase p)) ≃ syms s :=
  Equiv.ofBijective (fun x => combine hp x.1 x.2) (by
    constructor
    · rintro ⟨q,g⟩ ⟨q',g'⟩ h
      change combine hp q g = combine hp q' g' at h
      have e : q = q' := by
        refine Subtype.ext ?_
        rw [← target hp q g, h, target]
      subst q'
      have e' : twist hp q * g.val = twist hp q * g'.val := congrArg Subtype.val h
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel e'))
    · intro g
      let q : digit hp := ⟨g.val.pos p, g.property.mem hp, g.val.kind_eq p⟩
      let u := twist hp q
      have hus : Inside s u := twist_in hp q hp q.property.1
      have hin : Inside (s.erase p) (u⁻¹ * g.val) := by
        intro i hi
        by_cases e : i = p
        · subst i
          change u.pos.symm q.val = p
          exact u.pos.injective ((u.pos.apply_symm_apply _).trans (twist_p hp q).symm)
        exact hus.inv.mul g.property i fun h => hi (Finset.mem_erase.mpr ⟨e,h⟩)
      exact ⟨(q, ⟨_, hin⟩), Subtype.ext (mul_inv_cancel_left u g.val)⟩)

theorem few (q q' : digit hp) (g : syms (s.erase p)) :
    ∃ u : Finset R.Pos, u ⊆ s ∧ u.card ≤ 4 ∧
      Inside u ((twist hp q * g.val)⁻¹ * (twist hp q' * g.val)) := by
  let t : Finset R.Pos := {p,q.val,q'.val}
  have tp : p ∈ t := by simp [t]
  have ht : t ⊆ s := by simp [t,Finset.insert_subset_iff,hp,q.property.1,q'.property.1]
  have tc : t.card ≤ 4 := by
    calc
      _ ≤ ({q.val,q'.val} : Finset R.Pos).card + 1 := Finset.card_insert_le ..
      _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_le_two) _
      _ ≤ 4 := by decide
  have v : Inside t ((twist hp q)⁻¹ * twist hp q') :=
    (twist_in hp q tp (by simp [t])).inv.mul (twist_in hp q' tp (by simp [t]))
  rw [mul_inv_rev, ← mul_assoc, mul_assoc g.val⁻¹ _ (twist hp q')]
  refine ⟨_,?_,Finset.card_image_le.trans tc,v.twisted g.val⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact (g.property.mono (Finset.erase_subset ..)).inv.mem (ht hj)

end Peel

/-! ## Testing after permutation marking -/

variable {B B' : Format Arena2} {c : Tariff K} (P : Price Arena2 c)

/-- Price after tagging with a label from V, permuting rack according
to label, and testing the rack against L. -/
@[expose] public def fare {G : Format Arena2} (L : G → (R → K) →ₗ[K] K)
    (t : B → R → K) (V : Slot) (v : V → R.Aut) (d : ℝ) : WithBot ℝ :=
  (Tile.tag d V * B * G).cost P
    (fun z => L z.2 (fun r => t z.1.2 ((v z.1.1).perm.symm r)))

variable {V U W : Slot} {G : Format Arena2} (L : G → (R → K) →ₗ[K] K)
variable (u : U → R.Aut) (v : V → R.Aut)

/-- Absorb a digit and tag into the tester. -/
def absorb (d : ℝ) : (Tile.tag d U * G) → (R → K) →ₗ[K] K := fun z =>
  let m : (R → K) →ₗ[K] (R → K) :=
    { toFun := fun f r => f ((u z.1).perm.symm r)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  (L z.2).comp m

theorem rel_tag (d : ℝ) (A : Slot) (s : Arena2) (x y : A) :
    (Tile.tag d A).rel s x y ↔ ((s = 0 ∨ s = wall d) → x = y) := by simp [Tile.tag]

section Sym
variable [Price.ScoreRules] [c.Full] (t : B → R → K)

theorem rename (e : V ≃ U) (he : ∀ i, u (e i) = v i) (d : ℝ) :
    fare P L t U u d = fare P L t V v d := by
  symm
  have h : (Tile.tag d V).Emb (Tile.tag d U) e :=
    ⟨fun _ _ _ => by rw [rel_tag, rel_tag, e.injective.eq_iff], fun _ => rfl⟩
  refine Match.cost_eq P
    (((h.prodCongr (emb_refl B)).prodCongr (emb_refl G)).match_equiv ?_)
  rintro ⟨⟨i,x⟩,y⟩
  change L y (fun r => t x ((u (e i)).perm.symm r)) = _
  rw [he]

theorem combine_fare (e : (U × V) ≃ W) (w : W → R.Aut)
    (he : ∀ i j, w (e (i,j)) = u i * v j) (d : ℝ) :
    fare P L t W w d = fare P (absorb L u d) t V v d := by
  symm
  let m : (V × B) × U × G → (W × B) × G :=
    fun ((j,x),i,y) => ((e (i,j),x),y)
  refine Match.cost_eq P (Emb.match_of (e := m) ⟨?_,?_⟩ ?_ ?_)
  · rintro s ⟨⟨j,x⟩,i,y⟩ ⟨⟨j',x'⟩,i',y'⟩
    simp only [m, rel_mul, rel_tag, e.injective.eq_iff, Prod.mk.injEq, imp_and]
    exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨b,c⟩,a,d⟩,
      fun ⟨⟨b,c⟩,a,d⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩
  · rintro ⟨⟨j,x⟩,i,y⟩
    change 0 + B.score x + G.score y = _ + (0 + G.score y)
    rw [zero_add (G.score y)]; rfl
  · rintro ⟨⟨j,x⟩,i,y⟩
    change L y (fun r => t x ((w (e (i,j))).perm.symm r)) = _
    rw [he]; rfl
  · rintro ⟨⟨z,x⟩,y⟩ _
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective z
    exact ⟨((j,x),i,y),rfl⟩

theorem single [Subsingleton V] (j k : ℝ) :
    fare P L t V v j = fare P L t V v k := by
  have h : (Tile.tag j V).Emb (Tile.tag k V) (Equiv.refl V) :=
    ⟨fun _ x y => by rw [Subsingleton.elim (α := V) x y]; simp, fun _ => rfl⟩
  exact Match.cost_eq P
    (((h.prodCongr (emb_refl B)).prodCongr (emb_refl G)).match_equiv (fun _ => rfl))

end Sym

public theorem match_fare [Price.ScoreRules] [c.Full]
    {t : B → R → K} {t' : B' → R → K} (h : B.Match B' t t') (d : ℝ) :
    fare P L t V v d = fare P L t' V v d := by
  let T := Tile.tag d V
  have h1 := h.attach T (fun a i r => a ((v i).perm.symm r)) (fun _ => rfl)
  have h2 := h1.attach G (fun a z => L z a) (fun _ => map_zero _)
  refine Match.cost_eq P (Match.trans ?_ (Match.trans h2 ?_))
  · exact ((emb_comm T B).prodCongr (emb_refl G)).match_equiv (fun _ => rfl)
  · exact ((emb_comm B' T).prodCongr (emb_refl G)).match_equiv (fun _ => rfl)

/-! ## Expose the moving slot -/

variable {A : Slot} (f : A → ℝ) {F : Format Arena2} (t : A → F → R → K)

/-- An automorphism can be applied on the rack via center operation. -/
@[expose] public def Mimics (c : Tariff K) (f : A → ℝ) (t : A → F → R → K)
    (g : R.Aut) (b : ℝ) : Prop :=
  ∃ M : Matrix A A K, Ticket c.scalar f f M b ∧
    ∀ a x r, (∑ a', M a a' * t a' x r) = t a x (g.perm r)

public abbrev tupled : (atom (0 : Arena2) A f * F) → R → K :=
  fun z => t z.1 z.2

abbrev hub (A U V : Slot) := (U*V)*A
abbrev wt (f : A → ℝ) (U V : Slot) (x : hub A U V) := f x.2

def framed (z : hub A U V) (y : V × F × G) (i : U) : K :=
  if @Eq (U × V) z.1 (i,y.1) then
    L y.2.2 (fun r => t z.2 y.2.1 ((u i * v y.1).perm.symm r))
  else 0

abbrev observer (V : Slot) (F G : Format Arena2) (d : ℝ) :=
  atom (wall d) V * (F * G)

theorem as_swing [Price.ScoreRules] [c.Full] (d k : ℝ) :
    fare P (absorb L u k) (tupled f t) V v d =
      (atom 0 (hub A U V) (wt f U V) * observer V F G d * atom (wall k) U).cost P
        (fun z => framed L u v t z.1.1 z.1.2 z.2) := by
  let embed : (V × A × F) × U × G → (hub A U V × (V × F × G)) × U :=
    fun ((j,a,x),i,y) => ((((i,j),a),j,x,y),i)
  refine Match.cost_eq P (Emb.match_of (e := embed) ⟨?_,?_⟩ ?_ ?_)
  · rintro s ⟨⟨j,a,x⟩,i,y⟩ ⟨⟨j',a',x'⟩,i',y'⟩
    rw [rel_mul (Tile.tag d V * _), rel_mul (Tile.tag d V), rel_mul (Tile.tag k U),
      rel_tag, rel_tag, or_imp, or_imp]
    constructor
    · rintro ⟨⟨C,J,X,Y⟩,I⟩
      exact ⟨⟨⟨fun h => congrArg (·.1.2) (C h), J⟩,
        fun h => congrArg Prod.snd (C h), X⟩,
        ⟨fun h => congrArg (·.1.1) (C h), I⟩,Y⟩
    · rintro ⟨⟨⟨J0,J⟩,A,X⟩,⟨I0,I⟩,Y⟩
      exact ⟨⟨fun h => Prod.ext (Prod.ext (I0 h) (J0 h)) (A h), J,X,Y⟩,I⟩
  · rintro ⟨⟨j,a,x⟩,i,y⟩
    change f a + (0 + (F.score x + G.score y)) + 0 =
      0 + (f a + F.score x) + (0 + G.score y)
    simp only [zero_add, add_zero, add_assoc]
  · intro z
    rw [framed, ite_eq_left rfl]; rfl
  · rintro ⟨⟨⟨pair,a⟩,j,x,y⟩,i⟩ nz
    have e : pair = (i,j) := by
      by_contra hn
      exact nz (ite_eq_right hn)
    subst pair
    exact ⟨((j,a,x),i,y),rfl⟩

theorem digit_portable {b : ℝ}
    (hm : ∀ j i h, Mimics c f t ((u j * v h)⁻¹ * (u i * v h)) b) :
    Portable c.scalar (wt f U V) (framed L u v t) b := by
  apply Portable.of_witness
  intro i j
  choose m hm₁ hm₂ using hm j i
  let M : Matrix ((U × V) × A) ((U × V) × A) K :=
    Matrix.of fun z w =>
      if w.1.1 = i ∧ z.1 = (j,w.1.2) then m w.1.2 z.2 w.2 else 0
  refine ⟨M, fun z w => ?_, ?_⟩
  · unfold M
    rw [Matrix.of_apply]
    split
    · exact hm₁ _ _ _
    · simp
  rintro ⟨p,a⟩ ⟨h,x,y⟩ k
  let vct (s : U) (a : A) (r : R) := t a x ((u s * v h).perm.symm r)
  change (∑ w : (U × V) × A, M (p,a) w *
      if w.1 = (k,h) then L y (vct k w.2) else 0) =
    if k = i then (if @Eq (U × V) p (j,h) then L y (vct j a) else 0) else 0
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (k,h)]
  · simp only [M, Matrix.of_apply, ite_true]
    by_cases hk : k = i
    · subst k
      by_cases hp : p = (j,h)
      · simp only [hp, true_and, ite_true]
        have e : (∑ a', m h a a' • vct i a') = vct j a := by
          funext r
          simp only [Finset.sum_apply, Pi.smul_apply, vct, smul_eq_mul, hm₂]
          change t a x ((u j * v h).perm.symm
            ((u i * v h).perm ((u i * v h).perm.symm r))) = _
          rw [Equiv.apply_symm_apply]
        simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (L y) e
      · simp [hp]
    · simp [hk]
  · intro p hp
    simp [hp]

/-! ## Peel induction -/

def gain (V : Slot) (j k : ℝ) := (j-k) * Real.log (Fintype.card V)

def err (b j : ℝ) := 32 * b^2 / j

@[expose] public def Mobile (c : Tariff K) (f : A → ℝ) (t : A → F → R → K)
    (b : R.Pos → ℝ) : Prop :=
  ∀ (s : Finset R.Pos) (g : R.Aut), Inside s g → Mimics c f t g (∑ p ∈ s, b p)

variable {j k : ℝ} {b : R.Pos → ℝ}

def Goal (j k : ℝ) (b : R.Pos → ℝ) (s : Finset R.Pos) : Prop :=
  ∀ (G : Format Arena2) (L : G → (R → K) →ₗ[K] K),
    fare P L (tupled f t) (syms s) Subtype.val j ≤
      fare P L (tupled f t) (syms s) Subtype.val k +
        ↑(gain (syms s) j k + ∑ p ∈ s, err (b p) j)

theorem gain_prod (e : (U × V) ≃ W) (j k : ℝ) :
    gain W j k = gain U j k + gain V j k := by
  rw [gain, ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), mul_add]
  rfl

variable [Price.ScoreRules] [WidthRules]
variable (hna : ¬c.arch) (hj : 0 < j) (hle : j ≤ k)
    (hb : ∀ p, 0 ≤ b p) (hm : Mobile c f t b)
include hna hj hle hb hm

theorem all_sets (s : Finset R.Pos) : Goal P f t j k b s := by
  have := c.full_of_nonarch hna
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro G L
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [single P L (V := syms (R := R) ∅) _ _ j k]
      have card : Fintype.card (syms (R := R) ∅) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨1,fun _ _ => rfl⟩, fun _ => Subsingleton.elim _ _⟩
      rw [gain, card]
      simp
    obtain ⟨p,hp,max⟩ := s.exists_max_image b hs
    let U := digit hp
    let V := syms (s.erase p)
    let u : U → R.Aut := twist hp
    let v : V → R.Aut := Subtype.val
    have cheap (q q' : U) (h : V) :
        Mimics c f t ((u q * v h)⁻¹ * (u q' * v h)) (4*b p) := by
      obtain ⟨r,hr,cf,inside⟩ := few hp q q' h
      obtain ⟨M,money,e⟩ := hm r _ inside
      refine ⟨M,money.mono ?_,e⟩
      calc
        ∑ i ∈ r, b i ≤ ∑ _i ∈ r, b p := Finset.sum_le_sum fun i hi => max i (hr hi)
        _ = r.card * b p := by simp
        _ ≤ 4 * b p := mul_le_mul_of_nonneg_right (by exact_mod_cast cf) (hb p)
    have move :
        fare P (absorb L u j) (tupled f t) V v j ≤
          fare P (absorb L u k) (tupled f t) V v j + ↑(gain U j k + err (b p) j) := by
      have b0 : 0 ≤ 4*b p := mul_nonneg (by norm_num) (hb p)
      rw [as_swing, as_swing, show err (b p) j = 2*(4*b p)^2/j by unfold err; ring]
      exact Bruhat.swing P (F := observer V F G j) _ _ hna hj hle b0
        (digit_portable L u v f t cheap)
    have step := ih _ (Finset.erase_ssubset hp) _ (absorb L u k)
    have eq := combine_fare P L u v (tupled f t) (W := syms s) (peel hp)
      Subtype.val (fun _ _ => rfl)
    rw [eq j, eq k]
    refine move.trans ((add_le_add step le_rfl).trans_eq ?_)
    rw [add_assoc, ← WithBot.coe_add]
    refine congrArg (_ + ·) (congrArg WithBot.some ?_)
    rw [gain_prod (U := U) (V := V) (W := syms s) (peel hp),
      ← Finset.add_sum_erase s (fun p => err (b p) j) hp]
    dsimp only [V]
    abel

public theorem shorten :
    fare P L (tupled f t) (.of R.Aut) id j ≤
      fare P L (tupled f t) (.of R.Aut) id k +
        WithBot.some ((j-k) * Real.log (Fintype.card R.Aut) +
          ∑ p, 32 * (b p)^2 / j : ℝ) := by
  have := c.full_of_nonarch hna
  let e : syms (R := R) Finset.univ ≃ R.Aut := {
    toFun := Subtype.val
    invFun g := ⟨g, fun i hi => (hi (Finset.mem_univ i)).elim⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  have eq := rename P L (U := .of R.Aut) (V := syms Finset.univ)
    id Subtype.val (tupled f t) e (fun _ => rfl)
  rw [eq j, eq k, ← Fintype.card_congr e]
  exact all_sets P f t hna hj hle hb hm Finset.univ G L

end OAI.NumberTheory.BSD.C02.Digits
