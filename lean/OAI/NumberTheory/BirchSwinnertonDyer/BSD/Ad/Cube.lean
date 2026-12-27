module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PadLayers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Stacking and expanding bands

Given a split band, 'stack' its two states via tensor and the binary
label equivalence; the split need not respect addition. On enlarging
a band, expand a state by stacking with the cold endpoint beacon on the
new low digits and hot endpoint beacon on new high digits.
-/

open CAT Labels

/-- Length of the reference step (interpolated). -/
def Span.stepLen (I : Span) (α : Type) (h : ℝ) : ℝ :=
  -(I.width * (Nat.card α * h) * Real.log 2)

namespace World

variable {S : World} {α β : Type} [Finite α] [Finite β]

namespace Sky

def stack {b c d : α → Band} (g : Split b c d)
    (x : S.Sky (Labels c)) (y : S.Sky (Labels d)) : S.Sky (Labels b) :=
  (x.ten y).perm g.equiv.symm

def pairBand (b : α ⊕ β → Band)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))) :
    S.Sky (Labels b) :=
  (x.ten y).perm (bundle b)

def netLen {b : α → Band} (x : S.Sky (Labels b)) (I : Span) : ℝ :=
  x.len - I.baseLen b

def expand {b : α → Band} (I : Span) (c : α → Band)
    (x : S.Sky (Labels b)) : S.Sky (Labels c) :=
  Classical.epsilon fun y => ∀ {a e d} (g : Split c a e) (h : Split e b d),
    y = stack g (S.beacon _ I.lo) (stack h x (S.beacon _ I.hi))

end Sky

def stepBand (S : World) (I : Span) (b : α → Band) (k : ℤ) :
    S.Sky (Labels b) :=
  Sky.stack (split_below b k) (S.beacon _ I.lo) (S.beacon _ I.hi)

namespace Sky
variable {b c d : α → Band}

lemma stack_assoc {a e f}
    (h : Split b c d) (g : Split c a e) (h' : Split b a f) (g' : Split f e d)
    (x : S.Sky (Labels a)) (y : S.Sky (Labels e)) (z : S.Sky (Labels d)) :
    stack h (stack g x y) z = stack h' x (stack g' y z) := by
  unfold stack
  dance
  exact h.equiv_assoc g h' g'

lemma stack_beacon (h : Split b c d) (t : ℝ) :
    stack h (S.beacon _ t) (S.beacon _ t) = S.beacon _ t := by
  rw [stack, ten_beacon, perm_beacon]

lemma expand_eq (I : Span) {a e} (h : Split b a c) (g : Split c d e)
    (x : S.Sky (Labels d)) :
    x.expand I b =
      stack h (S.beacon _ I.lo) (stack g x (S.beacon _ I.hi)) := by
  have hex : ∃ y, ∀ {a' c' e'} (h' : Split b a' c') (g' : Split c' d e'),
      y = stack h' (S.beacon _ I.lo) (stack g' x (S.beacon _ I.hi)) := by
    refine ⟨stack h (S.beacon _ I.lo) (stack g x (S.beacon _ I.hi)), ?_⟩
    intro a' c' e' h' g'
    obtain ⟨rfl,rfl,rfl⟩ := split_inner_unique h g h' g'
    rfl
  exact Classical.epsilon_spec hex h g

lemma stack_tensor (h : Split b c d) : IsTensor (stack (S:=S) h) := by
  constructor
  intros
  rw [stack, stack, dist_perm, dist_sq_ten]

lemma stack_left_nil (h : Split b c b) (x : S.Sky (Labels c)) (y : S.Sky (Labels b)) :
    stack h x y = y := by
  have := Labels.subsingleton c (fun i => ((h i).lo.symm.trans (h i).seam.symm))
  let : Unique (Labels c) := ⟨⟨0⟩,fun _ => Subsingleton.elim ..⟩
  have : h.equiv.symm = Equiv.uniqueProd _ _ := by
    refine Equiv.ext fun p => ?_
    rw [Equiv.symm_apply_eq,h.equiv_apply]
    exact Prod.ext (Subsingleton.elim ..) (extract_self ..).symm
  rw [stack,this,ten_unique_left]

lemma stack_right_nil (h : Split b b c) (x : S.Sky (Labels b)) (y : S.Sky (Labels c)) :
    stack h x y = x := by
  have := Labels.subsingleton c (fun i => (h i).seam.symm.trans (h i).hi)
  let : Unique (Labels c) := ⟨⟨0⟩,fun _ => Subsingleton.elim ..⟩
  have : h.equiv.symm = Equiv.prodUnique _ _ := by
    refine Equiv.ext fun p => ?_
    rw [Equiv.symm_apply_eq,h.equiv_apply]
    exact Prod.ext (extract_self ..).symm (Subsingleton.elim ..)
  rw [stack,this,ten_unique_right]

lemma expand_push_cold {a} (h : Split b c d) (ha : a ≤ d) (I : Span)
    (x : S.Sky (Labels a)) :
    stack h (S.beacon _ I.lo) (x.expand I d) = x.expand I b := by
  obtain ⟨e,f,m,g,k⟩ := split_inner ha
  obtain ⟨_,h',g'⟩ := h.assoc' g
  rw [expand_eq I g k, ← stack_assoc h' g' h g, stack_beacon, expand_eq I h' k]

lemma expand_push_hot {a} (h : Split b c d) (ha : a ≤ c) (I : Span)
    (x : S.Sky (Labels a)) :
    stack h (x.expand I c) (S.beacon _ I.hi) = x.expand I b := by
  obtain ⟨e,f,m,g,k⟩ := split_inner ha
  obtain ⟨_,h',g'⟩ := h.assoc g
  obtain ⟨_,g'',k'⟩ := g'.assoc k
  rw [expand_eq I g k, stack_assoc h g h' g', stack_assoc g' k g'' k', stack_beacon,
    expand_eq I h' g'']

lemma expand_expand (hc : c ≤ b) (hd : d ≤ c) (I : Span) (x : S.Sky (Labels d)) :
    (x.expand I c).expand I b = x.expand I b := by
  obtain ⟨_,_,_,g,h⟩ := split_inner hc
  rw [expand_eq I g h, expand_push_hot h hd, expand_push_cold g (hd.trans h.left)]

@[simp] lemma expand_self (I : Span) (x : S.Sky (Labels b)) : x.expand I b = x := by
  rw [expand_eq I (split_nil b) (split_nil' b), stack_left_nil, stack_right_nil]

lemma expand_cold (h : Split b c d) (I : Span) (x : S.Sky (Labels d)) :
    x.expand I b = stack h (S.beacon _ I.lo) x := by
  rw [← expand_push_cold h le_rfl, expand_self]

lemma expand_hot (h : Split b c d) (I : Span) (x : S.Sky (Labels c)) :
    x.expand I b = stack h x (S.beacon _ I.hi) := by
  rw [← expand_push_hot h le_rfl, expand_self]

lemma dist_expand (h : b ≤ c) (I : Span) (x y : S.Sky (Labels b)) :
    dist (x.expand I c) (y.expand I c) = dist x y := by
  obtain ⟨_,_,_,g,k⟩ := split_inner h
  simp [expand_eq I g k,stack]

lemma isometry_expand (h : b ≤ c) (I : Span) :
    Isometry (expand (S:=S) (b:=b) I c) :=
  .of_dist_eq (dist_expand h I)

lemma len_stack (g : Split b c d) (x : S.Sky (Labels c)) (y : S.Sky (Labels d)) :
    (stack g x y).len = x.len + y.len := by simp [stack]

lemma netLen_expand (h : b ≤ c) (I : Span) (x : S.Sky (Labels b)) :
    (x.expand I c).netLen I = x.netLen I := by
  obtain ⟨_,_,_,g,k⟩ := split_inner h
  rw [expand_eq I g k, netLen, len_stack, len_stack, len_beacon, len_beacon, netLen,
    ← g.cold, ← k.hot]
  unfold Info.bits
  ring

lemma netLen_relabel (I : Span) (e : β ≃ α) (x : S.Sky (Labels (b ∘ e))) :
    (x.perm (EquivLike.toEquiv (relabel e b))).netLen I = x.netLen I := by
  simp [netLen,I.baseLen_relabel]

lemma pairBand_beacon (b : α ⊕ β → Band) (t : ℝ) :
    pairBand b (S.beacon _ t) (S.beacon _ t) = S.beacon _ t := by
  rw [pairBand, ten_beacon, perm_beacon]

lemma pairBand_tensor (b : α ⊕ β → Band) : IsTensor (pairBand (S:=S) b) := by
  constructor
  intros
  rw [pairBand, pairBand, dist_perm, dist_sq_ten]

lemma netLen_pairBand (I : Span) (b : α ⊕ β → Band)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))) :
    (pairBand b x y).netLen I = x.netLen I + y.netLen I := by
  rw [pairBand,netLen,len_perm,len_ten,I.baseLen_sum,netLen,netLen]
  ring

@[fun_prop] lemma continuous_netLen (I : Span) :
    Continuous (fun x : S.Sky (Labels b) => x.netLen I) :=
  continuous_len.sub continuous_const

lemma netLen_mix (I : Span) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (x y : S.Sky (Labels b)) :
    (mix t x y).netLen I = (1-t) * x.netLen I + t * y.netLen I := by
  rw [netLen,netLen,netLen,len_mix x ht]
  ring

lemma stepBand_eq (I : Span) (k : ℤ) (h : Split b c d)
    (hk : lo d = fun _ => k) :
    S.stepBand I b k = stack h (S.beacon _ I.lo) (S.beacon _ I.hi) := by
  obtain rfl : d = above b k := by
    refine band_ext ?_ ?_
    swap; · exact h.top.symm
    funext i
    have hi : (b i).lo ≤ (d i).lo := (h.right i).1
    have hi' := (d i).le.trans (h.right i).2
    have hi'' : (d i).lo = k := congrFun hk i
    simp only [lo,above,Band.upper_lo]; omega
  obtain rfl := h.left_unique (split_below b k)
  rfl

lemma expand_step (I : Span) (k : ℤ) (hb : nil (fun _ => k) ≤ b)
    (x : S.Sky (Labels (nil (fun _ : α => k)))) :
    x.expand I b = S.stepBand I b k := by
  obtain ⟨a,d,c,h,g⟩ := split_inner hb
  rw [expand_eq I h g, Subsingleton.elim x (S.beacon _ I.hi), stack_beacon,
    stepBand_eq I k h g.bottom]

lemma netLen_step (I : Span) (k : ℤ) (hb : nil (fun _ => k) ≤ b) :
    (S.stepBand I b k).netLen I = I.stepLen α k := by
  rw [← expand_step _ _ hb (S.beacon _ 0), netLen_expand hb, netLen, I.baseLen_nil, len_beacon]
  simp [Span.stepLen]

lemma pairBand_stack {b c d : α ⊕ β → Band} (h : Split b c d)
    (x₁ : S.Sky (Labels (c ∘ Sum.inl))) (x₂ : S.Sky (Labels (d ∘ Sum.inl)))
    (y₁ : S.Sky (Labels (c ∘ Sum.inr))) (y₂ : S.Sky (Labels (d ∘ Sum.inr))) :
    pairBand b (stack (h.comp Sum.inl) x₁ x₂) (stack (h.comp Sum.inr) y₁ y₂) =
      stack h (pairBand c x₁ y₁) (pairBand d x₂ y₂) := by
  unfold pairBand stack
  dance
  intro a b c d
  rw [Equiv.eq_symm_apply, AddEquiv.coe_toEquiv, h.equiv_bundle]
  simp only [Equiv.apply_symm_apply]
  rfl

lemma pairBand_expand {b c : α ⊕ β → Band} (le : b ≤ c) (I : Span)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))) :
    pairBand c (x.expand I _) (y.expand I _) = (pairBand b x y).expand I c := by
  obtain ⟨_,_,_,h,g⟩ := split_inner le
  rw [expand_eq I (h.comp Sum.inl) (g.comp _), expand_eq I (h.comp Sum.inr) (g.comp _),
    pairBand_stack h, pairBand_stack g, pairBand_beacon, pairBand_beacon, expand_eq I h g]

lemma relabel_stack (h : Split b c d) (e : β ≃ α)
    (x : S.Sky (Labels (c ∘ e))) (y : S.Sky (Labels (d ∘ e))) :
    (stack (h.comp e) x y).perm (relabel e b) =
      stack h (x.perm (relabel e c)) (y.perm (relabel e d)) := by
  unfold stack
  dance
  intro a b
  rw [Equiv.eq_symm_apply, AddEquiv.coe_toEquiv, h.equiv_relabel, Equiv.apply_symm_apply]
  rfl

lemma relabel_expand (le : b ≤ c) (e : β ≃ α) (I : Span) (x : S.Sky (Labels (b ∘ e))) :
    (x.expand I _).perm (EquivLike.toEquiv (relabel e c)) =
      (x.perm (EquivLike.toEquiv (relabel e b))).expand I c := by
  obtain ⟨_,_,_,h,g⟩ := split_inner le
  rw [expand_eq I (h.comp e) (g.comp e), relabel_stack h, relabel_stack g,
    perm_beacon, perm_beacon, expand_eq I h g]

lemma pairBand_step (b : α ⊕ β → Band) (I : Span) (k : ℤ) :
    pairBand b (S.stepBand I _ k) (S.stepBand I _ k) = S.stepBand I b k := by
  have h := pairBand_stack (split_below b k) (S.beacon _ I.lo) (S.beacon _ I.hi)
    (S.beacon _ I.lo) (S.beacon _ I.hi)
  simp only [pairBand_beacon] at h
  exact h

lemma relabel_step (e : β ≃ α) (b : α → Band) (I : Span) (k : ℤ) :
    (S.stepBand I (b ∘ e) k).perm (relabel e b) = S.stepBand I b k := by
  have h := relabel_stack (split_below b k) e (S.beacon _ I.lo) (S.beacon _ I.hi)
  simp only [perm_beacon] at h
  exact h


lemma stack_eq (h : Split b c d)
    {x x' : S.Sky (Labels c)} {y y' : S.Sky (Labels d)} :
    stack h x y = stack h x' y' ↔ x = x' ∧ y = y' :=
  ⟨(stack_tensor h).injective, by rintro ⟨rfl,rfl⟩; rfl⟩

@[simp] lemma dist_stack_left (h : Split b c d)
    (x : S.Sky (Labels c)) (y y' : S.Sky (Labels d)) :
    dist (stack h x y) (stack h x y') = dist y y' :=
  ((stack_tensor h).isometry_right x).dist_eq ..

@[simp] lemma dist_stack_right (h : Split b c d)
    (x x' : S.Sky (Labels c)) (y : S.Sky (Labels d)) :
    dist (stack h x y) (stack h x' y) = dist x x' :=
  ((stack_tensor h).isometry_left y).dist_eq ..

lemma pairBand_eq (b : α ⊕ β → Band)
    {x x' : S.Sky (Labels (b ∘ Sum.inl))} {y y' : S.Sky (Labels (b ∘ Sum.inr))} :
    pairBand b x y = pairBand b x' y' ↔ x = x' ∧ y = y' :=
  ⟨(pairBand_tensor b).injective, by rintro ⟨rfl,rfl⟩; rfl⟩

end Sky
end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
