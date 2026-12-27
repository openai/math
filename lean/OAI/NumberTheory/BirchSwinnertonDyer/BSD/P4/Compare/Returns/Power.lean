module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Returns.Algebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Returns.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DecayComp

/-!
# Power estimates for return maps

The budget of the prefix inverse can grow exponentially with the
iteration index; composing with powers first keeps the composite
budget polynomial. We package this as a fuel requirement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Depth BSD.P3.Vol BSD.Bound

namespace BSD.P4.Compare.Returns

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {I J : Type*}

/-- At cost u: delay at least a; budget polynomial after d units
of preliminary delay. -/
def Fuel (X Y : I → PropCat C) (u a d : I → ℝ) (F : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ l : I → Label, (∀ i, a i ≤ (l i).a) ∧
    Poly u (fun i => Real.exp (-d i) * (l i).K) ∧
    PWt u l 0 (fun i => (F i).mat)

abbrev Clear (X Y : I → PropCat C) (u a : I → ℝ) (F : ∀ i, X i ⟶ Y i) :=
  Fuel X Y u a (fun _ => 0) F

abbrev Nonneg (X : I → PropCat C) := ∀ i, (X i).seq.toShape.Nonneg

variable {X Y Z : I → PropCat C} {s t : Speed}
    {u u' a b d e : I → ℝ} {F F' : ∀ i, X i ⟶ Y i}

namespace Fuel


lemma congr (h : Fuel X Y u a d F) (h' : ∀ i, F i = F' i) :
    Fuel X Y u a d F' := funext h' ▸ h

lemma reindex (h : Fuel X Y u a d F) (j : J → I) :
    Fuel (fun i => X (j i)) (fun i => Y (j i)) (fun i => u (j i))
      (fun i => a (j i)) (fun i => d (j i)) (fun i => F (j i)) :=
  let ⟨_,ha,hd,h⟩ := h
  ⟨_,fun _ => ha _,hd.comp j,h.preindex _⟩

lemma mono (h : Fuel X Y u a d F) (hu : Poly u' u) :
    Fuel X Y u' a d F :=
  let ⟨_,ha,hd,h⟩ := h; ⟨_,ha,hd.mono hu,h.mono hu⟩

lemma relax (h : Fuel X Y u a d F)
    (ha : ∀ i, b i ≤ a i) (hd : ∀ i, d i ≤ e i) :
    Fuel X Y u b e F := by
  obtain ⟨l,hl,hK,h⟩ := h
  refine ⟨l,fun i => (ha i).trans (hl i),hK.of_le' fun i => ?_,h⟩
  have := (l i).pos
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exact hd i

lemma add (h : Fuel X Y u a d F) (h' : Fuel X Y u a d F') :
    Fuel X Y u a d (fun i => F i + F' i) := by
  obtain ⟨l,hl,hK,h⟩ := h
  obtain ⟨m,hm,hL,h'⟩ := h'
  exact ⟨_, fun i => le_min (hl i) (hm i),
    (hK.max hL).congr fun _ => (mul_max_of_nonneg _ _ (Real.exp_pos _).le).symm, h.add_sup h'⟩

lemma neg (h : Fuel X Y u a d F) :
    Fuel X Y u a d (fun i => -F i) :=
  let ⟨_,ha,hd,h⟩ := h; ⟨_,ha,hd,h.neg⟩

lemma sub (h : Fuel X Y u a d F) (h' : Fuel X Y u a d F') :
    Fuel X Y u a d (fun i => F i - F' i) :=
  (h.add h'.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma comp {G : ∀ i, Y i ⟶ Z i} (h : Fuel X Y u a d F) (k : Fuel Y Z u b e G)
    (le : ∀ i, e i ≤ d i + a i) :
    Fuel X Z u (fun i => a i + b i) d (fun i => F i ≫ G i) := by
  obtain ⟨l,hl,hK,h⟩ := h
  obtain ⟨m,hm,hL,k⟩ := k
  refine ⟨fun i => l i * m i, fun i => add_le_add (hl i) (hm i),
    (hK.max hL).of_le' (fun i => ?_), (h.comp k).of_le (by simp)⟩
  rw [abs_of_pos (mul_pos (Real.exp_pos _) (Label.pos _)), Label.mul_K,
    mul_max_of_nonneg _ _ (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  have := (m i).pos
  gcongr
  linarith [hl i, le i]

lemma quick {b : ℝ} (h : Clear X Y u a F)
    (hX : Nonneg X) (hY : Nonneg Y) (ha : ∀ i, b ≤ a i)
    (hst : s * Real.exp (-b/2) < (t:ℝ)) :
    Quick X Y s t u 0 F := by
  obtain ⟨l,hl,hK,h⟩ := h
  exact ⟨_,Speed.margin_pos hst,h.decay_margin hX hY (by simpa using hK)
    (fun i => (ha i).trans (hl i)) hst⟩

lemma quickClip {b : ℝ} (h : Clear X Y u a F)
    (hX : Nonneg X) (hY : Nonneg Y)
    (hst : s * Real.exp (-b/2) < (t:ℝ)) :
    Quick X Y s t u 0 (fun i => if b ≤ a i then F i else 0) := by
  obtain ⟨c,hc,hc'⟩ := (h.reindex (fun i : {i // b ≤ a i} => i.val)).quick
    (fun _ => hX _) (fun _ => hY _) (fun i => i.property) hst
  obtain ⟨_,_,_,h⟩ := h
  refine ⟨c,hc,h.source,h.target,.const _ hc,of_weight ?_⟩
  apply ScaledWeight.cases (fun e => b ≤ a e.i)
  · refine ((hc'.entries.weight).reindex
      (fun e : {e : MEntry (fun i => (X i).seq) (fun i => (Y i).seq) // b ≤ a e.i} =>
        ⟨⟨e.val.i,e.property⟩,e.val.x,e.val.y⟩)).congr fun e => ?_
    dsimp only
    rw [_root_.ite_eq_left e.property]
  · refine ScaledWeight.zero.congr fun e => ?_
    dsimp only
    rw [_root_.ite_eq_right e.property]
    rfl


lemma pow {S : ∀ i, End (X i)} {n : I → ℕ}
    (h : Fuel X X u a d S) (ha : ∀ i, 0 ≤ a i) (hn : Poly u (fun i => n i)) :
    Fuel X X u (fun i => n i * a i) d (fun i => S i ^ n i) := by
  obtain ⟨l,hl,hK,h⟩ := h
  let m (i : I) : Label :=
    ⟨n i * (l i).a, n i * (l i).b, (l i).K,
      mul_le_mul_of_nonneg_left (l i).ab (by positivity), (l i).pos⟩
  have reg : Regular u m :=
    ⟨hn.mul h.regular.a, hn.mul h.regular.b,h.regular.logK⟩
  have bound (i : I) : Label.ChainBound (fun _ : Fin (n i) => l i) (m i) := by
    refine ⟨by simp [m], by simp [m], fun k => ?_⟩
    exact mul_le_of_le_one_left (l i).pos.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ =>
        (ha i).trans (hl i))))
  refine ⟨m, fun i => mul_le_mul_of_nonneg_left (hl i) (by positivity), hK, ?_⟩
  have := (h.repeat_bound hn reg bound).congr
    (G := fun i => (S i ^ n i).asHom.mat) (fun i => by
      rw [← BSD.chain_pow]
      exact (MatSystem.mat_chain (X := fun _ => X i) (fun _ : Fin (n i) => S i)).symm)
  exact this.of_le (by simp)

end Fuel


/-! ## Lane criteria -/

abbrev lane (n : ℤ) : ℝ := n
abbrev gain (a : ℝ) (i : Slot) : ℝ := ((i.2+1 : ℕ) : ℝ) * a

variable (X Y Z : ℤ → PropCat C)

abbrev slot (i : Slot) := X i.1

structure Fast (S : ∀ n, End (X n)) : Prop where
  nonneg : Nonneg X
  fast : ∃ a : ℝ, 0 < a ∧ Clear X X lane (fun _ => a) S

structure Link (S : ∀ n, End (X n)) (T : ∀ n, End (Y n)) (f : ∀ n, X n ⟶ Y n) : Prop where
  source : Fast X S
  target : Fast Y T
  clear : Clear X Y lane (fun _ => 0) f
  move (n) : S n ≫ f n = f n ≫ T n

abbrev steps (S : ∀ n, End (X n)) (i : Slot) : X i.1 ⟶ X i.1 :=
  S i.1 ^ (i.2+1)

/-- A sufficient prefix test for existence of returns at all level pairs. -/
def Test (S : ∀ n, End (X n)) (T : ∀ n, End (Y n)) (f : ∀ n, X n ⟶ Y n) : Prop :=
  ∃ L a, 0 < a ∧ Clear (slot Y) (slot X) cost (gain a) L ∧
    Gap X X (steps X S) (fun i => f i.1 ≫ L i) ∧
    Gap Y Y (steps Y T) (fun i => L i ≫ f i.1)


variable {X Y Z}
    {S : ∀ n, End (X n)} {T : ∀ n, End (Y n)} {U : ∀ n, End (Z n)}
    {f : ∀ n, X n ⟶ Y n} {g : ∀ n, Y n ⟶ Z n} {a : ℝ}

lemma Fuel.slots (hf : Clear X Y lane (fun _ => a) f) :
    Clear (slot X) (slot Y) cost (fun _ => a) (fun i => f i.1) :=
  (hf.reindex Prod.fst).mono (show Poly cost (fun i => (i.1:ℝ)) from
    (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (by positivity))

lemma Fuel.steps (h : Clear X X lane (fun _ => a) S) (ha : 0 ≤ a) :
    Clear (slot X) (slot X) cost (gain a) (steps X S) :=
  h.slots.pow (fun _ => ha) (by
    simp only [Nat.cast_add, Nat.cast_one]
    refine ((Poly.refl _).add (.const cost 1)).of_le' fun i => ?_
    rw [abs_of_pos (by positivity)]
    exact add_le_add_left (le_add_of_nonneg_left (abs_nonneg _)) 1)

lemma Fast.rapid (h : Fast X S) (s : Speed) :
    Rapid X X s s (steps X S) := by
  obtain ⟨a,ha,hS⟩ := h.fast
  refine (hS.steps ha.le).quick (fun _ => h.nonneg _) (fun _ => h.nonneg _)
    (b := a) (fun _ => le_mul_of_one_le_left ha.le (by norm_cast; omega)) ?_
  exact mul_lt_of_lt_one_right s.pos (Real.exp_lt_one_iff.mpr (by linarith))


lemma Link.comp (h : Link X Y S T f) (k : Link Y Z T U g) :
    Link X Z S U (fun n => f n ≫ g n) where
  source := h.source
  target := k.target
  clear := by simpa using h.clear.comp k.clear (by simp)
  move n := by rw [← Category.assoc, h.move, Category.assoc, k.move, Category.assoc]

lemma Link.rapid (h : Link X Y S T f) (hst : s < t) :
    Rapid X Y s t (fun i => f i.1) :=
  h.clear.slots.quick (fun _ => h.source.nonneg _) (fun _ => h.target.nonneg _)
    (fun _ => le_rfl) (by simpa using show (s:ℝ) < t from hst)

@[reassoc]
lemma Link.steps_move (h : Link X Y S T f) (i : Slot) :
    steps X S i ≫ f i.1 = f i.1 ≫ steps Y T i := by
  unfold steps
  generalize i.2 + 1 = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, End.mul_def, pow_succ, End.mul_def, Category.assoc, ih,
      ← Category.assoc, h.move, Category.assoc]


/-- Prefix test: if f has a zero-delay section g and source powers
kill ker(f) through exponentially growing depths. -/
lemma Link.test_section (h : Link X Y S T f) {g : ∀ n, Y n ⟶ X n}
    (hg : Clear Y X lane (fun _ => 0) g) (eqn : ∀ n, g n ≫ f n = 𝟙 _)
    (gap : Gap X X (steps X S) (fun i => f i.1 ≫ g i.1 ≫ steps X S i)) :
    Test X Y S T f := by
  obtain ⟨a,ha,hS⟩ := h.source.fast
  refine ⟨_,a,ha,?_,gap,Gap.tail fun i _ => ?_⟩
  · simpa using hg.slots.comp (hS.steps ha.le) (by simp)
  · rw [Category.assoc, h.steps_move, ← Category.assoc, eqn, Category.id_comp]

/-- Prefix test: after enough powers, either direction can be
recovered through exponentially growing depths with an expensive
approximate inverse R. -/
lemma Link.test_recover (h : Link X Y S T f)
    {R : ∀ i : Slot, Y i.1 ⟶ X i.1} (ha : 0 < a)
    (hT : Clear Y Y lane (fun _ => a) T)
    (hR : Fuel (slot Y) (slot X) cost (fun _ => 0) (gain a) R)
    (h₁ : Gap X X (steps X S) (fun i => steps X S i ≫ f i.1 ≫ R i))
    (h₂ : Gap Y Y (steps Y T) (fun i => steps Y T i ≫ R i ≫ f i.1)) :
    Test X Y S T f := by
  refine ⟨fun i => steps Y T i ≫ R i,a,ha,?_,?_,?_⟩
  · simpa using (hT.steps ha.le).comp hR (by simp)
  · simpa only [h.steps_move_assoc] using h₁
  · simpa only [Category.assoc]

private lemma Gap.clip {F G G' : ∀ i : Slot, X i.1 ⟶ Y i.1}
    (h : Gap X Y F G) (ha : 0 < a) (b : ℝ)
    (he : ∀ i, b ≤ gain a i → G i = G' i) : Gap X Y F G' := by
  obtain ⟨p,c,hc,h⟩ := h
  refine ⟨p + Growth.const (b/a),c,hc,fun i y x hi ne => ?_⟩
  rw [Growth.add_apply,Growth.const_apply] at hi
  have hb : b ≤ gain a i := by
    apply (div_le_iff₀ ha).mp
    push_cast
    linarith [le_abs_self (b/a), p.nonneg |(i.1:ℝ)|]
  rw [← he i hb] at ne
  exact h i y x (by linarith [abs_nonneg (b/a)]) ne

lemma Link.rapid_test (h : Link X Y S T f) (k : Test X Y S T f) (s t : Speed) :
    ∃ L, Rapid Y X t s L ∧
      Gap X X (steps X S) (fun i => f i.1 ≫ L i) ∧
      Gap Y Y (steps Y T) (fun i => L i ≫ f i.1) := by
  obtain ⟨L,a,ha,hL,h₁,h₂⟩ := k
  let b := -2*Real.log ((s:ℝ)/2/t)
  refine ⟨_,hL.quickClip (fun _ => h.target.nonneg _) (fun _ => h.source.nonneg _)
    (b := b) ?_, h₁.clip ha b (by intro i hi; simp [hi]), h₂.clip ha b (by intro i hi; simp [hi])⟩
  have := s.pos
  have := t.pos
  rw [show -b/2 = Real.log ((s:ℝ)/2/t) by unfold b; ring,
    Real.exp_log (by positivity), mul_div_cancel₀ _ t.pos.ne']
  exact half_lt_self s.pos


/-! ## Composition and coherification -/

lemma Quick.comp {X Y Z : I → PropCat C}
    {F : ∀ i, X i ⟶ Y i} {G : ∀ i, Y i ⟶ Z i} {w w' : I → ℝ} {r : Speed}
    (h : Quick X Y s t u w F) (k : Quick Y Z t r u w' G) :
    Quick X Z s r u (fun i => w i + w' i) (fun i => F i ≫ G i) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  refine ⟨min c d,lt_min hc hd,?_⟩
  exact h.comp_min k

section
variable {F : ∀ i : Slot, X i.1 ⟶ Y i.1} {G : ∀ i : Slot, Y i.1 ⟶ Z i.1} {r : Speed}

lemma Rapid.cat (h : Rapid X Y s t F) (k : Rapid Y Z t r G) :
    Rapid X Z s r (fun i => F i ≫ G i) :=
  (Quick.comp h k).of_le (by simp)

lemma Tiny.pre (k : Tiny Y Z t r G) (h : Rapid X Y s t F) :
    Tiny X Z s r (fun i => F i ≫ G i) := by
  obtain ⟨p,c,hc,k⟩ := k
  exact ⟨p,c,hc,(Quick.comp h k).of_le (by simp)⟩

lemma Tiny.post (h : Tiny X Y s t F) (k : Rapid Y Z t r G) :
    Tiny X Z s r (fun i => F i ≫ G i) := by
  obtain ⟨p,c,hc,h⟩ := h
  exact ⟨p,c,hc,(Quick.comp h k).of_le (by simp)⟩
end

structure Ticket (X Y : ℤ → PropCat C) (S : ∀ n, End (X n)) (T : ∀ n, End (Y n))
    (f : ∀ n, X n ⟶ Y n) : Prop extends Link X Y S T f where
  gives (s t : Speed) (hst : s < t) : ∃ L, Rapid Y X t s L ∧
    Tiny X X s s (fun i => steps X S i - f i.1 ≫ L i) ∧
    Tiny Y Y t t (fun i => L i ≫ f i.1 - steps Y T i)

lemma Link.ticket (h : Link X Y S T f) (k : Test X Y S T f) :
    Ticket X Y S T f := by
  refine ⟨h,fun s t hst => ?_⟩
  obtain ⟨L,hL,h₁,h₂⟩ := h.rapid_test k s t
  refine ⟨L,hL,h₁.tiny (h.source.rapid _) ((h.rapid hst).cat hL), ?_⟩
  exact (h₂.tiny (h.target.rapid _) (hL.cat (h.rapid hst))).neg.congr (by simp)

private structure Level (C : Type*) [Category* C] [Preadditive C] [CostCat C] where
  lanes : ℤ → PropCat C
  sp : Speed

private instance : Category (Level C) where
  Hom A B := ∀ n, A.lanes n ⟶ B.lanes n
  id _ _ := 𝟙 _
  comp f g n := f n ≫ g n
  id_comp _ := funext fun _ => Category.id_comp _
  comp_id _ := funext fun _ => Category.comp_id _
  assoc _ _ _ := funext fun _ => Category.assoc ..

private abbrev lev (X : ℤ → PropCat C) (s : Speed) : Level C := ⟨X,s⟩


private def ctl : Control (Level C) where
  Good {A B} f := Rapid A.lanes B.lanes A.sp B.sp (fun i => f i.2 i.1)
  Rel {A B} f g := Tiny A.lanes B.lanes A.sp B.sp (fun i => f i.2 i.1 - g i.2 i.1)
  comp h k := h.cat k
  reindex p h hp := h.subseq p hp
  symm h := h.neg.congr (fun _ => neg_sub ..)
  trans h k := (h.add k).congr (fun _ => sub_add_sub_cancel ..)
  pre h k := (k.pre h).congr (fun _ => Preadditive.comp_sub ..)
  post h k := (h.post k).congr (fun _ => Preadditive.sub_comp ..)
  subseq p h hp := h.subseq p hp
  eqTail h k he := (Gap.tail (fun i hi => congrFun (he i.2 hi) i.1)).tiny h k

private abbrev op (X : ℤ → PropCat C) (s : Speed) (S : ∀ n, End (X n)) :
    End (lev X s) := S

private lemma iter_steps (s : Speed) (S : ∀ n, End (X n)) :
    iter (op X s S) = fun k n => steps X S (n,k) := by
  funext k
  unfold iter steps
  dsimp only
  generalize k+1 = m
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    rw [pow_succ, End.mul_def, ih]
    simp_rw [pow_succ, End.mul_def]
    rfl


private lemma Fast.powered (h : Fast X S) (s : Speed) :
    Powered ctl (op X s S) := by
  rw [Powered, iter_steps]
  exact h.rapid s

private lemma Link.inter (h : Link X Y S T f) (hst : s < t) :
    Inter ctl (op X s S) (op Y t T) f :=
  ⟨h.rapid hst, funext h.move⟩

private lemma Ticket.arrows (h : Ticket X Y S T f) (hst : s < t) :
    ∃ L, Gives ctl (op X s S) (op Y t T) f L := by
  obtain ⟨L,hL,h₁,h₂⟩ := h.gives s t hst
  exact ⟨fun k n => L (n,k), hL, by rw [iter_steps]; exact h₁, by rw [iter_steps]; exact h₂⟩

lemma Ticket.comp (h : Ticket X Y S T f) (k : Ticket Y Z T U g) :
    Ticket X Z S U (fun n => f n ≫ g n) := by
  refine ⟨h.toLink.comp k.toLink, fun s t hst => ?_⟩
  obtain ⟨r,hs,ht⟩ := exists_between hst
  obtain ⟨_,hf⟩ := h.arrows hs
  obtain ⟨_,hg⟩ := k.arrows ht
  obtain ⟨L,hL,h₁,h₂⟩ := hf.comp hg (h.source.powered _) (k.target.powered _)
    (h.inter hs) (k.inter ht)
  rw [iter_steps] at h₁ h₂
  exact ⟨fun i => L i.2 i.1, hL,h₁,h₂⟩

lemma Ticket.package (h : Ticket X Y S T f) (hst : s < t) :
    ∃ L, Package X Y s t S T f L := by
  have hS := h.source.powered s
  have hT := h.target.powered t
  obtain ⟨_,hg⟩ := h.arrows hst
  obtain ⟨L,⟨hL,h₁,h₂⟩,h₃,h₄⟩ := hg.coherent hS hT (h.inter hst)
  replace h₂ := ctl.symm h₂
  rw [iter_steps] at h₁ h₂
  exact ⟨fun n k => L k n,h.move, Rapid.swift hS.good 0, Rapid.swift hT.good 0,
    (h.rapid hst).swift 0, Rapid.swift hL, Tiny.swiftTail h₁, Tiny.swiftTail h₂,
    Tiny.swiftTail h₃, Tiny.swiftTail h₄⟩

end BSD.P4.Compare.Returns

end OAI.NumberTheory.BirchSwinnertonDyer
