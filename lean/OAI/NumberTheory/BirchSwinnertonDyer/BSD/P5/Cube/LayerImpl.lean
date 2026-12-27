module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Fired
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharpEval
public import OAI.NumberTheory.BirchSwinnertonDyer.NProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Tagged
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Pixel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Gain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.EvalRank

/-!
# Adaptive blocking for the axis layer estimate

Branch on each axis: continue the current block using its longer Kakeya
approximant, or close the block by taking an error term (and start a new
block on the next axis). Overflows: we can set approximants zero
beyond length cutoff (the expansion lemma itself just takes a
disagreement bound that is trivial beyond that length).

Expand into terms with charges: price estimate linear in charge,
support decaying exponentially in (charge times cutoff)
up to a factor exponential in the total number of axes.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P5.Cube

open Real Filter MeasureTheory P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Depth RankCat
open Fintype (card)

variable {κ J : Type} [Fintype κ] [Fintype J]

lemma select (e : J ↪ κ) :
    MeasurePreserving (fun x j => x (e j)) (prob κ) (prob J) := by
  classical
  let p x := x ∈ Set.range e
  let k : J ≃ Subtype p := Equiv.ofInjective _ e.injective
  let := Subtype.fintype p
  exact ((measurePreserving_piCongrLeft (fun _ => std) k).symm _).comp
    (measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ => std) p))

omit [Fintype κ] [Fintype J] in
lemma Ridge.pull (e : J → κ) {n} {r} (h : Ridge n r) :
    Ridge n (fun x => r (x ∘ e)) := by
  induction h with
  | zero => exact .zero
  | neg _ ih => exact ih.neg
  | add _ _ i j => exact i.add j
  | one q _ =>
    let p := q.comp (LinearMap.pi (fun j => LinearMap.proj (e j)) : (κ → ℝ) →ₗ[ℝ] (J → ℝ)).toAffineMap
    have l : (fun x => bit {y | 0 ≤ q y} (x ∘ e)) = bit {x | 0 ≤ p x} :=
      funext fun _ => bit_congr Iff.rfl
    rw [l]
    by_cases z : p = 0
    · rw [z, show {x | 0 ≤ (0 : Score κ) x} = {x | 0 ≤ AffineMap.const ℝ _ (1:ℝ) x} by simp]
      exact .one _ (fun e => by simpa using DFunLike.congr_fun e 0)
    · exact .one p z

def ink (f : (κ → ℝ) → ℤ) := (prob κ).real (Function.support f)

open Set Function in
lemma ink_mul {s t : Set κ} {f g : (κ → ℝ) → ℤ}
    (hf : DependsOn f s) (hg : DependsOn g t) (d : Disjoint s t) :
    ink (f*g) = ink f * ink g := by
  classical
  obtain ⟨F,rfl⟩ := dependsOn_iff_exists_comp.mp hf
  obtain ⟨G,rfl⟩ := dependsOn_iff_exists_comp.mp (hg.mono d.symm.subset_compl_right)
  let e : (κ → ℝ) ≃ᵐ ((s → ℝ) × (↥(sᶜ) → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd _ (· ∈ s)
  have he : MeasurePreserving e (prob κ) ((prob s).prod (prob ↥(sᶜ))) :=
    measurePreserving_piEquivPiSubtypeProd _ _
  have rect (a : Set (s → ℝ)) (b : Set (↥(sᶜ) → ℝ)) :
      (prob κ).real (s.domRestrict ⁻¹' a ∩ sᶜ.domRestrict ⁻¹' b) =
        (prob s).real a * (prob ↥(sᶜ)).real b := by
    change (prob κ (e ⁻¹' (a ×ˢ b))).toReal = _
    rw [← e.map_apply, he.map_eq, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  rw [ink, ink, ink, Pi.mul_def, support_mul, support_comp_eq_preimage, support_comp_eq_preimage, rect]
  congr 1
  · simpa using (rect (support F) univ).symm
  · simpa using (rect univ (support G)).symm

section
variable {C : Type*} [Category* C] [Preadditive C] [Price C] {X : C}

/-- Cost at charge q with base overhead B. -/
def Mint (B q : ℝ) (f : X ⟶ X) : Prop :=
  ∀ s : ℝ, 0 ≤ s → price f (q * (s+B)) (q * exp (-s))

lemma Mint.mul {f g : End X} {B q r : ℝ} (h : Mint B q f) (k : Mint B r g) :
    Mint B (q+r) (f*g) := by
  intro s hs
  rw [add_comm q, add_mul, add_mul]
  exact price_comp (k s hs) (h s hs)

lemma Mint.error {f g h : End X} {B : ℝ} (hf : Mint B 1 f) (hg : Mint B 1 g)
    (hh : Mint B 1 h) (hb : 1 ≤ B) :
    Mint B 3 (f*g - h) := by
  intro s hs
  rw [show (3 : ℝ) = 1+1+1 by norm_num, add_mul _ 1 (exp _), sub_eq_add_neg]
  refine price_add (hf.mul hg s hs) (price_neg (hh s hs)) ?_
  have le := exp_le_exp.mpr (show 1 * (s+B) ≤ (1+1) * (s+B) by linarith)
  refine (add_le_add le_rfl le).trans ?_
  rw [add_mul (1+1),exp_add,← mul_two]
  gcongr
  linarith [Real.add_one_le_exp (1 * (s+B))]

end

variable {R : Realization} {D : R.Rect}

open Finset

abbrev bill (f : End (R.V D)) : End (Tagged.obj D.volume (R.V D)) :=
  tag D.volume f

variable {b : Board D κ} {j : J ↪ κ} {t : J → ℝ} {B k : ℝ}

/-- Target symbol on a block. -/
def aim (j : J ↪ κ) (t : J → ℝ) (s : Finset J) := ∏ i ∈ s, led (j i) (t i)

/-- One block approximant, with measure-of-exception bound. -/
def Near (b : Board D κ) (j : J ↪ κ) (t : J → ℝ) (B k : ℝ) (s : Finset J)
    (f : End (R.V D)) : Prop :=
  Mint B 1 (bill f) ∧
  ∃ a, Pixel b f a ∧ DependsOn a (j '' s) ∧
    wrong (aim j t s) a ≤ exp (s.card - k) / 2

omit [Fintype J]

lemma near_empty (hb : 1 ≤ B) : Near b j t B k ∅ 1 := by
  refine ⟨fun s hs => price_mono (price_id _) (by linarith) (by positivity),
    1,.one b,fun _ _ _ => rfl, ?_⟩
  simp [wrong,aim]
  positivity

lemma near_zero (s : Finset J) (hs : k + 1 ≤ s.card) :
    Near b j t B k s 0 := by
  refine ⟨fun _ _ => price_mono (price_zero _) le_rfl (by positivity),
    0,.zero b,fun _ _ _ => rfl, ?_⟩
  exact measureReal_le_one.trans (by linarith [Real.add_one_le_exp (s.card - k)])

omit [Fintype κ] in
lemma aim_eq (s : Finset J) :
    aim j t s = fun x => lower (fun i : s => t i) (fun i => x (j i)) := by
  funext x
  simp only [aim,led,lower,bit,prod_apply]
  by_cases h : (fun i : s => x (j i)) ≤ (fun i : s => t i)
  · rw [Set.indicator_of_mem (show (fun i : s => x (j i)) ∈ _ from h)]
    exact prod_eq_one fun i hi => Set.indicator_of_mem (show x ∈ _ from h ⟨i,hi⟩) _
  · rw [Set.indicator_of_notMem (show (fun i : s => x (j i)) ∉ _ from h)]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero i.property (Set.indicator_of_notMem (show x ∉ _ from hi) _)

lemma near_ridge [R.World] (s : Finset J)
    {n : ℕ} {g : (s → ℝ) → ℤ} (r : Ridge n g)
    (size : 2 * log (1+n) ≤ B)
    (h : wrong (lower (fun i : s => t i)) g ≤ exp (s.card - k) / 2) :
    ∃ f, Near b j t B k s f := by
  let e : s ↪ κ := (Function.Embedding.subtype _).trans j
  obtain ⟨f,p,v⟩ := (r.pull e).pixel b
  refine ⟨f,fun u _ => ?_,_,p,?_,?_⟩
  · refine price_tag.mpr ⟨by positivity,price_mono (v u)
      (by simpa) ?_⟩
    rw [abs_of_nonneg D.volume_nonneg, one_mul]
  · intro x y hx
    exact congrArg g (funext fun i => hx _ ⟨_,i.property,rfl⟩)
  rw [aim_eq]
  exact ((select e).measureReal_preimage
    (measurableSet_eq_fun (lower_measurable _) r.measurable).compl.nullMeasurableSet).le.trans h

/-- The property the expansion terms will have. -/
def Charged (b : Board D κ) (j : J ↪ κ) (B k : ℝ) (s : Finset J)
    (f : End (R.V D)) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧ d ≤ s.card ∧ Mint B (1+3*d) (bill f) ∧
    ∃ a, Pixel b f a ∧ DependsOn a (j '' s) ∧ ink a ≤ exp (s.card - d*k)

variable [DecidableEq J] {s r : Finset J} {i : J}
variable {f p g y : End (R.V D)}

omit [DecidableEq J] in
lemma Near.charged (h : Near b j t B k s f) :
    Charged b j B k s f :=
  let ⟨m,a,p,e,_⟩ := h
  ⟨0,le_rfl,by positivity,by simpa,a,p,e,
    measureReal_le_one.trans (one_le_exp_iff.mpr (by simp))⟩

private lemma ink_error {a a' : (κ → ℝ) → ℤ} (hi : i ∉ s) :
    ink (a * led (j i) (t i) - a') ≤ wrong (aim j t s) a + wrong (aim j t (insert i s)) a' := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le ..)
  intro x hx
  by_cases eq : aim j t s x = a x
  · right
    have e : aim j t (insert i s) = led (j i) (t i) * aim j t s := prod_insert hi
    rw [e]
    simpa only [_root_.Set.mem_ofPred,Function.mem_support,Pi.sub_apply,sub_ne_zero,Pi.mul_apply,eq,mul_comm] using hx
  exact Or.inl eq

lemma Charged.step [R.World] (hb : 1 ≤ B)
    (hf : Near b j t B k s f) (hp : Pixel b p (led (j i) (t i)))
    (hg : Near b j t B k (insert i s) g) (hi : i ∉ s)
    (hy : Charged b j B k r y) (dis : Disjoint (insert i s) r) :
    Charged b j B k (insert i s ∪ r) ((f*p - g)*y) := by
  obtain ⟨m,a,h,da,e⟩ := hf
  obtain ⟨m',a',h',da',e'⟩ := hg
  have hm : Mint B 1 (bill p) := by
    intro u _
    refine price_tag.mpr ⟨by positivity,price_mono (led_price _ _ hp u) (by linarith) ?_⟩
    rw [abs_of_nonneg D.volume_nonneg, one_mul]
  let A := a * led (j i) (t i) - a'
  have dep : DependsOn A (j '' (insert i s : Finset J)) := by
    intro x y ex
    refine congrArg₂ (· - ·) (congrArg₂ (· * ·)
      (da (fun l hl => ?_)) (bit_congr ?_)) (da' ex)
    · obtain ⟨_,hl,rfl⟩ := hl
      exact ex _ ⟨_, mem_insert_of_mem hl, rfl⟩
    · simp [ex (j i) ⟨_, mem_insert_self .., rfl⟩]
  have bound : ink A ≤ exp ((insert i s).card - k) := by
    refine (ink_error hi).trans ((add_le_add e e').trans ?_)
    conv_rhs => rw [← add_halves (exp _)]
    gcongr
    exact subset_insert _ _
  obtain ⟨d,hd,dr,v,c,P,dc,bd⟩ := hy
  refine ⟨1+d,by positivity, ?_, ?_, A*c, ((h.mul hp).sub h').mul P, ?_, ?_⟩
  · rw [card_union_of_disjoint dis, card_insert_of_notMem hi]
    push_cast
    linarith
  · rw [show 1+3*(1+d) = 3 + (1+3*d) by ring]
    exact (m.error hm m' hb).mul v
  · intro x y ex
    rw [coe_union, Set.image_union] at ex
    exact congrArg₂ (· * ·) (dep fun l hl => ex _ (.inl hl)) (dc fun l hl => ex _ (.inr hl))
  rw [ink_mul dep dc, card_union_of_disjoint dis]
  · refine (mul_le_mul bound bd measureReal_nonneg (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp, Nat.cast_add]
    exact le_of_eq (by ring)
  exact Set.disjoint_image_of_injective j.injective (by simpa using dis)

lemma expand [R.World] {u : J → End (R.V D)} (hb : 1 ≤ B)
    (leds : ∀ i, Pixel b (u i) (led (j i) (t i)))
    (approx : ∀ block, ∃ g, Near b j t B k block g)
    (dis : Disjoint s r) (start : Near b j t B k s f) :
    ∃ (A : Type) (_ : Fintype A) (x : A → End (R.V D)),
      card A = 2 ^ r.card ∧ ∑ l, x l = f * nprod r u ∧
      ∀ l, Charged b j B k (s ∪ r) (x l) := by
  induction r using Finset.induction_on generalizing s f with
  | empty =>
    exact ⟨Unit,inferInstance,fun _ => f,by simp,by simp,fun _ => by simpa using start.charged⟩
  | @insert i r hi ih =>
    obtain ⟨is,sr⟩ := disjoint_insert_right.mp dis
    obtain ⟨g,hg⟩ := approx (insert i s)
    have ir := disjoint_insert_left.mpr ⟨hi,sr⟩
    obtain ⟨A,_,x,nA,sx,cx⟩ := ih ir hg
    obtain ⟨Z,_,y,nZ,sy,cy⟩ := ih (by simp) (near_empty hb)
    rw [one_mul] at sy
    rw [empty_union] at cy
    rw [union_insert, ← insert_union]
    refine ⟨A ⊕ Z,inferInstance,Sum.elim x (fun l => (f * u i - g) * y l),
      by rw [Fintype.card_sum,nA,nZ,card_insert_of_notMem hi,pow_succ,mul_two],
      ?_, ?_⟩
    · rw [Fintype.sum_sum_type, nprod_insert (fun _ _ _ => (leds _).comm (leds _)) hi]
      simp only [Sum.elim_inl,Sum.elim_inr,sx, ← mul_sum,sy]
      rw [← add_mul, add_sub_cancel, mul_assoc]
    · rintro (a|z)
      · exact cx a
      · exact Charged.step hb start (leds _) hg is (cy z) ir

end BSD.P5.Cube

open CategoryTheory
namespace BSD.P5.Cube

open Real Filter MeasureTheory P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Depth RankCat
open Fintype (card)

/-- Choose cutoff exponent k=δ logpace. Kakeya cost in this regime is
linear in the scale, at error exp(−k)/2. -/
lemma regime :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧
      ∀ (u : ℝ) (A : Type) [Fintype A], card A ≤ δ * logpace u + 1 →
      ∀ v : A → ℝ, 0 ≤ v → v ≤ 1 →
      ∃ n : ℕ, 2 * log (1+n) ≤ B * pace u ∧
        ∃ g, Ridge n g ∧ wrong (lower v) g ≤ exp (-(δ * logpace u)) / 2 := by
  obtain ⟨C,hc,h⟩ := kakeya_lower
  have cp : 0 < (C:ℝ) := by exact_mod_cast hc
  let δ := (2 * (C:ℝ))⁻¹
  let B := 2 * (4^C * exp 1)
  refine ⟨δ,B,by unfold δ; positivity,
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by simp)), ?_⟩
  intro u A _ ca v lo hi
  let k := δ * logpace u
  have kp : 0 < k := by unfold k δ; positivity
  obtain ⟨n,b,g,r,e⟩ := h A v (exp (-k) / 2) lo hi (by positivity)
    (by gcongr; exact exp_lt_one_iff.mpr (neg_neg_of_pos kp))
  refine ⟨n,?_,g,r,e⟩
  change _ ≤ k + 1 at ca
  have l : card A + (1 : ℝ) ≤ 2 * exp k := by linarith [Real.add_one_le_exp k]
  calc
    _ ≤ 2 * (4 * exp (2*k))^C := by
      refine mul_le_mul_of_nonneg_left (b.trans ?_) (by norm_num)
      rw [exp_neg]
      apply pow_le_pow_left₀ (by positivity)
      rw [two_mul k, exp_add]
      field_simp
      linarith
    _ = B * pace u := by
      rw [mul_pow, ← exp_nat_mul,
          show (C : ℝ) * (2 * k) = logpace u by unfold k δ; field_simp,
          logpace, exp_add, exp_log (pace_pos _)]
      unfold B
      ring

section

variable {I C : Type*} [Category* C] [Preadditive C] [Price C]
variable {t n : I → ℝ} {δ B : ℝ} {X : I → C} {f : ∀ i, X i ⟶ X i}

def Leaf (δ B u N : ℝ) {x : C} (w : x ⟶ x) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧ d ≤ N ∧ Mint (B * pace u) (1+3*d) w ∧
    CanShrink w (exp (N - d * (δ * logpace u)))

/-- Each term is affordable at our subquadratic rate. Combine
the two estimates by truncating on charge, with truncation depending
on requested tolerance. -/
lemma subQ_leaf (δp : 0 < δ) (bp : 1 ≤ B) (len : Lin t n)
    (h : ∀ i, Leaf δ B (t i) (n i) (f i)) : SubQ t f := by
  classical
  choose d hd dn m low using h
  have nn (i) : 0 ≤ 1 + 3*d i := by specialize hd i; positivity
  have paid : Paid .lin t (fun i => 1 + 3*d i) f := by
    refine ⟨nn,fun M => ⟨_,
      ((lin_pace id).const_mul |M|).add ((lin_pace id).const_mul B),
      fun _ => by have := zero_le_one.trans bp; positivity, fun i => ?_⟩⟩
    exact price_mono (m i (|M| * pace (t i)) (by positivity)) le_rfl
      (mul_le_mul_of_nonneg_left (by rw [← neg_mul]; gcongr; exact le_abs_self _) (nn i))
  have dl : Lin t d := len.of_le' (fun i => by rw [abs_of_nonneg (hd i)]; exact dn _)
  refine Affordable.of_approx (paid.mild
    ((Lin.const _ _).add (dl.const_mul 3)).poly) (fun L => ?_)
  obtain ⟨A,_,ha⟩ := len
  let p i := d i ≤ (A + L) / δ * spiral (t i)
  refine ⟨fun i => if p i then f i else 0, Affordable.cases p ?_ ?_, ?_⟩
  · refine ((paid.reindex (Subtype.val (p:=p))).subQ
      ((Sublin.const _ _).add (Sublin.const_mul ⟨(A + L) / δ,fun i => ?_⟩ _))).congr
      (fun i => (_root_.ite_eq_left i.property).symm)
    exact (abs_of_nonneg (hd i)).trans_le i.property
  · exact Affordable.zero.congr (fun i => (_root_.ite_eq_right i.property).symm)
  · refine .of_forall fun i => ?_
    dsimp only
    split
    · rw [sub_self]
      intro s b v
      have z := price_comp v (price_zero (Y:=X i) (-s))
      simp only [add_neg_cancel, add_zero, Limits.comp_zero] at z
      exact price_mono z le_rfl (le_add_of_nonneg_right (by positivity))
    · rename_i hi
      rw [sub_zero]
      refine (low i).mono (exp_le_exp.mpr ?_)
      have a : n i ≤ A * pace (t i) := (le_abs_self _).trans (ha i)
      have b := mul_le_mul_of_nonneg_right (not_le.mp hi).le
        (show 0 ≤ δ * logpace (t i) by positivity)
      rw [mul_mul_mul_comm, spiral_mul_logpace, div_mul_cancel₀ _ δp.ne'] at b
      linarith

lemma close (δp : 0 < δ) (bp : 1 ≤ B)
    {m : I → ℕ} (sz : Lin t (fun i => m i))
    (dec : ∀ i, ∃ (A : Type) (_ : Fintype A) (x : A → (X i ⟶ X i)),
      card A = 2 ^ m i ∧ ∑ a, x a = f i ∧
      ∀ a, Leaf δ B (t i) (m i) (x a)) :
    SubQ t f := by
  choose A _ x n e w using dec
  have size : ExpLin t (fun i => card (A i)) := by
    simp only [n,Nat.cast_pow,Nat.cast_ofNat]
    exact expLin_pow sz 2
  have terms := subQ_leaf δp bp (sz.comp (Sigma.fst (β:=A)))
    (f:=fun a => x a.1 a.2) (fun _ => w _ _)
  exact (Affordable.sum size terms).congr e

end

variable {R : Realization} [R.World] {I : Type*} {t : I → ℝ}
variable {J : I → Type} [∀ i, Fintype (J i)] {D : I → R.Rect}

open P3.Vol in
omit [R.World] in
lemma shrink {D : R.Rect} (f : End (R.V D)) : CanShrink f (rk f) :=
  Ban.canShrink (R.V D).finite f.arch

theorem subQ_layer_pos (pos : ∀ i, 0 < (D i).volume)
    (sz : Lin t (fun i => card (J i)))
    (l : ∀ i, J i ↪ ℝ) {f : ∀ i, J i → End (R.V (D i))}
    (h : ∀ i j, Box.Fired R.VDiagram (l i j) (f i j)) :
    SubQ t (fun i => tag (D i).volume (nprod Finset.univ (f i))) := by
  classical
  obtain ⟨δ,B,δp,bp,k⟩ := regime
  refine close δp bp sz (fun i => ?_)
  obtain ⟨κ,_,b,j,p⟩ := extend (pos i) (l i) (h i)
  choose v hv led using p
  have approx (s) : ∃ g, Near b j v (B * pace (t i)) (δ * logpace (t i)) s g := by
    rcases le_total (s.card : ℝ) (δ * logpace (t i) + 1) with hs|hs
    · obtain ⟨n,hc,G,r,hG⟩ := k (t i) s (by simpa)
        (fun a => v a) (fun a => (hv _).1) (fun a => (hv _).2)
      exact near_ridge s r hc (hG.trans (by gcongr; linarith))
    exact ⟨0,near_zero s hs⟩
  have hb := one_le_mul_of_one_le_of_one_le bp (one_le_pace (t i))
  obtain ⟨A,_,x,n,e,w⟩ := expand hb led approx (r:=Finset.univ)
    (by simp) (near_empty hb)
  rw [Finset.empty_union] at w
  refine ⟨A,inferInstance,fun a => bill (x a),by simpa,?_,fun a => ?_⟩
  · rw [one_mul] at e; exact e
  obtain ⟨d,hd,ds,m,c,p,_,bd⟩ := w a
  rw [Finset.card_univ] at ds bd
  refine ⟨d,hd,ds,m,CanShrink.tag ((shrink _).mono ?_) (by positivity)⟩
  rw [abs_of_pos (pos _)]
  exact p.rank_le.trans (mul_le_mul_of_nonneg_left bd (pos _).le)

omit [R.World] in
lemma zeroVolume {D : R.Rect} (h : ¬0 < D.volume) (f : End (R.V D)) : 0 = f := by
  have e : rk f ≤ D.volume := by
    rw [← Category.id_comp f,← R.vol_volume, ← R.V_dim, ← P3.Vol.Lat.rank_id]
    exact rk_comp_le_left ..
  exact ((rk_eq_zero _).mp (le_antisymm (e.trans (not_lt.mp h)) (rk_nonneg _))).symm

public theorem subQ_layerImpl
    (sz : Lin t (fun i => card (J i)))
    (l : ∀ i, J i ↪ ℝ) {f : ∀ i, J i → End (R.V (D i))}
    (h : ∀ i j, Box.Fired R.VDiagram (l i j) (f i j)) :
    SubQ t (fun i => tag (D i).volume (nprod Finset.univ (f i))) :=
  .cases (fun i => 0 < (D i).volume)
    (subQ_layer_pos Subtype.property (sz.comp Subtype.val) (fun _ => l _) (fun _ => h _))
    (Affordable.zero.congr (fun i => zeroVolume i.property _))

end BSD.P5.Cube

end OAI.NumberTheory.BirchSwinnertonDyer
