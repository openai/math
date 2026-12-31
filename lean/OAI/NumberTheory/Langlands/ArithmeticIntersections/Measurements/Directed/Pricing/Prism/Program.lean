module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Battery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Plain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Desk.Normalize

@[expose] public section

noncomputable section

/-!
# The curvature stacked test on register-wise matrix sandwiches.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

open Tensor (Format)
open Player

variable {I : Type}

/-- One local register's stacked matrices. -/
structure Slice (t : Timer I) (b : ℕ) (L : Label I) (d : Letter) where
  send (i : I) : L i → Matrix (idle t d b i) (full t d i) ℚ
  take (i : I) : L i → Matrix (full t d i) (idle t d b i) ℚ

variable {t : Timer I} {b : ℕ} {L : Label I}

abbrev idleFin (t : Timer I) (d : Letter) (b : ℕ) (i : I) :
    Fintype (idle t d b i) := Fintype.ofFinite _

attribute [local instance] idleFin

namespace Slice

variable {d : Letter} (p : Slice t b L d)

def reads (u v : Info L) : Prop :=
  (∀ i l m, (u i).r l m → p.send i l = p.send i m) ∧
  (∀ i l m, (v i).r l m → p.take i l = p.take i m)

abbrev action (i l) := p.take i l * p.send i l

abbrev stack : Stack Label.one L :=
  ⟨main t d, middle t d b, main t d, -(b*d.size), b*d.size,
    fun i _ l => (p.send i l).submatrix (buffer t d b i).index (battery t d i).index,
    fun i _ l => (p.take i l).submatrix (battery t d i).index (buffer t d b i).index⟩

lemma valid {u v} (h : p.reads u v) : p.stack.Valid t u v := by
  refine ⟨⟨main_valid ..,middle_valid ..,(step ..).symm⟩,
    ⟨middle_valid .., main_valid .., step ..⟩, ?_, ?_⟩
  · intro i s l m eq; exact congrArg (fun x => Matrix.submatrix x _ _) (h.1 i l m eq)
  · intro i s l m eq; exact congrArg (fun x => Matrix.submatrix x _ _) (h.2 i l m eq)

end Slice

variable {ι : Type}

abbrev Slices (t : Timer I) (b : ℕ) (L : Label I) (d : ι → Letter) :=
  ∀ j, Slice t b L (d j)

variable {d : ι → Letter}

def slide (p : Slices t b L d) (i : I) (l : L i) : film t d i :=
  Matrix.of fun y x => ∏ᶠ j, (p j).action i l (y j) (x j)

lemma slide_reindex (p : Slices t b L d)
    {s : Shape} (e : s.pos ≃ ι) (i l) :
    slide (fun j => p (e j)) i l =
      (slide p i l).submatrix (post t e d i) (post t e d i) := by
  ext y x
  simp only [slide,Matrix.of_apply,Matrix.submatrix_apply]
  rw [← finprod_comp_equiv e (f := fun j => (p j).action i l _ _)]
  apply finprod_congr
  intro j
  have z (u) : post t e d i u (e j) = u j :=
    Equiv.piCongrLeft_apply_apply (fun j => full t (d j) i) e u j
  exact congrArg₂ _ (z y).symm (z x).symm

section
variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type}

omit [QLinear C] in
private lemma relocate_pair {A B A' B' : C} (e : A = A') (g : B = B') (x y) :
    relocate C (congrArg₂ (· ⊗ₒ ·) e g) (x ⊗ₐ y) =
      relocate C e x ⊗ₐ relocate C g y := by cases e; cases g; rfl

abbrev stageOffer (C : Ac.{0}) [Tensor C] [QLinear C] (h : ℝ) (s : Shape)
    (d : s.pos → Letter) (x : s.pos → H) (p : Slices t b L d) :
    Offer C H (Label.one ×ₗ L) :=
  ⟨⟨shelf t s d x, shelf t s d x, 0, ∑ j, h * (b * (d j).size)⟩,
    fun i l => showTape t C s d x i (slide p i l.2)⟩

omit [QLinear C] in
private lemma offer_ext {A : Rack I C H} {a a' b b' : ℝ}
    {f g : ∀ i, L i → _} (ha : a = a') (hb : b = b') (h : ∀ i l, f i l = g i l) :
    (⟨⟨A,A,a,b⟩,f⟩ : Offer C H L) = ⟨⟨A,A,a',b'⟩,g⟩ := by
  rw [ha,hb,show f = g from funext fun i => funext (h i)]

variable (C)

private lemma stage_pair (h : ℝ) (m n : Shape)
    (d : (m.pair n).pos → Letter) (x : (m.pair n).pos → H) (p : Slices t b L d) :
    stageOffer C h (m.pair n) d x p =
      (stageOffer C h m (d ∘ Sum.inl) (x ∘ Sum.inl) (fun j => p (.inl j))).pair
      (stageOffer C h n (d ∘ Sum.inr) (x ∘ Sum.inr) (fun j => p (.inr j))) := by
  refine offer_ext (zero_add _).symm (Fintype.sum_sum_type (fun j : m.pos ⊕ n.pos =>
    h * (b * (d j).size))) (fun i l => ?_)
  change showTape t C (m.pair n) d x i _ =
    showTape t C m (d ∘ Sum.inl) (x ∘ Sum.inl) i _ ⊗ₐ
    showTape t C n (d ∘ Sum.inr) (x ∘ Sum.inr) i _
  simp only [showTape,Box.Model.mat]
  rw [← relocate_pair, ← Box.mat_kronecker]
  apply congrArg (relocate C _)
  apply congrArg (Box.mat C _ _)
  ext a a'
  change (∏ᶠ j : m.pos ⊕ n.pos, (_ : ℚ)) = (∏ᶠ _ : m.pos, (_ : ℚ)) * ∏ᶠ _ : n.pos, (_ : ℚ)
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  rfl

private lemma stage_one (h : ℝ) (d : Shape.one.pos → Letter) (x : Shape.one.pos → H)
    (p : Slices t b L d) : stageOffer C h .one d x p = .one := by
  refine offer_ext rfl (Fintype.sum_empty _) (fun i l => ?_)
  change Box.mat C .one .one _ = aid _
  let : DecidableEq Box.one.Ix := inferInstanceAs (DecidableEq Unit)
  refine Eq.trans ?_ (Box.mat_id C _)
  congr 1
  ext ⟨⟩ ⟨⟩
  rw [Matrix.one_apply_eq]
  change (∏ᶠ _ : Empty, _) = _
  rw [finprod_eq_prod_of_fintype,Fintype.prod_empty]

private lemma stage_leaf (h : ℝ) (d : Shape.leaf.pos → Letter) (x : Shape.leaf.pos → H)
    (p : Slices t b L d) :
    stageOffer C h .leaf d x p = (p ()).stack.offer C (x ()) 0 h := by
  refine offer_ext (neg_add_cancel _).symm ?_ (fun i l => ?_)
  · rw [Fintype.sum_unique, zero_mul, zero_add]
  change Box.mat .. = Box.mat ..
  apply congrArg (Box.mat C _ _)
  ext a a'
  change (∏ᶠ _ : Unit, _) = _
  rw [finprod_eq_prod_of_fintype,Fintype.prod_unique]
  exact ((buffer t (d ()) b i).index.sum_comp (fun z =>
    (p ()).take i l.2 ((battery t (d ()) i).index a) z *
    (p ()).send i l.2 z ((battery t (d ()) i).index a'))).symm

end

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H}

private abbrev Absorb (P Q : Player w L) := (P * Q).Ahead P

private lemma both {P Q R : Player w L} (hq : Absorb P Q) (hr : Absorb P R) :
    Absorb P (Q*R) :=
  (Sim.rassoc ..).ahead.trans ((hq.right _).trans hr)

variable [TableLaw w] {h : ℝ}

private lemma project (m : Modest w.t L) (hh : 0 ≤ h) (D : Desk (H × ℝ) L)
    (s : Shape) (d : s.pos → Letter) (x : s.pos → H) (p : Slices w.t b L d)
    (hp : ∀ j, (p j).reads (D.hear (x j,0)) (D.hear (x j,h))) :
    ∃ P, Absorb (D.play w) P ∧ P.permits (stageOffer C h s d x p) := by
  induction s with
  | one =>
    rw [stage_one]
    exact ⟨1,(Sim.unit _).ahead,rfl⟩
  | leaf =>
    rw [stage_leaf]
    refine ⟨stacked w (x ()) 0 h _ _, ?_, ⟨_, (p ()).valid (hp ()), rfl⟩⟩
    exact ((split_stack m _ hh _ _).left _).trans (both (D.absorb m _) (D.absorb m _))
  | pair s t l r =>
    rw [stage_pair]
    obtain ⟨_,a,b⟩ := l _ (x ∘ Sum.inl) (fun j => p (.inl j)) (fun j => hp _)
    obtain ⟨_,c,e⟩ := r _ (x ∘ Sum.inr) (fun j => p (.inr j)) (fun j => hp _)
    exact ⟨_,both a c,permits.mul b e⟩

lemma stack_bound [Finite ι] (lists : ListedMarket w) (deals : Contracts w)
    (hh : 0 ≤ h) {K : Type} [Finite K] {F : Format (H × ℝ) K}
    {q : K → ℚ} {a : ℝ} (price : (market w).val .one .one F 0 (quant C q) ≤ ↑a)
    {s : Shape} (e : s.pos ≃ ι) (x : ι → H) (p : Slices w.t b (words w.t K) d)
    (hp : ∀ j, (p j).reads (Desk.specs w.t F (x j,0)) (Desk.specs w.t F (x j,h)))
    {z : ∀ i, film w.t d i}
    (hz : ∀ᶠ i in w.t.fl, z i = ∑ᶠ l, weight q i l • slide p i l) :
    small w e d x z (a - ∑ᶠ j, h * (b * (d j).size)) := by
  let D := Desk.canonical w.t F
  have fits : D.Fits F := Desk.fits_canonical ..
  obtain ⟨P,g,r⟩ := project (modest_words ..) hh D s (d ∘ e) (x ∘ e) (fun j => p (e j))
    (fun j => by rw [show D.hear = _ from fits]; exact hp _)
  have ahead : P.Ahead (D.play w) :=
    (((Sim.pad P).trans ((D.pad w).left _)).trans (Sim.comm ..)).ahead.trans g
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  refine bound lists deals fits price ahead r (showSafe w e d x z) ?_
  filter_upwards [hz] with i hi
  change play C w.t e d x i (z i) = _
  let := Fintype.ofFinite ((words w.t K) i)
  rw [hi, finsum_eq_sum_of_fintype, map_sum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun l _ => ?_
  change _ = _ • showTape w.t C s (d ∘ e) (x ∘ e) i (slide (fun j => p (e j)) i l)
  rw [map_smul, slide_reindex p e i l]
  rfl

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# Tagging gate blocks. Each active bin maps to a single stacked pricing test.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

open Curvature Classical
open Tensor (Format)

variable {I ι H : Type}

abbrev tags (k : ℕ) := Fin k → Bool

set_option backward.isDefEq.respectTransparency.types false in
lemma card_tags (k : ℕ) : Nat.card (tags k) = 2 ^ k := by
  simp [tags, Nat.card_eq_fintype_card]

abbrev slots (t : Timer I) (b : ℕ) (i : I) := (phase t i).pos × Fin b

lemma card_slots (t : Timer I) (b : ℕ) (i : I) : Nat.card (slots t b i) = b * t.n i := by
  simp [slots, Nat.card_eq_fintype_card, card_phase, Nat.mul_comm]

abbrev titles (t : Timer I) (k : ℕ) := words t (tags k)

lemma card_titles (t : Timer I) (k : ℕ) (i : I) :
    Nat.card (titles t k i) = 2 ^ (k * t.n i) := by
  change Nat.card ((phase t i).pos → tags k) = _
  rw [Nat.card_fun,card_tags,Nat.card_eq_fintype_card,card_phase,pow_mul]

variable [Finite ι] [Nonempty ι]

abbrev key (d : ι → Letter) := ∀ j, (d j).sym

abbrev board (x : ι → H) (h : ℝ) :=
  sites (points x 0) (points x h)

omit [Nonempty ι] in
lemma low (x : ι → H) (h) (j) : (x j,0) ∈ board x h := by
  simp only [board,sites,Finset.mem_union,Set.Finite.mem_toFinset]
  exact Or.inl ⟨j,rfl⟩

omit [Nonempty ι] in
lemma high (x : ι → H) (h) (j) : (x j,h) ∈ board x h := by
  simp only [board,sites,Finset.mem_union,Set.Finite.mem_toFinset]
  exact Or.inr ⟨j,rfl⟩

abbrev page (d : ι → Letter) (b k : ℕ) :=
  tags k × (Fin b → key d × key d)

abbrev program (d : ι → Letter) (b k : ℕ) (x : ι → H) (h : ℝ) :
    Format (H × ℝ) (page d b k) :=
  (Format.diag (board x h) ⟨_,low x h (Classical.arbitrary ι)⟩).prod
    ((placard d x h).pow b)

variable {d : ι → Letter} {b k : ℕ}

abbrev text (g : RatGate (dims d)) (b k) (z : page d b k) :=
  1 * Tensor.tpow (coeffs g) b z.2

abbrev tagPrice (p : Plain H) (x : ι → H) (h : ℝ) (k : ℕ) :=
  p.width .trivial (board x h) * (k * log 2)

lemma program_price {C : Ac.{0}} [Tensor C] [QLinear C] [Zero H]
    {w : World I C H} {p : Plain H} (pr : Projection w p)
    (g : RatGate (dims d)) (x : ι → H) (h : ℝ) (b k : ℕ) :
    (market w).val .one .one (program d b k x h) 0 (quant C (text g b k)) ≤
      ↑(tagPrice p x h k + b * level p x h g) := by
  erw [← pr.ordinal, program, pr.law.prod _ _ (fun _ => 1),pr.diag,
    card_tags, Nat.cast_pow, Nat.cast_ofNat, log_pow, WithBot.coe_add]
  apply add_le_add le_rfl
  rw [Format.pow, Tensor.tpow, pr.pi]
  refine (Finset.sum_le_sum fun _ _ => level_ge p x h g).trans ?_
  rw [← WithBot.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

abbrev Roles (t : Timer I) (d : ι → Letter) (b : ℕ) (i) :=
  Reg (dims d) (slots t b i)

/-- The word label as tag and gate input/output references. -/
def address (t : Timer I) (d : ι → Letter) (b k : ℕ) (i) :
    words t (page d b k) i ≃ titles t k i × Roles t d b i × Roles t d b i where
  toFun l :=
    (fun a => (l a).1, fun j s => ((l s.1).2 s.2).1 j, fun j s => ((l s.1).2 s.2).2 j)
  invFun z a :=
    (z.1 a, fun m => (fun j => z.2.1 j (a,m),fun j => z.2.2 j (a,m)))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nonempty ι] in
lemma weight_text (t : Timer I) (g : RatGate (dims d)) (i)
    (l : words t (page d b k) i) :
    weight (text g b k) i l =
      powers g (address t d b k i l).2.2 (address t d b k i l).2.1 := by
  simp only [weight,text,one_mul,Tensor.tpow,Tensor.tpi,powers,Matrix.of_apply,
    finprod_eq_prod_of_fintype]
  rw [Fintype.prod_prod_type]
  rfl

structure Scene (t : Timer I) (d : ι → Letter) (b k : ℕ) (i : I) where
  give (j) : titles t k i → (slots t b i → (d j).sym) →
    Matrix (idle t (d j) b i) (full t (d j) i) ℚ
  get (j) : titles t k i → (slots t b i → (d j).sym) →
    Matrix (full t (d j) i) (idle t (d j) b i) ℚ

variable {t : Timer I}

abbrev Acts (g : RatGate (dims d)) {i} (s : Scene t d b k i) (z : film t d i) :=
  ∀ y x, z y x = ∑ᶠ c, ∑ᶠ u, ∑ᶠ v, powers g v u * ∏ᶠ j, ∑ᶠ r,
    s.get j c (v j) (y j) r * s.give j c (u j) r (x j)

omit [Finite ι] [Nonempty ι] in
lemma scenes (g : RatGate (dims d)) {z : ∀ i, film t d i}
    (hz : ∀ᶠ i in t.fl,
      Bin g (slots t b i) (fun j => idle t (d j) b i) (titles t k i) (z i)) :
    ∃ s : ∀ i, Scene t d b k i, ∀ᶠ i in t.fl, Acts g (s i) (z i) := by
  let (i : I) : Nonempty (Scene t d b k i) := ⟨⟨fun _ _ _ => 0,fun _ _ _ => 0⟩⟩
  refine ⟨fun i => Classical.epsilon fun r => Acts g r (z i), ?_⟩
  filter_upwards [hz] with i hi
  obtain ⟨a,b,h⟩ := hi
  exact Classical.epsilon_spec (p := fun r => Acts g r (z i)) ⟨⟨a,b⟩,h⟩

variable (s : ∀ i, Scene t d b k i)

def acts : Slices t b (words t (page d b k)) d := fun j =>
  ⟨fun i l => let z := address t d b k i l; (s i).give j z.1 (z.2.1 j),
   fun i l => let z := address t d b k i l; (s i).get j z.1 (z.2.2 j)⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma reads (x : ι → H) (h : ℝ) (j) :
    (acts s j).reads
      (Desk.specs t (program d b k x h) (x j,0))
      (Desk.specs t (program d b k x h) (x j,h)) := by
  constructor
  · intro i l m he
    have ha : ∀ a, (program d b k x h).eqAt (x j,0) (l a) (m a) := he
    simp only [program,Format.prod_eqAt,Format.diag_eqAt,Format.pow_eqAt,placard,strand,
      Format.pi_eqAt,Format.single_eqAt] at ha
    exact congrArg₂ ((s i).give j)
      (funext fun a => (ha a).1 (low _ _ _)) (funext fun z => ((ha z.1).2 z.2).1 j rfl)
  · intro i l m he
    have ha : ∀ a, (program d b k x h).eqAt (x j,h) (l a) (m a) := he
    simp only [program,Format.prod_eqAt,Format.diag_eqAt,Format.pow_eqAt,placard,strand,
      Format.pi_eqAt,Format.single_eqAt] at ha
    exact congrArg₂ ((s i).get j)
      (funext fun a => (ha a).1 (high _ _ _)) (funext fun z => ((ha z.1).2 z.2).2 j rfl)

omit [Nonempty ι] in
lemma acts_eq (g : RatGate (dims d)) (i : I) {z}
    (ha : Acts g (s i) z) :
    z = ∑ᶠ l, weight (text g b k) i l • slide (acts s) i l := by
  let := Fintype.ofFinite (titles t k i)
  let := Fintype.ofFinite (Roles t d b i)
  rw [← finsum_comp_equiv (address t d b k i).symm,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  ext y x
  rw [ha,finsum_eq_sum_of_fintype, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type,Matrix.sum_apply,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.sum_apply,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_apply, weight_text, Equiv.apply_symm_apply, smul_eq_mul,
    slide,Matrix.of_apply]
  congr 1
  apply finprod_congr
  intro j
  let := idleFin t (d j) b i
  rw [finsum_eq_sum_of_fintype]
  rfl

lemma bin_stack {C : Ac.{0}} [Tensor C] [QLinear C] [Zero H] {w : World I C H} [TableLaw w]
    {p : Plain H} (pr : Projection w p) {s : Shape} (e : s.pos ≃ ι)
    (g : RatGate (dims d)) (x : ι → H) {h} (hh : 0 ≤ h)
    (z : ∀ i, film w.t d i)
    (hz : ∀ᶠ i in w.t.fl,
      Bin g (slots w.t b i) (fun j => idle w.t (d j) b i) (titles w.t k i) (z i)) :
    small w e d x z (b * (level p x h g - h * entropy (dims d)) + tagPrice p x h k) := by
  obtain ⟨a,ha⟩ := scenes _ hz
  have hc : (∑ᶠ j, h * (b * (d j).size)) = h * (b * entropy (dims d)) := by
    let := Fintype.ofFinite ι
    simp_rw [entropy, finsum_eq_sum_of_fintype,Letter.size_eq, Finset.mul_sum]
  have eq : (b * (level p x h g - h * entropy (dims d)) + tagPrice p x h k) =
      tagPrice p x h k + b * level p x h g - ∑ᶠ j, h * (b * (d j).size) := by rw [hc]; ring
  rw [eq]
  exact stack_bound pr.lists pr.deals hh (program_price pr g x h b k) e x _ (reads a x h)
    (ha.mono fun i => acts_eq a g i)

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
