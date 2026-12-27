module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Deluxe.Portfolio


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack

open CategoryTheory CategoryTheory.Preadditive Real
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Depth Depth.RankCat P3.Stars P4 P4.Slice.Test

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [Price C]
variable {β : ℝ}
variable {I J : Type} {u : I → ℝ}
variable {r : I → Rack} {M : I → Type} {W : ∀ i, M i → Window}
variable {X : ∀ i, Pond (r i).domain (W i) C}
variable {a b c : ∀ i, Test (r i)}
variable {q : Rapid u β X}
variable {f g : ∀ i, (X i).obj (a i) ⟶ (X i).obj (b i)}

open Deluxe

/-- A pool of uniformly controlled tests, for certifying
that all the expansions take place on good stars. -/
def Deluxe.Wallet (u : I → ℝ) (U : ∀ i, Set (Test (r i))) : Prop :=
  ∀ ⦃J : Type⦄ (p : J → I) ⦃d : ∀ j, Test (r (p j))⦄, (∀ j, d j ∈ U (p j)) → Fit (u ∘ p) d

/-- Exact expansion, with log-count and weight bounds of level `k`. -/
def Deluxe (k : Mode) (q : Rapid u β X)
    (f : ∀ i, (X i).obj (a i) ⟶ (X i).obj (b i)) : Prop :=
  ∃ U, Wallet u U ∧ ∃ s, (∀ L, 0 ≤ s L) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
    Portfolio (q.aq i) (u i) (U i) s (f i) (B * k.weight (u i))

abbrev Hip (q : Rapid u β X)
    (f : ∀ i, (X i).obj (a i) ⟶ (X i).obj (b i)) : Prop :=
  Deluxe .sparse q f

/-- Arbitrary relative exponential rank accuracy by moderately many signed words,
each using boundedly many layers and a `Sublin` number of sparse steps.
All bounds in the approximant are uniform for a given rank accuracy exponent. -/
structure Classy (q : Rapid u β X) (base : I → ℝ)
    (f : ∀ i, (X i).obj (a i) ⟶ (X i).obj (b i)) : Prop where
  mild : Mild u f
  approx : ∀ L, ∃ g, Deluxe .layer q g ∧
    ∀ i, rk (f i - g i) ≤ |base i| * exp (-L * pace (u i))

/-- Relative comparison of bases, allowing a moderate factor.
Usually a rank bound. -/
def Engulf (u src dst : I → ℝ) : Prop :=
  ∃ K : ℝ, ∀ i, |src i| ≤ |dst i| * exp (K * pace (u i))

namespace Deluxe

/-! ### Pricing expansions -/

def Mode.rate : Mode → Rate
  | .layer => .subq
  | .sparse => .lin

variable {k : Mode}

omit [RankCat C] in
lemma Mode.afford_iff : Affordable k.rate u f ↔
    ∀ L, ∃ K : ℝ, ∀ i, price (f i)
      (K * (spiral (u i) * k.weight (u i))) (exp (-L * pace (u i))) := by
  cases k
  · exact subQ_iff
  · simp only [weight, spiral_mul_logpace]
    exact cheap_iff

lemma afford (h : Deluxe k q f) : Affordable k.rate u f := by
  obtain ⟨_,_,s,hs,B,hB,h⟩ := h
  rw [Mode.afford_iff]
  intro L
  let L' := L + 2 * B
  refine ⟨(1 + s L') * B, fun i => price_mono
    ((h i).pay hs (mul_nonneg hB (k.nonneg _)) L') (le_of_eq (by ring)) ?_⟩
  rw [← exp_add, exp_le_exp]
  unfold L'
  linarith [mul_le_mul_of_nonneg_left (k.le_pace (u i)) hB]

lemma cheap (h : Hip q f) : Cheap u f := h.afford

lemma mild (h : Deluxe k q f) : Mild u f := h.afford.mild

lemma layer (h : Deluxe k q f) : Deluxe .layer q f := by
  obtain ⟨_,w,_,s,_,b,h⟩ := h
  exact ⟨_,w,_,s,_,b,fun i => (h i).relax (mul_le_mul_of_nonneg_left (k.le_pace _) b)⟩

lemma subQ (h : Deluxe k q f) : SubQ u f := h.layer.afford

lemma classy (h : Deluxe k q f) (base : I → ℝ) : Classy q base f :=
  ⟨h.mild,fun _ => ⟨f,h.layer,fun i => by rw [sub_self, rk_zero]; positivity⟩⟩

end Deluxe

namespace Engulf

variable {src via dst : I → ℝ}

lemma of_le (h : ∀ i, |src i| ≤ |dst i|) : Engulf u src dst :=
  ⟨0, fun i => by simpa using h i⟩

lemma trans (h : Engulf u src via) (h' : Engulf u via dst) : Engulf u src dst := by
  obtain ⟨K,h⟩ := h
  obtain ⟨K',h'⟩ := h'
  refine ⟨K' + K, fun i => (h i).trans ?_⟩
  rw [add_mul,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h' i) (exp_pos _).le

lemma comp (h : Engulf u src dst) (p : J → I) : Engulf (u ∘ p) (src ∘ p) (dst ∘ p) := by
  obtain ⟨K,h⟩ := h
  exact ⟨K, fun _ => h _⟩

lemma of_expLin {r : I → ℝ} (hr : ExpLin u r) (h : ∀ i, |src i| ≤ |dst i| * r i) :
    Engulf u src dst := by
  obtain ⟨K,_,hK⟩ := hr.bound
  exact ⟨K, fun i => (h i).trans <| mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hK i)) (abs_nonneg _)⟩

end Engulf

namespace Classy

lemma widen {src dst : I → ℝ} (h : Classy q src f) (le : Engulf u src dst) :
    Classy q dst f := by
  obtain ⟨K,le⟩ := le
  refine ⟨h.mild, fun L => ?_⟩
  obtain ⟨_,d,e⟩ := h.approx (L + K)
  refine ⟨_,d,fun i => (e i).trans <|
    (mul_le_mul_of_nonneg_right (le i) (exp_pos _).le).trans ?_⟩
  rw [mul_assoc,←exp_add, show K * pace (u i) + -(L+K) * pace (u i) = -L * pace (u i) by ring]

lemma subQ [SharpRank C] {base : I → ℝ} (h : Classy q base f) (b : ExpLin u base) :
    SubQ u f := by
  refine Affordable.of_approx h.mild fun L => ?_
  obtain ⟨L',sz⟩ := allocation b.abs L
  obtain ⟨_,d,e⟩ := h.approx L'
  exact ⟨_,d.subQ,Filter.Eventually.of_forall fun i =>
    (SharpRank.shrink _).mono ((e i).trans (sz i))⟩

end Classy

namespace Deluxe

namespace Wallet

variable {U U' : ∀ i, Set (Test (r i))}

lemma comp (h : Wallet u U) (p : J → I) : Wallet (u ∘ p) (fun j => U (p j)) :=
  fun _ v _ m => h (p ∘ v) m

lemma empty : Wallet u (fun i => (∅ : Set (Test (r i)))) :=
  fun _ _ _ m => ⟨⟨0,le_rfl,fun j => (m j).elim⟩,
    (Window.Light.zero _).congr (fun z => (m z.1).elim)⟩

lemma single (h : Fit u a) : Wallet u (fun i => {a i}) :=
  fun _ p _ m => (h.comp p).congr (fun j => (Set.mem_singleton_iff.mp (m j)).symm)

lemma union (h : Wallet u U) (h' : Wallet u U') : Wallet u (fun i => U i ∪ U' i) :=
  fun _ p d m => Fit.split (fun j => d j ∈ U (p j))
    (h (p ∘ Subtype.val) (fun j => j.property))
    (h' (p ∘ Subtype.val) (fun j => (Set.mem_union _ _ _ |>.mp (m j)).resolve_left j.property))

lemma cases (q : I → Prop)
    (h : Wallet (fun i : Subtype q => u i) (fun i => U i))
    (h' : Wallet (fun i : {i // ¬q i} => u i) (fun i => U i)) :
    Wallet u U :=
  fun _ p _ m => Fit.split (fun j => q (p j))
    (h (fun j => ⟨_,j.property⟩) (fun j => m j))
    (h' (fun j => ⟨_,j.property⟩) (fun j => m j))

lemma congr (h : Wallet u U) (e : ∀ i, U i = U' i) : Wallet u U' := funext e ▸ h

lemma iUnion {K : I → Type} {V : ∀ z : Sigma K, Set (Test (r z.1))}
    (h : Wallet (u ∘ Sigma.fst) V) : Wallet u (fun i => ⋃ j, V ⟨i,j⟩) := by
  intro A p d m
  choose j hj using fun i => Set.mem_iUnion.mp (m i)
  exact h (fun i => ⟨_,j i⟩) hj

end Wallet

/-! ### Exact expansions: first principles -/

variable {k : Mode}

lemma atom (ha : Fit u a) (hb : Fit u b) (cost : Affordable k.rate u f)
    (hf : ∀ i, Asset (q.aq i) (u i) (f i) k) :
    Deluxe k q f := by
  choose s pay using Mode.afford_iff.mp cost
  refine ⟨_, (Wallet.single ha).union (Wallet.single hb), fun L => |s L|,
    fun _ => abs_nonneg _, 1, zero_le_one, fun i => ?_⟩
  rw [one_mul]
  refine Portfolio.single ?_ (k.nonneg _)
  rw [←Category.comp_id (f i), ←add_zero (k.weight _)]
  exact SignedWord.cons (.inl rfl) (.inr rfl) (hf i) (fun L =>
    price_mono (pay L i) (mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg (spiral_pos _).le (k.nonneg _))) le_rfl) (.nil _)

lemma id (a : ∀ i, Test (r i)) : Deluxe k q (fun i => 𝟙 ((X i).obj (a i))) :=
  ⟨_, Wallet.empty, fun _ => 0, fun _ => le_rfl, 0, le_rfl,
    fun _ => (Portfolio.id _).relax (by rw [zero_mul])⟩

lemma zero : Deluxe k q (fun i => (0 : (X i).obj (a i) ⟶ (X i).obj (b i))) :=
  ⟨_, Wallet.empty, fun _ => 0, fun _ => le_rfl, 0, le_rfl, fun _ => Portfolio.zero⟩

lemma reindex (h : Deluxe k q f) (p : J → I) :
    Deluxe k (q.comp p) (fun j => f (p j)) := by
  obtain ⟨_,t,_,s,_,b,h⟩ := h
  exact ⟨_,t.comp p,_,s,_,b,fun _ => h _⟩

lemma neg (h : Deluxe k q f) : Deluxe k q (fun i => -f i) := by
  obtain ⟨_,t,_,s,_,b,h⟩ := h
  exact ⟨_,t,_,s,_,b,fun i => (h i).neg⟩

lemma congr (h : Deluxe k q f) (e : ∀ i, f i = g i) : Deluxe k q g :=
  funext e ▸ h

lemma comp {l : ∀ i, (X i).obj (b i) ⟶ (X i).obj (c i)}
    (h : Deluxe k q f) (h' : Deluxe k q l) :
    Deluxe k q (fun i => f i ≫ l i) := by
  obtain ⟨_,t,s,hs,_,b,h⟩ := h
  obtain ⟨_,t',s',_,_,b',h'⟩ := h'
  refine ⟨_,t.union t',s ⊔ s',fun L => (hs L).trans (le_max_left ..),_,
    add_nonneg b b', fun i => ?_⟩
  rw [add_mul]
  exact ((h i).mono Set.subset_union_left le_sup_left).comp
    ((h' i).mono Set.subset_union_right le_sup_right)

lemma cases (p : I → Prop)
    (h : Deluxe k (q.comp (fun i : Subtype p => i.val)) (fun i => f i))
    (h' : Deluxe k (q.comp (fun i : {i // ¬p i} => i.val)) (fun i => f i)) :
    Deluxe k q f := by
  classical
  obtain ⟨U,t,s,hs,B,b,h⟩ := h
  obtain ⟨U',t',s',_,B',_,h'⟩ := h'
  refine ⟨fun i => if hi : p i then U ⟨i,hi⟩ else U' ⟨i,hi⟩, Wallet.cases p
    (t.congr fun i => by rw [_root_.dite_eq_left i.property])
    (t'.congr fun i => by rw [_root_.dite_eq_right i.property]),
    s ⊔ s', fun L => (hs L).trans (le_max_left ..), max B B',
    le_max_of_le_left b, fun i => ?_⟩
  dsimp only
  split
  · exact ((h ⟨i,‹_›⟩).mono (Set.Subset.refl _) le_sup_left).relax
      (mul_le_mul_of_nonneg_right (le_max_left ..) (k.nonneg _))
  · exact ((h' ⟨i,‹_›⟩).mono (Set.Subset.refl _) le_sup_right).relax
      (mul_le_mul_of_nonneg_right (le_max_right ..) (k.nonneg _))

end Deluxe

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack
