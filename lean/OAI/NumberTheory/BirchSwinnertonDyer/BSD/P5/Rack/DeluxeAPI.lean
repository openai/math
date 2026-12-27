module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Deluxe
public import OAI.NumberTheory.BirchSwinnertonDyer.NProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RapidAPI

/-!
# Composition principles for structural approximants
-/

public section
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

variable {K : I → Type} {F : ∀ i, K i → ((X i).obj (a i) ⟶ (X i).obj (b i))}

namespace Deluxe

variable {k : Mode}

lemma mul {f g : ∀ i, End ((X i).obj (a i))}
    (h : Deluxe k q f) (h' : Deluxe k q g) : Deluxe k q (fun i => (f i * g i : End _)) :=
  h'.comp h

lemma sum [∀ i, Fintype (K i)] {B : ℝ} (b : 0 ≤ B)
    (card : ∀ i, Fintype.card (K i) ≤ exp (B * k.weight (u i)))
    (h : Deluxe k (q.comp Sigma.fst) (fun z : Sigma K => F z.1 z.2)) :
    Deluxe k q (fun i => ∑ j, F i j) := by
  obtain ⟨_,t,_,s,_,b',h⟩ := h
  refine ⟨_, t.iUnion, _, s, _, add_nonneg b b', fun i => ?_⟩
  rw [add_mul]
  exact Portfolio.sum (mul_nonneg b (k.nonneg _)) (card i)
    fun j => (h ⟨i,j⟩).mono (fun _ z => Set.mem_iUnion.mpr ⟨j,z⟩) le_rfl

lemma sum_layer [∀ i, Fintype (K i)]
    (card : ExpLin u (fun i => Fintype.card (K i)))
    (h : Deluxe .layer (q.comp Sigma.fst) (fun z : Sigma K => F z.1 z.2)) :
    Deluxe .layer q (fun i => ∑ j, F i j) := by
  obtain ⟨_,b,c⟩ := card.bound
  exact sum b (fun i => (le_abs_self _).trans (c i)) h

lemma ite (h : Deluxe k q f) (h' : Deluxe k q g) (p : I → Prop) [DecidablePred p] :
    Deluxe k q (fun i => if p i then f i else g i) :=
  cases p ((h.reindex _).congr (fun i => (_root_.ite_eq_left i.property).symm))
    ((h'.reindex _).congr fun i => (_root_.ite_eq_right i.property).symm)

lemma add (h : Deluxe k q f) (h' : Deluxe k q g) : Deluxe k q (fun i => f i + g i) := by
  refine (sum (F:=fun i (j : Bool) => if j then f i else g i) zero_le_one ?_
    ((h.reindex Sigma.fst).ite (h'.reindex _) (fun z : Σ _ : I, Bool => z.2))).congr (fun i => Fintype.sum_bool _)
  intro i
  simp
  linarith [k.one_le (u i), add_one_le_exp (k.weight (u i))]

lemma sub (h : Deluxe k q f) (h' : Deluxe k q g) : Deluxe k q (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Multiplying a short list of sparse steps. -/
lemma short_prod {F : ∀ i, K i → End ((X i).obj (a i))} {l : ∀ i, List (K i)}
    (card : Sublin u (fun i => (l i).length))
    (h : Hip (q.comp Sigma.fst) (fun z : Sigma K => F z.1 z.2)) :
    Deluxe .layer q (fun i => ((l i).map (F i)).prod) := by
  obtain ⟨B,b,c⟩ := card.bound
  obtain ⟨_,t,_,s,D,d,h⟩ := h
  refine ⟨_, t.iUnion, _, s, _, mul_nonneg b.le d, fun i => ?_⟩
  refine (Portfolio.prod (d:=D * logpace (u i)) (fun j => (h ⟨i,j⟩).mono
    (fun _ z => Set.mem_iUnion.mpr ⟨j,z⟩) le_rfl) _).relax ?_
  have le := (le_abs_self _).trans (c i)
  change _ * (D * logpace (u i)) ≤ (B * D) * pace (u i)
  refine (mul_le_mul_of_nonneg_right le (by positivity)).trans ?_
  rw [←spiral_mul_logpace]
  exact le_of_eq (by ring)

lemma short_nprod {F : ∀ i, K i → End ((X i).obj (a i))} {s : ∀ i, Finset (K i)}
    (card : Sublin u (fun i => (s i).card))
    (h : Hip (q.comp Sigma.fst) (fun z : Sigma K => F z.1 z.2)) :
    Deluxe .layer q (fun i => nprod (s i) (F i)) :=
  short_prod (by simpa) h

end Deluxe

namespace Classy

variable {base : I → ℝ}

lemma id (a : ∀ i, Test (r i)) : Classy q base (fun i => 𝟙 ((X i).obj (a i))) :=
  (Deluxe.id (k:=.sparse) a).classy _

lemma zero : Classy q base (fun i => (0 : (X i).obj (a i) ⟶ (X i).obj (b i))) :=
  (Deluxe.zero (k:=.sparse)).classy _

lemma congr (h : Classy q base f) (e : ∀ i, f i = g i) : Classy q base g :=
  funext e ▸ h

lemma neg (h : Classy q base f) : Classy q base (fun i => -f i) := by
  refine ⟨h.mild.neg, fun L => ?_⟩
  obtain ⟨g,d,e⟩ := h.approx L
  exact ⟨_,d.neg,fun i => by
    rw [show -f i - -g i = -(f i - g i) by abel, rk_neg]; exact e i⟩

lemma reindex (h : Classy q base f) (p : J → I) :
    Classy (q.comp p) (base ∘ p) (fun j => f (p j)) := by
  refine ⟨h.mild.reindex _, fun L => ?_⟩
  obtain ⟨_,d,e⟩ := h.approx L
  exact ⟨_,d.reindex _,fun _ => e _⟩

private lemma half (u base : I → ℝ) (L : ℝ) :
    ∃ L', ∀ i, |base i| * exp (-L' * pace (u i)) + |base i| * exp (-L' * pace (u i)) ≤
      |base i| * exp (-L * pace (u i)) := by
  obtain ⟨L',h⟩ := allocation (ExpLin.const u 2) L
  exact ⟨L',fun i => by rw [←mul_add, ←two_mul]; gcongr; exact h i⟩

lemma comp {l : ∀ i, (X i).obj (b i) ⟶ (X i).obj (c i)}
    (h : Classy q base f) (h' : Classy q base l) :
    Classy q base (fun i => f i ≫ l i) := by
  refine ⟨h.mild.comp h'.mild, fun L => ?_⟩
  obtain ⟨L',p⟩ := half u base L
  obtain ⟨_,d,e⟩ := h.approx L'
  obtain ⟨_,d',e'⟩ := h'.approx L'
  exact ⟨_,d.comp d', fun i =>
    (rk_sub_comp ..).trans ((add_le_add (e i) (e' i)).trans (p i))⟩

lemma mul {f g : ∀ i, End ((X i).obj (a i))}
    (h : Classy q base f) (h' : Classy q base g) :
    Classy q base (fun i => (f i * g i : End _)) :=
  h'.comp h

/-- It's enough to approximate in relative rank by classy maps. -/
lemma of_approx (hf : Mild u f)
    (h : ∀ L, ∃ g, Classy q base g ∧
      ∀ i, rk (f i - g i) ≤ |base i| * exp (-L * pace (u i))) :
    Classy q base f := by
  refine ⟨hf,fun L => ?_⟩
  obtain ⟨L',p⟩ := half u base L
  obtain ⟨g,c,e⟩ := h L'
  obtain ⟨_,d,e'⟩ := c.approx L'
  exact ⟨_,d, fun i =>
    (dist_triangle _ (g i) _).trans ((add_le_add (e i) (e' i)).trans (p i))⟩

lemma sum [∀ i, Fintype (K i)]
    (card : ExpLin u (fun i => Fintype.card (K i)))
    (h : Classy (q.comp Sigma.fst) (base ∘ Sigma.fst) (fun z : Sigma K => F z.1 z.2)) :
    Classy q base (fun i => ∑ j, F i j) := by
  refine ⟨Affordable.sum card h.mild,fun L => ?_⟩
  obtain ⟨L',p⟩ := allocation card L
  obtain ⟨g,d,e⟩ := h.approx L'
  refine ⟨_,Deluxe.sum_layer (F:=fun i j => g ⟨i,j⟩) card d, fun i => ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le (n:=fun _ => |base i| * exp (-L' * pace (u i)))
    _ (f:=fun j => F i j - g ⟨i,j⟩) (fun j _ => e ⟨i,j⟩)).trans ?_
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (p i) (abs_nonneg _)

lemma cases (p : I → Prop)
    (h : Classy (q.comp (fun i : Subtype p => i.val)) (base ∘ Subtype.val) (fun i => f i))
    (h' : Classy (q.comp (fun i : {i // ¬p i} => i.val)) (base ∘ Subtype.val) (fun i => f i)) :
    Classy q base f := by
  classical
  refine ⟨Affordable.cases p h.mild h'.mild, fun L => ?_⟩
  obtain ⟨g,d,e⟩ := h.approx L
  obtain ⟨g',d',e'⟩ := h'.approx L
  refine ⟨fun i => if hi : p i then g ⟨i,hi⟩ else g' ⟨i,hi⟩, Deluxe.cases p
    (d.congr fun i => by rw [_root_.dite_eq_left i.property])
    (d'.congr fun i => by rw [_root_.dite_eq_right i.property]),
    fun i => ?_⟩
  dsimp only
  split
  · exact e ⟨i,‹_›⟩
  · exact e' ⟨i,‹_›⟩

lemma ite (h : Classy q base f) (h' : Classy q base g) (p : I → Prop) [DecidablePred p] :
    Classy q base (fun i => if p i then f i else g i) :=
  cases p ((h.reindex _).congr (fun i => (_root_.ite_eq_left i.property).symm))
    ((h'.reindex _).congr fun i => (_root_.ite_eq_right i.property).symm)

lemma add (h : Classy q base f) (h' : Classy q base g) :
    Classy q base (fun i => f i + g i) :=
  (sum (F:=fun i (j : Bool) => if j then f i else g i) (.const ..)
    ((h.reindex Sigma.fst).ite (h'.reindex _) (fun z : Σ _ : I, Bool => z.2))).congr
      fun _ => Fintype.sum_bool _

lemma sub (h : Classy q base f) (h' : Classy q base g) :
    Classy q base (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

end Classy

/-! ### Elementary layers and sparse moves -/

namespace Rapid
variable (q)

lemma classy_arr (base : I → ℝ) (ha : Fit u a) (hb : Fit u b) (h : ∀ i, (a i).Restrict (b i)) :
    Classy q base (fun i => (X i).arr (h i).le) :=
  (Deluxe.atom (k:=.layer) ha hb (q.here.subQ_arr ha hb (fun i => (h i).le))
    (fun i => .arr (h i))).classy _

lemma classy_undo (base : I → ℝ) (ha : Fit u a) (hb : Fit u b)
    (h : ∀ i, (a i).Critical (b i) β) :
    Classy q base (fun i => (q.here.cube i).undo (h i)) :=
  (Deluxe.atom (k:=.layer) hb ha (q.here.subQ_undo ha hb h) (fun i => .undo (h i))).classy _

lemma classy_box (base : I → ℝ) (ha : Fit u a)
    {k : I → ℝ} {s : I → Set (ℝ → ℝ)} (hs : ∀ i, BoxSector (a i).face (k i) (s i)) :
    Classy q base (fun i => (X i).cut (a i) (s i)) :=
  (Deluxe.atom (k:=.layer) ha ha (q.here.subQ_box ha hs) (fun i => .box (hs i))).classy _

lemma classy_back (base : I → ℝ) (hb : Fit u b) (g : ∀ i, (a i).Broad (b i) β) :
    Classy q base (fun i => (q.here.cube i).back (g i)) := by
  have ha := hb.sprout (fun i => (g i).toSprout)
  have hc := hb.trim a β
  exact (q.classy_arr _ hb hc (fun _ => (Test.trim_shrink ..).toRestrict)).comp
    (q.classy_undo _ ha hc _)

lemma hip_sparse (ha : Fit u a) (hb : Fit u b) (h : ∀ i, (a i).Sparse (b i)) :
    Hip q (fun i => (X i).arr (h i).le) :=
  Deluxe.atom ha hb (q.here.cheap_sparse ha hb h) (fun i => .sparse (h i))

lemma hip_interval (ha : Fit u a) {j k : I → ℝ}
    (hj : ∀ i, j i ∈ (a i).face) (hk : ∀ i, k i ∈ (a i).face)
    {s : I → Set ℝ} (hs : ∀ i, (s i).OrdConnected) :
    Hip q (fun i => (X i).cut (a i) {t | t (j i) - t (k i) ∈ s i}) :=
  Deluxe.atom ha ha (q.here.cheap_interval ha hj hk hs)
    (fun i => .interval (hj i) (hk i) (hs i))

lemma hip_remove (ha : Fit u a) (hb : Fit u b) (m : ∀ i, M i) {j k : I → ℝ}
    (h : ∀ i, (a i).Cover (b i) (j i) (k i) (W i (m i))) :
    Hip q (fun i => (X i).remove (m i) (h i)) :=
  Deluxe.atom hb ha (q.here.cheap_remove ha hb m h) (fun i => .remove _ (h i))

lemma hip_graft (hb : Fit u b) {j : I → ℝ} (g : ∀ i, (a i).Graft (b i) (j i)) :
    Hip q (fun i => (X i).arr (g i).le) :=
  q.hip_sparse (hb.of_graft g) hb (fun i => (g i).sparse)

variable {t : ∀ i, Ticket (M i)}

lemma hip_run (hb : Fit u b) (hc : Fit u (fun i => (t i).clipped (b i)))
    (ok : ∀ i, (t i).Ok (W i) (b i)) (g : ∀ i, (a i).Graft (b i) (t i).j) :
    Hip q (fun i => Ticket.run (X i) (ok i) (g i)) := by
  have ha := hb.of_graft g
  have cov := fun i => (ok i).covered (g i)
  have hca := hc.of_graft (fun i => (cov i).toGraft)
  have mem := fun i => (ok i).mem (g i)
  have cut := q.hip_interval ha mem (fun i => (a i).root_mem) (fun i => (t i).gate.ord)
  have v := q.here.cheap_inv ha hca (fun i => (ok i).clip (g i))
    (fun _ => Gate.sparse ..) cut.cheap
  have v' := Deluxe.atom (q:=q) (k:=.sparse) hca ha v (fun i => .gate _ (mem i))
  exact (q.hip_sparse hb hc (fun _ => Gate.sparse ..)).comp
    ((q.hip_remove hca hc _ cov).comp (v'.comp cut))

lemma hip_reset (ha : Fit u a) (hc : Fit u (fun i => (t i).clipped (a i)))
    (ok : ∀ i, (t i).Ok (W i) (a i)) :
    Hip q (fun i => Ticket.reset (X i) (ok i)) :=
  have g := fun i => (a i).graft_erase (ok i).leaf
  (q.hip_run ha hc ok g).comp (q.hip_graft ha g)

end Rapid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack
