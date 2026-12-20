module

public import OAI.NumberTheory.HeckeWeil.Prism.PL.Cvx
public import OAI.NumberTheory.HeckeWeil.Prism.Show

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open Filter Topology

attribute [local instance] Sensor.decided

variable {L M N V K : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace PL

variable {f g : PL V}

lemma Body.add (hf : f.Body) (hg : g.Body) : (f + g).Body :=
  ⟨hf.cvx.add hg.cvx, hf.homog.add hg.homog⟩

lemma Body.smul (hf : f.Body) {t : ℝ} (ht : 0 ≤ t) : (t • f).Body :=
  ⟨hf.cvx.smul ht, hf.homog.smul t⟩

lemma Body.sup (hf : f.Body) (hg : g.Body) : (f ⊔ g).Body :=
  ⟨hf.cvx.sup hg.cvx, hf.homog.sup hg.homog⟩

lemma Body.apply_zero (hf : f.Body) : f 0 = 0 := hf.homog.apply_zero

lemma Body.subadd (hf : f.Body) (x y) : f (x + y) ≤ f x + f y := by
  have h := hf.cvx.convexOn.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : 0 ≤ (1 : ℝ) / 2) (by norm_num : 0 ≤ (1 : ℝ) / 2) (by norm_num)
  rw [← smul_add, hf.homog _ (by norm_num), smul_eq_mul, smul_eq_mul] at h
  linarith

lemma body_zero : Body (0 : PL V) := ⟨cvx_zero, homog_zero⟩

end PL

lemma setoidHas_bot (y : L → K) : SetoidHas ⊥ y :=
  fun _ _ h => congrArg y h

lemma SetoidHas.pull {q} {y : L → K} (h : SetoidHas q y) (f : M → L) :
    SetoidHas (Setoid.comap f q) (y ∘ f) := fun _ _ e => h e

variable [Field K] {v : K → ℝ}

lemma ValGE.zero {r} : ValGE v 0 r := fun h => False.elim (h rfl)

lemma ValGE.mono {x a} (h : ValGE v x a) {b} (hb : b ≤ a) :
    ValGE v x b := fun hx => hb.trans (h hx)

namespace Sensor

variable (s : Sensor V L K)

section

omit [Field K]

lemma pull_id : s.pull id = s := rfl

lemma pull_pull (f : M → L) (g : N → M) : (s.pull f).pull g = s.pull (f ∘ g) := rfl

lemma pull_full_inj (h e : PL V) (y : L → K) {f : M → L}
    (hf : Function.Injective f) :
    (full h e y).pull f = .full h e (y ∘ f) := by
  refine Sensor.ext ?_ rfl rfl rfl
  exact Setoid.ext fun _ _ => hf.eq_iff

lemma Chord.refl (t) (s : Sensor V L K) : Chord t s s s where
  q₁ := rfl
  q₂ := rfl
  y₁ := rfl
  y₂ := rfl
  h := by rw [← add_smul, sub_add_cancel, one_smul]
  e := by rw [← add_smul, sub_add_cancel, one_smul]

lemma Chord.pull {t} {a b c : Sensor V L K} (h : Chord t a b c)
    (f : M → L) : Chord t (a.pull f) (b.pull f) (c.pull f) :=
  ⟨congrArg (Setoid.comap f) h.q₁, congrArg (Setoid.comap f) h.q₂,
    congrArg (· ∘ f) h.y₁, congrArg (· ∘ f) h.y₂, h.h, h.e⟩

end

lemma pull_label (q : Setoid L) (h : PL V) (f : M → L) :
    Sensor.pull (K := K) (.label q h) f = .label (Setoid.comap f q) h := rfl

variable {s}

lemma Good.pull (hs : s.Good v) (f : M → L) : (s.pull f).Good v :=
  ⟨hs.body, hs.le, hs.near, hs.has.pull f, fun _ => hs.int _⟩

lemma good_label (q : Setoid L) {h : PL V} (hh : h.Body) :
    (label q h).Good v :=
  ⟨hh, le_rfl, .refl _ _, fun _ _ _ => rfl, fun _ => .zero⟩

lemma good_full {h e : PL V} {y : L → K} (hh : h.Body)
    (he : h ≤ e) (near : h =ᶠ[𝓝 0] e) (hy : ∀ x, ValGE v (y x) 0) :
    (full h e y).Good v := ⟨hh, he, near, setoidHas_bot y, hy⟩

end Sensor

namespace Infers

variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {b : A → PL V → Prop}

lemma map {y f} (h : Infers v b y f) (φ : A →ₐ[K] B) {c : B → PL V → Prop}
    (go : ∀ x g, b x g → Infers v c (φ x) g) :
    Infers v c (φ y) f := by
  induction h with
  | basic h => exact go _ _ h
  | lower _ h ih => exact ih.lower h
  | zero => rw [map_zero]; exact .zero
  | sup _ _ i j => exact i.sup j
  | neg _ i => rw [map_neg]; exact i.neg
  | smul _ h i => rw [map_smul]; exact i.smul h
  | add _ _ i j => rw [map_add]; exact i.add j
  | mul _ _ h i j => rw [map_mul]; exact i.mul j h

lemma lift {y f} (h : Infers v b y f) {c}
    (go : ∀ x g, b x g → Infers v c x g) :
    Infers v c y f :=
  h.map (AlgHom.id K A) go

lemma sub {y z f} (h : Infers v b y f) (i : Infers v b z f) :
    Infers v b (y - z) f := by
  rw [sub_eq_add_neg]; exact h.add i.neg

lemma sum {I : Type} {y : I → A} {f} {s : Finset I} (h : ∀ i ∈ s, Infers v b (y i) f) :
    Infers v b (∑ i ∈ s, y i) f :=
  Finset.sum_induction _ (fun z => Infers v b z f) (fun _ _ => Infers.add) .zero h

end Infers

namespace Kit

variable {a b c : Kit V L K} {d : Kit V M K} {s : Sensor V L K} {R : ℝ}

section

omit [Field K]

lemma pull_id (a : Kit V L K) : a.pull id = a :=
  Finset.image_id

lemma pull_pull (a : Kit V L K) (f : M → L) (g : N → M) :
    (a.pull f).pull g = a.pull (f ∘ g) :=
  Finset.image_image

lemma pull_empty (f : M → L) :
    (∅ : Kit V L K).pull f = ∅ :=
  Finset.image_empty ..

lemma pull_singleton (s : Sensor V L K) (f : M → L) :
    ({s} : Kit V L K).pull f = {s.pull f} :=
  Finset.image_singleton ..

lemma pull_union (a b : Kit V L K) (f : M → L) :
    (a ∪ b).pull f = a.pull f ∪ b.pull f :=
  Finset.image_union ..

lemma pull_insert (a : Kit V L K) (s) (f : M → L) :
    Kit.pull (insert s a) f = insert (s.pull f) (a.pull f) :=
  Finset.image_insert ..

lemma mem_pull (hs : s ∈ a) (f : M → L) :
    s.pull f ∈ a.pull f := Finset.mem_image_of_mem _ hs

lemma Lip.subset (h : a.Lip R) (sub : b ⊆ a) : b.Lip R :=
  fun s hs => h s (sub hs)

lemma Lip.union (h : a.Lip R) (i : b.Lip R) : Lip (a ∪ b) R :=
  fun s hs => (Finset.mem_union.mp hs).elim (h s) (i s)

lemma lip_singleton : Lip {s} R ↔ LipschitzWith R.toNNReal s.h ∧ LipschitzWith R.toNNReal s.e := by
  simp only [Lip, Finset.mem_singleton, forall_eq]

lemma Lip.insert (h : a.Lip R) (i : LipschitzWith R.toNNReal s.h ∧ LipschitzWith R.toNNReal s.e) :
    Lip (insert s a) R :=
  (Finset.forall_mem_insert ..).mpr ⟨i, h⟩

lemma Lip.pull (h : a.Lip R) (f : M → L) : (a.pull f).Lip R := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  exact h s hs

lemma Lip.pair (h : a.Lip R) (i : d.Lip R) : (a.pair d).Lip R :=
  (h.pull Prod.fst).union (i.pull Prod.snd)

lemma Lip.mono (h : a.Lip R) {S} (le : R ≤ S) : a.Lip S :=
  fun s hs =>
    let k := Real.toNNReal_le_toNNReal le
    ⟨(h s hs).1.weaken k, (h s hs).2.weaken k⟩

lemma exists_lip (a : Kit V L K) : ∃ R : ℝ, 0 ≤ R ∧ a.Lip R := by
  induction a using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp [Lip]⟩
  | insert s a _ ih =>
    obtain ⟨R, hR, h⟩ := ih
    obtain ⟨A, hA⟩ := s.h.exists_lipschitz
    obtain ⟨B, hB⟩ := s.e.exists_lipschitz
    refine ⟨max R (max A B), le_max_of_le_left hR,
      (h.mono (le_max_left ..)).insert ⟨hA.weaken ?_, hB.weaken ?_⟩⟩
    · rw [← NNReal.coe_le_coe]
      exact (le_max_of_le_right (le_max_left ..)).trans (le_max_left ..)
    · rw [← NNReal.coe_le_coe]
      exact (le_max_of_le_right (le_max_right ..)).trans (le_max_left ..)

lemma Sep.mono (h : a.Sep) (sub : a ⊆ b) : b.Sep :=
  fun _ _ e => h fun s hs => e s (sub hs)

lemma Sep.pull (h : a.Sep) {f : M → L} (hf : Function.Injective f) :
    (a.pull f).Sep :=
  fun _ _ e => hf (h fun _ hs => e _ (mem_pull hs f))

lemma Sep.pair (h : a.Sep) (i : d.Sep) : (a.pair d).Sep :=
  fun _ _ e => Prod.ext
    (h fun _ hs => e _ (Finset.mem_union_left _ (mem_pull hs Prod.fst)))
    (i fun _ hs => e _ (Finset.mem_union_right _ (mem_pull hs Prod.snd)))

end

lemma Good.subset (h : a.Good v) (sub : b ⊆ a) : b.Good v :=
  fun s hs => h s (sub hs)

lemma Good.union (h : a.Good v) (i : b.Good v) : Good (a ∪ b) v :=
  fun s hs => (Finset.mem_union.mp hs).elim (h s) (i s)

lemma good_singleton : Good {s} v ↔ s.Good v := by
  simp only [Good, Finset.mem_singleton, forall_eq]

lemma Good.insert (h : a.Good v) (i : s.Good v) :
    Good (insert s a) v :=
  (Finset.forall_mem_insert ..).mpr ⟨i, h⟩

lemma Good.pull (h : a.Good v) (f : M → L) : (a.pull f).Good v := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  exact (h s hs).pull f

lemma Good.pair (h : a.Good v) (i : d.Good v) : (a.pair d).Good v :=
  (h.pull Prod.fst).union (i.pull Prod.snd)

lemma ok_singleton (hs : s.Good v) (hq : s.q = ⊥) : OK {s} v := by
  refine ⟨good_singleton.mpr hs, fun x y e => ?_⟩
  have h := e s (Finset.mem_singleton_self s)
  rw [hq] at h
  exact h

lemma OK.insert (h : a.OK v) (i : s.Good v) : OK (insert s a) v :=
  ⟨h.good.insert i, h.sep.mono (Finset.subset_insert ..)⟩

lemma OK.union (h : a.OK v) (i : b.Good v) : OK (a ∪ b) v :=
  ⟨h.good.union i, h.sep.mono Finset.subset_union_left⟩

lemma OK.pull (h : a.OK v) {f : M → L} (hf : Function.Injective f) :
    (a.pull f).OK v :=
  ⟨h.good.pull f, h.sep.pull hf⟩

lemma OK.pair (h : a.OK v) (i : d.OK v) : (a.pair d).OK v :=
  ⟨h.good.pair i.good, h.sep.pair i.sep⟩

lemma Ready.mono (h : a.Ready v R) {S} (le : R ≤ S) : a.Ready v S :=
  ⟨h.ok, h.nonneg.trans le, h.lip.mono le⟩

lemma Ready.pull (h : a.Ready v R) {f : M → L} (hf : Function.Injective f) :
    (a.pull f).Ready v R :=
  ⟨h.ok.pull hf, h.nonneg, h.lip.pull f⟩

lemma Ready.pair (h : a.Ready v R) (i : d.Ready v R) : (a.pair d).Ready v R :=
  ⟨h.ok.pair i.ok, h.nonneg, h.lip.pair i.lip⟩

variable {q : Setoid L} {h : PL V} {y : L → K}

lemma Detects.body (z : a.Detects q h) (ha : a.Good v) :
    h.Body := by
  induction z with
  | trivial k => exact k
  | basic m => exact (ha _ m).body
  | lower _ k _ => exact k
  | sup _ _ i j => exact i.sup j
  | mono _ _ i => exact i
  | inf _ _ i _ => exact i

omit [Field K] in
lemma Detects.pull (z : a.Detects q h) (f : M → L) :
    (a.pull f).Detects (Setoid.comap f q) h := by
  induction z with
  | trivial k => exact .trivial k
  | basic m => exact .basic (mem_pull m f)
  | lower _ k le i => exact i.lower k le
  | sup _ _ i j => exact i.sup j
  | mono _ le i => exact i.mono (fun _ _ e => le e)
  | inf _ _ i j => exact i.inf j

lemma Detects.exposes (z : a.Detects q h) (has : SetoidHas q y) {r}
    (hy : ∀ x, ValGE v (y x) r) : a.Exposes v y (h + PL.const r) :=
  .basic (.detects z has hy)

lemma Detects.exposes_base (z : a.Detects q h) (has : SetoidHas q y)
    (hy : ∀ x, ValGE v (y x) 0) : a.Exposes v y h := by
  simpa using z.exposes has hy

lemma Detects.replace (z : a.Detects q h) {g} (e : a.Exposes v y g) {y'}
    (has : SetoidHas q (y - y')) {r} (cost : ∀ x, ValGE v (y x - y' x) r)
    (le : g ≤ h + PL.const r) :
    a.Exposes v y' g := by
  simpa using e.sub ((z.exposes has cost).lower le)

lemma exposes_basic (v) (m : s ∈ a) : a.Exposes v s.y s.e :=
  .basic (.basic m)

/-- Label pullback. -/
def precompAlg (K : Type) [Field K] (f : M → L) : (L → K) →ₐ[K] (M → K) where
  toFun x := x ∘ f
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma Exposes.pull (z : a.Exposes v y h) (f : M → L) :
    (a.pull f).Exposes v (y ∘ f) h := by
  refine z.map (precompAlg K f) ?_
  intro x g hx
  cases hx with
  | basic m => exact exposes_basic _ (mem_pull m f)
  | detects d has hb => exact (d.pull f).exposes (has.pull f) fun _ => hb _

lemma covers_subset (v) (sub : b ⊆ a) : a.Covers b v :=
  fun _ m => ⟨.basic (sub m), exposes_basic _ (sub m)⟩

lemma Covers.refl (a : Kit V L K) (v) : a.Covers a v := covers_subset _ (le_refl a)

lemma Covers.detects (c : b.Covers a v) (z : a.Detects q h) : b.Detects q h := by
  induction z with
  | trivial k => exact .trivial k
  | basic m => exact (c _ m).1
  | lower _ k le i => exact i.lower k le
  | sup _ _ i j => exact i.sup j
  | mono _ le i => exact i.mono le
  | inf _ _ i j => exact i.inf j

lemma Covers.exposes (c : b.Covers a v) (z : a.Exposes v y h) :
    b.Exposes v y h := by
  refine z.lift ?_
  intro x g hx
  cases hx with
  | basic m => exact (c _ m).2
  | detects d has hb => exact (c.detects d).exposes has hb

lemma Covers.trans (h : a.Covers b v) (i : b.Covers c v) : a.Covers c v :=
  fun _ m => ⟨h.detects (i _ m).1, h.exposes (i _ m).2⟩

lemma Detects.subset (z : a.Detects q h) (sub : a ⊆ b) : b.Detects q h :=
  (covers_subset (fun _ => 0) sub).detects z

lemma Exposes.subset (z : a.Exposes v y h) (sub : a ⊆ b) : b.Exposes v y h :=
  (covers_subset v sub).exposes z

lemma Covers.subset (h : a.Covers b v) (sub : a ⊆ c) : c.Covers b v :=
  (covers_subset _ sub).trans h

lemma covers_singleton :
    a.Covers {s} v ↔ a.Detects s.q s.h ∧ a.Exposes v s.y s.e := by
  simp [Covers]

lemma covers_union :
    a.Covers (b ∪ c) v ↔ a.Covers b v ∧ a.Covers c v := by
  simp only [Covers, Finset.mem_union, or_imp, forall_and]
  tauto

lemma covers_insert :
    a.Covers (insert s b) v ↔ (a.Detects s.q s.h ∧ a.Exposes v s.y s.e) ∧ a.Covers b v :=
  Finset.forall_mem_insert ..

lemma Covers.pull (h : a.Covers b v) (f : M → L) : (a.pull f).Covers (b.pull f) v := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨(h _ hs).1.pull f, (h _ hs).2.pull f⟩

lemma Covers.pair {e} (h : a.Covers b v) (i : d.Covers e v) :
    (a.pair d).Covers (b.pair e) v :=
  covers_union.mpr ⟨(h.pull Prod.fst).subset Finset.subset_union_left,
    (i.pull Prod.snd).subset Finset.subset_union_right⟩

omit [Field K]

lemma Scores.zero : a.Scores 0 := .const 0

lemma Scores.subset {u} (h : a.Scores u) (sub : a ⊆ b) : b.Scores u := by
  induction h with
  | const => exact .const _
  | basic m k => exact .basic (sub m) k
  | add _ _ i j => exact i.add j

lemma Scores.pull {u} (h : a.Scores u) (f : M → L) : (a.pull f).Scores (u ∘ f) := by
  induction h with
  | const => exact .const _
  | basic m k => exact .basic (mem_pull m f) (k.pull f)
  | add _ _ i j => exact i.add j

lemma Scores.pair {u w} (h : a.Scores u) (i : d.Scores w) :
    (a.pair d).Scores (fun x => u x.1 + w x.2) :=
  ((h.pull Prod.fst).subset Finset.subset_union_left).add
    ((i.pull Prod.snd).subset Finset.subset_union_right)

lemma Scores.smul {u} (h : a.Scores u) (r : ℝ) : a.Scores (r • u) := by
  induction h with
  | const => exact .const _
  | basic m k => exact .basic m fun _ _ e => congrArg (r • ·) (k e)
  | add _ _ i j => rw [smul_add]; exact i.add j

lemma scores_all (m : s ∈ a) (hq : s.q = ⊥) (u) : a.Scores u :=
  .basic m (by rw [hq]; exact setoidHas_bot _)

lemma Chord.refl (t) (a : Kit V L K) : Chord t a a a :=
  ⟨a, inferInstance, Subtype.val, Subtype.val, Subtype.val,
    Subtype.range_val.symm, Subtype.range_val.symm, Subtype.range_val.symm,
    fun _ => .refl ..⟩

variable {t : ℝ}

lemma Chord.singleton {x y z : Sensor V L K} (h : Sensor.Chord t x y z) :
    Kit.Chord t {x} {y} {z} :=
  ⟨Unit, inferInstance, fun _ => x, fun _ => y, fun _ => z,
    by simp, by simp, by simp, fun _ => h⟩

lemma Chord.image {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (h : Chord t a b c) (f : Sensor V L K → Sensor W M K)
    (g : ∀ x y z, Sensor.Chord t x y z → Sensor.Chord t (f x) (f y) (f z)) :
    Chord t (a.image f) (b.image f) (c.image f) := by
  obtain ⟨I, i, p, q, r, e, j, k, l⟩ := h
  exact ⟨I, i, f ∘ p, f ∘ q, f ∘ r,
    by rw [Finset.coe_image, e, Set.range_comp],
    by rw [Finset.coe_image, j, Set.range_comp],
    by rw [Finset.coe_image, k, Set.range_comp], fun x => g _ _ _ (l x)⟩

lemma Chord.pull (h : Chord t a b c) (f : M → L) :
    Chord t (a.pull f) (b.pull f) (c.pull f) :=
  h.image _ (fun _ _ _ i => i.pull f)

lemma Chord.union {a' b' c' : Kit V L K} (h : Chord t a b c) (h' : Chord t a' b' c') :
    Chord t (a ∪ a') (b ∪ b') (c ∪ c') := by
  obtain ⟨I, i, p, q, r, e, j, k, l⟩ := h
  obtain ⟨I', i', p', q', r', e', j', k', l'⟩ := h'
  refine ⟨I ⊕ I', inferInstance, Sum.elim p p', Sum.elim q q', Sum.elim r r', ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_union, e, e', Set.Sum.elim_range]
  · rw [Finset.coe_union, j, j', Set.Sum.elim_range]
  · rw [Finset.coe_union, k, k', Set.Sum.elim_range]
  · exact fun x => by cases x <;> [exact l _; exact l' _]

lemma Chord.insert {x y z} (h : Chord t a b c) (i : Sensor.Chord t x y z) :
    Chord t (insert x a) (insert y b) (insert z c) := by
  simpa using (Chord.singleton i).union h

lemma Chord.pair {e f} (h : Chord t a b c) (i : Chord t d e f) :
    Chord t (a.pair d) (b.pair e) (c.pair f) :=
  (h.pull Prod.fst).union (i.pull Prod.snd)

end Kit

end OAI.NumberTheory.HeckeWeil.Prism
