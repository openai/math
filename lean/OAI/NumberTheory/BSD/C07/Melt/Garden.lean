module
public import OAI.NumberTheory.BSD.C07.Melt.Coin
public import OAI.NumberTheory.BSD.Prob.Label
import OAI.NumberTheory.BSD.Prob.Label.Cell

/-!
# Gardens of flags

Packaging distributivity and specialization on all readings.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial
open Set HeckeWeil.AR

/-! ## Cells and `FlatSpec` -/

variable {L L' : Type*} [RankLat L] [RankLat L']
  {f : L → L'} {r : ℝ} {s : Set L}

lemma Scales.id : Scales (id : L → L) 1 := ⟨monotone_id, by simp, rfl, rfl⟩

lemma FlatSpec.id (h : FlatSpec f s) : FlatSpec (id : L → L) s :=
  ⟨h.distrib, fun _ _ => rfl, fun _ _ => rfl⟩

lemma FlatSpec.subset {t : Set L} (h : FlatSpec f t) (le : s ⊆ t) :
    FlatSpec f s := h.of_le (hull_mono le)

section

variable {p : Cell L} {p' : Cell L'} {x y : L}

/-- Stability and rigidity w.r.t. specialization from a specializing cell. -/
lemma Scales.master (h : Scales f r)
    (yes : f p.yes = p'.yes) (no : f p.no = p'.no)
    (hx : p.Preserves x) :
    p'.Preserves (f x) ∧ f (x ⊓ p.yes) = f x ⊓ p'.yes := by
  have a : f (x ⊓ p.yes) ≤ f x ⊓ p'.yes := by
    rw [← yes]
    exact le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  have b : f (x ⊓ p.no) ≤ f x ⊓ p'.no := by
    rw [← no]
    exact le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  have c : len (f x) = len (f (x ⊓ p.yes)) + len (f (x ⊓ p.no)) := by
    rw [h.len_eq, hx.len_eq, h.len_eq, h.len_eq, mul_add]
  refine ⟨Cell.preserves_iff_len.mpr (c.le.trans (add_le_add (len_mono a) (len_mono b))),
    eq_of_len a ?_⟩
  linarith [len_mono b, p'.len_add_le (f x)]

lemma Gen.preserves (hx : Gen s x) (h : ∀ z ∈ s, p.Preserves z) : p.Preserves x := by
  induction hx with
  | bot => exact p.preserves_bot
  | top => exact p.preserves_top
  | base hh => exact h _ hh
  | inf _ _ ih jh => exact ih.inf jh
  | sup _ _ ih jh => exact ih.sup jh

private lemma faces (h : ∀ z ∈ s, p.Preserves z)
    (hx : x ≤ p.no) (hy : y ≤ p.yes)
    (z : L) (hz : Gen s z) :
    y ⊓ (x ⊔ z) = y ⊓ z := by
  rw [inf_comm, inf_comm y z,
    ← inf_eq_right.mpr hy, ← inf_assoc,
    (Cell.preserves_of_le_no hx).sup_inf_yes (hz.preserves h),
    inf_comm x p.yes, Cell.disjoint_of_le le_rfl hx,
    bot_sup_eq, inf_assoc]

lemma branching_cell (scale : Scales f r) (h : ∀ z ∈ s, p.Preserves z)
    (hx : x ≤ p.no) (hy : y ≤ p.yes)
    (yes : f p.yes = p'.yes) (no : f p.no = p'.no) :
    Branching f s x y := by
  right; right
  refine ⟨faces h hx hy, faces ?_ ((scale.mono hx).trans no.le) ((scale.mono hy).trans yes.le)⟩
  rintro _ ⟨_,hz,rfl⟩
  exact (scale.master yes no (h _ hz)).1

lemma aligned_cell (scale : Scales f r) (h : ∀ z ∈ s, p.Preserves z)
    (yes : f p.yes = p'.yes) (no : f p.no = p'.no) :
    Aligned f s p.yes where
  distrib {x y} hx hy := by
    simp_rw [inf_comm p.yes]
    exact (hx.preserves h).sup_inf_yes (hy.preserves h)
  map_inf hx := by
    rw [inf_comm, (scale.master yes no (hx.preserves h)).2, yes, inf_comm]

end

lemma FlatSpec.until (scale : Scales f r) {t : Set L}
    (base : FlatSpec f s)
    (step : ∀ u : Set L, s ⊆ u → u ⊆ s ∪ t →
      FlatSpec f u → ∀ x ∈ t, Aligned f u x) :
    FlatSpec f (s ∪ t) := by
  classical
  let U (v : Finset t) : Set L := s ∪ Subtype.val '' (v : Set t)
  apply FlatSpec.of_directed U
  · have mono : Monotone U := fun _ _ h =>
      union_subset_union (Subset.refl _) (image_mono h)
    exact mono.directed_le
  · intro y hy
    rcases hy with h | h
    · exact ⟨∅, .base (.inl h)⟩
    · exact ⟨{⟨y,h⟩}, .base (.inr ⟨_, Finset.mem_singleton_self _, rfl⟩)⟩
  · intro v
    induction v using Finset.induction_on with
    | empty => simpa [U]
    | @insert x v _ ih =>
      have : U (insert x v) = insert x.val (U v) := by
        simp only [U, Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
      rw [this]
      refine ih.ins scale (step (U v) subset_union_left ?_ ih x.val x.property)
      rintro _ (h | ⟨y,_,rfl⟩)
      · exact .inl h
      · exact .inr y.property

/-- Specializing binary decompositions can be added to a patch if
they split all generators. -/
lemma FlatSpec.cells (scale : Scales f r) {t : Set L}
    (base : FlatSpec f s)
    (cells : ∀ x ∈ t, ∃ (p : Cell L) (p' : Cell L'),
       p.yes = x ∧ f p.yes = p'.yes ∧ f p.no = p'.no ∧
       ∀ z ∈ s ∪ t, p.Preserves z) :
    FlatSpec f (s ∪ t) := by
  apply base.until scale
  intro u _ hu _ x hx
  obtain ⟨_,_,rfl,yes,no,h⟩ := cells x hx
  exact aligned_cell scale (fun _ hz => h _ (hu hz)) yes no

lemma FlatSpec.chain (mono : Monotone f)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) :
    FlatSpec f s := by
  let P (x : L) := x = ⊥ ∨ x = ⊤ ∨ x ∈ s
  have chain : ∀ {x y}, P x → P y → x ≤ y ∨ y ≤ x := by
    rintro x y (rfl | rfl | hx) (rfl | rfl | hy) <;> try simp
    exact h _ hx _ hy
  have p : ∀ {x}, Gen s x → P x := by
    intro x hx
    induction hx with
    | bot => exact .inl rfl
    | top => exact .inr (.inl rfl)
    | base hx => exact .inr (.inr hx)
    | inf _ _ ih jh =>
      rcases chain ih jh with le | le
      · rwa [inf_eq_left.mpr le]
      · rwa [inf_eq_right.mpr le]
    | sup _ _ ih jh =>
      rcases chain ih jh with le | le
      · rwa [sup_eq_right.mpr le]
      · rwa [sup_eq_left.mpr le]
  constructor
  · intro x y z _ hy hz
    rcases chain (p hy) (p hz) with le | le
    · rw [sup_eq_right.mpr le, sup_eq_right.mpr (inf_le_inf_left _ le)]
    · rw [sup_eq_left.mpr le, sup_eq_left.mpr (inf_le_inf_left _ le)]
  · intro x y hx hy
    rcases chain (p hx) (p hy) with le | le
    · rw [inf_eq_left.mpr le, inf_eq_left.mpr (mono le)]
    · rw [inf_eq_right.mpr le, inf_eq_right.mpr (mono le)]
  · intro x y hx hy
    rcases chain (p hx) (p hy) with le | le
    · rw [sup_eq_right.mpr le, sup_eq_right.mpr (mono le)]
    · rw [sup_eq_left.mpr le, sup_eq_left.mpr (mono le)]

/-! ## Wings

One trial's flags: each branch a chain, different branches living on
disjoint summands. -/

/-- Readings of a trial, with endpoint (bare pencil event) at `none`. -/
abbrev Wing (L : Type*) := Option ℝ → Sig → L

/-- Readings in valid range. -/
def levels (B : Box) (d : Dial) (z : Wing L) : Set L :=
  {x | ∃ e, d.Legal B e ∧ ∃ k, z e k = x}

omit [RankLat L] in
lemma mem_levels {B : Box} {d : Dial} {z : Wing L}
    {e : Option ℝ} (he : d.Legal B e) (k : Sig) : z e k ∈ levels B d z :=
  ⟨e, he, k, rfl⟩

/-- A wing that is ready to join to the old levels `s`.
Specifically: it pays against every old observation, as do the
candidate specialized levels (which are required a priori to
contain the specializations). The branches have separate support. -/
structure Ready (B : Box) (slot : Box → L) (slot' : Box → L') (f : L → L')
    (s : Set L) (d : Dial) (z : Wing L) (z' : Wing L') : Prop where
  le {e} : d.Legal B e → ∀ k, f (z e k) ≤ z' e k
  pay {e} : d.Legal B e → ∀ q w, Gen s w →
    Pays B slot d e (fun σ => z e (q,σ)) w
  pay' {e} : d.Legal B e → ∀ q w, Gen s w →
    Pays B slot' d e (fun σ => z' e (q,σ)) (f w)
  chain (k) (e e') : z e k ≤ z e' k ∨ z e' k ≤ z e k
  split (k) : ∃ (p : Cell L) (p' : Cell L'), f p.yes = p'.yes ∧ f p.no = p'.no ∧
    (∀ e, z e k ≤ p.yes) ∧ (∀ k' ≠ k, ∀ e, z e k' ≤ p.no) ∧
    ∀ w ∈ s, p.Preserves w

variable {B : Box} {slot : Box → L} {slot' : Box → L'}
    {d : Dial} {z : Wing L} {z' : Wing L'}

lemma Ready.adjoin {t : Set L} (h : Ready B slot slot' f s d z z')
    (scale : Scales f 1)
    (spec_slot : ∀ b ≤ B, f (slot b) = slot' b)
    (sub : t ⊆ s)
    (slots : ∀ b ≤ B, Gen t (slot b))
    (old : FlatSpec f t) :
    FlatSpec f (t ∪ levels B d z) ∧
    ∀ e, d.Legal B e → ∀ k, f (z e k) = z' e k := by
  have aligned : ∀ {e}, d.Legal B e → ∀ k,
      Aligned f t (z e k) ∧ f (z e k) = z' e k := by
    rintro e he ⟨q,σ⟩
    refine pays_aligned scale slots spec_slot old
      (fun _ => h.le he _) (fun _ hw => h.pay he q _ (hw.mono sub))
      (fun _ hw => h.pay' he q _ (hw.mono sub)) σ
  refine ⟨old.adjoin scale ?_ ?_, fun _ he k => (aligned he k).2⟩
  · rintro _ ⟨e,he,k,rfl⟩
    exact (aligned he k).1
  · rintro _ ⟨e,_,k,rfl⟩ _ ⟨e',_,k',rfl⟩
    rcases eq_or_ne k k' with rfl|hne
    · exact (h.chain k e e').imp_right Or.inl
    obtain ⟨p,p',yes,no,a,b,c⟩ := h.split k'
    refine branching_cell scale ?_ (b _ hne _) (a _) yes no
    rintro _ (hw | ⟨l,_,i,rfl⟩)
    · exact c _ (sub hw)
    · rcases eq_or_ne i k' with rfl|hin
      · exact Cell.preserves_of_le_yes (a _)
      · exact Cell.preserves_of_le_no (b _ hin _)

/-- All observations from a set of permanent trials together with slots. -/
def garden (B : Box) (slot : Box → L) (Z : Index → Wing L) (s : Set Index) : Set L :=
  slot '' Iic B ∪ {x | ∃ i ∈ s, x ∈ levels B i.1.1 (Z i)}

variable {Z : Index → Wing L}

omit [RankLat L] in
lemma garden_slot {s : Set Index} (b : Box) (hb : b ≤ B) :
    slot b ∈ garden B slot Z s := .inl ⟨_,hb,rfl⟩

omit [RankLat L] in
lemma garden_mem {s : Set Index}
    {i : Index} (hi : i ∈ s) {e : Option ℝ} (he : i.1.1.Legal B e) (k : Sig) :
    Z i e k ∈ garden B slot Z s := .inr ⟨i,hi,mem_levels he k⟩

omit [RankLat L] in
lemma garden_mono {s t : Set Index} (sub : s ⊆ t) :
    garden B slot Z s ⊆ garden B slot Z t := by
  rintro _ (h | ⟨i,hi,h⟩)
  · exact .inl h
  · exact .inr ⟨i,sub hi,h⟩

lemma garden_flat {Z' : Index → Wing L'}
    (scale : Scales f 1)
    (spec_slot : ∀ b ≤ B, f (slot b) = slot' b)
    (base : FlatSpec f (slot '' Iic B))
    (ready : ∀ i, Ready B slot slot' f (garden B slot Z ({i}ᶜ)) i.1.1 (Z i) (Z' i)) :
    FlatSpec f (garden B slot Z univ) ∧
    ∀ (i : Index) (e), i.1.1.Legal B e → ∀ k, f (Z i e k) = Z' i e k := by
  classical
  refine ⟨?_, fun i => ?_⟩
  · apply FlatSpec.of_directed (fun s : Finset Index => garden B slot Z s)
    · have mono : Monotone (fun s : Finset Index => garden B slot Z s) :=
        fun _ _ h => garden_mono h
      exact mono.directed_le
    · rintro _ (h | ⟨i,_,h⟩)
      · exact ⟨∅, .base (.inl h)⟩
      · exact ⟨{i}, .base (.inr ⟨i,Finset.mem_singleton_self _,h⟩)⟩
    · intro s
      induction s using Finset.induction_on with
      | empty => simpa [garden]
      | @insert i s hi ih =>
        have sub : (s : Set Index) ⊆ {i}ᶜ := by
          rintro _ hj rfl
          exact hi hj
        apply ((ready i).adjoin scale spec_slot (garden_mono sub)
          (fun b hb => .base (garden_slot b hb)) ih).1.subset
        rintro _ (h | ⟨j,hj,h⟩)
        · exact .inl (.inl h)
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact .inr h
          · exact .inl (.inr ⟨_,hj,h⟩)
  · exact ((ready i).adjoin scale spec_slot (fun _ h => Or.inl h)
      (fun _ hb => .base ⟨_,hb,rfl⟩) base).2

omit [RankLat L] in
lemma garden_gens :
    (Ctx.permanent B slot (fun i e => Z i e)).gens ⊆ garden B slot Z univ := by
  rintro _ (h | ⟨i,e,he,k,rfl⟩)
  · exact .inl h
  · exact garden_mem (mem_univ i) (Dial.legal_some.mpr he) k

end OAI.NumberTheory.BSD.C07.Trial
