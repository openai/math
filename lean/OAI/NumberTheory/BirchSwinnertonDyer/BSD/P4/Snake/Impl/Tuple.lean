module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleDefs

/-!
# Adjoining a vertex via the pair construction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject
open Category Preadditive

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable [LinearOrder ι]

lemma recursion (A : Finset ι → Type*)
    (R : ∀ {K L j}, Snoc K L j → A K → A L → Prop)
    (nil : Nonempty (A ∅))
    (add : ∀ {K L j} (w : Snoc K L j) (a : A K), ∃ b, R w a b) :
    ∃ x : ∀ K, A K, ∀ {K L j} (w : Snoc K L j), R w (x K) (x L) := by
  let wf := measure (@Finset.card ι)
  have step (L : Finset ι) (a : ∀ K, wf.rel K L → A K) :
      ∃ b, ∀ {K j} (w : Snoc K L j), R w (a K w.card_lt) b := by
    by_cases e : L = ∅
    · subst L; exact ⟨nil.some, fun w => (Finset.notMem_empty _ w.mem).elim⟩
    obtain ⟨K,j,w⟩ := Snoc.exists_of_ne e
    obtain ⟨b,g⟩ := add w (a K w.card_lt)
    refine ⟨b, fun w' => ?_⟩
    obtain ⟨rfl,rfl⟩ := w.unique w'
    exact g
  choose f hf using step
  let x := wf.wf.fix f
  refine ⟨x, fun {K L j} w => ?_⟩
  rw [show x L = _ from wf.wf.fix_eq f L]
  exact hf _ (fun k _ => x k) w

variable {K L : Finset ι} {i j : ι}

lemma append (w : Snoc K L j) (A : ∀ i, i ∈ L → Type*)
    (b : ∀ i (h : i ∈ K), A i (w.sub h)) (a : A j w.mem) :
    ∃ f : ∀ i h, A i h, (∀ i h, f i (w.sub h) = b i h) ∧ f j w.mem = a := by
  let f i (h : i ∈ L) : A i h :=
    if e : i ∈ K then b i e else by
      obtain rfl := (w.cases h).resolve_left e
      exact a
  refine ⟨f, fun i h => _root_.dite_eq_left h, ?_⟩
  dsimp only [f]
  rw [_root_.dite_eq_right w.not_mem]

omit [LinearOrder ι] in
lemma slot_nil (F : List (Edge ι)) : IsZero ((0 : Bundle S C).slot F) :=
  .of_epi ((0 : Bundle S C).π F) (isZero_zero _)

namespace Pos

lemma empty (X : PosSys S C ∅) : Nonempty X.Sol := by
  exact ⟨⟨0, fun _ => 0, fun hi => (Finset.notMem_empty _ hi).elim,
    fun _ _ _ _ => (slot_nil _).eq_of_tgt .., fun _ _ _ =>
    ⟨0, fun _ hi => (Finset.notMem_empty _ hi).elim⟩⟩⟩

lemma step (w : Snoc K L j) (X : PosSys S C L) (s : (X.sub w.sub).Sol) :
    ∃ r : X.Sol, PosSys.Step w s r := by
  let P := ((X.cap w).prescribe s).pair
  obtain ⟨v, short, top⟩ := append w (fun i h => On [] P.bundle (X.v h))
    (fun _ h => P.short.post (s.leg h)) P.top
  refine ⟨⟨P.bundle, fun hi => v _ hi, ?_, ?_, ?_⟩, P.short,
    fun i hi => (short i hi).symm, ?_⟩
  · intro i k hi hk l F e
    have u : i ∈ K := (w.cases hi).resolve_right (l.trans_le (w.le hk)).ne
    rw [short i u, On.post_ar, assoc]
    rcases w.cases hk with uk | rfl
    · rw [short k uk, On.post_ar, ← s.law u uk l F e]
    · rw [top]
      exact P.leg u F e
  · intro Y F out f g h
    refine P.ext (out.mono w.sub) (s.ext (out.mono w.sub) ?_) ?_
    · intro i u
      rw [assoc, assoc, ← On.post_ar, ← short]
      exact h _
    · rw [← top]; exact h _
  · intro Y F out a h
    obtain ⟨b,hb⟩ := s.exists_lift (out.mono w.sub) (fun _ hi => a (w.sub hi))
      (fun _ _ hi hk => h (w.sub hi) (w.sub hk))
    have fits : PPair.Fits ((X.cap w).prescribe s) b (a w.mem) := by
      intro i hi G g e
      change b.ar G g ≫ (s.leg hi).ar G .nil ≫ _ = _
      rw [← assoc, ← On.post_ar, hb]
      exact h _ _ _ _ _ _
    refine ⟨P.lift (out.mono w.sub) _ _ fits, ?_⟩
    intro i hi
    apply On.ext
    rcases w.cases hi with u | rfl
    · rw [short i u, On.post_ar, On.post_ar, P.lift_short_assoc,
        ← On.post_ar, hb]
    · rw [top, On.post_ar, P.lift_top]
  · dsimp only
    rw [top]
    exact ⟨P.shape⟩
end Pos

lemma pos_table (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] :
    Nonempty (PosSys.Table S C) := by
  obtain ⟨x,h⟩ := recursion (fun K => ∀ X : PosSys S C K, X.Sol)
    (fun w a b => ∀ X, PosSys.Step w (a _) (b X)) ⟨fun X => (Pos.empty X).some⟩ (by
      intro K L j w a
      choose b hb using fun X => Pos.step w X (a _)
      exact ⟨b,hb⟩)
  exact ⟨fun X => x _ X, fun X w => h w X⟩

namespace Neg

lemma empty (X : NegSys S C ∅) : Nonempty X.Sol := by
  exact ⟨⟨0, fun _ => 0, fun hi => (Finset.notMem_empty _ hi).elim,
    fun _ _ _ _ => (slot_nil _).eq_of_src .., fun _ _ _ =>
    ⟨0, fun _ hi => (Finset.notMem_empty _ hi).elim⟩⟩⟩

lemma step (w : Snoc K L j) (X : NegSys S C L) (s : (X.sub w.sub).Sol) :
    ∃ r : X.Sol, NegSys.Step w s r := by
  let P := ((X.cap w).prescribe s).pair
  obtain ⟨v, short, top⟩ := append w (fun i h => On [] (X.v h) P.bundle)
    (fun _ h => P.short.pre (s.leg h)) P.top
  refine ⟨⟨P.bundle, fun hi => v _ hi, ?_, ?_, ?_⟩, P.short,
    fun i hi => (short i hi).symm, ?_⟩
  · intro i k hi hk l F e
    have u : i ∈ K := (w.cases hi).resolve_right (l.trans_le (w.le hk)).ne
    rw [short i u, On.pre_ar, ← assoc]
    rcases w.cases hk with uk | rfl
    · rw [short k uk, On.pre_ar, ← s.law u uk l F e]
    · rw [top]
      exact P.leg u F e
  · intro Y F out f g h
    refine P.ext (out.mono w.sub) (s.ext (out.mono w.sub) ?_) ?_
    · intro i u
      rw [← assoc, ← assoc, ← On.pre_ar, ← short]
      exact h _
    · rw [← top]; exact h _
  · intro Y F out a h
    obtain ⟨b,hb⟩ := s.exists_desc (out.mono w.sub) (fun _ hi => a (w.sub hi))
      (fun _ _ hi hk => h (w.sub hi) (w.sub hk))
    have fits : NPair.Fits ((X.cap w).prescribe s) b (a w.mem) := by
      intro i hi G g e
      change (_ ≫ (s.leg hi).ar G .nil) ≫ b.ar G g = _
      rw [assoc, ← On.pre_ar, hb]
      exact h _ _ _ _ _ _
    refine ⟨P.desc (out.mono w.sub) _ _ fits, ?_⟩
    intro i hi
    apply On.ext
    rcases w.cases hi with u | rfl
    · rw [short i u, On.pre_ar, On.pre_ar, assoc, P.desc_short,
        ← On.pre_ar, hb]
    · rw [top, On.pre_ar, P.desc_top]
  · dsimp only
    rw [top]
    exact ⟨P.shape⟩
end Neg

lemma neg_table (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] :
    Nonempty (NegSys.Table S C) := by
  obtain ⟨x,h⟩ := recursion (fun K => ∀ X : NegSys S C K, X.Sol)
    (fun w a b => ∀ X, NegSys.Step w (a _) (b X)) ⟨fun X => (Neg.empty X).some⟩ (by
      intro K L j w a
      choose b hb using fun X => Neg.step w X (a _)
      exact ⟨b,hb⟩)
  exact ⟨fun X => x _ X, fun X w => h w X⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
