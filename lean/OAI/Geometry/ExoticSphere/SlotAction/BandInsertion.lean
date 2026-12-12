import OAI.Geometry.ExoticSphere.SlotAction.Contexts
import OAI.Geometry.ExoticSphere.SlotAction.VertexOperations

/-!
Inserting a marked band into a vertex word respects composition and turning the band.
-/

/-! ## Basic actions of `SignedColor` -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction.VertexActions
open _root_.CategoryTheory Incidence Manifold.TorusGluing
open Inputs LinearGrammar

abbrev band : Inputs SignedColor := atom .band

abbrev bandSlot : (VertexColor.band : SignedColor).slots := ⟨0, rfl⟩

variable (x : Inputs SignedColor) (i : x.ι) (s : (x.color i).slots) (r : Bool)

section

private def withAttachBand : Op (x.sum band) (x.color i) where
  vertexInput := if x.color i = .band then none else some (.inl i)
  bandWord d :=
    if d ≠ s.1 then []
    else if x.color i ≠ .band then [(.inr (), 1)]
    else if r then [(.inl i, 1), (.inr (), 1)] else [(.inr (), 1), (.inl i, 1)]
  core := by
    intro j
    split
    · intro k; cases k
    · rintro ⟨⟩; exact ⟨rfl, by assumption⟩

  band := by
    intro d j t
    by_cases e : d ≠ s.1
    · rw [ite_eq_left e]; simp
    rw [ite_eq_right e]
    have hd : d ∈ (x.color i).slots := (not_ne_iff.mp e).symm ▸ s.prop
    split
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨rfl, hd, by simp⟩
    next e' =>
      have hi : (x.sum band).color (.inl i) = .band := not_ne_iff.mp e'
      split <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;>
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
        exact ⟨by first | exact hi | rfl,hd,by simp⟩
  nodup d := by split_ifs <;> simp [LinearWord]
  unique := by
    intro d d' j t t'
    by_cases e : d ≠ s.1
    · rw [ite_eq_left e]; simp
    by_cases e' : d' ≠ s.1
    · rw [ite_eq_left e']; simp
    exact fun _ _ => (not_ne_iff.mp e).trans (not_ne_iff.mp e').symm

private theorem withAttachBand_used :
    used (withAttachBand x i s r) = {.inl i, .inr ()} := by
  ext j
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  change ((withAttachBand x i s r).vertexInput = some j ∨ ∃ d t, (j, t) ∈
      (withAttachBand x i s r).bandWord d) ↔ _
  dsimp only [withAttachBand]

  constructor
  · rintro (h | ⟨_,_,h⟩)
    · split at h <;> cases h; exact .inl rfl
    split_ifs at h <;> simp at h <;> tauto
  · rintro (rfl|rfl)
    · by_cases e : x.color i = .band
      · right; exact ⟨s.1, 1, by simp [e]; split <;> simp⟩
      · left; rw [ite_eq_right e]
    · right; exact ⟨s.1, 1, by split_ifs <;> simp_all⟩

open Classical in
private def attachBandTerms (j : x.ι) : Op (x.sum band) (x.color j) :=
  if e : j = i then
    ascribe (withAttachBand x i s r) _ (congrArg _ e.symm)
  else var (x.sum band) (.inl j)

private theorem used_attachBandTerms (j k) :
    k ∈ used (attachBandTerms x i s r j) ↔
    k = .inl j ∨ k = .inr () ∧ j = i := by
  by_cases e : j = i
  · subst j; simp [attachBandTerms, withAttachBand_used]
  · erw [attachBandTerms, dite_eq_right e]
    erw [used_var]
    simp [e]

def attachBand : x.sum band ⟶ x where
  term := attachBandTerms x i s r
  disjointInputs := by
    intro j j' k
    rw [used_attachBandTerms, used_attachBandTerms]
    rintro (rfl|⟨rfl,rfl⟩)
    · simp
    · simp [eq_comm]

theorem total_attachBand : Total (attachBand x i s r) := by
  rintro (j|_)
  · exact ⟨j, (used_attachBandTerms ..).mpr (.inl rfl)⟩
  · exact ⟨i, (used_attachBandTerms ..).mpr (.inr ⟨rfl, rfl⟩)⟩

private theorem term_attachBand :
    (attachBand x i s r).term i = withAttachBand x i s r := by
  simp [attachBand, attachBandTerms]

theorem term_ne {j} (h : j ≠ i) :
    (attachBand x i s r).term j = var (x.sum band) (.inl j) := dite_eq_right h

theorem vertexInput_attachBand (j) :
    ((attachBand x i s r).term j).vertexInput =
    if x.color j = .band then none else some (.inl j) := by
  by_cases h : j = i
  · subst j; rw [term_attachBand]; rfl
  rw [term_ne _ _ _ _ h]; rfl

theorem bandWord_attachBand (d) :
    ((attachBand x i s r).term i).bandWord d =
    if d ≠ s.1 then []
    else if x.color i ≠ .band then [(.inr (), 1)]
    else if r then [(.inl i, 1), (.inr (), 1)] else [(.inr (), 1), (.inl i, 1)] := by
  rw [term_attachBand]; rfl

end

section

variable {y : Inputs SignedColor} (f : y ⟶ x.sum band)

theorem term_comp_attachBand_ne {j} (h : j ≠ i) :
    (f ≫ attachBand x i s r).term j = f.term (.inl j) := by
  erw [term_comp, term_ne _ _ _ _ h, var_sub]

theorem vertexInput_comp_attachBand (j) :
    ((f ≫ attachBand x i s r).term j).vertexInput = (f.term (.inl j)).vertexInput := by

  rw [term_comp, VertexOperation.sub_eq', VertexOperation.vertexInput_sub, vertexInput_attachBand]
  split
  · next h => rw [(f.term (.inl j)).vertexInput_none h]; rfl
  · rfl

open Classical in
theorem bandWord_comp_attachBand (j d) :
    ((f ≫ attachBand x i s r).term j).bandWord d =
    if j = i ∧ d = s.1 then
      if r = false ∧ x.color i = .band then
        (f.term (.inr ())).bandWord 0 ++ (f.term (.inl j)).bandWord d
      else (f.term (.inl j)).bandWord d ++ (f.term (.inr ())).bandWord 0
    else (f.term (.inl j)).bandWord d := by
  by_cases e : j = i
  swap
  · rw [term_comp_attachBand_ne _ _ _ _ _ e, ite_eq_right (fun h => e h.1)]
  subst j
  rw [term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub, vertexInput_attachBand,
      bandWord_attachBand]
  by_cases h : x.color i = .band
  swap
  · by_cases k : d = s.1 <;> simp [h, k]
  have s0 : s.1 = 0 := by
    have p := s.prop
    have : ∀ d, d ∈ (x.color i).slots → d = 0 := by rw [h]; exact fun _ k => k
    exact this _ p
  by_cases e : d = s.1
  · have e' : d = 0 := e.trans s0
    subst d
    cases r <;> simp [h, s0]
  · have w : d ∉ (x.color i).slots := by rw [h]; exact e ∘ (fun a => a.trans s0.symm)
    simp [e, h, (f.term (.inl i)).out w]

end

theorem delete_attachBand : x.left band ≫ attachBand x i s r = 𝟙 x := by
  classical
  apply hom_ext
  intro j
  apply VertexOperation.ext
  · rw [vertexInput_comp_attachBand]; rfl
  funext d
  rw [bandWord_comp_attachBand]
  change (if _ then if _ then [] ++ _ else _ ++ [] else _) = _
  split_ifs <;> try rfl
  rw [List.append_nil]; rfl

section
variable (c : SignedColor) (s : c.slots)

abbrev merge : (atom c).sum band ⟶ atom c :=
  attachBand _ () s true

theorem total_merge : Total (merge c s) := total_attachBand _ _ _ _

def send (t : TorusMatrix) : band ⟶ atom c where
  term _ := {
    vertexInput := none
    bandWord d := if d = s.1 then [((), t)] else []
    core := by simp
    band := by
      intro d j v
      split
      · next e => exact fun _ => ⟨rfl, e.symm ▸ s.prop, by simp⟩
      · simp
    nodup d := by split <;> simp [LinearWord]
    unique := by
      intro d d' _ _ _
      split <;> split <;> simp [*]
  }
  disjointInputs := fun _ _ _ _ _ => rfl

theorem vertexInput_send (t) :
    ((send c s t).term ()).vertexInput = none := rfl

theorem bandWord_send (t d) :
    ((send c s t).term ()).bandWord d =
      if d = s.1 then [((), t)] else [] := rfl

theorem total_send (t) : Total (send c s t) := by
  rintro ⟨⟩
  exact ⟨(), VertexOperation.used_bandWord _ (s := s.1) (t := t) (by rw [bandWord_send]; simp)⟩

theorem vertexInput_comp_send (t) {y} (f : y ⟶ band) :
    ((f ≫ send c s t).term ()).vertexInput = none := by
  rw [term_comp, VertexOperation.sub_eq', VertexOperation.vertexInput_sub, vertexInput_send]; rfl

theorem bandWord_comp_send (t) {y} (f : y ⟶ band) (d) :
    ((f ≫ send c s t).term ()).bandWord d =
      if d = s.1 then twist t ((f.term ()).bandWord 0) else [] := by
  rw [term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub, vertexInput_send,
      bandWord_send]
  split <;> simp

abbrev insertIdentity := send c s 1

theorem total_insertIdentity : Total (insertIdentity c s) := total_send _ _ _

theorem right_merge : (atom c).right band ≫ merge c s = insertIdentity c s := by
  apply hom_ext
  rintro ⟨⟩
  apply VertexOperation.ext
  · rw [vertexInput_comp_attachBand]; rfl
  funext d
  rw [bandWord_comp_attachBand, bandWord_send]
  simp only [true_and, Bool.true_eq_false, false_and,↓reduceIte]
  split
  · rfl
  · rfl

end

abbrev step (t) := send .band bandSlot t

theorem total_step (t) : Total (step t) := total_send _ _ _

theorem step_one : step 1 = 𝟙 band := by
  apply hom_ext
  rintro ⟨⟩
  apply VertexOperation.ext
  · rw [step, vertexInput_send, term_id, VertexOperation.var_eq', VertexOperation.vertexInput_var,
        ite_eq_left rfl]
  funext d
  rw [step, bandWord_send, term_id, VertexOperation.var_eq', VertexOperation.bandWord_var]
  by_cases e : d = 0 <;> simp [e]

theorem step_mul (t u) : step u ≫ step t = step (t*u) := by
  apply hom_ext
  rintro ⟨⟩
  apply VertexOperation.ext
  · rw [vertexInput_comp_send, vertexInput_send]
  funext d
  rw [bandWord_comp_send, bandWord_send, bandWord_send]
  simp

abbrev stack := merge .band bandSlot

theorem total_stack : Total stack := total_merge _ _

end SlotAction.VertexActions

end

end OAI.Geometry.ExoticSphere

/-! ## Action identities in `SignedColor` -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction.VertexActions
open _root_.CategoryTheory Incidence Manifold.TorusGluing
open Inputs
variable {x : Inputs SignedColor} (c : SignedColor) (s : c.slots)

def vertexInput (f : x ⟶ atom c) := (f.term ()).vertexInput

def bandInputs (f : x ⟶ atom c) := (f.term ()).bandWord

def word (f : x ⟶ band) := bandInputs .band f 0

lemma bandInputs_ext {f g : x ⟶ atom c} (hr : vertexInput c f = vertexInput c g)
    (hs : ∀ d, bandInputs c f d = bandInputs c g d) : f = g :=
  hom_ext (by
    rintro ⟨⟩
    exact VertexOperation.ext hr (funext hs))

lemma word_ext {f g : x ⟶ band} (h : word f = word g) : f = g := by
  apply bandInputs_ext .band
  · exact ((f.term ()).vertexInput_none rfl).trans ((g.term ()).vertexInput_none rfl).symm
  intro d
  by_cases e : d = 0
  · subst d; exact h
  exact ((f.term ()).out e).trans ((g.term ()).out e).symm

lemma vertexInput_merge (f : x ⟶ (atom c).sum band) :
    vertexInput c (f ≫ merge c s) = vertexInput c (f ≫ fst _ _) := by
  rw [vertexInput, merge, vertexInput_comp_attachBand, vertexInput, term_comp_fst]

lemma bandInputs_merge (f : x ⟶ (atom c).sum band) (d) :
    bandInputs c (f ≫ merge c s) d = bandInputs c (f ≫ fst _ _) d ++
      (if d = s.1 then word (f ≫ snd _ _) else []) := by
  rw [bandInputs, merge, bandWord_comp_attachBand, bandInputs, term_comp_fst, word, bandInputs,
      term_comp_snd]
  simp only [true_and, Bool.true_eq_false, false_and,↓reduceIte]
  split
  · rfl
  · rw [List.append_nil]

lemma word_stack (f : x ⟶ band.sum band) :
    word (f ≫ stack) = word (f ≫ fst _ _) ++ word (f ≫ snd _ _) := by
  rw [word, stack, bandInputs_merge, ite_eq_left rfl]
  rfl

lemma word_step (t) (f : x ⟶ band) :
    word (f ≫ step t) = twist t (word f) := by
  rw [word, bandInputs, step, bandWord_comp_send, ite_eq_left rfl]
  rfl

lemma assoc_merge :
    sumMap (merge c s) (𝟙 band) ≫ merge c s =
      (Inputs.assoc _ _ _ ≫ sumMap (𝟙 (atom c)) stack) ≫ merge c s := by
  apply bandInputs_ext c
  · rw [vertexInput_merge, vertexInput_merge, sumMap_fst, vertexInput_merge, Category.assoc,
        sumMap_fst, Category.comp_id, assoc_fst]
  intro d
  rw [bandInputs_merge, bandInputs_merge, sumMap_fst, sumMap_snd, Category.comp_id,
      bandInputs_merge,
      Category.assoc, sumMap_fst, Category.comp_id, assoc_fst, Category.assoc, sumMap_snd,
      ← Category.assoc, word_stack, Category.assoc, Category.assoc, assoc_snd_fst, assoc_snd_snd]
  split <;> simp

lemma left_merge : Inputs.left _ _ ≫ merge c s = 𝟙 _ :=
  delete_attachBand ..

lemma right_stack : Inputs.right _ _ ≫ stack = 𝟙 _ :=
  (right_merge ..).trans step_one

def exchange : ((atom c).sum band).sum band ⟶ ((atom c).sum band).sum band :=
  Inputs.assoc _ _ _ ≫ sumMap (𝟙 _) (swap _ _) ≫ unassoc _ _ _

@[reassoc]
lemma exchange_assoc :
    exchange c ≫ Inputs.assoc _ _ _ = Inputs.assoc _ _ _ ≫ sumMap (𝟙 _) (swap _ _) := by
  rw [exchange, Category.assoc, Category.assoc, unassoc_assoc, Category.comp_id]

lemma exchange_fst_fst :
    exchange c ≫ fst _ _ ≫ fst _ _ = fst _ _ ≫ fst _ _ := by
  rw [← assoc_fst, exchange_assoc_assoc, sumMap_fst, Category.comp_id]

lemma exchange_fst_snd :
    exchange c ≫ fst _ _ ≫ snd _ _ = snd _ _ := by
  rw [← assoc_snd_fst, exchange_assoc_assoc, sumMap_snd_assoc, swap_fst, assoc_snd_snd]

lemma exchange_snd :
    exchange c ≫ snd _ _ = fst _ _ ≫ snd _ _ := by
  rw [← assoc_snd_snd, exchange_assoc_assoc, sumMap_snd_assoc, swap_snd, assoc_snd_fst]

lemma cross_merge (s' : c.slots) (hne : s ≠ s') :
    sumMap (merge c s) (𝟙 band) ≫ merge c s' =
      (exchange c ≫ sumMap (merge c s') (𝟙 band)) ≫ merge c s := by
  apply bandInputs_ext c
  · rw [vertexInput_merge, vertexInput_merge, sumMap_fst, vertexInput_merge,
        Category.assoc, sumMap_fst, ← Category.assoc, vertexInput_merge, Category.assoc, exchange_fst_fst]
  intro d
  rw [bandInputs_merge, bandInputs_merge, sumMap_fst, sumMap_snd, Category.comp_id,
      bandInputs_merge,
      Category.assoc, sumMap_fst, ← Category.assoc, bandInputs_merge]
  simp only [Category.assoc, sumMap_snd, Category.comp_id, exchange_fst_fst, exchange_fst_snd,
      exchange_snd]
  split_ifs with h k
  · exact (hne (Subtype.ext (h.symm.trans k))).elim
  all_goals simp

lemma stack_step_pos (t : TorusMatrix) (h : t.det = 1) :
    stack ≫ step t = sumMap (step t) (step t) ≫ stack := by
  have p := word_stack (𝟙 _)
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at p
  apply word_ext
  rw [word_step, p, twist_append, ite_eq_right (by simp [rev, h]), word_stack, sumMap_fst,
      sumMap_snd,
      word_step, word_step]

lemma stack_step_neg (t : TorusMatrix) (h : t.det = -1) :
    stack ≫ step t = (swap _ _ ≫ sumMap (step t) (step t)) ≫ stack := by
  have p := word_stack (𝟙 _)
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at p
  apply word_ext
  rw [word_step, p, twist_append, ite_eq_left (by simp [rev, h]), word_stack,
      Category.assoc, Category.assoc, sumMap_fst, sumMap_snd, swap_fst_assoc, swap_snd_assoc,
      word_step, word_step]

end SlotAction.VertexActions

end

end OAI.Geometry.ExoticSphere

/-! ## Marked gaps -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction.VertexActions
open _root_.CategoryTheory Incidence Manifold.TorusGluing
open LinearGrammar Inputs

variable {x y : Inputs SignedColor} (f : x ⟶ y) (j : y.ι) (d : Slot)

def liftWord {I : Type} (u : Word I) : Word (I ⊕ Unit) :=
  u.map (fun p => (.inl p.1, p.2))

private lemma relabel_liftWord (u : Word x.ι) (k : x.ι → Word (x.sum band).ι)
    (h : ∀ i t, (i, t) ∈ u → k i = [(.inl i, 1)]) :
    relabel u k = liftWord u :=
  (relabel_congr h).trans (relabel_map u Sum.inl)

structure MarkedInsertion (u v : Word x.ι) (g : x.sum band ⟶ y) : Prop where
  vertexInput j' : (g.term j').vertexInput = (f.term j').vertexInput.map Sum.inl
  rest j' d' : ¬(j' = j ∧ d' = d) → (g.term j').bandWord d' = liftWord ((f.term j').bandWord d')
  markedWord : (g.term j).bandWord d = liftWord u ++ (.inr (), 1) :: liftWord v

lemma MarkedInsertion.unique {f : x ⟶ y} {j d u v} {g g'}
    (h : MarkedInsertion f j d u v g) (h' : MarkedInsertion f j d u v g') : g = g' := by
  apply hom_ext
  intro j'
  apply VertexOperation.ext
  · rw [h.vertexInput, h'.vertexInput]
  funext d'
  by_cases k : j' = j ∧ d' = d
  · obtain ⟨rfl, rfl⟩ := k
    rw [h.markedWord, h'.markedWord]
  · rw [h.rest j' d' k, h'.rest j' d' k]

section

variable (g : x.sum band ⟶ x)

private lemma vertexInput_expand
    (hb : ∀ i, x.color i ≠ .band → (g.term i).vertexInput = some (.inl i)) :
    ((g ≫ f).term j).vertexInput = (f.term j).vertexInput.map Sum.inl := by
  rw [term_comp, VertexOperation.sub_eq', VertexOperation.vertexInput_sub]
  cases h : (f.term j).vertexInput with
  | none => rfl
  | some i =>
    obtain ⟨h1, h2⟩ := (f.term j).core h
    exact hb i (h1.symm ▸ h2)

private lemma bandWord_expand
    (hl : ∀ i, x.color i ≠ .band → (g.term i).bandWord d = []) :
    ((g ≫ f).term j).bandWord d =
      relabel ((f.term j).bandWord d) (fun i => (g.term i).bandWord 0) := by
  rw [term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub]
  cases h : (f.term j).vertexInput with
  | none => rfl
  | some i =>
    obtain ⟨h1, h2⟩ := (f.term j).core h
    simp [hl i (h1.symm ▸ h2)]

private lemma bandWord_exact
    (hp : ∀ i, x.color i = .band → (g.term i).bandWord 0 = [(.inl i, 1)]) :
    ((g ≫ f).term j).bandWord d =
      ((f.term j).vertexInput.elim [] fun i => (g.term i).bandWord d) ++ liftWord
        ((f.term j).bandWord d) := by
  rw [term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub]
  congr 1
  exact relabel_liftWord (x := x) _ _ fun i t h => hp i ((f.term j).band h).1

end

lemma liftWord_fst :
    ((x.fst band ≫ f).term j).bandWord d = liftWord ((f.term j).bandWord d) := by
  rw [bandWord_expand]
  · apply relabel_liftWord
    intro i t h
    rw [term_fst, VertexOperation.var_eq', VertexOperation.bandWord_var,
        ite_eq_left ⟨((f.term j).band h).1, rfl⟩]
  intro i hi
  rw [term_fst, VertexOperation.var_eq', VertexOperation.bandWord_var, ite_eq_right]
  exact fun h => hi h.1

lemma markedInsertion_final (s : (y.color j).slots) :
    MarkedInsertion f j s.1 ((f.term j).bandWord s.1) []
      (sumMap f (𝟙 band) ≫ attachBand y j s true) := by
  constructor
  · intro j'
    rw [vertexInput_comp_attachBand, term_sumMap_inl]
    apply vertexInput_expand
    intro i hi
    rw [term_fst, VertexOperation.var_eq', VertexOperation.vertexInput_var, ite_eq_right]
    exact hi
  · intro j' d' h
    rw [bandWord_comp_attachBand, ite_eq_right h, term_sumMap_inl, liftWord_fst]
  · rw [bandWord_comp_attachBand, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by simp), term_sumMap_inl,
        liftWord_fst, term_sumMap_inr, Category.comp_id, term_snd, VertexOperation.var_eq', VertexOperation.bandWord_var, ite_eq_left ⟨rfl, rfl⟩]
    rfl

variable (i : x.ι) (s : (x.color i).slots) (r : Bool)

lemma markedInsertion_vertexInput (h : (f.term j).vertexInput = some i) :
    MarkedInsertion f j s.1 [] ((f.term j).bandWord s.1)
      (attachBand x i s r ≫ f) := by
  obtain ⟨e, hj⟩ := (f.term j).core h
  have hi : x.color i ≠ .band := e.symm ▸ hj
  have hp (i' : x.ι) (hi' : x.color i' = .band) :
      ((attachBand x i s r).term i').bandWord 0 = [(.inl i', 1)] := by
    have hn : i' ≠ i := by rintro rfl; exact hi hi'
    rw [term_ne _ _ _ _ hn, VertexOperation.var_eq', VertexOperation.bandWord_var,
        ite_eq_left ⟨hi', rfl⟩]
  constructor
  · intro j'
    apply vertexInput_expand
    intro i' hi'
    rw [vertexInput_attachBand, ite_eq_right hi']

  · intro j' d' k
    rw [bandWord_exact _ _ _ _ hp]
    cases h' : (f.term j').vertexInput with
    | none => rfl
    | some i' =>
      simp only [Option.elim_some]
      by_cases e' : i' = i
      · subst i'
        have k' :=
          f.disjointInputs ((f.term j').used_vertexInput h') ((f.term j).used_vertexInput h)
        rw [bandWord_attachBand, ite_eq_left (show d' ≠ s.1 from fun u => k ⟨k', u⟩)]
        rfl
      obtain ⟨p, q⟩ := (f.term j').core h'
      have n : x.color i' ≠ .band := p.symm ▸ q
      rw [term_ne _ _ _ _ e', VertexOperation.var_eq', VertexOperation.bandWord_var,
          ite_eq_right (fun a => n a.1)]
      rfl
  · rw [bandWord_exact _ _ _ _ hp, h]
    simp only [Option.elim_some, bandWord_attachBand]
    rw [ite_eq_right (not_not_intro rfl), ite_eq_left hi]
    rfl

def insertInverse (x : Inputs SignedColor) (i : x.ι) (s : (x.color i).slots) (t : TorusMatrix)
    (r : Bool) :=
  sumMap (𝟙 x) (step t⁻¹) ≫ attachBand x i s (r ^^ rev t)

variable (t : TorusMatrix)

lemma total_insertInverse : Total (insertInverse x i s t r) :=
  ((Total.id _).sumMap (total_step _)).comp (total_attachBand _ _ _ _)

private lemma insertInverse_else {i' : x.ι} (h : i' ≠ i) :
    (insertInverse x i s t r).term i' = var (x.sum band) (.inl i') := by
  rw [insertInverse, term_comp_attachBand_ne _ _ _ _ _ h, term_sumMap_inl, Category.comp_id,
      term_fst]

private lemma bandSlot_only {c : SignedColor} (h : c = .band) (s : c.slots) : s.1 = 0 := by
  subst c; exact s.2

private lemma insertInverse_here (hi : x.color i = .band) :
    twist t (((insertInverse x i s t r).term i).bandWord 0) =
      if r then [(.inl i, t), (.inr (), 1)]
      else [(.inr (), 1), (.inl i, t)] := by
  rw [insertInverse, bandWord_comp_attachBand, ite_eq_left ⟨rfl, (bandSlot_only hi s).symm⟩,
      term_sumMap_inl,
    term_sumMap_inr, Category.comp_id, term_fst, step, bandWord_comp_send, ite_eq_left rfl,
    term_snd, VertexOperation.var_eq', VertexOperation.var_eq', VertexOperation.bandWord_var, VertexOperation.bandWord_var,
    ite_eq_left (And.intro (show (x.sum band).color (.inl i) = .band from hi) rfl),
    ite_eq_left (And.intro (show (x.sum band).color (.inr ()) = .band from rfl) rfl)]
  cases r <;> cases e : rev t <;> simp [twist, e, hi, t.mul_inv]

private lemma relabel_else (w : Word x.ι)
    (k : ∀ i' t', (i', t') ∈ w → i' ≠ i ∧ x.color i' = .band) :
    relabel w (fun i' => ((insertInverse x i s t r).term i').bandWord 0) = liftWord w := by
  apply relabel_liftWord
  intro i' t' h
  obtain ⟨n, p⟩ := k _ _ h
  rw [insertInverse_else _ _ _ _ n, VertexOperation.var_eq', VertexOperation.bandWord_var,
      ite_eq_left ⟨p, rfl⟩]

lemma markedInsertion_band {u v} (h : (f.term j).bandWord d = u ++ (i, t) :: v) :
    MarkedInsertion f j d
      (if r then u ++ [(i, t)] else u)
      (if r then v else (i, t) :: v)
      (insertInverse x i s t r ≫ f) := by
  have hm : (i,t) ∈ (f.term j).bandWord d := by simp [h]
  have hi := ((f.term j).band hm).1
  have hl (d' : Slot) (i' : x.ι) (n : x.color i' ≠ .band) :
      ((insertInverse x i s t r).term i').bandWord d' = [] := by
    have e : i' ≠ i := by rintro rfl; exact n hi
    rw [insertInverse_else _ _ _ _ e, VertexOperation.var_eq', VertexOperation.bandWord_var,
        ite_eq_right (fun a => n a.1)]
  constructor
  · intro j'
    apply vertexInput_expand
    intro i' n
    have e : i' ≠ i := by rintro rfl; exact n hi
    rw [insertInverse_else _ _ _ _ e, VertexOperation.var_eq', VertexOperation.vertexInput_var,
        ite_eq_right]
    exact n

  · intro j' d' k
    rw [bandWord_expand _ _ _ _ (hl d')]
    apply relabel_else
    intro i' t' hm'
    refine ⟨?_, ((f.term j').band hm').1⟩
    rintro rfl
    obtain rfl := f.disjointInputs ((f.term j').used_bandWord hm') ((f.term j).used_bandWord hm)
    exact k ⟨rfl, (f.term j').unique hm' hm⟩
  · have l := (f.term j).nodup d
    rw [LinearWord, h, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at l
    rw [bandWord_expand _ _ _ _ (hl d), h, relabel_append, relabel_cons,
      insertInverse_here _ _ _ _ hi, relabel_else, relabel_else]
    · cases r <;> simp [liftWord]
    · intro i' t' hg
      have p : (i',t') ∈ (f.term j).bandWord d := by simp [h,hg]
      refine ⟨?_, ((f.term j).band p).1⟩
      rintro rfl
      exact l.2.1.1 (List.mem_map.mpr ⟨_, hg, rfl⟩)
    · intro i' t' hg
      have p : (i',t') ∈ (f.term j).bandWord d := by simp [h,hg]
      refine ⟨?_, ((f.term j).band p).1⟩
      exact l.2.2 i' (List.mem_map.mpr ⟨_, hg, rfl⟩) i List.mem_cons_self

end SlotAction.VertexActions

end

end OAI.Geometry.ExoticSphere
