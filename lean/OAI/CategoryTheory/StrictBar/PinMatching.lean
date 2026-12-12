import OAI.CategoryTheory.StrictBar.WeightedSites

/-!
A site map pairs some input pins and identifies a preimage for each surviving output pin.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

variable {x y z : WeightedSites C true}

structure Pin (x : WeightedSites C true) where
  atom : InputPort (Slot x)
  lt_count : atom.num < (portShape x.context atom.slot).count

namespace Pin

variable (a : StrictBar.Pin x)

lemma ext {a b : StrictBar.Pin x} (h : a.atom = b.atom) : a = b := by
  cases a; cases b; cases h; rfl

abbrev slot := a.atom.slot

abbrev index := a.atom.num

abbrev sign := (portShape x.context a.slot).outgoing a.index

abbrev weight := x.weight a.slot a.index

abbrev scale := x.signed a.atom

lemma shaped : a.atom.Pin (portShape x.context) a.sign :=
  ⟨x.site _, a.lt_count, rfl⟩

instance : Finite (StrictBar.Pin x) := by
  let g : ((i : Slot x) × Fin (portShape x.context i).count) → StrictBar.Pin x :=
    fun ⟨i, n⟩ => ⟨⟨i, n⟩, n.isLt⟩
  let := Fintype.ofFinite (Slot x)
  exact Finite.of_surjective g (fun a => ⟨⟨a.slot, a.index, a.lt_count⟩, rfl⟩)

noncomputable instance : Fintype (StrictBar.Pin x) := Fintype.ofFinite _

lemma empty (h : x.Portless) : IsEmpty (StrictBar.Pin x) :=
  ⟨fun a => (Nat.not_lt_zero _) ((h _ ▸ a.lt_count))⟩

end Pin

abbrev siteForest (f : x ⟶ y) := forest f.context

lemma siteForest_slotMap (f : x ⟶ y) (i : Slot x) (j : Slot y) :
    i ∈ (siteForest f j).used ↔ slotMap f i = some j :=
  forest_slotMap ..

lemma siteForest_valid (f : x ⟶ y) (j : Slot y) :
    (siteForest f j).Valid (portShape x.context) (portShape y.context j) :=
  forest_valid ..

lemma siteForest_comp (f : x ⟶ y) (g : y ⟶ z) (k : Slot z) :
    siteForest (f ≫ g) k = (siteForest g k).sub (siteForest f) :=
  forest_comp ..

lemma siteForest_id (i : Slot x) :
    siteForest (𝟙 x) i = Wiring.var (portShape x.context) i :=
  (forest_proj (Projects.id_mem x.context) (slotMap_id i)).2

variable {f : x ⟶ y} {i : Slot x} {j : Slot y}
  {t : Option ℕ} {a : InputPort (Slot x)} {l : List (InputPort (Slot x))}

lemma siteForest_pin (h : (siteForest f j).Line t l) (ha : a ∈ l) :
    a.num < (portShape x.context a.slot).count :=
  ((siteForest_valid ..).validPort h ha).2

lemma lineSlot (h : (siteForest f j).Line t l) (ha : a ∈ l) :
    slotMap f a.slot = some j :=
  (siteForest_slotMap ..).mp ((siteForest_valid ..).validPort h ha).1

lemma line_unique (h : (siteForest f j).Line t l) (ha : a ∈ l)
    {j' t' l'} (h' : (siteForest f j').Line t' l') (ha' : a ∈ l') :
    j = j' ∧ t = t' ∧ l = l' := by
  obtain rfl : j = j' := Option.some.inj ((lineSlot h ha).symm.trans (lineSlot h' ha'))
  exact ⟨rfl, (siteForest_valid ..).only h h' ha ha'⟩

lemma root_sign {b : StrictBar.Pin y} {p : StrictBar.Pin x}
    (h : p.atom ∈ (siteForest f b.slot).root b.index) :
    p.sign = b.sign :=
  ((siteForest_valid ..).optionalPort_of_pin (Wiring.root_line ..) h p.shaped).2.2.symm

lemma unique_preimagePin (f : x ⟶ y) (b : StrictBar.Pin y) :
    ∃ p : StrictBar.Pin x, (siteForest f b.slot).root b.index = [p.atom] := by
  have line := (siteForest f b.slot).root_line b.index
  obtain ⟨a, ha⟩ := WeightedSites.pin_unwind x y f.context b.lt_count
  change a ∈ (siteForest f b.slot).root b.index at ha
  have k (p : InputPort (Slot x)) (hp : p ∈ (siteForest f b.slot).root b.index) :
      p.Pin (portShape x.context) b.sign :=
    let n : StrictBar.Pin x := ⟨p, siteForest_pin line hp⟩
    ⟨x.site _, n.lt_count, root_sign (p := n) hp⟩
  refine ⟨⟨a, siteForest_pin line ha⟩, ?_⟩
  have h (p : InputPort (Slot x)) (hp : p ∈ (siteForest f b.slot).root b.index) : p = a :=
    (siteForest_valid ..).same line hp (k p hp) ha (k a ha)
  have v := (siteForest_valid ..).nodup line
  change _ = [a]
  generalize (siteForest f b.slot).root b.index = l at h ha v ⊢
  rcases l with _|⟨p,l⟩
  · cases ha
  obtain rfl := h _ List.mem_cons_self
  rcases l with _|⟨q,l⟩
  · rfl
  obtain rfl := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ((List.nodup_cons.mp v).1 List.mem_cons_self).elim

def pullPin (f : x ⟶ y) (b : StrictBar.Pin y) := (unique_preimagePin f b).choose

lemma root_back (f : x ⟶ y) (b : StrictBar.Pin y) :
    (siteForest f b.slot).root b.index = [(pullPin f b).atom] :=
  (unique_preimagePin f b).choose_spec

lemma back_in (f : x ⟶ y) (b : StrictBar.Pin y) :
    (pullPin f b).atom ∈ (siteForest f b.slot).root b.index := by
  rw [root_back]
  exact List.mem_cons_self

lemma back_sign (f : x ⟶ y) (b : StrictBar.Pin y) :
    (pullPin f b).sign = b.sign :=
  root_sign (back_in ..)

lemma back_slotMap (f : x ⟶ y) (b : StrictBar.Pin y) :
    slotMap f (pullPin f b).slot = some b.slot :=
  lineSlot (Wiring.root_line ..) (back_in ..)

lemma back_weight {k : ℝˣ} (h : WeightedSites.Carries f k) (b : StrictBar.Pin y) :
    b.weight = (k : ℝ) * (pullPin f b).weight :=
  h.root (back_in ..)

lemma back_same_weight (f : x ⟶ y) (b b' : StrictBar.Pin y) :
    b.weight = b'.weight ↔ (pullPin f b).weight = (pullPin f b').weight := by
  obtain ⟨k, -, h⟩ := f.law
  rw [back_weight h b, back_weight h b', mul_right_inj' k.ne_zero]

lemma back_scale {k : ℝˣ} (h : WeightedSites.Carries f k) (b : StrictBar.Pin y) :
    b.scale = (k : ℝ) * (pullPin f b).scale := by
  change (if b.sign then b.weight else -_) = _ * (if (pullPin f b).sign then _ else -_)
  rw [back_sign]
  split
  · exact back_weight h b

  · rw [mul_neg]; exact congrArg Neg.neg (back_weight h b)

lemma back_injective (f : x ⟶ y) : Function.Injective (pullPin f) := by
  intro b b' e
  obtain ⟨s, n, _⟩ := line_unique (Wiring.root_line ..) (back_in f b)
    (Wiring.root_line _ b'.index) (e.symm ▸ back_in f b')
  exact Pin.ext (InputPort.ext s (Option.some.inj n))

lemma back_id (p : StrictBar.Pin x) : pullPin (𝟙 x) p = p := by
  have := back_in (𝟙 x) p
  rw [siteForest_id] at this
  simp only [Wiring.var, ite_eq_left p.lt_count, List.mem_singleton] at this
  exact Pin.ext this

lemma back_comp (f : x ⟶ y) (g : y ⟶ z) (b : StrictBar.Pin z) :
    pullPin (f ≫ g) b = pullPin f (pullPin g b) := by
  have : (pullPin f (pullPin g b)).atom ∈ (siteForest (f ≫ g) b.slot).root b.index := by
    rw [siteForest_comp]
    exact List.mem_flatMap.mpr ⟨_, back_in g b, back_in f _⟩
  rw [root_back, List.mem_singleton] at this
  exact Pin.ext this.symm

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

variable {x y z : WeightedSites C true}

/-- Ordered oriented knot. -/
def PairedAt (f : x ⟶ y) (j : Slot y) (p q : StrictBar.Pin x) :=
  [p.atom, q.atom] ∈ (siteForest f j).joinsInputs

def PairedBy (f : x ⟶ y) (p q : StrictBar.Pin x) :=
  ∃ j, PairedAt f j p q ∨ PairedAt f j q p

variable {f : x ⟶ y} {j : Slot y} {p q r : StrictBar.Pin x}

lemma exists_pairedPins {l} (h : l ∈ (siteForest f j).joinsInputs) :
    ∃ p q : StrictBar.Pin x, l = [p.atom, q.atom] := by
  have v := siteForest_valid f j
  have e := Wiring.joinsInputs_line h
  obtain ⟨a, ha, pa⟩ := (v.bit e (d := true)).mp trivial
  obtain ⟨b, hb, pb⟩ := (v.bit e (d := false)).mp trivial
  have ne : b ≠ a := by
    rintro rfl
    cases pa.2.2.symm.trans pb.2.2
  obtain ⟨l, rfl⟩ := v.left e ha pa
  refine ⟨⟨a, pa.2.1⟩, ⟨b, pb.2.1⟩, ?_⟩
  change _ = [a, b]
  obtain ⟨not_a, nod⟩ := List.nodup_cons.mp (v.nodup e)
  have only (c) (hc : c ∈ l) : c = b := by
    have m : c ∈ a::l := List.mem_cons_of_mem _ hc

    let n : StrictBar.Pin x := ⟨c, siteForest_pin e m⟩
    have k : c.Pin (portShape x.context) n.sign := n.shaped
    cases t : n.sign with
    | false => exact v.same e m (t ▸ k) hb pb
    | true =>
      have w := v.same e ha pa m ⟨k.1, k.2.1, t⟩
      exact False.elim (not_a (w.symm ▸ hc))
  have b_in := (List.mem_cons.mp hb).resolve_left ne
  rcases l with _|⟨c,l⟩
  · cases b_in
  obtain rfl := only _ List.mem_cons_self
  rcases l with _|⟨d,l⟩
  · rfl
  obtain rfl := only _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ((List.nodup_cons.mp nod).1 List.mem_cons_self).elim

namespace PairedAt

variable (h : PairedAt f j p q)
include h

lemma signs : p.sign = true ∧ q.sign = false := by
  have ⟨a, b⟩ := (List.pairwise_cons.mp ((siteForest_valid ..).order (Wiring.joinsInputs_line h))).1
    _ List.mem_cons_self
  exact ⟨Bool.eq_true_of_not_eq_false (fun e => a (e ▸ p.shaped)),
    Bool.eq_false_iff.mpr (fun e => b ⟨x.site _, q.lt_count, e⟩)⟩

lemma weight : p.weight = q.weight := by
  obtain ⟨_, _, s⟩ := f.law
  exact s.pairedAt h List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)

lemma pairedBy : PairedBy f p q := ⟨_, Or.inl h⟩

end PairedAt

namespace PairedBy

variable (h : PairedBy f p q)
include h

lemma flip : PairedBy f q p := ⟨_, h.choose_spec.symm⟩

lemma sign : p.sign ≠ q.sign := by
  rcases h with ⟨_,k|k⟩ <;> rw [k.signs.1,k.signs.2] <;> decide

lemma ne : p ≠ q := fun e => h.sign (congrArg _ e)

lemma weight : p.weight = q.weight := by
  rcases h with ⟨_,k|k⟩
  · exact k.weight
  · exact k.weight.symm

lemma line : ∃ j l, l ∈ (siteForest f j).joinsInputs ∧ (∀ a, a ∈ l ↔ a = p.atom ∨ a = q.atom) := by
  rcases h with ⟨j,k|k⟩
  · exact ⟨_, _, k, by simp⟩
  · exact ⟨_, _, k, by simp [or_comm]⟩

lemma live : p.slot ∈ DG.live f := by
  obtain ⟨_, _, k, t⟩ := h.line
  exact ⟨_, lineSlot (Wiring.joinsInputs_line k) ((t _).mpr (Or.inl rfl))⟩

lemma unique (h' : PairedBy f p r) : q = r := by
  obtain ⟨_, _, k, t⟩ := h.line
  obtain ⟨_, _, k', t'⟩ := h'.line
  obtain ⟨_, _, rfl⟩ := line_unique (Wiring.joinsInputs_line k) ((t _).mpr (Or.inl rfl))
    (Wiring.joinsInputs_line k') ((t' _).mpr (Or.inl rfl))
  rcases (t' _).mp ((t _).mpr (Or.inr rfl)) with e|e
  · exact False.elim (h.ne (Pin.ext e.symm))
  · exact Pin.ext e

lemma not_back (b : StrictBar.Pin y) : pullPin f b ≠ p := by
  rintro rfl
  obtain ⟨_, _, k, t⟩ := h.line
  cases (line_unique (Wiring.joinsInputs_line k) ((t _).mpr (Or.inl rfl))
    (Wiring.root_line ..) (back_in f b)).2.1

end PairedBy

lemma lineSlot_cases (u : p.slot ∈ live f) :
    (∃ b, pullPin f b = p) ∨ (∃ q, PairedBy f p q) := by
  obtain ⟨j, w⟩ := u
  obtain ⟨t, l, h, k⟩ := (siteForest_valid f j).locate (a := p.atom)
    ⟨(siteForest_slotMap ..).mpr w, p.lt_count⟩
  cases t with
  | some n =>
    let b : StrictBar.Pin y := ⟨⟨j, n⟩, ((siteForest_valid ..).optionalPort_of_pin h k p.shaped).2.1⟩
    have ht : l = [(pullPin f b).atom] :=
      (show l = (siteForest f b.slot).root b.index from h).trans (root_back ..)
    exact Or.inl ⟨b, Pin.ext (List.mem_singleton.mp ((congrArg (p.atom ∈ ·) ht).mp k)).symm⟩

  | none =>
    obtain ⟨r, s, rfl⟩ := exists_pairedPins (f := f) (j := j) h
    have m : PairedAt f j r s := h
    right
    rw [List.mem_cons, List.mem_singleton] at k
    rcases k with e|e
    · obtain rfl := Pin.ext e
      exact ⟨_, m.pairedBy⟩
    · obtain rfl := Pin.ext e
      exact ⟨_, m.pairedBy.flip⟩

lemma not_pairedBy_id : ¬ PairedBy (𝟙 x) p q :=
  fun h => h.not_back p (back_id _)

lemma back_expand (f : x ⟶ y) (a b : StrictBar.Pin y) :
    Wiring.expand (siteForest f) [a.atom, b.atom] = [(pullPin f a).atom, (pullPin f b).atom] := by
  change (siteForest f a.slot).root a.index ++ ((siteForest f b.slot).root b.index ++ []) = _
  rw [root_back, root_back]
  rfl

lemma pairedAt_comp (f : x ⟶ y) (g : y ⟶ z) {k : Slot z} :
    PairedAt (f ≫ g) k p q ↔
      (∃ a b, PairedAt g k a b ∧ pullPin f a = p ∧ pullPin f b = q) ∨
      (∃ j, PairedAt f j p q ∧ slotMap g j = some k) := by
  rw [PairedAt, siteForest_comp]
  apply or_congr
  · constructor
    · rintro ⟨l, h, e⟩
      obtain ⟨a, b, rfl⟩ := exists_pairedPins h
      rw [back_expand, List.cons.injEq, List.cons.injEq] at e
      exact ⟨a, b, h, Pin.ext e.1, Pin.ext e.2.1⟩
    · rintro ⟨_, _, h, rfl, rfl⟩
      exact ⟨_, h, back_expand ..⟩
  exact exists_congr (fun _ => by rw [siteForest_slotMap, and_comm]; rfl)

lemma pairedBy_comp_cases (f : x ⟶ y) (g : y ⟶ z) (h : PairedBy (f ≫ g) p q) :
    PairedBy f p q ∨ ∃ a b, PairedBy g a b ∧ pullPin f a = p ∧ pullPin f b = q := by
  rcases h with ⟨_,k|k⟩
  · rcases (pairedAt_comp f g).mp k with ⟨_,_,h,rfl,rfl⟩ | ⟨_,h,-⟩
    · exact Or.inr ⟨_, _, h.pairedBy, rfl, rfl⟩
    · exact Or.inl h.pairedBy
  · rcases (pairedAt_comp f g).mp k with ⟨_,_,h,rfl,rfl⟩ | ⟨_,h,-⟩
    · exact Or.inr ⟨_, _, h.pairedBy.flip, rfl, rfl⟩
    · exact Or.inl h.pairedBy.flip

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

abbrev flipped := WeightedSites.mirrorIndex (m := true) s hs

variable {x y : WeightedSites C true}

abbrev mirrorPin (x : WeightedSites C true) :
    StrictBar.Pin x ≃ StrictBar.Pin ((flipped s hs).obj x) where
  toFun p := ⟨p.atom, by
    change _ < (portShape (s.totalMap.obj _) _).count
    rw [portShape_flip s hs]
    exact p.lt_count⟩
  invFun p := ⟨p.atom, by
    change _ < (portShape x.context _).mirror.count
    rw [← portShape_flip s hs]
    exact p.lt_count⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma mirror_sign (p : StrictBar.Pin x) : (mirrorPin s hs x p).sign = !p.sign := by
  have k : (portShape (s.totalMap.obj x.context) p.slot).Pin p.index (!p.sign) := by
    rw [portShape_flip s hs, mirror_pin, Bool.not_not]
    exact p.shaped
  exact k.2.2

lemma mirror_scale (p : StrictBar.Pin x) : (mirrorPin s hs x p).scale = -p.scale := by
  change (if (mirrorPin s hs x p).sign then p.weight else -p.weight) =
    -(if p.sign then p.weight else -p.weight)
  rw [mirror_sign]
  cases p.sign <;> simp

lemma siteForest_flip (f : x ⟶ y) (j) :
    siteForest ((flipped s hs).map f) j = (siteForest f j).mirror :=
  forest_flip s hs ..

lemma back_flip (f : x ⟶ y) (p : StrictBar.Pin y) :
    pullPin ((flipped s hs).map f) (mirrorPin s hs y p) = mirrorPin s hs x (pullPin f p) := by
  have k := back_in ((flipped s hs).map f) (mirrorPin s hs y p)
  rw [siteForest_flip] at k
  change _ ∈ ((siteForest f p.slot).root p.index).reverse at k
  rw [List.mem_reverse, root_back, List.mem_singleton] at k
  exact Pin.ext k

lemma pairedAt_flip (f : x ⟶ y) (j) (p q : StrictBar.Pin x) :
    PairedAt ((flipped s hs).map f) j (mirrorPin s hs x p) (mirrorPin s hs x q) ↔
      PairedAt f j q p := by
  rw [PairedAt, siteForest_flip]
  change [p.atom, q.atom] ∈ List.reverse '' _ ↔ _
  constructor
  · rintro ⟨_, k, e⟩
    have := congrArg List.reverse e
    rw [List.reverse_reverse] at this
    exact (congrArg (· ∈ (siteForest f j).joinsInputs) this).mp k
  · exact fun k => ⟨_, k, rfl⟩

lemma pairedBy_flip (f : x ⟶ y) (p q : StrictBar.Pin x) :
    PairedBy ((flipped s hs).map f) (mirrorPin s hs x p) (mirrorPin s hs x q) ↔ PairedBy f p q :=
  exists_congr (fun _ => by rw [pairedAt_flip, pairedAt_flip, or_comm])

end

end OAI.CategoryTheory.StrictBar
