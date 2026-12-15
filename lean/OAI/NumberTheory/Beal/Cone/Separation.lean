module
public import OAI.NumberTheory.Beal.Cone.Tap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} [Finite X]
variable {b c : Body L X} {V : View Plane X} {f : X → Y}

/-- `b` carries taps jointly determining `f`. -/
def Encodes (b : Body L X) (f : X → Y) : Prop :=
  ∃ V : View Plane X, b + view L V ≤ b ∧
    ∀ x x', (∀ a, V.rel a x x') → f x = f x'

def Sep (b : Body L X) : Prop := b.Encodes id

theorem Encodes.mono {g : X → Z} (h : b.Encodes f)
    (hf : ∀ x x', f x = f x' → g x = g x') : b.Encodes g := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,hb,fun x y k => hf x y (hV x y k)⟩

theorem Encodes.add_right (h : b.Encodes f) (c : Body L X) : (b+c).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,by rw [add_right_comm]; exact add_le_add hb le_rfl,hV⟩

theorem Encodes.add_left (h : b.Encodes f) (c : Body L X) : (c+b).Encodes f := by
  rw [add_comm]; exact h.add_right c

theorem Encodes.pair {g : X → Z} (h : b.Encodes f) (k : b.Encodes g) :
    b.Encodes (fun x => (f x, g x)) := by
  obtain ⟨V,hb,hV⟩ := h
  obtain ⟨W,hc,hW⟩ := k
  refine ⟨V ⊔ W, ?_, fun x y r => Prod.ext (hV x y (fun a => (r a).1))
    (hW x y (fun a => (r a).2))⟩
  rw [view_sup, ← add_assoc]
  exact (add_le_add hb le_rfl).trans hc

theorem Encodes.comap [Finite Z] (h : b.Encodes f) (r : Z → X) :
    (b.comap r).Encodes (f ∘ r) := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.comap r, by simpa using comap_mono hb r, fun _ _ => hV _ _⟩

theorem Encodes.map (h : b.Encodes f) (p : Plane → Plane) : (b.map p).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.map p, by simpa using map_mono hb p, fun x y r => hV x y (fun a => r _ a rfl)⟩

theorem encodes_pi {I : Type} [Finite I] {Y : I → Type} {f : X → ∀ i, Y i}
    (h : ∀ i, b.Encodes (fun x => f x i)) : b.Encodes f := by
  choose V hb hV using h
  refine ⟨.join V, ?_, fun x y r => funext fun i => hV i x y (fun a => r a i)⟩
  let := Fintype.ofFinite I
  rw [view_join]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, ← add_assoc]
    exact (add_le_add (hb i) le_rfl).trans ih

theorem Sep.encodes (h : b.Sep) (f : X → Y) : b.Encodes f :=
  Encodes.mono h (fun _ _ => congrArg f)

theorem Sep.add_right (h : b.Sep) (c : Body L X) : (b+c).Sep :=
  Encodes.add_right h c

theorem Sep.add_left (h : b.Sep) (c : Body L X) : (c+b).Sep :=
  Encodes.add_left h c

theorem Sep.encodes_comap [Finite Y] (h : b.Sep) (r : Y → X) : (b.comap r).Encodes r :=
  Encodes.comap h r

theorem Sep.comap [Finite Y] (h : b.Sep) {r : Y → X} (hr : Function.Injective r) :
    (b.comap r).Sep :=
  (h.encodes_comap r).mono (fun _ _ e => hr e)

theorem Sep.map (h : b.Sep) (p : Plane → Plane) : (b.map p).Sep :=
  Encodes.map h p

theorem Sep.shift (h : b.Sep) (a : Plane) : (b.shift a).Sep := h.map _

theorem Sep.prod [Finite Y] {c : Body L Y} (h : b.Sep) (k : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).Sep :=
  ((h.encodes_comap Prod.fst).add_right _).pair ((k.encodes_comap Prod.snd).add_left _)

theorem sep_pi {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
    {b : ∀ i, Body L (Y i)} (h : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, Y i => x i)).Sep := by
  apply encodes_pi
  intro i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact ((h i).encodes_comap _).add_right _

theorem sep_view (h : V.Separates) : (view L V).Sep :=
  ⟨V, (view_add_self ..).le, fun _ _ e => h e⟩

@[simp] theorem encodes_tap (a : Plane) (f : X → Y) : (tap L a f).Encodes f :=
  ⟨.copy a f, (view_add_self ..).le, fun _ _ k => k a rfl⟩

@[simp] theorem sep_tap (a : Plane) : (tap L a (id : X → X)).Sep := encodes_tap _ _

theorem encodes_taps {S : Finset Plane} (h : S.Nonempty) (f : X → Y) :
    (taps L S f).Encodes f :=
  ⟨.copies S f, (view_add_self ..).le, fun _ _ k => k _ h.choose_spec⟩

theorem sep_taps {S : Finset Plane} (h : S.Nonempty) :
    (taps L S (id : X → X)).Sep :=
  encodes_taps h _

theorem sep_subsingleton [Subsingleton X] : b.Sep :=
  ⟨⊥, by simp, fun _ _ _ => Subsingleton.elim ..⟩

end OAI.NumberTheory.Beal.Cone.Body
