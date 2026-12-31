module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack.GermSG
public import OAI.NumberTheory.Langlands.LabelUltra
public import OAI.NumberTheory.Langlands.Groupoid

/-!
# Germ sensor register
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Stack

open Filter SG Lab

variable {I : Type} {U : UFrame I} {G : I → SG.{0,0}}
variable {X Y Z W : sg U G}

def Display (f : GA X Y) (g : ∀ i, GA (X i) (Y i)) : Prop :=
  ∀ᶠ i in U.f, Shows i f (g i)

namespace Display

lemma test {f f' : GA X Y} {g g'} (h : Display f g) (k : Display f' g')
    (eq : ∀ i, g i = g' i) : f = f' :=
  unique <| (h.and k).mono fun i ⟨a,b⟩ => ⟨_, a, (eq i).symm ▸ b⟩

lemma seq {f : GA X Y} {g : GA Y Z} {u v}
    (h : Display f u) (k : Display g v) : Display (f ≫₉ g) (fun i => u i ≫₉ v i) :=
  ((showseq f g).and (h.and k)).mono fun _ ⟨l,a,b⟩ => l _ _ a b

lemma tensor {f : GA X Y} {g : GA Z W} {u v}
    (h : Display f u) (k : Display g v) : Display (f ⊗₉ g) (fun i => u i ⊗₉ v i) :=
  ((showtensor f g).and (h.and k)).mono fun _ ⟨l,a,b⟩ => l _ _ a b

lemma id (X : sg U G) : Display (GA.id X) (fun i => GA.id (X i)) := showid X

end Display

def array (g : ∀ i, GA (X i) (Y i)) : GA X Y := Ticket.total U g

lemma display_array (g : ∀ i, GA (X i) (Y i)) : Display (array g) g :=
  Ticket.reps_iff.mp (Ticket.all _)

variable (F : LabelFamily I) (R : ∀ i, SGFun (F.K i).groupoid (G i))

namespace Cabinet

def obj (A : Lab F.kit) : sg F.U G := fun i => R i (A.seq i)

variable {A B C D : Lab F.kit}

def Works (f : Gate A B) (d : GA (obj F R A) (obj F R B)) : Prop :=
  ∀ {g : ∀ i, A.seq i → B.seq i}, A.Reps B f g →
    ∀ᶠ i in F.U.f, ∃ e : Gate (A.seq i) (B.seq i), (∀ x, g i x = e x) ∧
      Shows i d ((R i).map e)

private lemma exists_map (f : Gate A B) : ∃ d, Works F R f d := by
  obtain ⟨m, hm⟩ := f.isMap
  have h : ∀ᶠ i in F.U.f, Function.Bijective (m i) :=
    (A.str.inj B.str _ _ hm f.injective).and (A.str.eventually_surj B.str _ _ hm f.surjective)
  let gate (i : I) (hi : Function.Bijective (m i)) : Gate (A.seq i) (B.seq i) :=
    ⟨Equiv.ofBijective (m i) hi, (m i).isMap⟩
  let a (i : I) (hi : Function.Bijective (m i)) : GA (obj F R A i) (obj F R B i) :=
    (R i).map (gate i hi)
  refine ⟨pick h a, ?_⟩
  intro g hg
  have eq : ∀ᶠ i in F.U.f, ∀ x, g i x = m i x :=
    F.U.eventually_forall.mpr fun x => B.cls_eq_iff.mp ((hg x).symm.trans (hm x))

  filter_upwards [h,eq,picked (X := obj F R A) (Y := obj F R B) h a] with i hi heq hp
  exact ⟨gate i hi, heq, hp hi⟩

@[no_expose] def gate (f : Gate A B) : GA (obj F R A) (obj F R B) :=
  (exists_map F R f).choose

lemma show_for (f : Gate A B) {g} (h : A.Reps B f g) :
    ∀ᶠ i in F.U.f, ∀ e : Gate (A.seq i) (B.seq i), (∀ x, g i x = e x) →
      Shows i (gate F R f) ((R i).map e) := by
  filter_upwards [(exists_map F R f).choose_spec h] with i hi e he
  obtain ⟨e',he',w⟩ := hi
  have : e = e' := Gate.ext fun x => (he x).symm.trans (he' x)
  exact this.symm ▸ w

lemma display_gate (f : Gate A B) (g : ∀ i, Gate (A.seq i) (B.seq i))
    (h : A.Reps B f (fun i => g i)) :
    Display (gate F R f) (fun i => (R i).map (g i)) :=
  (show_for F R f h).mono fun _ hi => hi _ (fun _ => rfl)

def mul (A B : Lab F.kit) : GA (obj F R A ⋄₉ obj F R B) (obj F R (A.prod B)) :=
  array (fun i => (R i).mul (A.seq i) (B.seq i))
def unit : GA (sg F.U G).one (obj F R F.kit.unit) :=
  array (fun i => (R i).unit)

lemma display_mul (A B : Lab F.kit) :
    Display (mul F R A B) (fun i => (R i).mul (A.seq i) (B.seq i)) :=
  display_array _
lemma display_unit : Display (unit F R) (fun i => (R i).unit) := display_array _

private lemma some_gate (f : Gate A B) {g} (h : A.Reps B f g) :
    ∀ᶠ i in F.U.f, ∃ e : Gate (A.seq i) (B.seq i), (∀ x, g i x = e x) ∧
      Shows i (gate F R f) ((R i).map e) := (exists_map F R f).choose_spec h

lemma seq (f : Gate A B) (g : Gate B C) :
    gate F R (f.trans g) = gate F R f ≫₉ gate F R g := by
  obtain ⟨r,hr⟩ := f.isMap
  obtain ⟨s,hs⟩ := g.isMap
  have h : A.Reps C (f.trans g) (fun i x => s i (r i x)) :=
    fun x => (congrArg g (hr x)).trans (hs _)
  apply unique
  filter_upwards [some_gate F R f hr,some_gate F R g hs,show_for F R _ h,
    showseq (gate F R f) (gate F R g)] with i hr' hs' hg ht
  obtain ⟨e,he,we⟩ := hr'
  obtain ⟨d,hd,wd⟩ := hs'
  exact ⟨_, hg (e.trans d) (fun x => by rw [he, hd, Gate.trans_apply]),
    ((R i).map_seq e d).symm ▸ ht _ _ we wd⟩

lemma tensor (f : Gate A B) (g : Gate C D) :
    gate F R f ⊗₉ gate F R g ≫₉ mul F R B D =
      mul F R A C ≫₉ gate F R (f.prod g) := by
  obtain ⟨r,hr⟩ := f.isMap
  obtain ⟨s,hs⟩ := g.isMap
  have h : (A.prod C).Reps (B.prod D) (f.prod g)
      (fun i x => (r i x.1, s i x.2)) := fun _ => Prod.ext (hr _) (hs _)
  apply unique
  filter_upwards [some_gate F R f hr,some_gate F R g hs,show_for F R _ h,
    showtensor (gate F R f) (gate F R g),
    display_mul F R A C,display_mul F R B D,
    showseq (gate F R f ⊗₉ gate F R g) (mul F R B D),
    showseq (mul F R A C) (gate F R (f.prod g))] with i hr' hs' hg ht m₁ m₂ l r'
  obtain ⟨e,he,we⟩ := hr'
  obtain ⟨d,hd,wd⟩ := hs'
  exact ⟨_, l _ _ (ht _ _ we wd) m₂,
    ((R i).mul_nat e d).symm ▸ r' _ _ m₁ (hg (e.prod d) (fun _ => Prod.ext (he _) (hd _)))⟩

@[instance_reducible] def kit : SGFun F.kit.groupoid (sg F.U G) where
  obj := obj F R
  map := gate F R
  map_id X :=
    Display.test (display_gate F R (.refl X) (fun _ => .refl _) (fun _ => rfl))
      (.id _) (fun i => (R i).map_id _)
  map_seq := seq F R
  mul := mul F R
  unit := unit F R
  mul_nat := tensor F R
  assoc X Y Z :=
    Display.test
      (.seq (.tensor (display_mul F R X Y) (.id _))
        (.seq (display_mul F R _ Z)
          (display_gate F R (.assoc X Y Z) (fun _ => .assoc ..) (fun _ => rfl))))
      (.seq (showassoc _ _ _) (.seq (.tensor (.id _) (display_mul F R Y Z))
        (display_mul F R X _)))
      (fun i => (R i).assoc ..)
  braid X Y :=
    Display.test
      (.seq (display_mul F R X Y)
        (display_gate F R (.swap X Y) (fun _ => .swap ..) (fun _ => rfl)))
      (.seq (showbraid _ _) (display_mul F R Y X))
      (fun i => (R i).braid ..)
  lunit X :=
    Display.test
      (.seq (.tensor (display_unit F R) (.id _)) (.seq (display_mul F R _ X)
        (display_gate F R (.unitProd X) (fun _ => .unitProd _) (fun _ => rfl))))
      (showlUnit _) (fun i => (R i).lunit _)
  runit X :=
    Display.test
      (.seq (.tensor (.id _) (display_unit F R)) (.seq (display_mul F R X _)
        (display_gate F R (.prodUnit X) (fun _ => .prodUnit _) (fun _ => rfl))))
      (showrUnit _) (fun i => (R i).runit _)

end Cabinet

end Stack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
