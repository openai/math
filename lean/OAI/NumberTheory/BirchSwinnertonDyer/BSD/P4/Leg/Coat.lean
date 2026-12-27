module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin.Shuttle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg

open P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {α β I J : Type}
variable {b : Budget α} {c : Budget β}

/-- Cost margin for an expanded model sliced at legs `l`: the margin
for the focus word plus the margin for a reduced Tate presentation. -/
def sliceMargin {w : α → Wrd I} (hw : WrdCtrl b.u w) (k : Letter → ℝ)
    (l : I → ClosedLeg b) (j : I) : Ctrl b.u ℝ :=
  ⟨fun i => (w i).margin k j + margin k (l j i),
   (hw.margin k _).add (controlled_margin (l j).controlled k)⟩

@[simp] theorem sliceMargin_apply {w : α → Wrd I} (hw : WrdCtrl b.u w) (k : Letter → ℝ)
    (l : I → ClosedLeg b) (j : I) (i : α) :
    sliceMargin hw k l j i = (w i).margin k j + margin k (l j i) := rfl

/-! ### Satin presentation of a leg family -/

/-- A coat packages a presentation of a family of legs, stable under
changing plots. `Coat.ofLegs` chooses a canonical presentation. -/
@[ext]
structure Coat (b : Budget α) (I : Type) where
  legs : I → ClosedLeg b
  satin : α → Satin I
  eq (i) : (satin i).legs = fun j => legs j i
  good : Satin.Good b satin

namespace Coat

@[simps]
def one (b : Budget α) (I : Type) : Coat b I where
  legs := 0
  satin _ := .one
  eq _ := rfl
  good := .one _

@[simps]
def mul (s t : Coat b I) : Coat b I where
  legs := s.legs + t.legs
  satin i := .mul (s.satin i) (t.satin i)
  eq i := by rw [Satin.legs_mul,s.eq,t.eq]; rfl
  good := s.good.mul t.good


variable (s t : Coat b I)

@[simps]
def pull (r : β → α) (h : (b.comp r).LinLe c) : Coat c I where
  legs j := ClosedLeg.reindex r h (s.legs j)
  satin i := s.satin (r i)
  eq _ := s.eq _
  good := s.good.reindex r h

@[simps]
def reaxis (e : I ↪ J) : Coat b J where
  legs := Function.extend e s.legs 0
  satin i := (s.satin i).reaxis e
  eq i := by
    rw [Satin.legs_reaxis _ _ e.injective, s.eq]
    funext j
    unfold Function.extend; split <;> rfl
  good := s.good.reaxis _

open scoped Classical in
@[simps]
def pair (hb : b.Light) (x : I) {u v : α → ℝ} (hu : Lin b.u u) (hv : Lin b.u v) :
    Coat b I where
  legs := Pi.single x (.band hb hu hv)
  satin i := .pair x (u i) (v i)
  eq i := by
    ext j : 1
    simp only [Satin.legs_pair, Pi.single_apply]; split <;> rfl
  good := .pair hb x hu hv

@[simps]
def ofLegs [Fintype I] (l : I → ClosedLeg b) : Coat b I where
  legs := l
  satin i := .decode (fun j => l j i)
  eq _ := Satin.legs_decode _
  good := Satin.good_decode l


variable {R : Realization} [R.World] {M : Model R} [M.Full]
variable {B : α → AxBlock ℝ I}

theorem valid_satin {S : α → Satin I} (hB : ∀ i, M.Allows (B i)) (h : Satin.Good b S) :
    M.Valid b B (fun i => (S i).word) :=
  ⟨hB,h.ctrl,fun _ => M.accepts _,or_iff_not_imp_left.mpr h.light⟩


variable {w : α → Wrd I}

@[instance_reducible] def onWord (w : α → Wrd I) : α → Wrd I :=
  Satin.coat w s.satin

theorem valid (hw : M.Valid b B w) : M.Valid b B (s.onWord w) :=
  hw.mul (valid_satin hw.allows s.good)

theorem ctrl (hw : WrdCtrl b.u w) : WrdCtrl b.u (s.onWord w) :=
  hw.mul s.good.ctrl

theorem margin_ofLegs [Fintype I] (hw : WrdCtrl b.u w) (k : Letter → ℝ)
    (l : I → ClosedLeg b) (i : α) (j : I) :
    ((ofLegs l).onWord w i).margin k j = sliceMargin hw k l j i := by
  simp [onWord, Satin.coat, Satin.layer]

theorem ofLegs_positive [Fintype I] {l : I → ClosedLeg b} (h : 0 ≤ l) :
    Satin.Shuttle.Positive (ofLegs l).satin :=
  fun _ => Satin.nonneg_decode _ fun j => h j _



theorem onWord_reaxis (e : I ↪ J) :
    (s.reaxis e).onWord (fun i => (w i).reaxis e) =
      (fun i => (s.onWord w i).reaxis e) := by
  funext i; simp [onWord, Satin.coat, Satin.layer]



def relates (S : Satin.Shuttle b I) (s t : Coat b I) : Prop :=
  ∀ w, S.valid w → S.rel (s.onWord w) (t.onWord w)
    (fun i => Satin.switch (w i) (s.satin i) (t.satin i))

/-- After finite partition only, regardless of the plot, changing a
Tate presentation in the positive direction is covered by the shuttle. -/
theorem exists_partition_promote [Fintype I] (h : s.legs ≤ t.legs) :
    ∃ (ι : Type) (_ : Finite ι) (π : α → ι), ∀ (j : ι)
      {β : Type} (r : β → α) (_ : ∀ i, π (r i) = j)
      {c : Budget β} (hr : (b.comp r).LinLe c) (S : Satin.Shuttle c I),
      relates S (s.pull r hr) (t.pull r hr) := by
  let u := ofLegs (t.legs - s.legs)
  let tag (v : Coat b I) (i : α) := (v.satin i).plan
  let ι :=
    Set.range (tag s) × Set.range (tag t) × Set.range (tag u)
  have (v : Coat b I) : Finite (Set.range (tag v)) := v.good.plan
  refine ⟨ι, inferInstance, fun i => (⟨_, i, rfl⟩,⟨_, i, rfl⟩,⟨_, i, rfl⟩), ?_⟩
  intro j β r hj c hr S w hw
  exact S.promote hw (s.pull r hr).good (t.pull r hr).good (u.pull r hr).good
    ⟨_, fun i => congrArg (·.1.val) (hj i)⟩
    ⟨_, fun i => congrArg (·.2.1.val) (hj i)⟩
    ⟨_, fun i => congrArg (·.2.2.val) (hj i)⟩
    (fun i => by rw [eq, eq, eq]; funext k; simp [u])
    (fun i => ofLegs_positive (sub_nonneg.mpr h) (r i))

end Coat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
