module

public import OAI.NumberTheory.Langlands.SGBin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Loom

/-!
# Ordinary wider labels (any growth). Coordinate descriptions of gates, products, repeaters; cf.
`OrdGrid`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open Selection Lab Filter

variable (F : OrdFrame)

def widePart (t : Time) : KitFun F.wide F.proto.wide :=
  KitFun.ultra _ _ rfl (fun n => KitFun.power (Slot t n)) (by intros; trivial)

theorem reps_widePart_gate (t : Time) {A B : Lab F.wide} (e : Gate A B)
    {g : ∀ n, A.seq n → B.seq n} (hg : A.Reps B e g) :
    (F.widePart t A).Reps (F.widePart t B) ((F.widePart t).gate e)
      (fun n (x : Slot t n → A.seq n) i => g n (x i)) :=
  KitFun.ultra_gate_map (F := F.labScale.family.oversized)
    (G := F.proto.labScale.family.oversized)
    rfl _ (v := fun n => ⟨g n, trivial⟩) hg

theorem reps_widePart_mul (t : Time) (A B : Lab F.wide) :
    ((F.widePart t A).prod (F.widePart t B)).Reps
      (F.widePart t (A.prod B)) ((F.widePart t).mul A B)
        (fun n (p : (Slot t n → A.seq n) × (Slot t n → B.seq n)) i => (p.1 i, p.2 i)) :=
  fun _ => rfl

lemma widePart_obj_enlarge (t : Time) (A : Lab F.kit) :
    F.widePart t (F.enlarge A) = F.proto.enlarge (F.part t A) := rfl

def wideJoin (d : Slice) (A : Lab F.wide) :
    Gate ((F.widePart d.lhs A).prod (F.widePart d.rhs A)) (F.widePart d.total A) :=
  .ultraMap _ _ (fun _ => ⟨fun x => Slot.join d x.1 x.2, trivial⟩) (by
    filter_upwards [d.eventually_OK.filter_mono F.free] with n ok
    exact (Slot.joinEquiv d ok (A := A.seq n)).bijective)

theorem reps_wideJoin (d : Slice) (A : Lab F.wide) :
    ((F.widePart d.lhs A).prod (F.widePart d.rhs A)).Reps
      (F.widePart d.total A) (F.wideJoin d A) (fun _ x => Slot.join d x.1 x.2) :=
  Gate.reps_ultraMap _ _ _ _

lemma gate_finite (t : Time) {A B : Lab F.kit} (g : Gate A B) :
    (F.widePart t).gate (F.enlarge.gate g) =
      F.proto.enlarge.gate ((F.part t).gate g) := rfl

lemma mul_finite (t : Time) (A B : Lab F.kit) :
    (F.widePart t).mul (F.enlarge A) (F.enlarge B) =
      F.proto.enlarge.gate ((F.part t).mul A B) := rfl

lemma join_finite (d : Slice) (A : Lab F.kit) :
    F.wideJoin d (F.enlarge A) = F.proto.enlarge.gate (F.slotCombine d A) := rfl

private lemma mix (A B C D : Lab F.wide) :
    ((A.prod B).prod (C.prod D)).Reps ((A.prod C).prod (B.prod D))
      (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2))) (fun _ x => ((x.1.1,x.2.1),(x.1.2,x.2.2))) :=
  fun _ => rfl

open scoped SG in
private lemma bin_square {K L : LabelKit} (s t u : KitFun K L)
    (f : ∀ A, Gate ((s A).prod (t A)) (u A))
    (A B : Lab K)
    (h :
      (fun x : ((s A).prod (s B)).prod ((t A).prod (t B)) =>
        f _ (s.mul A B x.1, t.mul A B x.2)) =
      (fun x => u.mul A B (f A (x.1.1,x.2.1), f B (x.1.2,x.2.2)))) :
    s.sg.mul A B ⊗₉ t.sg.mul A B ≫₉ f _ =
      GA.mix4 _ _ _ _ ≫₉ f A ⊗₉ f B ≫₉ u.sg.mul A B :=
  Gate.ext (congrFun h)

def wideBin (d : Slice) : SGBin (F.widePart d.lhs).sg
    (F.widePart d.rhs).sg (F.widePart d.total).sg where
  app := F.wideJoin d
  natural {A B} g := by
    have h t := F.reps_widePart_gate t g g.toMap.reps_seq
    have l := (F.reps_wideJoin d B).comp ((h d.lhs).prod (h d.rhs))
    have r := (h _).comp (F.reps_wideJoin d A)
    exact Gate.ext (congrFun ((l.eq_iff r).mpr (Eventually.of_forall fun n =>
      funext fun x => (Slot.join_map d (g.toMap.seq n) x.1 x.2).symm)))
  mul A B := by
    have h t := F.reps_widePart_mul t A B
    have l := (F.reps_wideJoin d _).comp ((h d.lhs).prod (h d.rhs))
    have r := ((h d.total).comp ((F.reps_wideJoin d A).prod (F.reps_wideJoin d B))).comp
      (mix F.proto _ _ _ _)
    refine bin_square _ _ _ (F.wideJoin d) A B
      ((l.eq_iff r).mpr (Eventually.of_forall fun n => funext fun x => ?_))
    obtain ⟨⟨a,b⟩,c,d'⟩ := x
    exact Slot.join_pair d (A := A.seq n) (B := B.seq n) a c b d'
  unit := Gate.ext fun _ => (F.widePart d.total).read_ext fun _ =>
    Subsingleton.elim (α := F.wide.unit) _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
