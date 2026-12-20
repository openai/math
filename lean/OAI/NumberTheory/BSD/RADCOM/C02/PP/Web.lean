module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Extension
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Auxiliary

/-! # Final web, splits and point map -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP


namespace Target
open OAI.NumberTheory.HeckeWeil.AR Layout Obj

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]
open OAI.NumberTheory.HeckeWeil.G

/-- The final web. -/
@[instance_reducible] def web (E : Env X) [E.Laws] : Web (realm ι τ) where
  Pt a := Space E a.1 a.2
  act g := act g.1 g.2
  ten := tensor
  act_id := act_id
  act_seq _ _ x := act_trans _ _ _ _ x
  act_par _ _ x y := tensor_act _ _ _ _ x y
  act_swap := tensor_swap
  act_assoc := tensor_assoc
  act_unitor := tensor_unit
  act_zero _ := motion_zero ..
  dist_act _ := motion_dist _ _
  ten_zero _ _ := tensor_zero
  dist_ten_r := tensor_dist

instance : Lat (web E) where
  comparison a := inferInstanceAs
    (OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (Space E a.1 a.2))
  complete a := inferInstanceAs (CompleteSpace (Space E a.1 a.2))
  kit a := LatKit.of (Space E a.1 a.2)
  rate_one _ := (reach_final E).rate_one
  act_inf _ := act_inf _ _
  act_shift _ := motion_shift _ _
  inf_ten := inf_tensor
  sup_ten := sup_tensor
  shift_ten := tensor_shift

instance : AllTight (web E) where
  tight {a} x := BT.tight (X := Space E a.1 a.2) x

lemma average {x y z : ℝ}
    (h : mass (A.sum B) * z = mass A * x + mass B * y) :
    z = mass A / mass (A.sum B) * x + (1 - mass A / mass (A.sum B)) * y := by
  rw [one_sub_div (mass_ne _), show mass (A.sum B) - mass A = mass B by
    rw [mass_sum, add_sub_cancel_left]]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← h]
  exact (mul_div_cancel_left₀ _ (mass_ne _)).symm

def grading (E : Env X) [E.Laws] : Grading (web E) :=
  fun A B b _ =>
    { p := mass A / mass (A.sum B)
      pos := div_pos (mass_pos _) (mass_pos _)
      lt := (div_lt_one (mass_pos _)).mpr (by rw [mass_sum]; exact lt_add_of_pos_right _ (mass_pos _))
      stack := plus b
      proj := left b
      ker := right b
      proj_cont := continuous_left _
      ker_cont := continuous_right _
      stack_zero := plus_zero b
      stack_len := fun _ _ => average (plus_len b ..)
      stack_shift := plus_shift b
      stack_inf := plus_inf b
      join := fun h => (split b _ h).1
      meet := fun h => (split b _ h).2
      mix := fun x x' y y' _ u v => average (plus_mix b x x' y y' u v) }

def point (E : Env X) [E.Laws] : Realizer X (web E) :=
  fun _ _ x => put (letter E x)

lemma point_gen {x : X A L} (hx : E.Gen x) : point E x = put (atom hx) := by
  rw [point, letter_eq hx]

lemma shadow {P : Obj E A L} (s : Spot P) :
    Shadow E (point E) (grading E) (put P) := by
  obtain ⟨_,b,x,hx,rfl⟩ := s.std
  refine ⟨_,b,x,hx,?_⟩
  rw [point_gen hx]
  exact (left_put b ..).symm

lemma packed (P : Obj E A L) : Packed E (point E) (grading E) (put P) := by
  obtain ⟨_,b,Y,s,rfl⟩ := P.restrict
  refine ⟨_,b,put Y,(right_put b ..).symm,shadow s,?_⟩
  change Shadow E (point E) (grading E) (left b (put Y))
  rw [left_put]
  exact shadow (s.project _)

lemma graded (E : Env X) [E.Laws] : Graded E (point E) (grading E) where
  sum b _ _ hx hy := by
    rw [point_gen (hx.sum hy b), point_gen hx, point_gen hy, ← sum_atom _ hx hy]
    exact (plus_put b ..).symm
  dense A L :=
    (densePut (E := E) (A := A) (L := L)).mono
      (show Set.range put ⊆ {z : Space E A L | Packed E (point E) (grading E) z}
       from by rintro _ ⟨P,rfl⟩; exact packed P)

lemma actsThrough (E : Env X) [E.Laws] : ActsThrough X (web E) := by
  intro u L hu A B M g h e r
  change ∀ x : Space E A L, act g r x = act h r x
  refine extend₁ (isClosed_eq (continuous_act ..) (continuous_act ..)) ?_
  intro P
  rw [act_put, act_put, gate, gate, move, move, germ u hu P g h e]

lemma controlled (E : Env X) [E.Laws] : Controlled E (point E) := by
  intro A B Z L M N y z hy hz f g k w
  rw [point_gen hy]
  let d (a : (A.prod B).Gate (A.prod B)) (x : Space E A L) :=
    dist (tensor x (put (atom hy))) (act a (.refl _) (tensor x (put (atom hy))))
  have c a : Continuous (d a) :=
    (continuous_tensor continuous_id continuous_const).dist
      ((continuous_act ..).comp (continuous_tensor continuous_id continuous_const))
  change ∀ x, d g x ≤ (k : ℝ) * d f x
  refine extend₁ (isClosed_le (c _) (continuous_const.mul (c _))) ?_
  intro P
  simp only [d, tensor_put, act_put, dist_put]
  exact (reach_final E).d_sim P hy hz w

open Mark

lemma works (E : Env X) [E.Laws] [LooseData (web E)]
    (hw : LooseWindow (web E)) (hf : FuseMix (web E))
    (hs : ∀ (I : Slots) {A L} (x : I → X A L), (∀ j, E.Gen (x j)) →
      E.Gen (X.stack I x) ∧ point E (X.stack I x) = lstk I (fun j => point E (x j)))
    (hm : ∀ (I : Slots) {A L} (g : I.GLQ) {x : X (arrayRows I A) L}, E.Gen x →
      E.Gen (X.mix I g x) ∧ point E (X.mix I g x) = lmix I (A := row A L) g (point E x)) :
    Works E (point E) where
  window := hw
  fuseMix := hf
  actsThrough := actsThrough E
  origin A L := by rw [point_gen (Env.Laws.gen_o ..), origin, put_zero]
  mono hx hy h := by
    rw [point_gen hx, point_gen hy]
    exact put_mono (atom_mono hx hy h)
  lift hx t := by rw [point_gen (hx.lift t), point_gen hx, ← lift_atom, put_lift]
  ten hx hy := by
    rw [point_gen (hx.ten hy), point_gen hx, point_gen hy, ← ten_atom hx hy]
    exact (tensor_put ..).symm
  gate g r _ hx := by
    rw [point_gen ((hx.gate g).rel r), point_gen hx]
    exact ((act_put g r _).trans (congrArg put (move_atom (.gate g) r hx))).symm
  gen_stack I _ _ x hx := (hs I x hx).1
  stack I _ _ x hx := (hs I x hx).2
  gen_mix I _ _ g _ hx := (hm I g hx).1
  mix I _ _ g _ hx := (hm I g hx).2
  length hx := by
    rw [point_gen hx]
    exact (put_len _).trans ((regular_final E).atom_eq hx)
  gap hx hy t := by
    rw [point_gen hx, point_gen hy, ← first_δ hx hy]
    refine ((reach_final E).call_map (atom hx) (atom hy) t).trans_le ?_
    rw [lift_atom]
    exact (reach_final E).δ_atom ..
  approx hx hy _ hr := by
    rw [point_gen hx, point_gen hy] at hr
    exact (reach_final E).approx hx hy hr
  graded := ⟨grading E, graded E⟩
  controlled := controlled E

end Target
end OAI.NumberTheory.BSD.RADCOM.PP
