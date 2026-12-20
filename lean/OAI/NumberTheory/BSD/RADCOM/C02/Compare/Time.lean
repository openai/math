module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.RowsFrame

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT
open Filter OAI.NumberTheory.HeckeWeil.G
open scoped Topology
open Asymptotics

structure Y : Type 1 where
  n : ℕ
  t : ℕ+

structure Coord extends Y where
  k : ℕ

instance : Nonempty Y := ⟨⟨0, 1⟩⟩
instance : Nonempty Coord := ⟨⟨⟨0, 1⟩, 0⟩⟩

def ut : Ultrafilter ℕ+ := Ultrafilter.of atTop
def uk : Ultrafilter ℕ := Ultrafilter.of atTop
def uy : Ultrafilter Y := Tape.U.bind fun n => ut.map (Y.mk n)
def ui : Ultrafilter Coord := uy.bind fun y => uk.map (Coord.mk y)

lemma ut_le : ut.toFilter ≤ atTop := Ultrafilter.of_le _
lemma uk_le : uk.toFilter ≤ atTop := Ultrafilter.of_le _

def N (n : ℕ) : ℕ := Tape.n n ^ 10

def U (M : Tape.WeightPlan) (n : ℕ) : ℝ :=
  Tape.n n * Real.sqrt ((Tape.n n : ℝ) * M.val n * N n / 2)

/-- Size of the studio price unit in native units of the `t` local price. -/
def unit (M : Tape.WeightPlan) (scale : ℝ) (n : ℕ) : ℝ :=
  U M n / scale

def rate (i : ℕ) : ℝ := Real.exp (-((i : ℝ) ^ 2))

lemma N_pos (n : ℕ) : 0 < N n := pow_pos (Tape.n_pos n) _

lemma U_pos (M : Tape.WeightPlan) (n : ℕ) : 0 < U M n := by
  have := Tape.n_pos n
  have := N_pos n
  have := M.pos n
  unfold U
  positivity

lemma unit_pos (M : Tape.WeightPlan) {scale : ℝ} (hs : 0 < scale) (n : ℕ) :
    0 < unit M scale n :=
  div_pos (U_pos ..) hs

lemma rate_pos (i : ℕ) : 0 < rate i := Real.exp_pos _

/-- Allowed register growth (size measured here by finite cardinality). -/
def SmallRows (A : Rows Y) : Prop :=
  ∀ n, (fun t : ℕ+ => Real.log (Fintype.card (A ⟨n,t⟩))) =O[atTop]
    (fun t : ℕ+ => Real.log (t : ℝ))

lemma SmallRows.prod {A B : Rows Y} (ha : SmallRows A) (hb : SmallRows B) :
    SmallRows (A.prod B) := by
  intro n
  have h := (ha n).add (hb n)
  suffices e : (fun t : ℕ+ => Real.log (Fintype.card (A.prod B ⟨n,t⟩))) = _ from e.symm ▸ h
  funext t
  change Real.log (Fintype.card (_ × _)) = _
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma tendsto_t : Tendsto (fun t : ℕ+ => (t : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun b => ?_)
  filter_upwards [eventually_ge_atTop (⟨b+1, b.succ_pos⟩ : ℕ+)] with t ht
  exact (Nat.le_succ b).trans ht

lemma SmallRows.tiny {A : Rows Y} (h : SmallRows A) (n : ℕ) :
    Tendsto (fun t : ℕ+ => Real.log (Fintype.card (A ⟨n,t⟩)) / t) atTop (𝓝 0) :=
  ((h n).trans_isLittleO
    (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_t)).tendsto_div_nhds_zero

lemma const_t_size (x : ℝ) :
    (fun _ : ℕ+ => x) =O[atTop] (fun t : ℕ+ => Real.log (t : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_t).eventually (eventually_ge_atTop ‖x‖)]
    with t ht
  rw [one_mul]
  exact ht.trans (Real.le_norm_self _)

structure Rack : Type 1 where
  rows : Rows Y
  small : SmallRows rows

abbrev Rack.prod (A B : Rack) : Rack :=
  ⟨A.rows.prod B.rows, A.small.prod B.small⟩

abbrev rack (A : Rows ℕ) : Rack :=
  { rows := { carrier y := A y.n }
    small := fun n => const_t_size (Real.log (Fintype.card (A n))) }

abbrev Rack.const (X : Type) [Fintype X] [Nonempty X] : Rack :=
  rack (.const ℕ X)

/-- Base frame: temperature-small racks with arbitrary pointwise gates.
Just the corresponding `Rows.frame Y` restricted to such racks. -/
@[instance_reducible] def frame : Frame where
  Reg := Rack
  box := Rack.prod
  unit := Rack.const Unit
  Gate A B := Rows.Gate A.rows B.rows
  Ω := Y
  L A i := ULift (A.rows i)
  pack := (Equiv.ulift.prodCongr .ulift).trans (.symm .ulift)
  eval g i := Equiv.ulift.trans ((g i).trans (.symm .ulift))
  faithful h := by
    funext i
    exact Equiv.ext fun a => congrArg ULift.down (h i (.up a))
  id A := .refl A.rows
  inv := .symm
  seq := .trans
  par := .prod
  swap A B := .swap A.rows B.rows
  assoc A B C := .assoc A.rows B.rows C.rows
  unitor A := .runit A.rows
  eval_id _ _ _ := rfl
  eval_inv _ _ := rfl
  eval_seq _ _ _ _ := rfl
  eval_par _ _ _ _ _ := rfl
  eval_swap _ _ _ _ _ := rfl
  eval_assoc _ _ _ _ _ _ _ := rfl
  eval_unitor _ _ _ _ := rfl

instance : Copies frame where
  copy I := Rack.const I
  write _ _ := .symm .ulift
  perm _ _ e := fun _ => e
  fuse _ _ := fun _ => .refl _
  ctrl I {A B} := Rows.Gate.ctrl I (A := A.rows) (B := B.rows)
  eval_perm _ _ _ _ _ := rfl
  eval_fuse _ _ _ _ _ := rfl
  eval_ctrl _ _ _ _ _ _ _ := rfl

instance : CoeFun frame (fun _ => Y → Type) := ⟨fun A => A.rows⟩

/-- Row set of a base register on the physical index. -/
abbrev input (A : frame) : Rows Coord where
  carrier i := A i.toY

abbrev inputGate {A B : frame} (g : A ⟶ᵍ B) : (input A).Gate (input B) :=
  fun i => g i.toY

abbrev rackReg (A : Rows ℕ) : frame := rack A

end OAI.NumberTheory.BSD.RADCOM.CT
