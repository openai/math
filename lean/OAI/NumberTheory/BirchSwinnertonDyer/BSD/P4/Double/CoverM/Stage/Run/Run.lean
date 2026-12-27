module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Rise.Rise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Ensemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Height

/-!
# Unary comparator and readings

A run sets the width T on the x-axis. We want the reading splits
for Y at two durations, and a comparator for A,C,E.
The latter starts from the sensor map built here. All we need to
know about that map to lift it is its compatibility on the C-submodule
and quiet elements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat Short
open Germ

variable {R : Realization} [R.World] {N : Model R} {P : Stage N}
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit}

namespace Stage.Run

open Tune
open scoped Cut

section
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C] {I : Type*} [Finite I] [LinearOrder I]
variable {X Y Z : Sh I T C} {x : T} {q r : Cut T}
variable {a : Sat X Y 0} {e : Sat Y Z 0} {e' : Sat Z Y r}

private lemma localMatch (cy : Clean Y q r) (cz : Clean Z q r)
    (ha : a.Gains q) (he : e.InvertedBy e') (c : Concentrated X x)
    {f} (ret : play a x ≫ f = 𝟙 _) :
    ∃ g, play e x ≫ g = 𝟙 _ - f ≫ play a x ∧
      QSlot.inc (Γ Z) q x ≫ g = 0 ∧
      Quiet (Γ Z) q (𝟙 _ - g ≫ play e x) := by
  have i := cy.iso (x := x) cz he
  have s : IsSES (play a x) (modCut Y q x) := ha.ses cy.reg c
  let p := s.desc (𝟙 _ - f ≫ play a x) (by simp [reassoc_of% ret])

  have d : modCut Y q x ≫ p = _ := s.g_desc ..
  have := s.epi
  have d' : p ≫ modCut Y q x = 𝟙 _ := by
    rw [← cancel_epi (modCut Y q x), ← Category.assoc,d]
    simp [s.zero]
  have z : QSlot.inc (Γ Z) q x ≫ modCut Z q x = 0 :=
    (quiet_iff cz.reg).mp ⟨𝟙 _, Category.id_comp _⟩
  refine ⟨modCut Z q x ≫ inv (play (e.qslot [q]) x) ≫ p, ?_,?_,?_⟩
  · rw [← Category.assoc,play_mod,Category.assoc,IsIso.hom_inv_id_assoc,d]
  · rw [← Category.assoc,z,zero_comp]
  · rw [quiet_iff cz.reg,Preadditive.sub_comp,Category.assoc,play_mod]
    simp [reassoc_of% d']

end

variable (r : P.Run b B)

abbrev width : OTb b Unit := iheft () (r.c.times P.T)
abbrev mark (t : Cut ℝ) := span r.c t

abbrev Y (i : α) := Double.Y () (r.c i)
abbrev A (i : α) := Double.A () (r.c i)
abbrev C (i : α) := Double.C () (r.c i)
abbrev E (i : α) := Double.E () (r.c i)

lemma dirA : Direct N.catalog b B r.A :=
  ⟨ModelPlan.Valid.ins r.light r.allow P.positive (fun _ => ()) (lin_ca r.c.lin)⟩

lemma dirC : Direct N.catalog b B r.C :=
  ⟨ModelPlan.Valid.ins r.light r.allow P.positive (fun _ => ()) r.c.lin⟩

lemma dirE : Direct N.catalog b B r.E :=
  ⟨ModelPlan.Valid.ins r.light r.allow P.positive (fun _ => ()) (lin_ce r.c.lin)⟩

lemma dirY : Direct N.catalog b B r.Y :=
  ⟨ModelPlan.Valid.mul
    (.ins r.light r.allow P.positive (fun _ => ()) (lin_cb r.c.lin))
    (.ins r.light r.allow P.positive (fun _ => ()) (lin_cd r.c.lin))⟩

open Real

private lemma fee (i) :
    2 * N.cost plus * exp (r.c i) ≤ r.width.width () i := by
  rw [width,width_iheft,Response.Scale.times_apply]
  gcongr
  linarith [P.high,P.η_pos,N.cost_nonneg plus]

lemma costY : r.dirY.cost ≤ r.width.width () := by
  intro i
  change (r.Y i).margin _ _ ≤ _
  rw [Y,margin_Y,ite_eq_left rfl]
  exact r.fee i

private lemma cost (i) {d} (h : exp d ≤ 2 * exp (r.c i)) :
    (Double.C () d).margin N.cost () ≤ r.width.width () i := by
  rw [Double.C,WW.margin_ins,ite_eq_left rfl]
  refine (mul_le_mul_of_nonneg_left h (N.cost_nonneg plus)).trans ?_
  rw [← mul_assoc,mul_comm _ 2]
  exact r.fee i

lemma costA : r.dirA.cost ≤ r.width.width () :=
  fun i => r.cost i (d := ca (r.c i)) (by rw [exp_ca]; linarith [exp_pos (r.c i)])

lemma costC : r.dirC.cost ≤ r.width.width () :=
  fun i => r.cost i (d := r.c i) (by linarith [exp_pos (r.c i)])

lemma costE : r.dirE.cost ≤ r.width.width () :=
  fun i => r.cost i (d := ce (r.c i)) (by rw [exp_ce]; linarith [exp_pos (r.c i)])

lemma long_mark :
    (r.mark P.long).val = r.width.width () + r.width.width () := by
  rw [width,width_iheft,mark,span_val,← map_add]
  congr 1
  exact two_mul _

abbrev wireA := Wire R B r.A r.width
abbrev wireC := Wire R B r.C r.width
abbrev wireE := Wire R B r.E r.width
abbrev wireY := Wire R B r.Y r.width
abbrev pinY (t : Cut ℝ) := Pin R B r.Y r.width (r.mark t)

abbrev rigA := r.dirA.wire r.width
abbrev rigC := r.dirC.wire r.width
abbrev rigE := r.dirE.wire r.width
abbrev rigY := r.dirY.wire r.width
abbrev rigP (t : Cut ℝ) := r.dirY.pin r.width (r.mark t)

abbrev readY (t : Cut ℝ) : r.wireY ⟶ r.pinY t :=
  Germ.read R B r.Y r.width (r.mark t)

lemma ca_le : (fun i => ca (r.c i)) ≤ r.c.val := fun _ => (ca_lt _).le
lemma le_ce : r.c.val ≤ (fun i => ce (r.c i)) := fun _ => (lt_ce _).le

abbrev ac : r.wireA ⟶ r.wireC := Rise.wire R B r.ca_le r.width

abbrev ce : r.wireC ⟶ r.wireE := Rise.wire R B r.le_ce r.width

lemma lsm_ac : r.rigA.LSM r.rigC r.ac := by
  refine Rise.lsm (t := r.mark P.long) r.ca_le r.dirA r.dirC ?_ r.costA ?_
  · convert Bound.Poly.const b.u (P.long.val / 0.8) using 1
    ext i
    rw [mark,span_val,Response.Scale.times_apply,exp_ca,mul_div_mul_right _ _ (exp_pos _).ne']
  · rw [r.long_mark]
    exact add_le_add le_rfl r.costA

variable (s : Sonde R b B)

abbrev slotE := s.sense.slot (r.E s.i) []

abbrev q := chordI s.p () (r.c s.i)
abbrev inc := QSlot.inc (Γ (r.slotE s)) (r.q s) (plate s r.width)

/-- The two compatibility conditions on the unknown map. -/
structure Compatible (g : r.wireE ⟶ r.wireC) : Prop where
  valid : r.rigC.Lift r.rigC (r.ce ≫ g)
  silt (s : Sonde R b B) : r.inc s ≫ g s = 0

/-- Match modulo I. -/
def Correct (g : r.wireE ⟶ r.wireC) : Prop :=
  ∀ s, Quiet (Γ (r.slotE s)) (r.q s) (𝟙 _ - g s ≫ r.ce s)

private lemma localMap {f} (ret : r.ac s ≫ f = 𝟙 _) :
    ∃ g, r.ce s ≫ g = 𝟙 _ - f ≫ r.ac s ∧ r.inc s ≫ g = 0 ∧
      Quiet (Γ (r.slotE s)) (r.q s) (𝟙 _ - g ≫ r.ce s) :=
  let a := WOp.sharp_cutoff (p := s.p) () (ca_lt (r.c s.i)).le
  let e := WOp.sharp_cutoff (p := s.p) () (lt_ce (r.c s.i)).le
  let ⟨_,he⟩ := e.toRebates.cash (S := s.sense) (ps := []) .glob
  localMatch (clean_nil ..) (clean_nil ..) (a.gains .glob) he ((r.dirA.hot r.costA).lit s) ret

lemma queryable : ∃ g, r.Compatible g ∧ r.Correct g := by
  obtain ⟨f,lf,hf⟩ := r.lsm_ac.exists_ret
  choose g fix kills ok using fun s => r.localMap s (congrFun hf s)
  refine ⟨g,⟨?_,kills⟩,ok⟩
  rw [show r.ce ≫ g = 𝟙 _ - f ≫ r.ac from funext fix]
  exact r.rigC.lift_id.sub (lf.comp r.lsm_ac.lift)

/-- Lifted comparator. -/
structure Match where
  g : r.wireE ⟶ r.wireC
  lift : r.rigE.Lift r.rigC g
  match_mod : r.Correct g

/-- Joint goal. -/
structure Goal : Prop where
  short : r.rigY.LSE (r.rigP P.short) (r.readY P.short)
  mid : r.rigY.LSM (r.rigP P.mid) (r.readY P.mid)
  comparator : Nonempty r.Match

end Stage.Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
