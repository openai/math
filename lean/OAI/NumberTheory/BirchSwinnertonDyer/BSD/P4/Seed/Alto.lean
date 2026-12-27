module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Voice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.EffectiveInv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Clearance

Inverse to the effective column with a fee at p alone. This gives
the pullback identifying the modified sections by a kernel inside
the scalar wire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Preadditive Limits P2 P3 Columns SharedCat Log

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)
    {D E : Pole}

namespace Voice

variable (v : Voice) (lo : v.P.Low)

abbrev fee := Sense.effectFee p S.n v.c
abbrev op' (i) := (WAtom.effectiveInv v.P () v.c i (v.fee S)).op
abbrev key := τ p (v.fee S)

omit [R.World] in
lemma cost (i) : STw.ofTT p (v.op' S i).cost ≤ v.key S := by
  simp [op',key,τ,STw.path_apply]

def hush (i : v.m) : Sat (S.X v.w) (S.X 1) (v.key S) :=
  ((v.op' S i).evalX S).relax (v.cost S i)

lemma display_sing (j) :
    S.Display (ps := []) (x := 1) (y := v.w) (v.sing S j) (Coord.col _ j) := by
  have h := (v.single j).display_glob (ps := []) (v.ready S j) 1
  have eq : (v.op j).testMat p S.n 1 = Coord.col _ j :=
    Coord.map_col (PadicInt.toZModPow _) _
  rw [eq] at h
  exact h.relax _


include lo in
lemma display_hush (i) :
    S.Display (ps := []) (x := v.w) (y := 1) (v.hush S i) (Coord.row _ i) := by
  have g : (v.op' S i).Single .glob := by simp [op']
  have h := g.display_glob (ps := []) (WOp.effectiveInv_low_ready _ _ _ _ _ lo.drWeights) 1
  have eq : (v.op' S i).testMat p S.n 1 = Coord.row _ i :=
    Coord.map_row (PadicInt.toZModPow _) _
  rw [eq] at h
  exact h.relax (v.cost S i)

omit [R.World] in
lemma fee_nonneg : 0 ≤ v.fee S := Sense.effectFee_nonneg _ _ _
omit [R.World] in
lemma money : 0 ≤ v.key S :=
  _root_.map_nonneg (STw.path p) (v.fee_nonneg S)

include lo in
lemma hush_sing :
    (∑ i, ((v.hush S i).comp (v.sing S i)).relax (add_zero _).le) =
      (Sat.id _).relax (v.money S) := by
  have h := Sense.Display.sum Finset.univ
    (fun i _ => ((v.display_hush S lo i).comp (v.display_sing S i)).relax (add_zero _).le)
    (.of_nonneg (v.money S))
  rw [Coord.sum_col_row] at h
  exact h.unique (Sense.Display.id.relax _) S.bright_nil

include lo in
lemma sing_hush (i j : v.m) :
    ((v.sing S j).comp (v.hush S i)).relax (zero_add _).le =
    if i = j then (Sat.id _).relax (v.money S) else 0 := by
  have h := ((v.display_sing S j).comp (v.display_hush S lo i)).relax (zero_add _).le
  rw [Coord.row_col] at h
  split_ifs at h ⊢
  · exact h.unique (Sense.Display.id.relax _) S.bright_nil
  · exact h.eq_zero S.bright_nil


variable (h : D + v.fee S ≤ E)

omit [R.World] in
lemma pay (h : D + v.fee S ≤ E) : τ p D + v.key S ≤ τ p E :=
  ((τ p).add ..).ge.trans ((τ p).monotone h)
omit [R.World] in
lemma step (h : D + v.fee S ≤ E) : D ≤ E :=
  (le_add_of_nonneg_right (v.fee_nonneg S)).trans h

def liftRow (h : D + v.fee S ≤ E) (i : v.m) :
    (view S D).obj (S.X v.w) ⟶ (view S E).obj (S.X 1) :=
  S.apply.map ((v.hush S i).Γ.app _ _ (v.pay S h))

include lo in
lemma lift_sing :
    ∑ i, (v.liftRow S h i ≫ (view S E).map (v.sing S i).nat) =
      go S (S.X v.w) (v.step S h) := by
  have e := congrArg (fun f => S.apply.map (f.Γ.app _ _ (v.pay S h))) (v.hush_sing S lo)
  simp only [Sat.Γ_sum,Sat.sum_app,Sat.Γ_relax,Sat.Γ_comp,
    Sat.relax_app,Sat.comp_app _ _ (v.pay S h) (add_zero _).le,
    S.apply.map_sum,S.apply.map_comp,Sat.Γ_id,Sat.id_app] at e
  exact e


include lo in
lemma sing_lift (i j : v.m) :
    (view S D).map (v.sing S j).nat ≫ v.liftRow S h i =
      if i = j then go S (S.X 1) (v.step S h) else 0 := by
  have e := congrArg (fun f => S.apply.map (f.Γ.app _ _ (v.pay S h))) (v.sing_hush S lo i j)
  rw [Sat.Γ_relax,Sat.Γ_comp,Sat.relax_app,
    Sat.comp_app _ _ (add_zero _).le (v.pay S h), Functor.map_comp] at e
  split_ifs at e ⊢
  · rw [Sat.Γ_relax,Sat.Γ_id] at e; exact e
  · rw [Sat.Γ_zero,Sat.zero_app,Functor.map_zero] at e; exact e

def beta (h : D + v.fee S ≤ E) :
    (view S D).obj (S.X v.w) ⟶ (sensor S).obj (v.stack S E) :=
  Amp.col (sensor S) v.m (fun i => v.liftRow S h i ≫ (door S E).inv)

include lo in
lemma beta_alpha :
    v.beta S h ≫ v.alpha S E = go S (S.X v.w) (v.step S h) := by
  simp only [beta,Amp.col,sum_comp,assoc,pin_alpha,Iso.inv_hom_id_assoc]
  exact v.lift_sing S lo h

include lo in
lemma alpha_beta :
    v.alpha S D ≫ v.beta S h =
      (sensor S).map (v.up S (v.step S h)) := by
  apply Amp.ext (sensor S)
  intro i j
  rw [up,Amp.entry_addCopy,Amp.entry,assoc,beta,Amp.col_tip,
    pin_alpha_assoc,← assoc ((view S D).map _),sing_lift _ _ lo]
  split_ifs
  · rw [← assoc, ← go_door,assoc,Iso.hom_inv_id,comp_id]
  · rw [zero_comp,comp_zero]

end Voice

lemma go_regular {X : Room S} {d} (hd : QSlot.Reg X d)
    (le : D ≤ E) (h : τ p E - d.val = τ p D) :
    Mono (go S X le) ∧
    ExactPair (go S X le) ((view S E).map (QSlot.π X [d])) := by
  suffices ∀ y x (k : x ≤ y), y - d.val = x →
      Mono (S.apply.map ((Γ X).go k)) ∧
      ExactPair (S.apply.map ((Γ X).go k))
        (S.apply.map ((Γmap (QSlot.π X [d])).app y)) from
    this _ _ ((τ p).monotone le) h
  rintro y _ k rfl
  have : Mono ((Γ X).go k) := hd.sections _
  exact ⟨inferInstance, (hd.exact_sections _).map S.apply⟩

abbrev pRise (p : Nat.Primes) (d : ℝ) : Pole :=
  d • Pole.atBase (.finite p)

abbrev climbCut (p : Nat.Primes) (d : Cut ℝ) :=
  STw.ordPin p () (WKey.duration (.finite p) d)

lemma climb_regular (D : Pole) (d : Cut ℝ) (x : Wrd Unit)
    (le : D ≤ D + pRise p d) :
    Mono (go S (S.X x) le) ∧
    ExactPair (go S (S.X x) le) ((view S _).map (QSlot.π _ [climbCut p d])) := by
  apply go_regular S (show QSlot.Reg (S.X x) (climbCut p d)
    from S.bright_nil.reg x _ (STw.Fog.pin ..))
  rw [(τ p).add]
  unfold climbCut
  rw [← STw.ofTT_cut_pinCut]
  exact add_sub_cancel_right _ _


namespace Voice
variable (v : Voice) (lo : v.P.Low)

include lo in
lemma mono_alpha (D : Pole) : Mono (v.alpha S D) := by
  let d : Cut ℝ := ⟨S.n * Sense.effectCost p * Real.exp v.c, by
    have := Sense.effectCost_nonneg p; positivity⟩
  let le := v.step S (D := D) le_rfl
  have : Mono (go S (S.X 1) le) := (climb_regular S D d 1 le).1
  have h : Mono ((sensor S).map ((wire S).go le).raw) := by
    have : Mono ((sensor S).map ((wire S).go le).raw ≫ (door S _).hom) := by
      rw [go_door]; infer_instance
    exact mono_of_mono _ (door S _).hom
  have : Mono (v.alpha S D ≫ v.beta S le_rfl) := by
    rw [alpha_beta _ _ lo,up]
    constructor
    intro X f g e
    apply Amp.tip_ext (sensor S)
    intro i
    rw [← cancel_mono ((sensor S).map ((wire S).go le).raw), assoc, assoc,
      ← Amp.addCopy_tip, ← assoc, ← assoc, e]
  exact mono_of_mono _ (v.beta S le_rfl)

attribute [reassoc] beta_alpha


/-- Reading the kernel inside a scalar wire. -/
def KernelOf {X Y Z : R.sat.RAb} (i : X ⟶ Y) (f : Y ⟶ Z) : Prop :=
  i ≫ f = 0 ∧ ∀ {A} (g : A ⟶ Y), g ≫ f = 0 → ∃ b, b ≫ i = g

include lo in
lemma kernel_beta (D) (d : Cut ℝ) (h : D + v.fee S ≤ D + pRise p d)
    {A : Pane (.finite p)} (file : File p A (D + pRise p d))
    (a : A.depth = pRise p d) :
    KernelOf (v.beta S h)
      ((sensor S).map (v.note S A _) ≫ v.cut S A (D + pRise p d)) := by
  rw [← alpha_cut S v file,
    show mark p A = climbCut p d from congrArg (STw.ordPin p ()) (Subtype.ext a)]
  obtain ⟨m,e⟩ := climb_regular S D d v.w (v.step S h)
  constructor
  · rw [beta_alpha_assoc _ _ lo,e.zero]
  · intro X g z
    rw [← assoc] at z
    have := v.mono_alpha S lo (D + pRise p d)
    refine ⟨e.lift _ z,?_⟩
    rw [← cancel_mono (v.alpha S _),assoc,beta_alpha _ _ lo,ExactPair.lift_f]

include lo in
lemma beta_peek (h : D + v.fee S ≤ E) {s t}
    (f : File p (AP s t) D) (g : File p (AP s t) E)
    {n} (le : S.n ≤ n) :
    v.beta S h ≫ (sensor S).map (v.note S (AP s t) E ≫ v.wheel S n s t) =
      peek S v.w s t D := by
  rw [Functor.map_comp,← alpha_peek S v g le,beta_alpha_assoc _ _ lo,
    go_peek S _ _ f g]

end Voice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
