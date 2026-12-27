module
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Entails
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Quotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post

/-!
# Bookkeeping for Euler lengths

`Credit L X f` specifies Euler length function f on twists of X.
Slot Euler lengths are then given by differences. It suffices
to know filtrations on the slices.

`Account` is the desired formula on a sensor viewed through a lens.
It suffices to prove it on lenses killed by p; this step uses
chart-flatness of the sensor (already proved).

The length-normalizer is that on the unit through the same lens;
this is precisely what normalizes the scalar RR formula.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {I : Type} [Fintype I] [LinearOrder I]

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

def diff : List (Cut T) → (T → ℝ) →+ (T → ℝ)
  | [] => AddMonoidHom.id _
  | p :: ps =>
    { toFun := fun f d => diff ps f d - diff ps f (d - p.val)
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp only [map_add,Pi.add_apply]; abel }


lemma diff_pull {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    (τ : TMap T U) (f : U → ℝ) (ps) (d) :
    diff ps (fun t => f (τ t)) d = diff (ps.map τ.cut) f (τ d) := by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih =>
    simp [diff,ih,τ.sub]

lemma diff_translate (ps) (f : T → ℝ) (a d : T) :
    diff ps (fun t => f (t+a)) d = diff ps f (d+a) := by
  have h := diff_pull (TMap.translate a) f ps d
  rw [show ps.map (TMap.translate a).cut = ps from List.map_id ..] at h
  exact h

attribute [local instance] Abelian.hasFiniteBiproducts

variable {D : Type*} [Category* D] [Abelian D]

structure Credit (L : LocalLen D) (X : Sh I T D) (f : T → ℝ) : Prop where
  ok (d n) : L.ok (((RΓ X).obj d).homology n)
  eqn (d) : L.euler ((RΓ X).obj d) = f d

namespace Credit

variable {L : LocalLen D} {X Y Z : Sh I T D} {f g : T → ℝ}

lemma initial (h : L.WorksOn (RΓ X)) : Credit L X ((L.slotStat (RΓ X)).euler []) :=
  ⟨h.nil, fun _ => (L.euler_nil ..).symm⟩

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma iso (h : Credit L X f) (e : X ≅ Y) : Credit L Y f where
  ok d n := L.ok.prop_of_iso (HomologicalComplex.homologyMapIso ((RΓiso e).app d) _) (h.ok d n)
  eqn d := (L.euler_iso ((RΓiso e).app d).symm).trans (h.eqn d)

lemma translate (h : Credit L X f) (a : T) :
    Credit L (Sat.translate a ⋙ X) (fun d => f (d+a)) :=
  ⟨fun d => h.ok (d+a), fun d => h.eqn (d+a)⟩
lemma back (h : Credit L X f) (a : T) :
    Credit L (Sat.translateBack a ⋙ X) (fun d => f (d-a)) :=
  ⟨fun d => h.ok (d-a), fun d => h.eqn (d-a)⟩


omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma bounded (X : Sh I T D) (d) : ((RΓ X).obj d).CohBounded :=
  ⟨0,Nat.card I,inferInstance,inferInstance⟩

variable [L.ok.IsClosedUnderExtensions]

lemma works (h : Credit L X f) : L.WorksOn (RΓ X) :=
  L.worksOn_of_closed inferInstance h.ok

lemma les (h : Credit L X f) : (L.slotStat (RΓ X)).IsLES :=
  h.works.isLES (bounded X)

lemma slot (h : Credit L X f) (ps d) :
    (L.slotStat (RΓ X)).euler ps d = diff ps f d := by
  induction ps generalizing d with
  | nil => exact (L.euler_nil ..).trans (h.eqn d)
  | cons p ps ih =>
    rw [h.les.euler_cons,ih,ih]
    rfl

omit [AddCommGroup T] [IsOrderedAddMonoid T]
lemma ses {a : X ⟶ Y} {b : Y ⟶ Z} (s : IsSES a b)
    (hx : Credit L X f) (hz : Credit L Z g) : Credit L Y (f + g) := by
  have ok d := L.ok_middle inferInstance (s.mapRΓ.app d).les (hx.ok d) (hz.ok d)
  refine ⟨ok, fun d => ?_⟩
  rw [Pi.add_apply, ← hx.eqn, ← hz.eqn]
  exact L.euler_les (s.mapRΓ.app d).les (hx.ok d) (ok d) (hz.ok d) (bounded ..) (bounded ..)

lemma right {a : X ⟶ Y} {b : Y ⟶ Z} (s : IsSES a b)
    (hx : Credit L X f) (hy : Credit L Y g) : Credit L Z (g - f) := by
  have ok d := L.ok_right inferInstance (s.mapRΓ.app d).les (hx.ok d) (hy.ok d)
  refine ⟨ok, fun d => ?_⟩
  rw [Pi.sub_apply, ← hx.eqn, ← hy.eqn, eq_sub_iff_add_eq', eq_comm]
  exact L.euler_les (s.mapRΓ.app d).les (hx.ok d) (hy.ok d) (ok d) (bounded ..) (bounded ..)


omit [L.ok.IsClosedUnderExtensions] in
lemma zero (hx : IsZero X) : Credit L X 0 := by
  have z d n : IsZero (((RΓ X).obj d).homology n) :=
    (HomologicalComplex.homologyFunctor _ _ n).map_isZero
      (((evaluation _ _).obj d).map_isZero ((globalComplex T I).map_isZero hx))
  refine ⟨fun d n => L.ok.prop_of_isTerminal _ (z d n).isTerminal, fun d => ?_⟩
  simp [LocalLen.euler,L.zero (z d _)]

lemma layers {s : Type} {W : s → Sh I T D} {u : s → T → ℝ}
    (h : ∀ a, Credit L (W a) (u a)) {J} (e : LayersOn W J X) :
    Credit L X (∑ a ∈ J, u a) := by
  induction e with
  | empty z => simpa using zero (L := L) z
  | step _ he _ _ _ s ih =>
    rw [← he,Finset.sum_cons,add_comm]
    exact ses s ih (h _)

end Credit
end


variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p I)
variable (L : LocalLen (Obj S.P))

abbrev till : Obj S.P := (reps _).obj (vunit S.P)

abbrev rate (E : Lens S.P) : ℝ := L.len (E.pre.obj S.till) / R.b ^ Fintype.card I

omit [Fintype I] [LinearOrder I] in
lemma till_ses {E E' E'' : Lens S.P} {u : E ⟶ E'} {v : E' ⟶ E''} (s : IsSES u v) :
    IsSES ((Lens.preNat u).app S.till) ((Lens.preNat v).app S.till) := by
  apply Lens.preNatSES s
  intro _ _ _ _ _ t
  exact (t.map (AdditiveFunctor.forget _ _)).app _

omit [Fintype I] [LinearOrder I] in
/-- Induct from mod-p lenses *with* length defined on the unit test.
One extension step: if the length condition holds in the middle, it
holds on the right and left. Indeed the left term is also a quotient
of the middle, so after evaluation on the unit the right term is a
cokernel of an endomorphism; then the left term is a kernel. -/
lemma till_induction (Q : Lens S.P → Prop)
    (test : ∀ E : Lens S.P, p.val • 𝟙 E = 0 → L.ok (E.pre.obj S.till) → Q E)
    (step : ∀ {X Y Z} {u : X ⟶ Y} {v : Y ⟶ Z}, IsSES u v → Q X → Q Z → Q Y)
    (E : Lens S.P) : L.ok (E.pre.obj S.till) → Q E := by
  refine Lens.induction _ S.charBoundP (fun E => L.ok (E.pre.obj S.till) → Q E) test ?_ E
  intro X Y Z u v s e he hx hz hy
  have t := S.till_ses s
  have := t.mono
  have := t.epi
  have he' := (S.till_ses (IsSES.kernel e)).epi
  have h' : L.ok (Z.pre.obj S.till) :=
    L.ok_cokernel ((exactPair_epi_comp_iff ((Lens.preNat e).app S.till)).mpr t.toExactPair)
      hy hy
  have h := L.ok_kernel t.toExactPair hy h'
  exact step s (hx h) (hz h')

open LegTwist

section
omit [Fintype I]

def fold (p : Nat.Primes) : STw p I →+o SBase p I where
  toFun D := D.twist + legRect p D.leg
  map_zero' := by simp
  map_add' D D' := by simp; rw [add_add_add_comm]
  monotone' := fun _ _ h => add_le_add h.1 ((legRect p).monotone' h.2)

omit [LinearOrder I] in
lemma fold_apply (D : STw p I) : fold p D = D.twist + legRect p D.leg := rfl


omit [LinearOrder I] in
lemma fold_plain (d : SBase p I) : fold p (plain d) = d := by simp [fold_apply]

lemma fold_leg (i : I) (q : Leg) :
    fold p (oneLeg i q) = Twist.unary i (legPole p q) := by
  rw [fold_apply, ← legRect_single]
  have h : (oneLeg i q : STw p I).leg = Pi.single i q := by
    funext j; by_cases hj : j = i <;> simp [hj]
  simp [h]

end

lemma agrees_fold {b : SlotStat (SBase p I)} {r} (h : b.Agrees Finset.univ [] r)
    {ps s c} (hp : Pruning ps s c) :
    b.Agrees s (ps.map (TMap.ofHom (fold p)).cut) (r*c) := by
  have ee : Finset.erase = @Finset.erase I (fun a b => Classical.propDecidable (a = b)) := by
    congr
    exact Subsingleton.elim _ _
  induction hp with
  | nil => simpa using h
  | pin _ hi q ih =>
    rw [ee, ← mul_assoc, List.map_cons]
    apply ih.root_of_eq hi q
    exact fold_plain _
  | leg _ hi q ih =>
    rw [ee, ← mul_assoc, List.map_cons, ← mass_legPole p]
    apply ih.root_of_eq hi ⟨legPole p q,map_nonneg _ q.2⟩
    exact fold_leg _ _
  | seam _ hi hj q hc ih =>
    rw [ee, ← mul_assoc, List.map_cons]
    apply ih.leaf_of_eq hi hj q hc
    exact fold_plain _
  | perm _ e ih => exact ih.perm (e.map _)

variable (K : Palette p)

/-- Mean twist: add legs' translations, and shift by the mean
of the actual graded-line shifts in each axis. -/
def Palette.twist (x : Wrd I) (D : STw p I) : SBase p I :=
  fold p D + Twist.rectangle (K.ink x)

/-- Evaluate at the mean twist and multiply by rank. -/
def Palette.bill (x : Wrd I) : (SBase p I → ℝ) →+ (STw p I → ℝ) where
  toFun g D := Fintype.card x.ι * g (K.twist x D)
  map_zero' := funext fun _ => mul_zero _
  map_add' _ _ := funext fun _ => mul_add ..

def Account (E : Lens S.P) (x : Wrd I) : Prop :=
  ∃ g, Credit L (E.view S.mat) g ∧ Credit L (E.view (S.X x)) (K.bill x g)

section
variable [L.ok.IsClosedUnderExtensions]

theorem account_induction (x : Wrd I)
    (step : ∀ E : Lens S.P, p.val • 𝟙 E = 0 → L.ok (E.pre.obj S.till) → S.Account L K E x)
    (E : Lens S.P) : L.ok (E.pre.obj S.till) → S.Account L K E x := by
  refine S.till_induction L (fun E => S.Account L K E x) step ?_ E
  rintro X Y Z u v s ⟨f,hf,h1⟩ ⟨g,hg,h2⟩
  refine ⟨f + g, .ses (Lens.viewNatSES s (flatValues_pMat S.mat_pMat)) hf hg, ?_⟩
  rw [map_add]
  exact .ses (Lens.viewNatSES s (S.flat_X x)) h1 h2

end

theorem priced_mat (E : Lens S.P) (hu : L.ok (E.pre.obj S.till)) :
    Priced (E.view S.mat) L (S.rate L E) := by
  let r := ordinary (RefinedPole p) R.ref
  have hr : mass r = R.b := (RefinesPole.mass_ordinary _).trans R.width_ref
  refine .of_rectangle (S.mat_frame.push E.pre) ?_ (fun _ => r)
    (fun _ => hr.symm ▸ R.b_pos) ?_
  · intro D hd
    refine L.ok.prop_of_iso ((E.pre.mapIso (S.fplus.wideIso S.B hd).symm) ≪≫
      (Sh.Γpush E.pre S.mat).app D) ?_
    exact L.ok_raw ((reps _).comp E.pre) hu _
  · refine (L.iso ((Sh.Γpush E.pre S.mat).symm.app _ ≪≫ E.pre.mapIso
      (S.fplus.sections_base S.B).some)).trans ?_
    rw [hr, Finset.prod_const, Finset.card_univ, rate, div_mul_cancel₀ _ (pow_ne_zero _ R.b_pos.ne')]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
