module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Tint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero

/-!
# Taking one lattice at a time

We give a practical induction on words, with splice and layer data between
the slices. The leg-only twist is a translate on tests killed by p.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose]
public section
noncomputable section

namespace BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open Function

variable (x y z : Wrd I)


theorem step_splice {s : Type} [Fintype s] [DecidableEq s] {l m : I → Leg}
    {B : Grid I S.per s} (e : s × x.ι ≃ y.ι)
    (he : (B.tensor (S.grid x l)).reindex e = S.grid y m) :
    Nonempty (Splice (S.sliceSky x l) (S.sliceSky y m) B) :=
  (Stitch.peel (S.fixed x l) (S.fixed y m) e he).nonempty

theorem step_mul (l : I → Leg) :
    Nonempty (Splice (S.sliceSky y l) (S.sliceSky (x*y) l) (S.basis x)) :=
  S.step_splice _ _ (Equiv.refl _) (S.grid_mul x y l).symm

theorem step_leg (l δ : I → Leg) :
    Nonempty (Splice (S.sliceSky x l) (S.sliceSky x (l+δ)) (S.grid 1 δ)) :=
  S.step_splice _ _ (Equiv.punitProd _) (by rw [S.grid_one, Grid.line_tensor, S.grid_add])

theorem step_iso (e : x.ι ≃ y.ι) {l : I → Leg}
    (he : (S.grid x l).reindex e = S.grid y l) :
    Nonempty (S.slice x l ≅ S.slice y l) := by
  have h : (Grid.tensor (1 : Grid I S.per Unit) (S.grid x l)).reindex
      ((Equiv.punitProd _).trans e) = S.grid y l := by
    change Grid.reindex (Grid.reindex (Grid.tensor (1 : Grid I S.per Unit) (S.grid x l))
      (Equiv.punitProd _)) e = _
    rw [← Grid.line_one, Grid.line_tensor, Grid.scale_one, he]
  obtain ⟨η⟩ := S.step_splice _ _ _ h
  exact ⟨η.iso0 (by simp) (by simp) ()⟩


structure Alike : Prop where
  slice (l) : Nonempty (S.slice x l ≅ S.slice y l)
  bias (k l) : x.bias k l = y.bias k l
  card : Fintype.card x.ι = Fintype.card y.ι
  ink (K : Palette p) : K.ink x = K.ink y

theorem alike_assoc : S.Alike (x*(y*z)) ((x*y)*z) := by
  let e := (Equiv.prodAssoc x.ι y.ι z.ι).symm
  refine ⟨fun l => S.step_iso _ _ e ?_, ?_, Fintype.card_congr e, by simp [add_assoc]⟩
  · rw [S.grid_mul, S.grid_mul, S.grid_mul, S.basis_mul]
    funext i
    apply Units.ext
    ext a b : 1
    exact (mul_assoc ..).symm
  · intro k l
    funext i
    simp only [WW.bias_apply,WW.margin_mul,add_assoc]

theorem alike_unit : S.Alike (x*1) x := by
  refine ⟨fun l => S.step_iso _ _ (Equiv.prodPUnit _) ?_, ?_, Fintype.card_congr (Equiv.prodPUnit _), by simp⟩
  · rw [S.grid_mul',S.basis_one, ← Grid.line_one, Grid.tensor_line, Grid.scale_one]
  · intro k l
    funext i
    simp only [WW.bias_apply, WW.margin_mul, WW.margin_one, add_zero]


variable {x y z}

/-- It suffices to attach one shape or letter. -/
theorem induction (P : Wrd I → Prop)
    (iso : ∀ {x y}, S.Alike x y → P x → P y)
    (one : P 1)
    (shape : ∀ s x, P x → P (WW.base s*x))
    (ins : ∀ a i c x, P x → P (Wrd.ins a i c*x)) (x) :
    P x := by
  have step (x) : ∀ y, P y → P (x*y) := by
    induction x with
    | base s => exact shape s
    | ins a i c => exact ins a i c
    | mul x y hx hy => exact fun z h => iso (S.alike_assoc x y z) (hx _ (hy _ h))
  exact iso (S.alike_unit x) (step x 1 one)

theorem leg_induction (P : (I → Leg) → Prop) (zero : P 0)
    (step : ∀ i d l, P l → P (l+Pi.single i d)) (l) : P l := by
  have h : ∀ m, P m → P (m+l) := by
    induction l using Pi.single_induction with
    | zero => simp
    | add f g hf hg => exact fun m h => add_assoc m f g ▸ hg _ (hf _ h)
    | single i d => exact step i d
  simpa using h 0 zero

variable (x) {E : Lens S.P}


theorem shape_layers (s : Shape) (l : I → Leg) (E : Lens S.P) :
    Layers (fun _ : s => Sat.translate 0 ⋙ E.view (S.slice x l))
      (E.view (S.slice (WW.base s*x) l)) :=
  (S.step_mul (.base s) x l).some.layers_one E

theorem tint_layers (K : Palette p) (he : p.val • 𝟙 E = 0) (a : Letter) (i : I) (c : ℝ) (l) :
    Layers (fun t => Sat.translate (Twist.unary i (Tint.pole (K.tint a c t))) ⋙ E.view (S.slice x l))
      (E.view (S.slice (Wrd.ins a i c*x) l)) := by
  let := K.order a
  simp only [Palette.pole_tint]
  refine S.layers (s := a.ι) he (S.step_mul _ x l).some (S.unary_basis_ins i a c)
    (K.change a c) ?_ (fun _ _ => (K.flag a c).upper _ _) (K.unit a c)
  intro hn
  unfold reduceL
  rw [S.reduce_basis,(S.withN 1).basis_ins]
  rfl

theorem letter_layers (he : p.val • 𝟙 E = 0) (a : Letter) (i : I) (c : ℝ) :
    ∃ σ, ShiftMass a c σ ∧ ∀ l,
      Layers (fun t => Sat.translate (Twist.unary i (σ t)) ⋙ E.view (S.slice x l))
        (E.view (S.slice (Wrd.ins a i c*x) l)) := by
  obtain ⟨K⟩ : Nonempty (Palette p) := inferInstance
  exact ⟨_, K.shift a c, S.tint_layers x K he a i c⟩

section
omit [Finite I]

variable (p)

/-- Pole corresponding to a signed leg at level one. -/
def legPole : Leg →+o RefinedPole p :=
  let f : Leg →+ RefinedPole p :=
    { toFun := fun d => vanePole (Leg.xiL p 1 d).val
      map_zero' := by simp [vanePole,vane_one]
      map_add' := fun d e => by
        simp only [Leg.xiL_add,Units.val_mul,vanePole]
        rw [vane_mul (Leg.xiL p 1 d).isUnit (Leg.xiL p 1 e).isUnit, map_add] }
  ⟨f, by
    intro d e h
    change f d ≤ f e
    rw [← sub_nonneg, ← map_sub]
    change 0 ≤ RefinedPole.ofDuration (vane (Leg.xiL p 1 (e-d)).val)
    rw [← Leg.incl_xiA p 1 (sub_nonneg.mpr h), vane_incl]
    exact (map_zero RefinedPole.ofDuration).symm.le.trans (RefinedPole.ofDuration.monotone' (vaneCut _).2)⟩

@[simp] lemma mass_legPole (d : Leg) : mass (legPole p d) = Leg.charge d :=
  (RefinedPole.mass_ofDuration _).trans (Furl.degree_leg p d)

def legRect : (I → Leg) →+o SBase p I :=
  Twist.rectangleHom.comp
    { toFun := fun l i => legPole p (l i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add ..
      monotone' := fun _ _ h i => (legPole p).monotone' (h i) }

omit [LinearOrder I] in
lemma legRect_apply (l : I → Leg) :
    legRect p l = Twist.rectangle (fun j => legPole p (l j)) := rfl

lemma legRect_single (i : I) (d : Leg) :
    legRect p (Pi.single i d) = Twist.unary i (legPole p d) := by
  rw [legRect_apply]
  apply Twist.ext
  · funext j
    by_cases h : j = i <;> simp [h]
  · simp

end


omit [R.World] [Finite I] in
theorem step_leg_unary (i : I) (d : Leg) : (S.grid 1 (Pi.single i d)).Unary i :=
  S.unary_grid _ _ _ (by simp) (fun j hj => by simp [hj])

theorem step_leg_iso (he : p.val • 𝟙 E = 0) (l : I → Leg) (i : I) (d : Leg) :
    Nonempty (E.view (S.slice x (l+Pi.single i d)) ≅
      Sat.translate (legRect p (Pi.single i d)) ⋙ E.view (S.slice x l)) := by
  let B : Matrix Unit Unit (phasePeriod p 1).L :=
    ((S.withN 1).grid 1 (Pi.single i d) i).val
  have bb (a : Unit) : B a a = ((Leg.xiL p 1 d)⁻¹).val := by
    unfold B
    rw [grid_val,basis_one,Pi.one_apply,Units.val_one,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one,legScale_def,Pi.single_eq_same]
  have eq : legPole p d = -vanePole (B () ()) := by
    rw [bb,vanePole,vane_inv,map_neg,neg_neg]
    rfl
  rw [legRect_single,eq]
  refine Layers.of_unique () (S.layers (s := Unit) he (S.step_leg x _ _).some
    (S.step_leg_unary i d) (B := B) 1 ?_ ?_ (fun a => by rw [bb]; exact Units.isUnit _))
  · intro hn
    rw [Units.val_one,Matrix.map_one, mul_one]
    · exact S.reduce_grid _ _ _ hn
    · exact map_zero _
    · exact map_one _
  · rintro ⟨⟩ ⟨⟩ h; exact absurd h (lt_irrefl _)


section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
theorem tr_zero : Sat.translate (0 : T) = 𝟭 T :=
  CategoryTheory.Functor.ext (fun _ => add_zero _) (by intros; subsingleton)

theorem tr_add (a b : T) : Sat.translate (a+b) = Sat.translate a ⋙ Sat.translate b :=
  CategoryTheory.Functor.ext (fun _ => (add_assoc ..).symm) (by intros; subsingleton)
end

theorem leg_iso (he : p.val • 𝟙 E = 0) (l : I → Leg) :
    Nonempty (E.view (S.slice 1 l) ≅ Sat.translate (legRect p l) ⋙ E.view S.mat) := by
  induction l using leg_induction with
  | zero =>
    rw [map_zero,tr_zero]
    exact ⟨(Sh.push E.pre).mapIso S.base.symm⟩
  | step i d l ih =>
    rw [map_add, add_comm (legRect p l), tr_add]
    exact ⟨(S.step_leg_iso 1 he l i d).some ≪≫ Functor.isoWhiskerLeft _ ih.some⟩

end BSD.P4.Sense

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
