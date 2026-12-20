module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskeringTask
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Rank

/-!
# Strict coherence for PP bifunctors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {Q : Shape} {C : Sheet} {c : Rep Q C}

/-- Compare transformations, allowing equal functors. -/
lemma Generated.compare (g : Generated c)
    {F G F' G' : Fun C C} {m n}
    (h : Natural F G m) (i : Natural F' G' n)
    (f : F = F') (e : G = G')
    (a : ∀ x, m (c.ob x) = n (c.ob x)) (X) : m X = n X := by
  cases f; cases e
  exact g.ext h i a X

namespace Data

variable [Monoid Q.Lane] [C.Length] {M : Braid Q} {b : Bi C C C} (d : Data M c b)
include d

lemma unitL : b.L (c.ob 1) = Fun.id C := by
  apply d.gen.strict (d.sl _) Fun.strict_id
  · intro x; rw [d.mul, one_mul]; rfl
  · intro x y f; rw [d.left, d.coh.left_one]; rfl

lemma unitR : b.R (c.ob 1) = Fun.id C := by
  apply d.gen.strict (d.sr _) Fun.strict_id
  · intro x; rw [b.ob,d.mul,mul_one]; rfl
  · intro x y f; rw [d.right,d.coh.right_one]; rfl

/-- Associativity in the first argument, holding the other inputs at lanes. -/
lemma rr_lane (y z) :
    (b.R (c.ob z)).comp (b.R (c.ob y)) = b.R ((b.L (c.ob y)).ob (c.ob z)) := by
  rw [d.mul]
  apply d.gen.strict (Fun.strict_comp (d.sr _) (d.sr _)) (d.sr _)
  · intro x; simp [Fun.comp_ob,b.ob,d.mul,mul_assoc]
  · intro x x' p
    rw [Fun.comp_arr,d.right,d.right,d.right,d.coh.right_right]

lemma lr_lane (X z) :
    (b.R (c.ob z)).comp (b.L X) = (b.L X).comp (b.R (c.ob z)) := by
  apply d.gen.strict (Fun.strict_comp (d.sr _) (d.sl _)) (Fun.strict_comp (d.sl _) (d.sr _))
  · intro y
    have e := congrArg (fun F => F.ob X) (d.rr_lane y z)
    simpa [Fun.comp_ob,b.ob] using e
  intro y y' p
  rw [Fun.comp_arr, Fun.comp_arr]
  let h := d.gen.valid p
  refine d.gen.compare ((b.natL h).post (b.R (c.ob z)))
    (b.natL ((b.R (c.ob z)).arr_on h)) ?_ ?_ ?_ X
  · rw [b.ob,d.rr_lane]
  · rw [b.ob,d.rr_lane]
  · intro x; rw [d.left,d.right,d.right,d.left,d.coh.left_right]

lemma ll (X Y) :
    b.L ((b.L X).ob Y) = (b.L X).comp (b.L Y) := by
  apply d.gen.strict (d.sl _) (Fun.strict_comp (d.sl _) (d.sl _))
  · intro z
    have e := congrArg (fun F => F.ob Y) (d.lr_lane X z)
    simpa [Fun.comp_ob,b.ob] using e
  intro z z' p
  rw [Fun.comp_arr]
  have h := d.gen.valid p
  refine d.gen.compare ((b.natL h).pre (b.L X)) ((b.natL h).post (b.L X))
    (d.lr_lane X z) (d.lr_lane X z') (fun y => ?_) Y
  rw [← b.ob]
  refine d.gen.compare ((b.natL h).pre (b.R (c.ob y)))
    (b.natL ((b.L (c.ob y)).arr_on h)) (d.rr_lane y z) (d.rr_lane y z') (fun x => ?_) X
  rw [b.ob,d.mul,d.left,d.left,d.left,d.coh.left_left]

lemma lr (X Z) :
    (b.R Z).comp (b.L X) = (b.L X).comp (b.R Z) := by
  refine d.gen.of_arr fun f =>
    d.gen.compare (b.natR ((b.L X).arr_on f.on_self))
      ((b.natR f.on_self).post (b.L X)) (d.ll ..) (d.ll ..)
      (fun z => congrArg (fun F => F.arr f) (d.lr_lane X z)) Z

lemma rr (Y Z) :
    (b.R Z).comp (b.R Y) = b.R ((b.L Y).ob Z) := by
  refine d.gen.of_arr fun f =>
    d.gen.compare (b.natR ((b.R Y).arr_on f.on_self))
      ((b.natR f.on_self).pre (b.L Y))
      (by rw [b.ob,d.ll]) (by rw [b.ob,d.ll]) (fun z => ?_) Z
  rw [← b.ob]
  refine d.gen.compare ((b.natR f.on_self).post (b.R (c.ob z)))
    ((b.natR f.on_self).pre (b.R (c.ob z))) (d.lr ..) (d.lr ..) (fun y => ?_) Y
  rw [b.ob]
  exact congrArg (fun F => F.arr f) (d.rr_lane y z)

lemma assoc (X Y Z) : (b.L ((b.L X).ob Y)).ob Z = (b.L X).ob ((b.L Y).ob Z) :=
  congrArg (fun F => F.ob Z) (d.ll X Y)

/-- Extend the braid from lanes. -/
lemma exchange :
    ∃ m, b.Nat b.flip m ∧ ∀ x y, m (c.ob x) (c.ob y) = c.arr (M.swap x y) := by
  refine Bi.extend d.gen d.gen _ (fun x y => ?_) ?_ ?_
  · change _ :ₒ _ ⟶ (b.R _).ob _
    rw [b.ob,d.mul,d.mul]
    exact d.gen.valid _
  · intro x x' p y
    change (b.L _).arr _ ⊚ _ = _
    rw [d.left,d.right]
    exact (d.coh.swap_nat p y).symm
  · intro x y y' p
    change (b.R _).arr _ ⊚ _ = _
    rw [d.left,d.right]
    apply (iso_inv (d.gen.valid (M.swap y' x))
      (d.coh.swap_swap ..) (d.coh.swap_swap ..)).mono.cancel
    · simp [(d.gen.valid _).tgt,(d.gen.valid _).src]
    · simp [(d.gen.valid _).tgt,(d.gen.valid _).src]
    rw [← Arr.comp_assoc,d.coh.swap_nat, Arr.comp_assoc,d.coh.swap_swap,Arr.comp_id,
      ← Arr.comp_assoc,d.coh.swap_swap,Arr.id_comp]
    · exact (d.gen.valid _).tgt
    · exact (d.gen.valid _).src

def swap := d.exchange.choose

lemma swap_lane (x y) : d.swap (c.ob x) (c.ob y) = c.arr (M.swap x y) :=
  d.exchange.choose_spec.2 x y

lemma swap_nat : b.Nat b.flip d.swap := d.exchange.choose_spec.1

lemma swap_left (Y) : Natural (b.R Y) (b.L Y) (d.swap · Y) :=
  d.swap_nat.left Y

lemma swap_right (X) : Natural (b.L X) (b.R X) (d.swap X) :=
  d.swap_nat.right X

lemma swap_on (X Y) : d.swap X Y :ₒ (b.L X).ob Y ⟶ (b.L Y).ob X := by
  rw [← b.ob Y]
  exact (d.swap_right X).on Y

lemma swap_swap (X Y) : d.swap Y X ⊚ d.swap X Y = ((b.L X).ob Y).id := by
  refine Bi.unique d.gen d.gen (d.swap_nat.flip.comp d.swap_nat) b.refl
    (fun x y => ?_) X Y
  rw [d.swap_lane,d.swap_lane,d.mul,d.coh.swap_swap]

omit d [C.Length] in
private lemma paste {F G H I : Fun C C} {m n}
    (h : Natural F G m) (i : Natural H I n) (e : F = I) :
    Natural H G (fun A => m A ⊚ n A) := by
  cases e
  exact h.comp i

lemma hex (X Y Z) :
    d.swap ((b.L X).ob Y) Z =
      (b.R Y).arr (d.swap X Z) ⊚ (b.L X).arr (d.swap Y Z) := by
  refine d.gen.compare (d.swap_right ((b.L X).ob Y)) (paste
    ((d.swap_right X).post (b.R Y))
    ((d.swap_right Y).post (b.L X)) (d.lr X Y))
    (d.ll X Y) (d.rr X Y).symm (fun z => ?_) Z
  refine d.gen.compare ((d.swap_left (c.ob z)).pre (b.L X)) (paste
    (b.natR (d.swap_on X (c.ob z)))
    ((d.swap_left (c.ob z)).post (b.L X)) (d.ll ..))
    (d.lr ..) (d.ll ..).symm (fun y => ?_) Y
  rw [← b.ob]
  refine d.gen.compare ((d.swap_left (c.ob z)).pre (b.R (c.ob y))) (paste
    ((d.swap_left (c.ob z)).post (b.R (c.ob y)))
    (b.natL (d.swap_on (c.ob y) (c.ob z))) (d.rr ..))
    (d.rr ..) (d.lr ..).symm (fun x => ?_) X
  rw [b.ob,d.mul,d.swap_lane,d.swap_lane,d.swap_lane,d.left,d.right,d.coh.swap_mul]

open Builder

@[instance_reducible] def whisk : Whiskering C where
  unit := c.ob 1
  prod X := (b.L X).ob
  braid := d.swap
  left X := (b.L X).arr
  cyl X _ := (b.L X).cut

lemma right_eq (f : C.Arr) (Y) : d.whisk.right f Y = (b.R Y).arr f := by
  change d.swap Y _ ⊚ ((b.L Y).arr f ⊚ d.swap _ Y) = _
  rw [(d.swap_left Y).nat, ← Arr.comp_assoc,d.swap_swap,Arr.id_comp]
  rw [Map.tgt_arr,b.ob]

lemma cylR_eq {X : C.Ob} (Y) {U} (hu : U ≤ X.full) :
    d.whisk.cylR X Y U = (b.R Y).cut U :=
  d.gen.carry_eq (d.swap_right Y) (d.swap_left Y) hu (by rw [b.ob]; exact d.swap_swap X Y)

omit d [C.Length] in
lemma action (F : Fun C C) :
    (Wires.all C).Laws F.ob F.arr (fun _ => F.cut) where
  arr_on _ := F.arr_on (Arr.on_self _)
  arr_id := F.arr_idT
  arr_add h _ _ := F.arr_addT h
  arr_comp h _ _ := F.arr_compT h
  cut_bot _ := F.cut_bot
  cut_full := F.cut_fullT
  cut_inf := F.cut_infT
  cut_map _ := F.cut_mapT
  cut_comap _ := F.cut_comapT

lemma laws : d.whisk.Laws (Wires.all C) where
  unit_prod X := congrArg (fun F => F.ob X) d.unitL
  prod_unit X := (b.ob ..).symm.trans (congrArg (fun F => F.ob X) d.unitR)
  prod_assoc := d.assoc
  act X := action (b.L X)
  left_wire _ _ _ := trivial
  left_unit {f} _ := congrArg (fun F => F.arr f) d.unitL
  left_prod X Y f _ := congrArg (fun F => F.arr f) (d.ll X Y)
  cyl_unit {_ U} _ := congrArg (fun F => F.cut U) d.unitL
  cyl_prod X Y _ U _ := congrArg (fun F => F.cut U) (d.ll X Y)
  braid_on := d.swap_on
  braid_wire _ _ := trivial
  braid_braid := d.swap_swap
  braid_prod X Y Z := by rw [d.right_eq]; exact d.hex ..
  interchange _ _ := by rw [d.right_eq,d.right_eq]; exact b.square ..
  slide {f _ _} _ hv := by rw [d.right_eq]; exact d.gen.carry (b.natR f.on_self) hv

lemma test : d.whisk.RankTest len := by
  intro X Y U V hu hv
  rw [Whiskering.rect,d.cylR_eq Y hu]
  exact d.pure hu hv

lemma tensor [C.Ranked] [Whiskering.Available] :
    ∃ (_ : C.Tensor) (_ : C.Rectangle) (_ : C.PureRects)
      (_ : C.ProductLength), M.Strict c := by
  obtain ⟨t,r,p,w⟩ := Whiskering.Available.hasExtension d.laws d.test
  have l : C.ProductLength := {
    len_one := by
      rw [← Ob.full_one, w.one]
      exact d.unit
    len_mul hu hv := by
      rw [w.rect hu hv]
      exact d.test hu hv
  }
  exact ⟨t,r,p,l,{
    one := w.one.symm
    mul x y := (d.mul x y).symm.trans (w.mul ..).symm
    left x _ _ f := (d.left x f).symm.trans (w.left _ trivial).symm
    right f y := by rw [w.right _ trivial,d.right_eq,d.right]
    swap x y := (d.swap_lane x y).symm.trans (w.swap ..).symm
  }⟩

end Data

theorem tensor_theory [AbelTheory] [Builder.Whiskering.Available] :
    TensorTheory where
  free := free
  tensor M _ valid zero unit co grid := by
    obtain ⟨C,_,_,c,h⟩ := raw valid zero
    obtain ⟨b,d⟩ := h.data co unit grid
    obtain ⟨_,_,_,_,s⟩ := d.tensor
    exact h.result s

end OAI.NumberTheory.BSD.RADCOM.C06.PP
