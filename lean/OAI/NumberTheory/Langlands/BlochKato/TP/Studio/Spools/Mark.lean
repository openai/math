module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp

/-! Nominal towers, their columns, and the maps into slots. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools

open Tower Function
open scoped Classical

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
  (S : Spools R D) {p : ℕ}

@[instance_reducible]
def railNom (r : Rail p) : Tower R where
  X n := .of _ ((S.F (r.M n)).W 0)
  down h := S.Wmap (r.down h) 0
  down_self n x := by rw [r.down_self,Wmap_id]; rfl
  down_down h k x := by rw [←LinearMap.comp_apply,←Wmap_comp,r.down_down]

variable (p) [Fact p.Prime] (I : Type) [Fintype I]
abbrev knots := S.railNom (singleRail p)
abbrev knotsVec := S.railNom (multiRail p I)

def peek (i : I) : S.knotsVec p I ⟶t S.knots p where
  f n := S.Wmap (projection (digit p n) I i) 0
  down_f h x := by
    change S.Wmap (digit.down p h) 0 (S.Wmap _ 0 x) =
      S.Wmap _ 0 (S.Wmap (digits.down p I h) 0 x)
    rw [←LinearMap.comp_apply,←Wmap_comp, ←LinearMap.comp_apply,←Wmap_comp]
    rfl


-- cf same lemma in SpoolsOp
private lemma sum_inj_proj' (M : Coef) :
    ∑ i : I, (injection M I i).comp (projection M I i) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x => funext fun i => ?_
  rw [AddMonoidHom.finsetSum_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · exact Pi.single_eq_same (M:=fun _ => M) i (x i)
  · intro j _ h
    exact Pi.single_eq_of_ne (M:=fun _ => M) h.symm _
  · simp


private lemma proj_inj' (M : Coef) (i j : I) :
    (projection M I i).comp (injection M I j) = if i=j then AddMonoidHom.id _ else 0 := by
  split
  · subst j; exact AddMonoidHom.ext fun x => Pi.single_eq_same (M:=fun _ => M) i x
  · exact AddMonoidHom.ext fun x => Pi.single_eq_of_ne (M:=fun _ => M) ‹i≠j› x


omit [AddCommGroup D] in
private lemma proj_bijective (M : Coef) (d : D) :
    Bijective (LinearMap.pi (fun i => S.Wmap (projection M I i) d)) := by
  let go := LinearMap.pi fun i => S.Wmap (projection M I i) d
  let back := fun y : I → (S.F M).W d => ∑ i, S.Wmap (injection M I i) d (y i)
  have left x : back (go x) = x := by
    have e : ∑ i, S.Wmap ((injection M I i).comp (projection M I i)) d = .id := by
      change ∑ i, (S.WmapAdd _ _ d) ((injection M I i).comp (projection M I i)) = _
      rw [← _root_.map_sum (S.WmapAdd _ _ d), sum_inj_proj']
      exact S.Wmap_id ..
    replace e := LinearMap.congr_fun e x
    rw [LinearMap.sum_apply,LinearMap.id_apply] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro i _
    exact LinearMap.congr_fun (S.Wmap_comp (injection M I i) (projection M I i) d).symm x
  have right y : go (back y) = y := by
    funext i
    change S.Wmap _ d (∑ j, _) = _
    rw [map_sum, Finset.sum_eq_single i]
    · rw [←LinearMap.comp_apply,←Wmap_comp,proj_inj', ite_eq_left rfl, Wmap_id]; rfl
    · intro j _ h
      rw [←LinearMap.comp_apply,←Wmap_comp,proj_inj',ite_eq_right h.symm,Wmap_zero]; rfl
    simp
  exact ⟨LeftInverse.injective left, RightInverse.surjective right⟩

lemma peek_bijective (n) :
    Bijective (LinearMap.pi fun i => (S.peek p I i).f n) :=
  S.proj_bijective I _ _


lemma peekL_bijective :
    Bijective (LinearMap.pi fun i => (S.peek p I i).L p) := by
  let F := fun _ : I => S.knots p
  let m := Hom.pi (S.peek p I)
  have e i : (proj F i).comp m = S.peek p I i := by ext; rfl
  have : LinearMap.pi (fun i => (S.peek p I i).L p) = (piL F p).toLinearMap.comp (m.L p) := by
    ext x i
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe,piL_apply, LinearMap.pi_apply, ←e,
      Hom.comp_L]
    rfl
  rw [this]
  exact (piL F p).bijective.comp (m.L_bijective p (S.peek_bijective p I))


/-- The nominal spot in a slot. -/
def address (M : Coef) (k : Set D) :
    (S.F M).W 0 →ₗ[R] ((S.F M).slot k 0).cycles 0 :=
  ((S.F M).rf k _).cycles 0 ∘ₗ ((S.F M).Wcycles _).toLinearMap

lemma slot_address {M N : Coef} (f : M →+ N) (k x) :
    (S.slot f k 0).cycles 0 (S.address M k x) = S.address N k (S.Wmap f 0 x) := rfl

def postcard {p} (r : Rail p) (k : Set D) :
    S.railNom r ⟶t ((S.byRail r).slot k 0).cycles 0 where
  f _ := S.address _ k
  down_f _ _ := rfl

abbrev pinlet (k) : S.knots p ⟶t ((S.warp p).slot k 0).cycles 0 :=
  S.postcard _ _

abbrev pinletVec (k) : S.knotsVec p I ⟶t ((S.warps p I).slot k 0).cycles 0 :=
  S.postcard _ _

abbrev mark (m : ℕ) (i : I) (k : Set D) :=
  (S.pinlet p k).f m ∘ₗ (S.peek p I i).f m

lemma proj_pinletVec (m : ℕ) (i : I) (k x) :
    (S.slot (projection (digit p m) I i) k 0).cycles 0 ((S.pinletVec p I k).f m x) =
      S.mark p I m i k x := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools
