module

public import OAI.NumberTheory.BSD.C04.Stab.Desk
import OAI.NumberTheory.BSD.C04.Face.Append
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Single step building a desk

Given a desk at F, append a transverse wall a.
The single-ray theorem (assumed here) ensures:

* the action x at a is mono,
* its range pulls back exactly by the action y at an alternate wall.

Localize the quotient by x along y. Length of the quotient (before
localization) is a difference of old lengths; high enough along y this
is precisely new face capacity (times the factor). The wall action
descends, as does cover. Finally we verify the characterization of the
new desk and thus identify the restriction map.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function Filter

namespace OAI.NumberTheory.BSD

open scoped GOp

variable {C : Stage} {I : Type*} [AddCommGroup I]

namespace GOp

variable {X Y : I → C.Obj}

theorem Mono.len_range {a : GOp X Y} (h : a.Mono) {i j} (e : i + a.deg = j) :
    HeckeWeil.AR.len (a.range j) = (X i).vol := by
  rw [a.range_eq e, ← Hom.map_top, Hom.len_map_of_injective (h e)]
  rfl

theorem Carries.map_range {x : GOp X X} {y : GOp Y Y} {r : ∀ i, X i ⟶ₒ Y i}
    (h : (lift r).Carries x y) {i j} (e : i + x.deg = j) (he : Surjective (r i)) :
    (r j).map (x.range j) = y.range j := by
  rw [x.range_eq e, ← Hom.range_comp, (carries_lift_iff.mp h).2 _ _ e, Hom.range_comp,
    Hom.range_eq_top.mpr he, Hom.map_top, ← y.range_eq (by rwa [← h.deg])]

theorem lift_comp_lift {Z : I → C.Obj}
    (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    lift g ∘g lift f = lift (fun i => g i ∘ₒ f i) := by
  refine ext_on (by simp) ?_
  intro i j h
  simp only [deg_comp, deg_lift, add_zero] at h
  rw [h, run_comp_lift, run_lift, run_lift]

end GOp

namespace WallAct

variable {ι R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {w : WallPos ι R →+ I} {X Y : I → C.Obj}

/-- Descend wall action from `X` to `Y`. -/
theorem descend (D : WallAct w X) (x y : WallPos ι R)
    {r : ∀ i, X i ⟶ₒ Y i} {z : GOp Y Y}
    (hr : (GOp.lift r).Carries (D y) z) (hi : z.Iso)
    (hk : ∀ i, (r i).ker = (D x).range i)
    (ho : GOp.Often (w y) (fun i => Surjective (r i))) :
    ∃ E : WallAct w Y, D.Intertwine E (GOp.lift r) ∧ (E y).Iso := by
  have one (p) : ∃ g : GOp Y Y, g.deg = w p ∧ g.Carries z z ∧
      GOp.lift r ∘g D p = g ∘g GOp.lift r := by
    obtain ⟨g, hd, hc, he⟩ := GOp.carries_desc hr (hr.comp (D.commute p y)) hi (by
      rw [D.deg]
      refine ho.mono fun i h => ⟨h, ?_⟩
      rw [GOp.ker_comp _ _ rfl, ← Hom.gc,
        (GOp.lift r).ker_eq (add_zero _), GOp.run_lift, hk, hk]
      exact GOp.range_sq (D.commute p x) i _)
    exact ⟨g, by rw [hd]; simp, hc, he.symm⟩
  choose g hd hc he using one
  rw [← D.deg, hr.deg] at ho
  refine ⟨⟨g, hd, ?_, ?_⟩, fun p => he p, ?_⟩
  · exact GOp.eq_of_comp (hc 0) (.one z) hi.1 ho (by rw [← he]; simp)
  · intro p q
    exact GOp.eq_of_comp (hc _) ((hc p).comp (hc q)) hi.1 ho (by
      rw [← he, D.add, GOp.mul_eq_comp, ← GOp.assoc, he, GOp.assoc, he, ← GOp.assoc]; rfl)
  · have e : g y = z := GOp.eq_of_comp (hc y) rfl hi.1 ho ((he y).symm.trans hr)
    exact e.symm ▸ hi

end WallAct

namespace WallSys.Desk

variable {ι R : Type} [Finite ι] [Field R] [LinearOrder R] [StarRing R]
    [TrivialStar R] [StarOrderedRing R] [Algebra R ℝ]
    {c : ℝ} {W : WallSys ι R C c} {F : Face ι R}
    (E : Desk W F) {a b : Wall ι} {s : Thick R}

private theorem cut_add (ha : F.Free a) (hs : 0 < s.val) (A) :
    W.faceCut (F.add a s.val) A = W.faceCut F A ⊔ (W.D.single a s).range A := by
  classical
  unfold WallSys.faceCut WallAct.faceCut
  rw [ha.support_add hs, Finset.sup_insert, sup_comm,
    show (F.add a s.val).thickness a = s from Subtype.ext (ha.add_self hs.le)]
  apply congrArg (· ⊔ (W.D.single a s).range A)
  refine Finset.sup_congr rfl ?_
  intro w hw
  rw [show (F.add a s.val).thickness w = F.thickness w from
    Subtype.ext (F.subset_add a _ w hw)]

/-- Kernel and surjectivity for appending. -/
@[expose] def Exact [C.Strict] (E' : Desk W (F.add a s.val)) (A : Herm ι R) : Prop :=
  (E.res E' (F.le_add ..) A).ker = (E.D.single a s).range A ∧
    (F.PD (A - s.val • a.sq R) → Surjective (E.res E' (F.le_add ..) A))

section

variable (ha : F.Free a) (hs : 0 < s.val)
include ha hs

local notation "δ" => s.val • a.sq R
local notation "G" => F.add a s.val

private theorem often_ready :
    GOp.Often (δ) (fun A => (G).PD A → F.PD (A - (δ))) := by
  intro A
  by_cases h : (G).PD A
  · have h' : (G).PD (A - (δ)) :=
      (ha.pd_eff_add hs s.val).mp (by rwa [sub_add_cancel])
    obtain ⟨n,hn⟩ := ((cofinal_nat R).eventually (ha.eventually_pd_ray hs h')).exists
    rw [← smul_smul, Nat.cast_smul_eq_nsmul, sub_add_eq_add_sub] at hn
    exact ⟨n, fun _ => hn⟩
  · exact ⟨0, fun hp => (h (by simpa using hp)).elim⟩

private theorem vol_ready (hm : (E.D.single a s).Mono) (A)
    (hr : (G).PD A → F.PD (A - (δ))) :
    ((E.D.single a s).range A).quot.vol = c * algebraMap R ℝ ((G).cap A) := by
  have e : (A - (δ)) + (E.D.single a s).deg = A := by
    rw [WallAct.deg_single, WallPos.weight_single, sub_add_cancel]
  have h : F.cap (A - (δ)) = F.cap A - (G).cap A := by
    by_cases hp : (G).PD A
    · exact ha.cap_sub_of_pd hs (hr hp)
    · rw [ha.cap_sub hs, Face.cap_of_not hp, sub_zero, max_eq_left (F.cap_nonneg A)]
  rw [Cut.vol_quot, hm.len_range e, E.vol, E.vol, h, map_sub, mul_sub, sub_sub_cancel]

variable (hab : a.Alt b)
include hab

omit hs ha [Algebra R ℝ] [Finite ι] in
private theorem weight_y : WallPos.weight (WallPos.single b s) = δ := by
  rw [WallPos.weight_single, ← hab.sq R]

variable [C.Strict]

private theorem init (hm : (E.D.single a s).Mono)
    (hp : ∀ {A B}, A + (E.D.single b s).deg = B →
      ((E.D.single b s).run A B).comap ((E.D.single a s).range B) =
        (E.D.single a s).range A) :
    ∃ (Y : Herm ι R → C.Obj) (r : ∀ A, E.obj A ⟶ₒ Y A)
        (D : WallAct WallPos.weight Y),
      (∀ A, (Y A).vol = c * algebraMap R ℝ ((G).cap A)) ∧
      (∀ A, (r A).ker = (E.D.single a s).range A) ∧
      (∀ A, ((G).PD A → F.PD (A - (δ))) → Surjective (r A)) ∧
      E.D.Intertwine D (GOp.lift r) ∧ (D.single b s).Iso := by
  obtain ⟨Y,r,z,hv,hk,hr,hz⟩ := GOp.localize _ _
    (fun A => c * algebraMap R ℝ ((G).cap A)) hp (by
      intro A B h
      rw [← h, WallAct.deg_single, weight_y hab, Face.cap_congr (ha.eff_add hs _ _)])
    (by rw [WallAct.deg_single, weight_y hab]
        exact (often_ready ha hs).mono (E.vol_ready ha hs hm))
  have he A h := (GOp.epi_iff_vol (r A)).mpr
    (by rw [hk, hv]; exact E.vol_ready ha hs hm A h)
  obtain ⟨D, hd⟩ := E.D.descend _ _ hr hz hk (by
    rw [weight_y hab]
    exact (often_ready ha hs).mono he)
  exact ⟨Y,r,D,hv,hk,he,hd⟩

omit [C.Strict] in
private theorem desc_cover {Y : Herm ι R → C.Obj} {r : ∀ A, E.obj A ⟶ₒ Y A}
    {D : WallAct WallPos.weight Y}
    (he : ∀ A, ((G).PD A → F.PD (A - (δ))) → Surjective (r A))
    (hr : E.D.Intertwine D (GOp.lift r)) (hi : (D.single b s).Iso)
    {u v : Wall ι} (hu : u.Alt v) (t t' : Thick R)
    {B} (hp : (G).PD (B - (t.val + t'.val) • u.sq R)) :
    (D.single u t).Cover (D.single v t') B := by
  let k := (t.val + t'.val) • u.sq R
  rw [← sub_add_cancel B k]
  refine (often_ready ha hs).backward (fun A =>
      (G).PD A → (D.single u t).Cover (D.single v t') (A + k)) ?_ ?_ _ hp
  · intro A h hA
    have h1 : F.PD (A + k - k) := by
      rw [add_sub_cancel_right]
      exact (h hA).mono (sub_le_self _ (smul_nonneg hs.le (a.sq_nonneg R)))
    have h2 : F.PD (A + k - (δ)) := by
      rw [← sub_add_eq_add_sub]
      exact (h hA).add_nonneg (smul_nonneg (add_nonneg t.prop t'.prop) (u.sq_nonneg R))
    refine (E.cover hu t t' h1).carries (hr.single _ _) (hr.single _ _) ?_
    rw [GOp.run_lift]
    exact he _ (fun _ => h2)
  · rintro A _ rfl ih hA
    exact (ih ((ha.pd_eff_add hs _).mpr hA)).backward (D.single_commute b s u t)
      (D.single_commute b s v t') hi
      (by rw [WallAct.deg_single, weight_y hab, add_right_comm])

omit hab [C.Strict] in
private theorem desc_high {Y : Herm ι R → C.Obj} {r : ∀ A, E.obj A ⟶ₒ Y A}
    (he : ∀ A, ((G).PD A → F.PD (A - (δ))) → Surjective (r A))
    (hk : ∀ A, (r A).ker = (E.D.single a s).range A)
    {A} (hp : (A - (G).cost).PD) :
    Surjective (r A ∘ₒ E.enter A) ∧ (r A ∘ₒ E.enter A).ker = W.faceCut (G) A := by
  rw [ha.cost_add hs.le, ← sub_sub] at hp
  have h1 := E.high (hp.mono (sub_le_self _ (smul_nonneg hs.le (a.sq_nonneg R))))
  rw [sub_right_comm] at hp
  have he' := he A (fun _ => F.pd_of_pd (hp.mono (sub_le_self _ F.cost_nonneg)))
  refine ⟨he'.comp h1.1, ?_⟩
  rw [Hom.ker_comp, hk,
    ← GOp.Carries.map_range (E.nat.single _ _) (by
      rw [WallAct.deg_single, WallPos.weight_single, sub_add_cancel]) (E.high hp).1,
    Hom.comap_map, h1.2, cut_add ha hs]

/-- Append a wall. -/
theorem step (hm : (E.D.single a s).Mono)
    (hp : ∀ {A B}, A + (E.D.single b s).deg = B →
      ((E.D.single b s).run A B).comap ((E.D.single a s).range B) =
        (E.D.single a s).range A) :
    ∃ E' : Desk W (G), ∀ A, E.Exact E' A := by
  obtain ⟨Y,r,D,hv,hk,he,hr,hi⟩ := E.init ha hs hab hm hp
  let E' : Desk W (G) :=
    { obj := Y
      D := D
      vol := hv
      cover := E.desc_cover ha hs hab he hr hi
      zero := by
        intro w hw
        refine GOp.run_zero_of_comp (D.single_commute ..) hi.1
          (r := r) (by rw [WallAct.deg_single, weight_y hab]; exact (often_ready ha hs).mono he) ?_
        intro A B
        rw [WallAct.single, ← WallAct.intertwine_lift.mp hr]
        rcases ((ha.mem_support_add hs).mp hw) with h|hw
        · subst w
          rw [show (G).thickness a = s from Subtype.ext (ha.add_self hs.le),
            ← Hom.range_le_ker, hk]
          exact GOp.run_range_le ..
        · rw [show (G).thickness w = F.thickness w from
            Subtype.ext (F.subset_add a _ w hw), ← WallAct.single, E.zero hw]
          ext; simp
      enter := fun A => r A ∘ₒ E.enter A
      nat := by
        rw [← GOp.lift_comp_lift]
        exact hr.comp E.nat
      high := E.desc_high ha hs he hk }
  have h : E.down E' (F.le_add ..) = GOp.lift r :=
    E.uniq_down E' _ hr (GOp.lift_comp_lift r E.enter)
  refine ⟨E', ?_⟩
  intro A
  unfold Exact
  rw [res, h, GOp.run_lift]
  exact ⟨hk A, fun h => he A (fun _ => h)⟩

end

theorem exact_congr [C.Strict] {E' : Desk W (F.add a s.val)}
    (E'' : Desk W (F.add a s.val)) {A} (h : E.Exact E' A) :
    E.Exact E'' A := by
  unfold Exact
  rw [E.res_trans E' E'' (F.le_add ..) le_rfl]
  have he := E'.res_bijective E'' A
  exact ⟨by rw [Hom.ker_comp, Hom.ker_eq_bot.mpr he.1, Hom.comap_bot, h.1],
    fun hp => he.2.comp (h.2 hp)⟩

end WallSys.Desk
end OAI.NumberTheory.BSD
