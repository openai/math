module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Bay

/-!
# Lifting yard columns by stabilization
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Dia Function
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (x : R →+* Qbar) (D : Dia (Door R))

abbrev Rows := (s : ℕ) → fiber x (Halls k a ha D s)

def Steady (y : Rows k a ha x D) : Prop :=
  ∀ ⦃s t : ℕ⦄ (h : s ≤ t), reach x D (step k a ha h) (y t) = y s

open Filter

lemma steady_ext {y z : Rows k a ha x D} (hy : Steady k a ha x D y) (hz : Steady k a ha x D z)
    (e : ∀ s, reach x D (exc k a ha s) (y s) = reach x D (exc k a ha s) (z s)) :
    y = z := by
  funext s
  refine DG.part_ext (fun n => ?_)
  obtain ⟨t,h,b⟩ := ((eventually_ge_atTop s).and (exc_high k a ha D n)).exists
  let p (w : Rows k a ha x D) : (fiber x (Halls k a ha D t)).slice n :=
    ⟨_,DG.deg_part _ _ (w t)⟩
  have k : p y = p z := (b x).1 (Subtype.ext
    (((reach x D (exc k a ha t)).part_apply₀ _ _).symm.trans (by
      rw [e]
      exact DG.Hom.part_apply₀ ..)))
  rw [← hy h, ← hz h,DG.Hom.part_apply₀,DG.Hom.part_apply₀]
  exact congrArg _ (congrArg Subtype.val k)

variable (i : ℕ)

def Lights (z : fiber x (Rooms k a ha D)) (y : Rows k a ha x D) : Prop :=
  Steady k a ha x D y ∧ ∀ s, reach x D (exc k a ha s) (y s) = rakeIn k a ha x D s i z

lemma lift_deg {n : ℤ} {z} (dz : (fiber x (Rooms k a ha D)).Deg n z) :
    ∃ y, Lights k a ha x D i z y ∧
      ∀ s, (fiber x (Halls k a ha D s)).Deg (n+2*i) (y s) := by
  obtain ⟨m,b⟩ := eventually_atTop.1 (exc_high k a ha D (n+2*i))
  choose w e using fun (s : ℕ) (h : m ≤ s) =>
    (b s h x).2 ⟨_,(rakeIn k a ha x D s i).deg dz⟩
  have eq {s t : ℕ} (h : s ≤ t) (g : m ≤ t) :
      reach x D (exc k a ha s) (reach x D (step k a ha h) (w t g).val) = rakeIn k a ha x D s i z := by
    have et := congrArg Subtype.val (e t g)
    change reach x D (exc k a ha t) (w t g).val = _ at et
    rw [← reach_comp,exc_step, reach_comp,et]
    exact rake_step ..
  refine ⟨fun s => reach x D (step k a ha (le_max_left s m)) (w _ (le_max_right s m)).val,
    ⟨?_,fun _ => eq _ _⟩, fun _ => DG.Hom.deg₀ _ (w _ _).2⟩
  intro s t h
  let p : max s m ≤ max t m := max_le_max_right m h
  have g : ((reach x D (step k a ha p)).slice _) (w _ (le_max_right t m)) =
      w _ (le_max_right s m) :=
    (b _ (le_max_right s m) x).1 ((Subtype.ext (eq p _)).trans (e _ _).symm)
  have gv := congrArg Subtype.val g
  change reach x D (step k a ha p) (w _ _).val = _ at gv
  dsimp only
  rw [← gv,← reach_comp,← reach_comp,step_step,step_step]

lemma lights_add {z z' y y'} (h : Lights k a ha x D i z y) (h' : Lights k a ha x D i z' y') :
    Lights k a ha x D i (z+z') (y+y') :=
  ⟨fun _ _ g => (map_add _ _ _).trans (congrArg₂ _ (h.1 g) (h'.1 g)),
    fun s => by rw [Pi.add_apply,map_add,map_add,h.2 s,h'.2 s]⟩

lemma can_lift (z) : ∃ y, Lights k a ha x D i z y := by
  induction z using DG.induction with
  | deg _ _ d => obtain ⟨y,h,_⟩ := lift_deg k a ha x D i d; exact ⟨y,h⟩
  | add _ _ h h' =>
    obtain ⟨_,hy⟩ := h
    obtain ⟨_,hz⟩ := h'
    exact ⟨_,lights_add k a ha x D i hy hz⟩

def alley (z) := (can_lift k a ha x D i z).choose

lemma lights (z) : Lights k a ha x D i z (alley k a ha x D i z) :=
  (can_lift k a ha x D i z).choose_spec

lemma unique {z y} (h : Lights k a ha x D i z y) : y = alley k a ha x D i z :=
  steady_ext k a ha x D h.1 (lights k a ha x D i z).1 fun s =>
    (h.2 s).trans ((lights k a ha x D i z).2 s).symm

lemma alley_add (z z') : alley k a ha x D i (z+z') = alley k a ha x D i z + alley k a ha x D i z' :=
  (unique k a ha x D i (lights_add k a ha x D i (lights k a ha x D i z) (lights k a ha x D i z'))).symm

variable (s : ℕ)

/-- The PB column. -/
def lane : (fiber x (Rooms k a ha D)).Hom (fiber x (Halls k a ha D s)) (2*i) where
  toAddMonoidHom := AddMonoidHom.mk' (fun z => alley k a ha x D i z s) fun z z' =>
    congrFun (alley_add k a ha x D i z z') s
  map_deg _ _ d := by
    obtain ⟨_,h,g⟩ := lift_deg k a ha x D i d
    obtain rfl := unique k a ha x D i h
    exact g s
  d_map _ := by rw [DG.d_H,DG.d_H,map_zero,tw_zero]

lemma lane_step {s t : ℕ} (h : s ≤ t) (z) :
    reach x D (step k a ha h) (lane k a ha x D i t z) = lane k a ha x D i s z :=
  (lights k a ha x D i z).1 h

lemma lane_exc (z) :
    reach x D (exc k a ha s) (lane k a ha x D i s z) = rakeIn k a ha x D s i z :=
  (lights k a ha x D i z).2 s

lemma lane_cell (v : Door R) (z) : lane k a ha x (of v) i s z = hallCol k a ha x s v i z :=
  (congrFun (unique k a ha x (of v) i (z := z) (y := fun t => hallCol k a ha x t v i z)
    ⟨fun _ _ h => hallCol_step k a ha x v h i z,fun t => hallCol_exc k a ha x t v i z⟩) s).symm

lemma lane_run {E : Dia (Door R)} {n : ℤ} (f : D.Hom E n) (z) :
    run x (halls k a ha s) f (lane k a ha x E i s z) =
      lane k a ha x D i s (run x (rooms k a ha) f z) := by
  refine congrFun (unique k a ha x D i (z := run x (rooms k a ha) f z)
    (y := fun t => run x (halls k a ha t) f (lane k a ha x E i t z)) ⟨?_,?_⟩) s
  · intro _ _ h; dsimp only; rw [← run_reach,lane_step]
  · intro t; dsimp only; rw [← run_reach,lane_exc,rake_run]

lemma lane_full : Full (fun i => (lane k a ha x D i s).overQ) (s+1) := by
  refine pack_bij (Fin (s+1)) (scopeX x (rooms k a ha)) (scopeX x (halls k a ha s))
    (fun E i => (lane k a ha x E i.val s).toAddMonoidHom)
    (fun {A _ _} f i => lane_run k a ha x A i.val s f) ?_ D
  intro v
  refine Eq.mpr (congrArg Bijective ?_) (hallCol_full k a ha x s v)
  funext z
  change ∑ i, lane k a ha x (of v) i.val s (z i) = _
  exact Finset.sum_congr rfl fun i _ => lane_cell k a ha x i.val s v (z i)


def Full.eqv {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B]
    {f : ℕ → A →ₗ[ℚ] B} {s : ℕ} (h : Full f s) : (Fin s → A) ≃+ B :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun z : Fin s → A => ∑ i : Fin s, f i.val (z i))
      (by intros; simp [Finset.sum_add_distrib])) h

/-- Explicit PB isomorphism. -/
def mosa : (Fin (s+1) → fiber x (Rooms k a ha D)) ≃+ fiber x (Halls k a ha D s) :=
  (lane_full k a ha x D s).eqv

lemma mosa_sum (z) :
    mosa k a ha x D s z = ∑ i, lane k a ha x D i.val s (z i) := rfl

lemma mosa_single (j) (z) :
    mosa k a ha x D s (Pi.single j z) = lane k a ha x D j.val s z := by
  rw [mosa_sum,Finset.sum_eq_single j,Pi.single_eq_same]
  · exact fun _ _ h => by rw [Pi.single_eq_of_ne h,map_zero]
  · simp

lemma deg_mosa {n z} (d : (fiber x (Halls k a ha D s)).Deg n (mosa k a ha x D s z)) (j : Fin (s+1)) :
    (fiber x (Rooms k a ha D)).Deg (n - 2*j.val) (z j) := by
  let w (i : Fin (s+1)) := (fiber x (Rooms k a ha D)).part (n - 2*i.val) (z i)
  change w j = z j
  refine congrFun ((mosa k a ha x D s).injective ?_) j
  rw [← d.eq,mosa_sum,mosa_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => (DG.Hom.part_apply ..).symm

/-- Top coefficient. -/
def comb : (fiber x (Halls k a ha D s)).Hom (fiber x (Rooms k a ha D)) (-(2*s)) where
  toAddMonoidHom :=
    AddMonoidHom.mk' (fun z => (mosa k a ha x D s).symm z (Fin.last s)) fun _ _ => by
      rw [map_add]; rfl
  map_deg _ z d := deg_mosa k a ha x D s ((mosa k a ha x D s).apply_symm_apply z |>.symm ▸ d) (Fin.last s)
  d_map _ := by rw [DG.d_H,DG.d_H,map_zero,tw_zero]

lemma comb_mosa (z) :
    comb k a ha x D s (mosa k a ha x D s z) = z (Fin.last s) :=
  congrFun ((mosa k a ha x D s).symm_apply_apply z) _

lemma comb_lane (z) : comb k a ha x D s (lane k a ha x D s s z) = z := by
  change comb k a ha x D s (lane k a ha x D (Fin.last s).val s z) = _
  rw [← mosa_single,comb_mosa,Pi.single_eq_same]

lemma comb_low (j : Fin (s+1)) (h : j ≠ Fin.last s) (z) :
    comb k a ha x D s (lane k a ha x D j.val s z) = 0 := by
  rw [← mosa_single,comb_mosa,Pi.single_eq_of_ne h.symm]

lemma comb_run {E : Dia (Door R)} {n : ℤ} (f : D.Hom E n) (z) :
    run x (rooms k a ha) f (comb k a ha x E s z) =
      comb k a ha x D s (run x (halls k a ha s) f z) := by
  obtain ⟨w,rfl⟩ := (mosa k a ha x E s).surjective z
  rw [comb_mosa,mosa_sum,map_sum]
  simp only [lane_run]
  exact (comb_mosa k a ha x D s (fun i => run x (rooms k a ha) f (w i))).symm

abbrev loft := up s ⋙ rooms k a ha
abbrev Loft := D.map (loft k a ha s)

/-- Desuspend. -/
def swing : (fiber x (Loft k a ha D s)).Hom (fiber x (Rooms k a ha D)) (-(2*s)) :=
  (comb k a ha x D s).composeRight (reach x D (fall k a ha s))

lemma swing_eq (z) :
    swing k a ha x D s z = comb k a ha x D s (reach x D (fall k a ha s) z) := rfl

lemma swing_run {E : Dia (Door R)} {n : ℤ} (f : D.Hom E n) (z) :
    run x (rooms k a ha) f (swing k a ha x E s z) =
      swing k a ha x D s (run x (loft k a ha s) f z) := by
  rw [swing_eq,swing_eq,comb_run,run_reach]

lemma swing_cell (v : Door R) :
    swing k a ha x (of v) s (shine a ha x (view k ((up s).obj v)).P.line (s+i)) =
      shine a ha x (view k v).P.line i := by
  rw [swing_eq]
  refine Eq.trans ?_ (comb_lane k a ha x (of v) s _)
  refine congrArg _ ?_
  refine (shine_pull a ha x ((view k v).top s).line _ _ (drops k a ha s v).iso _).trans ?_
  rw [lane_cell]
  exact shine_bank ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang
