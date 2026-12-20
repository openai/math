module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Biexact

/-!
# Linearity, tensor exactness and tags in a rank ultraproduct
-/

public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

variable {K : Type*} [Field K]

theorem Fits.center (hx : Fits U X) (z : ∀ i, (C i).Center) :
    FitsArr U (fun i => (z i).app (X i)) :=
  .of_on hx hx (.of_forall fun _ => Center.on ..)

theorem Fits.sca [∀ i, (C i).Linear K] (hx : Fits U X) (a : K) :
    FitsArr U (fun i => (X i).sca a) :=
  hx.center (fun i => (C i).scalar K a)

theorem FitsArr.smul [∀ i, (C i).Linear K] (hf : FitsArr U f) (a : K) :
    FitsArr U (fun i => a • f i) :=
  (hf.tgt.sca a).comp hf

section
variable [∀ i, (C i).Tensor] [∀ i, (C i).Tag]

theorem Fits.tag (hx : Fits U X) (r : ℝ) : Fits U (fun i => (X i).tag r) :=
  hx.of_le (.of_forall fun i => by
    have h := ((X i).iso_enter r).rk_eq
    rw [Ob.src_enter, Ob.tgt_enter] at h
    exact h.ge)

theorem Fits.enter (hx : Fits U X) (r : ℝ) : FitsArr U (fun i => (X i).enter r) :=
  .of_on hx (hx.tag r) (.of_forall fun _ => Ob.enter_on ..)

end

variable [Small.{1} ι] [UPTheory]

private def centerApp (z : ∀ i, (C i).Center) (x : (UP U C).Ob) : (UP U C).Arr :=
  arr U (fun i => (z i).app (rep x i))

private theorem centerApp_on (z : ∀ i, (C i).Center) (x : (UP U C).Ob) :
    centerApp z x :ₒ x ⟶ x := by
  simpa only [ob_rep, centerApp] using arr_on (U := U) (.of_forall fun i => (z i).on (rep x i))

private theorem centerApp_eq (z : ∀ i, (C i).Center) (hx : Fits U X) :
    centerApp z (ob U X) = arr U (fun i => (z i).app (X i)) :=
  arr_congr ((rep_ob hx).mono fun _ => congrArg _)

variable [∀ i, (C i).Reg]
variable (U C)

private def centerVal (z : ∀ i, (C i).Center) : (UP U C).Center where
  app := centerApp z
  on := centerApp_on z
  natural a := by
    let I := (UP U C).idMap
    refine natural_extend I I (centerApp z) (centerApp_on z) ?_ a
    intro f hf
    change arr U f ⊚ _ = _ ⊚ arr U f
    rw [src_arr, tgt_arr, centerApp_eq z hf.src, centerApp_eq z hf.tgt,
      ← arr_comp hf (hf.src.center z), ← arr_comp (hf.tgt.center z) hf]
    exact arr_congr (.of_forall fun _ => Center.natural ..)
  stable x a ha := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨A, hA, rfl⟩ := cut_lift_on hx ha
    have ht := hx.cut (.of_forall hA)
    rw [centerApp_eq z hx, ← cut_map (hx.center z) ht]
    exact cut_mono ht (.of_forall fun i => (z i).stable _ _ (hA i))

/-- Map on centers. -/
def center : (∀ i, (C i).Center) →+* (UP U C).Center where
  toFun := centerVal U C
  map_one' := Center.ext fun x => by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    exact (centerApp_eq 1 hx).trans (arr_id hx)
  map_mul' z w := Center.ext fun x => by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    change centerApp (z*w) _ = centerApp z _ ⊚ centerApp w _
    rw [centerApp_eq _ hx, centerApp_eq z hx, centerApp_eq w hx]
    exact arr_comp (hx.center z) (hx.center w)
  map_zero' := Center.ext fun x => by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    exact (centerApp_eq 0 hx).trans (arr_zero hx hx)
  map_add' z w := Center.ext fun x => by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    change centerApp (z+w) _ = centerApp z _ + centerApp w _
    rw [centerApp_eq _ hx, centerApp_eq z hx, centerApp_eq w hx]
    exact arr_add (hx.center z) (hx.center w)

variable {U C}

theorem arr_center (hx : Fits U X) (z : ∀ i, (C i).Center) :
    arr U (fun i => (z i).app (X i)) = (center U C z).app (ob U X) :=
  (centerApp_eq z hx).symm

theorem center_congr {z w : ∀ i, (C i).Center}
    (h : ∀ᶠ i in (U : Filter ι), z i = w i) :
    center U C z = center U C w := by
  refine Center.ext fun x => ?_
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  rw [← arr_center hx, ← arr_center hx]
  exact arr_congr (h.mono fun i hi => by rw [hi])

section
variable [∀ i, (C i).Linear K]

instance : (UP U C).Linear K :=
  Linear.ofScalar ((center U C).comp (RingHom.pi (fun i => (C i).scalar K)))

theorem arr_sca (hx : Fits U X) (a : K) :
    arr U (fun i => (X i).sca a) = (ob U X).sca a :=
  arr_center hx (fun i => (C i).scalar K a)

theorem arr_smul (hf : FitsArr U f) (a : K) :
    arr U (fun i => a • f i) = a • arr U f := by
  change _ = (arr U f).tgt.sca a ⊚ arr U f
  rw [tgt_arr, ← arr_sca hf.tgt]
  exact arr_comp (hf.tgt.sca a) hf

end

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]

instance [∀ i, (C i).Linear K] [∀ i, (C i).Compatible K] :
    (UP U C).Compatible K where
  tensor x y a := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨Y, hy, rfl⟩ := ob_lift y
    rw [← ob_mul hx hy, ← arr_sca (hx.mul hy), ← arr_sca hx, ← arr_id hy,
      ← arr_mul (hx.sca a) hy.id]
    exact arr_congr (.of_forall fun _ => Compatible.tensor ..)

instance : (UP U C).Biexact :=
  biexact_of_len_mul tensor_length

variable [∀ i, (C i).Tag]

@[instance_reducible, instance] def instTag : (UP U C).Tag where
  tagged x r := ob U (fun i => (rep x i).tag r)
  enter x r := arr U (fun i => (rep x i).enter r)
  enter_on x r := by
    simpa only [ob_rep] using arr_on (U := U)
      (.of_forall fun i => (rep x i).enter_on r)
  enter_iso x r :=
    arr_iso ((fits_rep x).enter r) (.of_forall fun _ => Ob.iso_enter ..)
  apart x y _ _ h := ob_apart ((fits_rep x).tag _) ((fits_rep y).tag _)
    (.of_forall fun _ => Ob.tag_apart _ _ h)

theorem ob_tag (hx : Fits U X) (r : ℝ) :
    ob U (fun i => (X i).tag r) = (ob U X).tag r := by
  symm
  apply ob_congr
  exact (rep_ob hx).mono fun i hi => by rw [hi]

theorem arr_enter (hx : Fits U X) (r : ℝ) :
    arr U (fun i => (X i).enter r) = (ob U X).enter r := by
  symm
  apply arr_congr
  exact (rep_ob hx).mono fun i hi => by rw [hi]

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
