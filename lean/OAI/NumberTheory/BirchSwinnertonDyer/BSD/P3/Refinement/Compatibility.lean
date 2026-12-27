module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Tight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-! # Consequences of broadcast extension -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open _root_.CategoryTheory CategoryTheory P2 SharedCat Track

public section
noncomputable section

attribute [local instance 2000] Preorder.smallCategory

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
  (M : Refinement R z c p)
  {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  (n : ℕ)
  (B : AxBlock (Axis z) I)

local notation "X" k:max => (R.framem (c.val ^ k))
local notation "Y" k:max => (M.fplus k)

theorem controls : Determining (M.agreeTxn n B) where
  rigid := ((Y n).frame_min B).mono_Γ ((Y n).isSheaf B)
  high d := ⟨_,(Tight.of_cap R.ref d).le⟩
  ext h := Sat.ext_Γ_high ((Y n).isSheaf B) ((Y n).isSheaf B) (by simp [h])

open Filter in
theorem up_high {I A T : Type} [Finite I]
    [AddCommGroup A] [PartialOrder A] [IsDirectedOrder A]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    (r : RayData I A T) {u : T → Prop} (h : ∀ᶠ d in r.high, u d) (d) :
    ∃ e ≥ d, u e := by
  obtain ⟨w,he,hw⟩ := ((r.eventually_high.mp h d ⟨fun _ => ⟨Set.univ,Set.univ_nonempty⟩⟩).and (eventually_ge_atTop 0)).exists
  exact ⟨_, le_add_of_nonneg_right (map_nonneg _ hw), he⟩

private def batch : Set (Pt ((Y n).mat B)) :=
  (M.agreeTxn n B).pt '' {x | Concentrated ((X n).mat B.ord) x.deg}

private theorem sample (d : Twist I Pole Seam) {e}
    (fee : ordTw (RefinedPole p) d = e) :
    Sample (M.batch n B) e := by
  apply sample_image (S := M.agreeTxn n B) (M.controls n B).high fee
  intro x
  have a := (atlas Pole).wide_high (I := I) (S := Seam)
  let r := (atlas Pole).rays I Seam
  obtain ⟨y,h,hy,k⟩ := up_high r (a.and ((r.high_shift d).eventually a)) x
  have span u (w : Twist.Wide u) : Vec.Spanned ((Γ ((X n).mat B.ord)).obj u) :=
    (Obj.spanned_iff _).mpr ⟨_, ⟨((X n).wideIso B.ord w).symm⟩⟩
  have c := (X n).conc B.ord hy
  exact ⟨y,h,c,(span y hy).mono (fun _ _ => c), span _ k⟩


variable {B n}
  {C : AxBlock (Axis z) J}
  {D : AxBlock (Axis z) K}
  {x : ℝ} {d : Pole}

abbrev Ext (f : R.OSat x d) {i : I}
    (u : Sat ((Y n).mat B) ((Y n).mat B) (.unary i (ordinary _ d))) :=
  (M.agreeTxn n B).Rel (M.agreeTxn n B) (R.fan f (c.val^n) B.ord i) u

theorem ext_laws {i : I} (hi : (B.k i).val = x)
    {g : ∀ {d}, R.OSat x d →
      Sat ((Y n).mat B) ((Y n).mat B) (.unary i (ordinary _ d))}
    (k : ∀ {d} (f : R.OSat x d), M.Ext f (g f)) :
    Sat.Transfer.Laws (τ := fun d => Twist.unary i (ordinary _ d)) g :=
  (M.controls n B).transfer (fun _ => ordTw_unary ..) (R.fan_laws _ hi) k

variable {f : R.OSat x d}

theorem ext_red {m n} (le : m ≤ n) {i} (hi : (B.k i).val = x)
    {u v} (h : M.Ext (n := n) (B := B) (i := i) f u)
    (k : M.Ext (n := m) (B := B) (i := i) f v) :
    (M.redTxn le B).Rel (M.redTxn le B) u v := by
  refine rel_sample _ (M.controls m B).rigid rfl (M.sample n B _ (ordTw_unary ..)) ?_
  rintro _ ⟨q,_,rfl⟩
  rw [match_pt _ (ordTw_unary ..) h,agreeTxn_red,agreeTxn_red,match_pt _ (ordTw_unary ..) k]
  exact (M.agreeTxn m B).pt_mono ((R.fan_red f (pow_dvd_pow _ le) hi).pt q)

theorem ext_grow (a : I ↪ J) (s : B.Sub a C) {i} (hi : (B.k i).val = x)
    {u v} (h : M.Ext (n := n) (B := B) (i := i) f u)
    (k : M.Ext (n := n) (B := C) (i := a i) f v) :
    ((Y n).grow a s).Rel ((Y n).grow a s) u v := by
  refine rel_sample _ (M.controls n C).rigid
    (Twist.extend_unary ..) (M.sample n B _ (ordTw_unary ..)) ?_
  rintro _ ⟨q,_,rfl⟩
  rw [match_pt _ (ordTw_unary ..) h,← agree_grow,← agree_grow,match_pt _ (ordTw_unary ..) k]
  exact (M.agreeTxn n C).pt_mono ((R.fan_grow f _ a s.ord hi).pt q)

theorem ext_commute {y d'} {g : R.OSat y d'} {i j}
    (hi : (B.k i).val = x) (hj : (B.k j).val = y) (ne : i ≠ j)
    {u v} (h : M.Ext (n := n) (B := B) (i := i) f u)
    (k : M.Ext (n := n) (B := B) (i := j) g v) :
    u.Commutes v :=
  (M.controls n B).commute h k (R.fan_commute f g _ hi hj ne)

variable (a : I ↪ K) (b : J ↪ K) (s : B.Sub a D) (t : C.Sub b D)
  (hd : Disjoint B.s C.s)

theorem ext_right {i} (hi : (B.k i).val = x)
    {u v} (h : M.Ext (n := n) (B := B) (i := i) f u)
    (k : M.Ext (n := n) (B := D) (i := a i) f v)
    {d'} (w : Concentrated ((Y n).mat C) d') :
    (((Y n).stack a b s t hd).right w).Rel (((Y n).stack a b s t hd).right w) u v := by
  refine stack_sample _ (M.controls n D).rigid
    (Twist.extend_unary ..)
    (M.sample n B _ (ordTw_unary ..)) (M.sample n C 0 (map_zero _)) ?_ w
  rintro _ ⟨q,_,rfl⟩ _ ⟨r,cr,rfl⟩
  rw [match_pt _ (ordTw_unary ..) h, ← agree_stack, ← agree_stack, match_pt _ (ordTw_unary ..) k]
  apply (M.agreeTxn n D).pt_mono
  apply stack_match _ q r cr
  exact R.fan_stack_right f _ a b s.ord t.ord (AxBlock.disjoint_ord hd) hi _

theorem ext_left {i} (hi : (C.k i).val = x)
    {u v} (h : M.Ext (n := n) (B := C) (i := i) f u)
    (k : M.Ext (n := n) (B := D) (i := b i) f v)
    {d'} (w : Concentrated ((Y n).mat B) d') :
    (((Y n).stack a b s t hd).left w).Rel (((Y n).stack a b s t hd).left w) u v := by
  refine stack_sample ((Y n).stack a b s t hd).flip (M.controls n D).rigid
    (Twist.extend_unary ..)
    (M.sample n C _ (ordTw_unary ..)) (M.sample n B 0 (map_zero _)) ?_ w
  rintro _ ⟨q,_,rfl⟩ _ ⟨r,cr,rfl⟩
  rw [Stack.pt_flip, Stack.pt_flip,
    match_pt _ (ordTw_unary ..) h, ← agree_stack, ← agree_stack, match_pt _ (ordTw_unary ..) k]
  apply (M.agreeTxn n D).pt_mono
  let S := (X n).stack a b s.ord t.ord (AxBlock.disjoint_ord hd)
  rw [← S.pt_flip, ← S.pt_flip]
  apply stack_match S.flip q r cr
  exact R.fan_stack_left f _ a b s.ord t.ord (AxBlock.disjoint_ord hd) hi _

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
