module

public import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Comparison
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Pan
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Dense
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist

/-! # Returning masks

Take a return from saturation with suitable parameters fixed.
Pass mesh masks to the limit and return them. Because of preservation
of spectator tests we can still compare with every finite mesh,
at *arbitrary* cut parameters. This gives exact pressure equality
at arbitrary clear targets.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}
open Filter Topology
variable [W.Core]

/-- Exact pressure masks at a single center. -/
public structure Ideal (L : Weaver W G) (T : Kernel W G)
    (d : ℝ → ℝ → W.G.Cut) : Prop where
  clear (l r) : W.Clear T.obj (d l r)
  anti {l r l' r'} : Set.Ico l' r' ⊆ Set.Ico l r → d l r ≤ d l' r'
  trial {I J : Type} [Finite I] [Fintype J]
      (p : Portions J) (v : Venue L I) (hx : W.Neutral v.X)
      {M} {C : J → W.G.Cut} (hm : W.Clear v.obj M)
      (hc : ∀ j, W.Clear v.obj (C j)) :
    p.trial v T d M C = p.target v M C T.width 1

variable {R : Rotor W G} {T : Kernel W G} {U : Ultrafilter ℕ}

private structure Fixed (L : Weaver W G) (a : ∀ n, Reel R T n)
    (F : Coh.Strong W W) : Prop where
  center : F.c.ob T.obj = T.obj
  tape (d w) : F.c.ob (L.tape d w).obj = (L.tape d w).obj
  diag (d w P) : F.g.cut (T.diag (L.tape d w) P) = T.diag (L.tape d w) P
  mask (n l r) : F.g.cut ((a n).mask l r) = (a n).mask l r

private lemma near_fixed (L : Weaver W G) (a : ∀ n, Reel R T n) :
    ∀ᶠ F in W.near, Fixed L a F := by
  have tape : ∀ᶠ F in W.near, ∀ d w, F.c.ob (L.tape d w).obj = (L.tape d w).obj :=
    W.near_forall fun _ => W.near_forall fun _ => W.near_c_ob _
  have diag : ∀ᶠ F in W.near, ∀ d w P,
      F.g.cut (T.diag (L.tape d w) P) = T.diag (L.tape d w) P :=
    W.near_forall fun _ => W.near_forall fun _ => W.near_forall fun _ => W.near_g_cut _
  have mask : ∀ᶠ F in W.near, ∀ n l r,
      F.g.cut ((a n).mask l r) = (a n).mask l r :=
    W.near_forall fun _ => W.near_forall fun _ => W.near_forall fun _ => W.near_g_cut _
  filter_upwards [W.near_c_ob T.obj, tape, diag, mask]
  exact fun _ => Fixed.mk

variable [Finite I]
variable {a : ∀ n, Reel R T n} {F : Coh.Strong W W}

private lemma Fixed.center_gen (h : Fixed L a F) :
    F.g.ob (W.η.ob T.obj) = W.η.ob T.obj := by
  rw [← F.eta_ob, h.center]

private lemma Fixed.cloth (h : Fixed L a F) (c : L.Cloth I) :
    F.g.ob (W.η.ob c.obj) = W.η.ob c.obj := by
  rw [← F.eta_ob]
  congr 1
  unfold Weaver.Cloth.obj Weaver.batch
  exact Finset.ten_induction (fun X => F.c.ob X = X)
    (fun X Y hx hy => by rwₒ [F.c.ob_mul, hx, hy]) F.c.ob_one (fun _ _ => h.tape ..)

private lemma Fixed.full (h : Fixed L a F) (c : L.Cloth I) :
    F.g.cut c.full = c.full := by
  unfold Weaver.Cloth.full
  rw [F.g.cut_fullT, h.cloth]

private lemma Fixed.incident [L.Ready] [C08.AlgebraTheory]
    (h : Fixed L a F) (c : L.Cloth I) (P) :
    F.g.cut (c.incident T P) = c.incident T P := by
  rw [c.incident_meets, map_meets_finite F.g.cut]
  · rw [F.g.cut_mul, F.g.cut_fullT, h.center_gen, h.full]
    congr 1
    funext i
    rw [F.g.cut_mul, h.full]
    unfold Weaver.Cloth.slot
    rw [h.diag]
  · intro i Z hz
    apply F.g.cut_infT (show Z ≤ host (T.obj * c.obj) from hz.trans_eq (host_mul ..).symm)
    rw [c.obj_peel (Weaver.removesSubtype i), ← mul_assoc, gen_mul, full_mul]
    exact mul_le_mul' (((a 0).center.diag (c.basic i)).diag_le _) le_rfl

private lemma fold_inf {κ : Type} [Fintype κ]
    {A : Type*} [ConditionallyCompleteLattice A] [OrderBot A] (x : A) (f : κ → A) :
    Finset.univ.fold min x f = meets x f := by
  apply eq_of_forall_le_iff
  intro y
  have h (s : Finset κ) : y ≤ s.fold min x f ↔ y ≤ x ∧ ∀ i ∈ s, y ≤ f i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih => simp [ih, and_left_comm]
  simp [h, le_meets_iff]

private lemma spect_trial (v : Venue L I) {k} (e : Fin k ≃ J)
    (T : Kernel W G) (K : J → W.G.Cut) (M : W.G.Cut) (C : J → W.G.Cut) :
    spectCut (W.η.ob T.obj) (W.η.ob v.c.obj) (v.c.incident T v.p) (K ∘ e)
        (W.η.ob v.X) M (C ∘ e) =
      v.play T K M C := by
  unfold spectCut Venue.play Weaver.trialCut Coh.cyl
  rw [fold_inf, gen_mul]
  exact meets_comp_surjective _ (fun j => (W.η.ob T.obj).cross
    (W.η.ob v.c.obj * W.η.ob v.X) (K j) (C j)) e.surjective

variable [L.Ready] [Fintype J] [W.Scaled] [W.Trimmed] [W.Dense]
variable [R.Law] [R.HasTapes]
variable [C08.AlgebraTheory] [C08.RectangleTheory] [C08.StarTheory.{0}]
variable [SoftHard.Service.{0}]

private theorem test (hL : L.Normal R) (a : ∀ n, Reel R T n)
    (p : Portions J) (v : Venue L I) {k} (e : Fin k ≃ J) (n m : ℕ) :
    SpectBound (W.η.ob T.obj) (W.η.ob v.c.obj) (v.c.incident T v.p)
      (p.select (a n).mask ∘ e) (p.select (a m).mask ∘ e)
      ((p.err T.width n + p.err T.width m) * W.r v.c.obj) := by
  refine W.spectBound_of_bundle ((v.c.incident_le ..).trans_eq (full_mul ..).symm)
    (fun _ => ((a n).clear_mask ..).reg.le)
    (fun _ => ((a m).clear_mask ..).reg.le) ?_
  intro X hX M Z
  obtain ⟨C, rfl⟩ : ∃ C, Z = C ∘ e := ⟨Z ∘ e.symm, by ext; simp⟩
  intro hM hC
  let w := { v with X := X }
  have eq : (W.η.ob v.c.obj * W.η.ob X).full = host w.obj := by
    rw [← gen_mul]; rfl
  rw [eq] at hM hC
  have hc (j) : C j ≤ host w.obj := by simpa using hC (e.symm j)
  rw [show (W.η.ob X).rk = W.r X from rfl, mul_assoc, ← W.r_mul]
  have h := p.mesh_compare w (a n) (a m) hL hX hM hc
  unfold Portions.trial at h
  rw [← spect_trial w e, ← spect_trial w e] at h
  exact h

private theorem returned_compare (hL : L.Normal R) (a : ∀ n, Reel R T n)
    [FreeUl U] (P : Coh.Pan W U) (f : Fixed L a P.ret) (d)
    (hd : ∀ l r, P.Rep (W.η.ob T.obj) (fun n => (a n).mask l r) (d l r))
    (p : Portions J) (v : Venue L I)
    {M} (hm : M ≤ host v.obj) {C} (hc : ∀ j, C j ≤ host v.obj) (m : ℕ) :
    |p.trial v T d M C - p.trial v T (a m).mask M C| ≤
      p.err T.width m * W.r v.obj := by
  let e := (Fintype.equivFin J).symm
  have spec : SpectBound (W.η.ob T.obj) (W.η.ob v.c.obj) (v.c.incident T v.p)
      (p.select d ∘ e) (p.select (a m).mask ∘ e)
      (p.err T.width m * W.r v.c.obj) := by
    rw [← f.center_gen, ← f.cloth v.c]
    refine P.spect (k := fun n => p.select (a n).mask ∘ e)
      (k' := fun _ => p.select (a m).mask ∘ e)
      ((a m).center.neutral.bundle) v.c.bundle
      (P.fixed ((v.c.incident_le ..).trans_eq (full_mul ..).symm) (f.incident ..))
      (fun _ => hd ..) (fun _ => P.fixed (((a m).clear_mask ..).reg.le) (f.mask ..))
      ?_ (.of_forall fun n => test hL a p v e n m)
    have t := (p.err_tendsto T.width).mono_left (FreeUl.le_atTop U)
    simpa only [zero_add] using (t.add_const (p.err T.width m)).mul_const (W.r v.c.obj)
  have full : host v.obj = (W.η.ob v.c.obj * W.η.ob v.X).full :=
    congrArg Ob.full (gen_mul _ _)
  have h := spec.bound (W.η.ob v.X) M (C ∘ e)
    (hm.trans_eq full) (fun j => (hc (e j)).trans_eq full)
  rw [spect_trial v e, spect_trial v e] at h
  rw [Venue.obj, W.r_mul, ← mul_assoc]
  exact h

public lemma ideal [W.Monster] [Coh.Pan.Theory]
    (hL : L.Normal R) (a : ∀ n, Reel R T n) : ∃ d, Ideal L T d := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have : FreeUl u := ⟨id, tendsto_id.mono_left (Ultrafilter.of_le _)⟩
  obtain ⟨P, f⟩ := Coh.Pan.Theory.exists_pan W u (near_fixed L a)
  have h (l r) : W.Cheap T.obj u (fun n => (a n).mask l r) := by
    unfold Coh.Cheap
    exact tendsto_const_nhds.congr (fun n => ((a n).clear_mask l r).chargeDist.symm)
  choose d hd cd using fun l r => P.cheap (a 0).center.neutral
    (h l r) (.of_forall fun n => ((a n).clear_mask ..).reg.le)
  refine ⟨d, ?_, ?_, ?_⟩
  · simpa only [f.center] using cd
  · exact fun h' => P.mono (hd ..) (hd ..) (.of_forall fun n => (a n).mask_anti h')
  · intro I J _ _ p v hx M C hm hc
    have t : Tendsto (fun m => p.err T.width m * W.r v.obj) atTop (𝓝 0) := by
      simpa using (p.err_tendsto T.width).mul_const (W.r v.obj)
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    rw [← add_zero (0 : ℝ)]
    apply ge_of_tendsto' (t.add t)
    intro m
    exact (abs_sub_le _ _ _).trans (add_le_add
      (returned_compare hL a P f d hd p v hm.reg.le (fun j => (hc j).reg.le) m)
      (p.clear_compare v (a m) hL hx hm hc))

end OAI.NumberTheory.BSD.RADCOM.C09.Masks
