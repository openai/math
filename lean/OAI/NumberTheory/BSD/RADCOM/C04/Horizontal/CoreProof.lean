module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Kit
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Send
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PatchFactor
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame

open Sheet Filter Budget Mold LitMult

variable (W : Coh) [W.Coords] {E : Curve}
variable {A B : HMat ℕ} {s : Finset ℕ}
variable {p : Nat.Primes} {h : ℝ}

-- abbreviate the finite-level action matrix
private abbrev matrix (A B : HMat ℕ) (m : LitMult E) :=
  mat E A B (HFrame.mul m)

private lemma low_of_bound {X Y : Mold} {M : X.Mat Y} {c : ℝ} {v : Abs (some p)}
    (g : ∀ᶠ D in divFilter, ∀ i j, v.abs (M D i j) ≤ Real.exp (c * D^2)) :
    Low v c (entries M) := by
  intro ε he
  filter_upwards [g] with D gd
  rintro _ ⟨i, j, rfl⟩
  refine (gd i j).trans (Real.exp_le_exp.mpr ?_)
  rw [dsq, mul_comm c]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (sq_nonneg _)

variable [FrameAPI]
variable {ι : Type} [Fintype ι] {d : HMat ℕ} {m : LitMult E}
  {c : ι → HMat ℕ} {t : ι → LitMult E}

private lemma approximate {v : Abs (some p)} (hp : E.Good p)
    (ha : A.PD s) (hd : (A-d).PD s) (hc : ∀ i, (A-c i).PD s)
    (hm : Runs E (A-d) A (HFrame.mul m)) (ht : ∀ i, Runs E (A-c i) A (HFrame.mul (t i)))
    (hv : ImgLEAt v h A d m c t) :
    ∃ C : ∀ i, (sh E (A-d)).Mat (sh E (A-c i)), (∀ i, Low v 0 (entries (C i))) ∧
      Low v (-h) (entries (matrix (A-d) A m - ∑ i, matrix (A-c i) A (t i) ⊚ₘ C i)) := by
  let f D := (fr E (A-d) D).sec
  let Q D j (g : ι → E.world.Fn) :=
    (∀ i, (E.dLine D (A-c i)).Small v (g i)) ∧
    (E.dLine D A).LE v (m D * f D j - ∑ i, t i D * g i) (Real.exp (-h * D^2))
  let g D j := Classical.epsilon (Q D j)
  have hg : ∀ᶠ D in divFilter, ∀ j, Q D j (g D j) := by
    filter_upwards [hv, frame_for E hd, frame_loss_good E hd hp v] with D hv fd ld j
    exact Classical.epsilon_spec (p := Q D j) (hv (f D j) ⟨fd.sec_mem j, ld.sec j⟩)
  let C (i) : (sh E (A-d)).Mat (sh E (A-c i)) := fun D =>
    Matrix.of fun k j => (fr E (A-c i) D).coord (g D j i) k
  refine ⟨C, fun i => low_of_bound ?_, low_of_bound ?_⟩
  · filter_upwards [hg, frame_loss_good E (hc i) hp v] with D hg l k j
    have hs := (hg j).1 i
    exact (l.coord hs.1 hs.2 k).trans (by simp)
  · filter_upwards [hg, frame_for E hd, eventually_all.mpr (fun i => frame_for E (hc i)),
      hm, eventually_all.mpr ht, frame_loss_good E ha hp v] with D hg fd fc hm ht l k j
    have hs := (hg j).1
    have he := (hg j).2
    have hmem : m D * f D j - ∑ i, t i D * g D j i ∈ (E.dLine D A).sects :=
      Submodule.sub_mem _ (hm _ (fd.sec_mem j))
        (Submodule.sum_mem _ (fun i _ => ht i _ (hs i).1))
    have hcomp (i) :
        (matrix (A-c i) A (t i) ⊚ₘ C i) D k j = (fr E A D).coord (t i D * g D j i) k :=
      congrFun ((fc i).mat_mulVec_coord (fr E A D) (HFrame.mul (t i) D) (hs i).1) k
    have hs := l.coord hmem he k
    rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, one_mul] at hs
    rw [Pi.sub_apply, Finset.sum_apply, Matrix.sub_apply, Matrix.sum_apply]
    simp_rw [hcomp]
    exact hs

variable [Kit]

private lemma loc (S : Zone p) (ha : A.PD s) (hb : B.PD s) (hm : Adm (B-A) m) :
    (matrix A B m).Local S 0 := by
  refine ⟨(valid_mul ha hb hm).ok.toGood, fun v _ => ?_⟩
  obtain ⟨x, h⟩ := hm
  have i := (Kit.mul ha hb h).2
  simpa [Bill.atRP_apply] using i.pays.low i.based v

variable [Curve.WidthRank]

private lemma special (p : Nat.Primes) (hh : 0 ≤ h)
    (ha : A.PD s) (hb : B.PD s) (hm : Adm (B-A) m) :
    (W.place p).Specializes h (W.horiz E A) (W.horiz E B) (W.act E A B m) (W.actAt E p h A B m) ∧
    ∀ S : Zone p, W.part S ((W.place p).red h (W.horiz E B)) (W.actAt E p h A B m).im =
      ((W.place p).redArr h (e W E B)).map (W.patch S h 0 (matrix A B m)).im := by
  have z := (valid_mul ha hb hm).ok
  have l := loc (⊤ : Zone p) ha hb hm
  have spec := W.specializes_patch_zero hh z l
  have a := g_iso W E ha
  have b := g_iso W E hb
  have sa := (W.place p).specializes_arr hh a.left a.right (e_on W E ha)
  have sb := (W.place p).specializes_arr hh b.left b.right (e_on W E hb)
  have iso := (W.place p).iso_redArr h (e_iso W E ha)
  have he := W.extended p
  have inv := sa.inv he a.iso iso
  have sp : (W.place p).Specializes h (W.horiz E A) (W.horiz E B) (W.act E A B m)
      ((W.place p).redArr h (e W E B) ⊚ W.patch (⊤ : Zone p) h 0 (matrix A B m) ⊚
        ((W.place p).redArr h (e W E A)).inv) := by
    rw [Coh.act, send]
    exact sb.comp (spec.comp inv he) he
  refine ⟨sp.specializable.specializes, fun S => ?_⟩
  rw [Coh.actAt, sp.shadow, Arr.im_comp, iso.inv.epi.im_comp,
    W.part_map S ((W.place p).local_red hh _) ((W.place p).local_red hh _) sb.on',
    W.patch_specializes_zero S z l spec, Arr.im_comp]
  · rfl
  · exact inv.on'.tgt.trans spec.on'.src.symm

private lemma imageAt {S : Zone p} (hp : E.Good p) (hh : 0 ≤ h)
    (ha : A.PD s) (hd : (A-d).PD s) (hc : ∀ i, (A-c i).PD s)
    (hm : Adm d m) (ht : ∀ i, Adm (c i) (t i))
    (hv : ∀ v ∈ S, ImgLEAt v h A d m c t) :
    W.part S ((W.place p).red h (W.horiz E A)) (W.actAt E p h (A-d) A m).im ≤
      Finset.univ.sup fun i => (W.actAt E p h (A-c i) A (t i)).im := by
  have hm : Adm (A-(A-d)) m := by rwa [sub_sub_cancel]
  have ht (i) : Adm (A-(A-c i)) (t i) := by rw [sub_sub_cancel]; exact ht i
  have hraw : (W.patch S h 0 (matrix (A-d) A m)).im ≤
      Finset.univ.sup fun i => (W.patch S h 0 (matrix (A-c i) A (t i))).im := by
    refine W.patch_im_le_sup hh (loc S hd ha hm) (fun i _ => loc S (hc i) ha (ht i)) ?_
    intro v hs
    obtain ⟨C, lo, err⟩ := approximate hp ha hd hc (valid_mul hd ha hm).run
      (fun i => (valid_mul (hc i) ha (ht i)).run) (hv v hs)
    rw [zero_sub]
    exact ⟨C, fun i _ => lo i, err⟩
  rw [(special W p hh hd ha hm).2]
  refine (Arr.map_mono _ hraw).trans ?_
  rw [Arr.map_finset_sup]
  refine Finset.sup_mono_fun (fun i _ => ?_)
  rw [← (special W p hh (hc i) ha (ht i)).2]
  exact W.part_le S ((W.place p).local_red hh _) _

end OAI.NumberTheory.BSD.RADCOM.HFrame

namespace OAI.NumberTheory.BSD.RADCOM.HFrame

private lemma act (W : Coh) [W.Coords] (E : Curve) (A B m) :
    W.act E A B m = W.hsend E A B (mul m) := rfl

public theorem horizontalAPI [FrameAPI] [Kit] [BandBasis] [Curve.WidthRank] :
    Coh.HorizontalAPI where
  neutral_horiz := fun W _ E => neutral_horiz W E
  r_horiz := fun W _ E => r_horiz W E
  colors_horiz := fun W _ E => colors W E
  horiz_zero := fun W _ E => horiz_zero W E
  horiz_axis := fun W _ E i => horiz_axis W E i
  horiz_add := fun W _ E => horiz_add W E
  act_congr := by
    intro W _ E s A B m n ha hb hm h
    rw [act, act]
    apply (valid_mul ha hb hm).send_congr W
    filter_upwards [h] with D h v _
    change m D * v = n D * v
    rw [h]
  act_one := by
    intro W _ E s A ha
    have h : mul (1 : LitMult E) = fun _ => LinearMap.id :=
      funext fun _ => LinearMap.ext (fun _ => one_mul _)
    rw [act, h, send_id W E ha]
  act_add := by
    intro W _ E s A B m n ha hb hm hn
    have h : mul (m+n) = mul m + mul n :=
      funext fun _ => LinearMap.ext (fun _ => add_mul ..)
    rw [act, act, act, h]
    exact (valid_mul ha hb hm).send_add W (valid_mul ha hb hn)
  act_smul := by
    intro W _ E x s A B m ha hb hm
    have h : mul (x • m) = x • mul m :=
      funext fun D => LinearMap.ext (fun a => smul_mul_assoc x (m D) a)
    rw [act, act, h]
    exact (valid_mul ha hb hm).send_smul W x
  act_comp := by
    intro W _ E s A B C m n ha hb hc hm hn
    have h : mul (n*m) = comp (mul n) (mul m) :=
      funext fun _ => LinearMap.ext (fun _ => mul_assoc ..)
    rw [act, act, act, h]
    exact (valid_mul hb hc hn).send_comp W (valid_mul ha hb hm)
  act_tensor := by
    intro W _ E s t A B C D m n ha hb hc hd h hm hn
    have hk : LitMult.Adm (B+D-(A+C)) (m*n) := by
      rw [add_sub_add_comm]
      exact hm.mul hn
    exact (valid_mul (ha.add_union hc) (hb.add_union hd) hk).send_tensor W
      (valid_mul ha hb hm) (valid_mul hc hd hn) ha hc h hb hd h
      (.of_forall (fun _ _ _ _ _ => mul_mul_mul_comm ..))
  integral_act := by
    intro W _ E s A B c m ha hb hm
    exact (valid_mul ha hb hm.adm).integral W (Kit.mul ha hb hm).2
  spec_act := by
    intro W _ E p h s A B m hh ha hb hm
    exact (special W p hh ha hb hm).1
  act_image_le := by
    intro W _ E ι _ s A d e m t ha hd he hm ht h
    exact send_image_le W (valid_mul' ha hd hm) (fun i => valid_mul' ha (he i) (ht i))
      (range_sup hd he h)
  actAt_image_le := by
    intro W _ E ι _ p h S s A d e m t
    exact imageAt W
  ob_horiz := by
    intro W V _ _ F _ E s A
    exact ob_horiz E F
  arr_act := by
    intro W V _ _ F _ E s A B m ha hb hm
    exact (valid_mul ha hb hm).arr_send F

end OAI.NumberTheory.BSD.RADCOM.HFrame
