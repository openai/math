module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tea.Sip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.StudioPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twig.Twig

/-! # Trim sizes and conclusion -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject
namespace BSD.P3.Raw.Tea
open P2 SharedCat P4
variable {C : Context} {b : Cabin C} {D : Sheet C}

section
open Rx
variable {I 𝒞 : Type*} [LinearOrder I] [Fintype I] [Category* 𝒞] [Abelian 𝒞]
variable {X : Sh I (Twist I Pole Seam) 𝒞} {L : LocalLen 𝒞} {c : ℝ} {i j : I}
variable (p : I → Pole) (hp : ∀ k, 0 ≤ (p k).width)

include hp

lemma price (h : Priced X L c) (n : i ≠ j) (w : Spoke)
    (hw : (Twist.rectangle p - Twist.pair i j w.seam).Wide) :
    L.len ((Γ X).obj (Twist.rectangle p - Twist.pair i j w.seam)) *
        ((p i).width * (p j).width) =
      L.len ((Γ X).obj (Twist.rectangle p)) * (ofSeam w.profile).B (p i, p j) := by
  set x := Twist.rectangle p - Twist.pair i j w.seam
  have jmem : j ∈ Finset.univ.erase i := by simp [n.symm]
  let t := (Finset.univ.erase i).erase j
  have rest : ∏ k ∈ t, x.width k = ∏ k ∈ t, mass (p k) := by
    refine Finset.prod_congr rfl (fun k m => ?_)
    simp [t] at m
    simp [x,Twist.width_pair n,m]
  have rr : x.rrStar Finset.univ i =
      ∏ j, x.width j - ∑ j ∈ Finset.univ.erase i, rrEnergy (x.seam.atPair i j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, x.width k := by rw [Twist.rrStar]; congr!
  rw [h.len_rectangle p hp,h.len_of_concentrated (h.frame.concentrated hw),
    h.agrees.rr_star (Finset.mem_univ i) (by
      intro a ha b hb; simp [x,SeamTuple.pair_apply,show a ≠ i from ha.2,show b ≠ i from hb.2]),
    rr, Finset.sum_eq_single_of_mem _ jmem]
  · have e : rrEnergy (-w.seam) = w.profile.energy := Profile.energy_neg _
    have prod (f : I → ℝ) :
        ∏ k, f k = f i * (f j * ∏ k ∈ t, f k) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ _ jmem]
    rw [prod,prod,rest]
    simp [x, Twist.width_pair n,n,n.symm,e,B,predLen,mu,nu]
    rw [show mass w.seam = w.profile.mu by rfl,
      show mass (rev w.seam) = w.profile.nu from w.seam.mass_rev]; ring
  intro k m h
  simp [x,SeamTuple.pair_apply,h,n]

end

variable {a : Spokes} (h : b.Covers D a) (M : FAb)

lemma trim_size (p : Cut b.T) :
    esize (trim h M p) = elen ((Γ (b.X M)).obj (b.rect D - p)) := by
  have : Mono (QSlot.inc (Γ (b.X M)) p (b.rect D)) :=
    (C.R.studio_frame ..).mono_Γ (C.R.studio_isSheaf ..) _
  erw [trim,esize_push_of_mono,seam,esize_imageSubobject]
  exact erk_of_mono (QSlot.inc (Γ (b.X M)) p (b.rect D))

open Rx

structure Ready (D : Sheet C) (i j : ℝ) (w : Spoke) : Prop where
  left : w.mass < D.width i
  right : w.nu < D.width j
  clear : (ofSeam w.profile).Clear (D i,D j)

lemma trim_eq {i j} (hi : i ∈ b.range) (hj : j ∈ b.range)
    (n : i ≠ j) (w : Spoke) (r : Ready D i j w)
    (wd : (b.rect D - twig b i j w).Wide) :
    trim h M (twig b i j w) = D.van M w i j := by
  have fin := D.finite_W M.obj
  refine eq_of_le_of_esize_le (trim_le h M hi hj n w) ?_ (esize_ne_top _ fin)
  rw [← ENNReal.toReal_le_toReal (esize_ne_top _ fin) (esize_ne_top _ fin),
    ← mul_le_mul_iff_of_pos_right (mul_pos (D.width_pos i) (D.width_pos j))]
  refine (Sheet.Clearing.van_size n w (b.block.subset hi) (b.block.subset hj) r.left r.right M r.clear).trans_eq ?_
  rw [show D.charge M.obj = _ from (D.flen_W M.obj).symm, ← elen_iso (h.room.rectSec M),
    trim_size]
  have e := price (fun k => D (b.k k)) (fun k => (D.pos _).le)
    (C.R.studio_priced M.obj b.phys) (fun t => n (b.axis_inj hi hj t)) w wd
  rw [b.k_axis hi, b.k_axis hj] at e
  exact e.symm

include h in
lemma finish (c : hot b D a)
    (r : ∀ i ∈ leaves a, Ready D i a.root (a.spoke i)) :
    D.Presented M a := by
  refine ⟨trigger_image h M c, ?_⟩
  rw [trigger_kernel h M c, Sheet.trims]
  have e (i) (hi : i ∈ leaves a) :
      b.seam a i ∈ b.spokes a ∧ trim h M (b.seam a i) = D.van M (a.spoke i) i a.root := by
    have m : b.seam a i ∈ b.spokes a := List.mem_map_of_mem (Finset.mem_toList.mpr hi)
    obtain ⟨n,u⟩ := Finset.mem_erase.mp hi
    exact ⟨m, trim_eq h M (h.face u) h.root n _ (r i hi) (c.of_mem m)⟩
  refine le_antisymm (iSup₂_le fun p m => ?_) (iSup₂_le fun i hi => ?_)
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    exact le_iSup₂_of_le i (Finset.mem_toList.mp hi) (e _ (Finset.mem_toList.mp hi)).2.le
  · exact le_iSup₂_of_le _ (e i hi).1 (e i hi).2.ge

open Filter

lemma eventually_ready (i j : ℝ) (w : Spoke) :
    ∀ᶠ r in atTop, ∀ D : Sheet C, r ≤ D.width i → r ≤ D.width j → Ready D i j w := by
  obtain ⟨r,g⟩ := eventually_atTop.1
    (eventually_comap.1 ((ofSeam w.profile).eventually_clear w.smooth))
  filter_upwards [eventually_ge_atTop r,eventually_gt_atTop w.mass,eventually_gt_atTop w.nu]
    with s hrs x y D di dj
  exact ⟨x.trans_le di, y.trans_le dj, g _ (hrs.trans (le_min di dj)) _ rfl⟩

theorem broadly (v : Valid C a) : Sheet.Broadly C a := by
  obtain ⟨r,p⟩ := all (C := C) a
  obtain ⟨s,rs,k⟩ := ((eventually_ge_atTop r).and
    ((eventually_all_finset (leaves a)).mpr (fun i _ =>
      eventually_ready (C := C) i a.root (a.spoke i)))).exists
  refine ⟨s,fun D hd M => ?_⟩
  obtain ⟨b,h⟩ := (Cabin.eventually_covers D v).exists
  exact finish h M (p b h.fits D (fun i m => rs.trans (hd i m)))
    (fun i m => k i m D (hd i (Finset.mem_of_mem_erase m)) (hd _ a.root_mem))

end BSD.P3.Raw.Tea

end OAI.NumberTheory.BirchSwinnertonDyer
