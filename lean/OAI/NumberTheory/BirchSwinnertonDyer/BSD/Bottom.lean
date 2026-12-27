module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cut

/-!
# Maps at the bottom degree
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.DG

variable {A : DG} {i : ℤ}

/-- Select cycles representing the bottom cohomology. -/
def GE.injH (a : A.GE i) : A.H.Hom A :=
  A.classMap.desc
    (.mkZero ((A.part i).comp (A.cycles.ι.toAddMonoidHom))
      (fun n x d ↦ by
        change A.Deg n (A.part i x.val)
        rw [(Sub.dg_deg.mp d).part]
        split
        · exact Sub.dg_deg.mp d
        · exact deg_zero ..)
      (fun x ↦ by
        rw [d_cycles,map_zero]
        exact (cycle_coe x).part i))
    A.surjective_classMap
    (fun x e ↦ by
      obtain ⟨y,hy⟩ := (classMap_eq_zero _).mp e
      change A.part i x.val = 0
      rw [← hy,part_d,(a (show i-1 < i by omega)).part,map_zero])

@[simp] theorem GE.injH_cl (a : A.GE i) (x) (hx : A.Cycle x) :
    a.injH (A.cl x hx) = A.part i x := by
  unfold GE.injH cl; rw [Hom.desc_apply]
  rfl

end BSD.Plate.DG

namespace BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X : Land} {A B C : Box X} {i j k : ℤ}

namespace RawLE

theorem mem_tau (a : A.RawLE i) (x y) : y ∈ A.tau i x := by
  rw [tau_eq_top.mpr a]
  trivial

theorem cycle_part (a : A.RawLE i) (x y) : (A.stalk x).Cycle ((A.stalk x).part i y) :=
  DG.cycle_part_of_tau (a.mem_tau x y)

/-- Project to the top cohomology. -/
def projH (a : A.RawLE i) : A.raw A.H :=
  (A.tauProj i).comp ((A.tau i).lift (rid A) a.mem_tau)

theorem closed_projH (a : A.RawLE i) : a.projH.Closed 0 :=
  (A.closed_tauProj i).comp_left ((A.tau i).closed_lift _ a.mem_tau (closed_rid A))

theorem projH_apply (a : A.RawLE i) (x y) :
    a.projH x y = (A.stalk x).cl ((A.stalk x).part i y) (a.cycle_part x y) := rfl

theorem Hmap_projH (a : A.RawLE i) (x y) :
    Hmap (dcl a.projH) x y = A.zeroD_H.classIso x ((A.stalk x).H.part i y) := by
  obtain ⟨y,c,rfl⟩ := (A.stalk x).exists_cl y
  rw [Hmap_dcl_cl a.closed_projH.cyc,DG.part_cl]
  rfl

end RawLE

namespace RawGE

/-- Include the bottom cohomology. -/
def injH (a : A.RawGE i) : A.H.raw A :=
  raw.ofHom (fun x ↦ (a x).injH)
    (H.passes fun _ _ _ h _ ↦ (h.part i).congr fun _ ↦ (DG.GE.injH_cl ..).symm)

theorem closed_injH (a : A.RawGE i) : a.injH.Closed 0 :=
  raw.closed_ofHom ..

theorem injH_cl (a : A.RawGE i) (x y) (c : (A.stalk x).Cycle y) :
    a.injH x ((A.stalk x).cl y c) = (A.stalk x).part i y :=
  DG.GE.injH_cl (a x) y c

theorem Hmap_injH (a : A.RawGE i) (x y) :
    Hmap (dcl a.injH) x (A.zeroD_H.classIso x y) = (A.stalk x).H.part i y := by
  obtain ⟨y,c,rfl⟩ := (A.stalk x).exists_cl y
  rw [A.zeroD_H.classIso_apply,Hmap_dcl_cl a.closed_injH.cyc,DG.part_cl]
  exact DG.cl_congr (a.injH_cl ..)

end RawGE

theorem raw_top_bottom {u : A.raw B} (du : (A.raw B).Deg k u)
    (a : A.RawLE i) (b : B.RawGE j) (e : i+k ≤ j) (x y) :
    (B.stalk x).part j (u x ((A.stalk x).part i y)) = u x y := by
  rcases e.eq_or_lt with rfl|h
  · induction y using DG.induction with
    | add _ _ p q => rw [map_add,map_add,map_add,p,q,map_add]
    | deg n y d =>
      have d' := raw.deg_iff'.mp du x d
      rcases lt_trichotomy n i with h|rfl|h
      · rw [d.eq_zero h.ne',map_zero,map_zero]
        exact (b x (by omega) d').symm
      · rw [d.eq,d'.eq]
      · rw [a x h d]; simp
  · rw [a.raw b (show k < j-i by omega) du]
    simp

namespace RawLE
variable (a : A.RawLE i) (b : B.RawGE j)

/-- Realize a cohomology map at the bottom of the Hom. -/
def realizeH (a : A.RawLE i) (b : B.RawGE j) : (A.H.raw B.H).Hom (A.raw B) :=
  b.closed_injH.post.comp a.closed_projH.pre

theorem realizeH_apply (v) :
    a.realizeH b v = b.injH.comp (v.comp a.projH) := rfl

theorem cycle_realizeH (v) : (A.raw B).Cycle (a.realizeH b v) :=
  (a.realizeH b).cycle (cycle_H_raw _)

theorem closed_realizeH {v} (dv : (A.H.raw B.H).Deg k v) :
    (a.realizeH b v).Closed k :=
  ⟨(a.realizeH b).deg₀ dv, a.cycle_realizeH b _⟩

theorem realize_Hmap {u : A.raw B} (cu : u.Closed k) (e : i+k ≤ j) :
    a.realizeH b (Hmap (dcl u)) = u := by
  refine raw.ext' fun x y ↦ ?_
  change b.injH x (Hmap (dcl u) x (a.projH x y)) = _
  rw [a.projH_apply,Hmap_dcl_cl cu.cyc,b.injH_cl]
  exact raw_top_bottom cu.deg a b e _ _

theorem Hmap_realize {v} (dv : (A.H.raw B.H).Deg k v) (e : i+k ≤ j) :
    Hmap (dcl (a.realizeH b v)) = v := by
  refine raw.ext' fun x y ↦ ?_
  rw [realizeH_apply,dcl_comp b.closed_injH.cyc
      (raw.cycle_comp (cycle_H_raw v) a.closed_projH.cyc),
    dcl_comp (cycle_H_raw v) a.closed_projH.cyc,
    Hmap_comp_apply,Hmap_comp_apply,a.Hmap_projH,
    A.zeroD_H.classIso_apply,Hmap_dcl_cl (cycle_H_raw v),← B.zeroD_H.classIso_apply,
    b.Hmap_injH]
  exact raw_top_bottom dv a.derived.raw b.derived.raw e _ _

include a b

private theorem zero {f : A ⟶ B} (df : Deg k f) (e : i+k ≤ j) (h : Hmap f = 0) : f = 0 := by
  obtain ⟨u,cu,p⟩ := df.exists_rep
  have t := a.realize_Hmap b.resolve cu e
  rw [p,Hmap_comp,h,raw.comp_zero,map_zero] at t
  rw [← cancel_mono (dcl B.embed),← p,← t,dcl_zero,zero_comp]

end RawLE

variable {f f' : A ⟶ B}

theorem Deg.zero_of_Hmap (df : Deg k f)
    (a : A.LE i) (b : B.GE j) (e : i+k ≤ j) (h : Hmap f = 0) :
    f = 0 := by
  have := a.iso_τin
  have := b.iso_toGE
  rw [← cancel_mono (toGE j B),zero_comp,← cancel_epi (τin i A),comp_zero]
  exact RawLE.zero (rawLE_τle i A) (rawGE_τge j B)
    ((deg_τin ..).compL (df.compR (deg_toGE ..))) e (by simp [h])

theorem Deg.ext_Hmap (df : Deg k f) (df' : Deg k f')
    (a : A.LE i) (b : B.GE j) (e : i+k ≤ j) (h : Hmap f = Hmap f') :
    f = f' :=
  sub_eq_zero.mp ((df.sub df').zero_of_Hmap a b e (by rw [map_sub,h,sub_self]))

namespace RawLE
variable (a : A.RawLE i) (b : B.RawGE j)

theorem dcl_realizeH_Hmap (df : Deg k f) (e : i+k ≤ j) :
    dcl (a.realizeH b (Hmap f)) = f :=
  (a.closed_realizeH b df.deg_Hmap).deg_dcl.ext_Hmap df a.derived b.derived e
    (a.Hmap_realize b df.deg_Hmap e)

end RawLE

theorem Deg.exists_dcl (df : Deg k f)
    (a : A.RawLE i) (b : B.RawGE j) (e : i+k ≤ j) :
    ∃ u : A.raw B, u.Closed k ∧ dcl u = f :=
  ⟨_, a.closed_realizeH b df.deg_Hmap, a.dcl_realizeH_Hmap b df e⟩

theorem RawMap.Closed.ext_dcl {u u' : A.raw B} (cu : u.Closed k) (cu' : u'.Closed k)
    (a : A.RawLE i) (b : B.RawGE j) (e : i+k ≤ j) (h : dcl u = dcl u') :
    u = u' := by
  rw [← a.realize_Hmap b cu e,h,a.realize_Hmap b cu' e]

theorem exists_Hmap (a : A.LE i) (b : B.GE j) (e : i+k ≤ j)
    {v} (dv : (A.H.raw B.H).Deg k v) :
    ∃ f : A ⟶ B, Deg k f ∧ Hmap f = v := by
  let w := (Hmap (toGE j B)).comp (v.comp (Hmap (τin i A)))
  have cw : w.Closed k :=
    (deg_toGE ..).closed_Hmap.comp_left
      (RawMap.Closed.comp_right ⟨dv, cycle_H_raw _⟩ (deg_τin ..).closed_Hmap)
  have := a.iso_τin
  have := b.iso_toGE
  refine ⟨_, (deg_τin i A).inv₀.compL
    (((rawLE_τle _ _).closed_realizeH (rawGE_τge _ _) cw.deg).deg_dcl.compR
      (deg_toGE j B).inv₀), ?_⟩
  rw [Hmap_comp,Hmap_comp,(rawLE_τle _ _).Hmap_realize (rawGE_τge _ _) cw.deg e]
  unfold w
  rw [← raw.comp_assoc (Hmap (inv (toGE j B))),Hmap_inv_Hmap,raw.rid_comp,raw.comp_assoc,
    Hmap_Hmap_inv,raw.comp_rid]

theorem bijective_Hmap_slice (a : A.LE i) (b : B.GE j) (e : i+k ≤ j) :
    Function.Bijective (HmapHom (A:=A) (B:=B) |>.slice k) := by
  constructor
  · intro f g h
    exact Subtype.ext (Deg.ext_Hmap f.prop g.prop a b e (congrArg Subtype.val h))
  · intro v
    obtain ⟨f,df,h⟩ := exists_Hmap a b e v.prop
    exact ⟨⟨f,df⟩, Subtype.ext h⟩

namespace LE
variable (a : A.LE i) (b : B.GE j)

/-- Realize a map of cohomology boxes at the bottom degree; zero on other degrees. -/
def realize (a : A.LE i) (b : B.GE j) : A.H.raw B.H →+ (A ⟶ B) :=
  ((A.D B).slice (j-i)).subtype.comp
    (((AddEquiv.ofBijective _ (bijective_Hmap_slice a b (by omega))).symm.toAddMonoidHom).comp
      ((A.H.raw B.H).sliceProj (j-i)))

theorem deg_realize (v) : Deg (j-i) (a.realize b v) :=
  (show ∀ z : (A.D B).slice (j-i), Deg (j-i) z.val from fun z ↦ z.prop)
    ((AddEquiv.ofBijective _ (bijective_Hmap_slice a b (by omega))).symm
      ((A.H.raw B.H).sliceProj (j-i) v))

theorem Hmap_realize (v) : Hmap (a.realize b v) = (A.H.raw B.H).part (j-i) v :=
  congrArg Subtype.val
    ((AddEquiv.ofBijective _ (bijective_Hmap_slice a b (by omega))).apply_symm_apply
      ((A.H.raw B.H).sliceProj (j-i) v))

theorem realize_Hmap (f : A ⟶ B) : a.realize b (Hmap f) = part (j-i) f :=
  (a.deg_realize b _).ext_Hmap (deg_part ..) a b (by omega)
    (by rw [Hmap_realize,part_Hmap])

end LE

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
