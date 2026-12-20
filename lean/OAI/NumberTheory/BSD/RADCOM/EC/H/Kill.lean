module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Raw
public import Mathlib.RingTheory.Ideal.Basic

/-! # Annihilation on Čech cohomology -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


namespace Bundle

variable (V : Bundle X m) {L : Line X} {s : X.Fn}

/-- Multiplication by a section of a line as bundle map to the twist. -/
lemma mulTwist (hs : s ∈ L.sects) : s • 1 ∈ V.hom (V.twist L) :=
  Bundle.smul_mem hs V.one_mem

lemma mulTwistPow (hs : s ∈ L.sects) (k : ℕ) : s^k • 1 ∈ V.hom (V.twist (k • L)) :=
  V.mulTwist (Line.pow_mem hs k)

lemma mulReg (r : X.Reg) : r.val • 1 ∈ V.hom V :=
  (V.hom V).smul_mem r V.one_mem

end Bundle

namespace Cech

variable {V : Bundle X m} {W : Bundle X p} {U : Bundle X q}
variable {a : Matrix p m X.Fn}
variable {T : ι → X.Sub} {n : ℕ} {x : HC V T n}

/-- A given raw matrix gives a bundle map which kills `x` on cohomology. -/
def Kills (x : HC V T n) (W : Bundle X p) (a : Matrix p m X.Fn) : Prop :=
  ∃ ha : a ∈ V.hom W, cMap T ha n x = 0

namespace Kills

lemma mem (h : Kills x W a) : a ∈ V.hom W := h.fst

lemma eq_zero (h : Kills x W a) (ha : a ∈ V.hom W) : cMap T ha n x = 0 := h.snd

lemma of_cMap {b : Matrix q p X.Fn} (ha : a ∈ V.hom W)
    (h : Kills (cMap T ha n x) U b) : Kills x U (b*a) :=
  ⟨Bundle.mul_mem h.mem ha, (cMap_mul ha h.mem x).trans (h.eq_zero _)⟩

lemma mul {b : Matrix q p X.Fn} (h : Kills x W a) (hb : b ∈ W.hom U) : Kills x U (b*a) :=
  of_cMap h.mem ⟨hb, by rw [h.eq_zero, map_zero]⟩

lemma add {b : Matrix p m X.Fn} (h : Kills x W a) (k : Kills x W b) : Kills x W (a+b) :=
  ⟨(V.hom W).add_mem h.mem k.mem, by rw [cMap_add h.mem k.mem,h.eq_zero,k.eq_zero,zero_add]⟩

lemma zero (x : HC V T n) (W : Bundle X p) : Kills x W 0 := by
  refine ⟨(V.hom W).zero_mem,?_⟩
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext .zero fun _ _ _ _ => by rw [Mat.map_zero,Matrix.zero_mul]

lemma of_one (h : Kills x V 1) : x = 0 :=
  (cMap_one x).symm.trans (h.eq_zero _)

lemma of_rep (ha : a ∈ V.hom W) (z : (complex V T).Z n) (hz : cl V T n z = x)
    (h : (cxMap T ha).f n z.val = 0) : Kills x W a := by
  have hh : (cxMap T ha).z n z = 0 := Subtype.ext h
  exact ⟨ha,by rw [←hz,map_cl,hh,map_zero]⟩

end Kills

/-- Regular functions annihilating a class. -/
def killIdeal (x : HC V T n) : Ideal X.Reg where
  carrier := {r | Kills x V (r.val • 1)}
  zero_mem' := by
    change Kills x V ((0:X.Fn) • 1)
    rw [zero_smul]
    exact .zero ..
  add_mem' {r s} hr hs := by
    change Kills x V ((r.val+s.val) • 1)
    rw [add_smul]
    exact .add hr hs
  smul_mem' r s hs := by
    change Kills x V ((r.val*s.val) • 1)
    have h := Kills.mul (show Kills x V (s.val • 1) from hs) (V.mulReg r)
    rwa [Matrix.smul_mul,Matrix.one_mul,smul_smul] at h

lemma of_killIdeal (h : killIdeal x = ⊤) : x = 0 := by
  have h1 : 1 ∈ killIdeal x := h.symm ▸ (show (1 : X.Reg) ∈ (⊤ : Ideal X.Reg) from trivial)
  change Kills x V ((1:X.Fn) • 1) at h1
  rw [one_smul] at h1
  exact h1.of_one

variable {L : Line X} {s t : X.Fn}

lemma Kills.dual (h : Kills x (V.twist L) (s • 1)) (ht : t ∈ (-L).sects) :
    Kills x V ((s*t) • 1) := by
  have k := h.mul ((V.twist L).mulTwist ht)
  rwa [Bundle.twist_twist,add_neg_cancel,Bundle.twist_zero,
    Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_comm t s] at k

lemma Kills.pow_step {k j : ℕ} (hs : s ∈ L.sects)
    (h : Kills (cMap T (V.mulTwistPow hs k) n x)
      ((V.twist (k • L)).twist (j • L)) (s^j • 1)) :
    Kills x (V.twist ((k+j) • L)) (s^(k+j) • 1) := by
  have hh := Kills.of_cMap _ h
  rwa [Bundle.twist_twist,← add_smul,
    Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_comm,←pow_add] at hh

/-! Adjusting representatives. -/

lemma cl_eq_zero_iff (z : (complex V T).Z n) :
    cl V T n z = 0 ↔ (complex V T).cl n z = 0 := by
  rw [← (equiv V T n).injective.eq_iff, equiv_cl, map_zero]

lemma cl_zero_iff (z : (complex V T).Z 0) :
    cl V T 0 z = 0 ↔ z.val = 0 := by rw [cl_eq_zero_iff,Cx.cl_zero_iff]

lemma cl_succ_zero_iff (z : (complex V T).Z (n+1)) :
    cl V T (n+1) z = 0 ↔ ∃ y, (complex V T).d n y = z.val :=
  cl_eq_zero_iff z |>.trans ((complex V T).cl_succ_zero_iff z)

lemma cl_diff (d : (complex V T).obj n) :
    cl V T (n+1) ⟨(complex V T).d n d, (complex V T).dd d⟩ = 0 :=
  (cl_succ_zero_iff _).mpr ⟨d,rfl⟩

lemma cxPull_cxMap (u : Y ⟶ X) (ha : a ∈ V.hom W) (d : (complex V T).obj n) :
    (cxPull W T u).f n ((cxMap T ha).f n d) =
      (cxMap _ (Bundle.comap_mem u ha)).f n ((cxPull V T u).f n d) :=
  cochain_ext fun _ _ _ _ => by rw [read_pull,read_map,read_map,read_pull]; rfl

/-- Adjust a cocycle so its restriction is strictly zero if a primitive lifts
(after applying a map). -/
lemma adjust (u : Y ⟶ X) (z : (complex V T).Z (n+1)) {d}
    (hd : (complex (V.pull u) (pull T u)).d n d = (cxPull V T u).f (n+1) z.val)
    (ha : a ∈ V.hom W) (c : (complex W T).obj n)
    (hc : (cxPull W T u).f n c = (cxMap _ (Bundle.comap_mem u ha)).f n d) :
    ∃ w, cl W T (n+1) w = cMap T ha (n+1) (cl V T (n+1) z) ∧
      (cxPull W T u).f (n+1) w.val = 0 := by
  refine ⟨(cxMap T ha).z _ z - ⟨(complex W T).d n c, (complex W T).dd c⟩,
    by rw [map_cl,map_sub,cl_diff,sub_zero],?_⟩
  change (cxPull W T u).f _ ((cxMap T ha).f _ z.val - (complex W T).d n c) = 0
  rw [map_sub,← Cx.Map.commute,hc,Cx.Map.commute,hd,cxPull_cxMap,sub_self]

end Cech
end OAI.NumberTheory.BSD.RADCOM.AG
