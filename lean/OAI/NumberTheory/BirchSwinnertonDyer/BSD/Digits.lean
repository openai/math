module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Operators

/-!
## Standardness and reduction

Here a kit is assumed with the lattice subgroup standard. Transport
standardness to finite-level relations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD
open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat

namespace P3.Vol

variable {P : Probe} {X : P.RAb} {A : X.Part}

/-- Quantitative discreteness implies closed. -/
theorem Balls.closed_of_discrete (B : Balls X) (hg : A.IsGroup)
    {r : ℝ} (hr : 0 < r) (hd : A ⊓ B.ball (r+r) ≤ ⊥) : B.Closed A := by
  have thick {s} (hs : 0 < s) : B.cl A ≤ A + B.ball s := iInf₂_le s hs
  have h : B.cl A ⊓ B.ball r ≤ ⊥ := by
    rw [← B.sep]
    refine le_iInf₂ fun s hs ↦ ?_
    obtain e|e := le_total r s
    · exact inf_le_right.trans (B.ball_mono e)
    rintro U z ⟨hz,hb⟩
    refine (B.ball s).of_loc (((Part.add_apply ..).mp (thick hs hz)).mono ?_)
    rintro V f ⟨x,y,hx,hy,e'⟩
    have hr' := Part.mem_neg (Part.mono_mem (B.ball_mono e) hy)
    rw [B.neg_ball] at hr'
    have hxy := B.add_ball hr.le hr.le (Part.mem_add ((B.ball r).res f hb) hr')
    rw [← e', add_neg_cancel_right] at hxy
    have : x = 0 := (Part.zero_apply x).mp (hd ⟨hx,hxy⟩)
    rwa [← e', this, zero_add]
  intro U z hz
  refine A.of_loc (((Part.add_apply ..).mp (thick hr hz)).mono ?_)
  rintro V f ⟨x,y,hx,hy,e⟩
  have m := (B.cl A).res f hz
  rw [← e] at m
  have hy' := (B.isGroup_cl hg).add (B.le_cl A (hg.neg hx)) m
  rw [neg_add_cancel_left] at hy'
  have : y = 0 := (Part.zero_apply y).mp (h ⟨hy',hy⟩)
  rwa [← e, this, add_zero]

end P3.Vol

namespace P2.Realization
open Power

variable (R : Realization) {I : Type} [Finite I]

def tincl : Tuple (R.Wmod 0) I ⟶ Tuple R.W.arch.obj I :=
  piMap (fun _ ↦ R.wincl)

instance : Mono (R.tincl (I := I)) := by
  rw [RAb.mono_iff]
  intro U x y h
  exact funext fun i ↦ (RAb.mono_iff _).mp (inferInstanceAs (Mono R.wincl)) U (congrFun h i)

theorem tincl_ball {r : ℝ} (hr : r < 1) :
    ((R.W.arch.pow I).ball r).preimage R.tincl ≤ ⊥ := by
  have e : (R.W.arch.ball r).preimage R.wincl ≤ ⊥ := (R.V_discrete .base hr).le
  intro U x hx
  rw [Part.preimage_apply] at hx
  apply (Part.zero_apply _).mpr
  exact funext fun i ↦ (Part.zero_apply _).mp (e ((Ban.pi_ball ..).mp hx i))

theorem closed_tincl {A : (Tuple (R.Wmod 0) I).Part} (hg : A.IsGroup) :
    (R.W.arch.pow I).gauge.Closed (A.image R.tincl) := by
  refine Balls.closed_of_discrete _ (hg.image _) (r := 1/4) (by norm_num) ?_
  rintro U y ⟨hy,hb⟩
  obtain ⟨x,_,rfl⟩ := (Part.image_apply_of_mono ..).mp hy
  have hx : x = 0 := (Part.zero_apply _).mp (R.tincl_ball (by norm_num) hb)
  simp [hx]

structure PaintKit extends Kit R.W.arch where
  lattice (I : Type) [Finite I] :
    (atArity I).Standard (Part.image ⊤ R.tincl)

namespace PaintKit
variable {R} (k : PaintKit R)

theorem closed (A : Subobject (Power (R.Wmod 0) I)) :
    k.localPP.Closed (A.push (powerMap I R.wincl)) := by
  change (R.W.arch.pow I).gauge.Closed (coords _)
  rw [coords_push]
  exact R.closed_tincl (tupleRel A).isGroup_part

theorem good_image : k.localPP.Good (imageSubobject (powerMap I R.wincl)) := by
  change (k.atArity I).Standard (coords _)
  rw [← Subobject.push_top, coords_push, coords_top]
  exact k.lattice I

def disc : PPSystem (R.Wmod 0) :=
  k.localPP.restrict R.wincl k.closed (fun {_} [_] ↦ k.good_image)

theorem disc_good (A : Subobject (Power (R.Wmod 0) I)) :
    k.disc.Good A ↔ (k.atArity I).Standard ((coords A).image R.tincl) := by
  change (k.atArity I).Standard (coords (A.push (powerMap I R.wincl))) ↔ _
  rw [coords_push]
  rfl

theorem restrict {A : Subobject (Power R.W.arch.obj I)}
    (hc : k.localPP.Closed A) (h : k.localPP.Good A) :
    k.disc.Good (A.pull (powerMap I R.wincl)) := by
  change k.localPP.Good ((A.pull _).push _)
  rw [Subobject.push_pull]
  exact k.localPP.good_inf (by simpa only [←Subobject.push_top] using k.closed (I := I) ⊤)
    hc k.good_image h

attribute [local irreducible] disc
theorem goodKernel (m) : k.disc.GoodKernel (R.trans (dvd_zero m)) := by
  refine k.disc.goodKernel_of_exact ?_
    ((ShortComplex.exact_iff_image_eq_kernel _).mp (R.trans_exact (dvd_zero m)))
  exact k.disc.maps.nsmul_mem k.disc.maps.one_mem m

def finite (m) : PPSystem (R.Wmod m) :=
  k.disc.descend _ (k.goodKernel m)

theorem descends (m) : k.disc.Descends (k.finite m) (R.trans (dvd_zero m)) :=
  k.disc.descends_descend _ _

variable {m n : ℕ}

theorem descends_trans (i : m ∣ n) : (k.finite n).Descends (k.finite m) (R.trans i) :=
  PPSystem.Descends.of_comp (k.descends n) (by rw [trans_trans]; exact k.descends m)

theorem red (i : m ∣ n) {x} (hx : x ∈ (k.finite n).maps) :
    R.red i x ∈ (k.finite m).maps :=
  PPSystem.Descends.graph (k.descends_trans i) hx (R.trans_red' i x).symm

theorem cancel {a : ℕ} (ha : a ≠ 0) (e : n = a*m)
    {x : End (R.Wmod n)} (hx : a • x ∈ (k.finite n).maps) (i : m ∣ n) :
    R.red i x ∈ (k.finite m).maps := by
  subst n
  have := R.mono_times ha m
  refine PPSystem.Descends.cancel (b := (R.red i x).asHom)
    (k.descends_trans i) (R.times a m) ?_ ?_
  · rw [trans_times]
    exact (k.finite _).maps.nsmul_mem (k.finite _).maps.one_mem a
  · rw [R.trans_red'_assoc, trans_times, Preadditive.comp_nsmul, Category.comp_id]
    exact hx

end PaintKit
end P2.Realization
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
