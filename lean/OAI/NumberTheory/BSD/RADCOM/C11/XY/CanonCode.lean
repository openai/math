module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Root
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Canonical

/-! Canonical family is a normal path; identify recovered coordinates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

variable {A : Type} [CommRing A] [Algebra KB A]
variable {z : Spec KB A ⟶ M}

local notation "Y" => Spec KB A
local notation "X" => M.prod (Spec KB A)
local notation "c" => Spec.coord KB A

variable {d : ℕ}

/-- Generators over A. -/
def Generated (L : Line X) (d : ℕ) : Prop :=
  ∃ g : Fin d → (X).Fn, (∀ i, g i ∈ L.sects) ∧
    ∀ f ∈ L.sects, ∃ a : Fin d → A, f = ∑ i, g i * scalar (a i)

lemma Generated.twist {L N : Line X} (h : Generated L d)
    {s} (hs : (L - N).Frame s) : Generated N d := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨fun i => Ring.inverse s * g i, fun i => ?_, fun f hf => ?_⟩
  · have e := Line.mul_mem hs.inv.mem (hg i)
    rwa [neg_sub, sub_add_cancel] at e
  · have e := Line.mul_mem hs.mem hf
    rw [sub_add_cancel] at e
    obtain ⟨a,ha⟩ := h _ e
    refine ⟨a, ?_⟩
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← ha, ← mul_assoc, Ring.inverse_mul_cancel _ hs.unit, one_mul]

def canonCode (z : Y ⟶ M) (d : ℕ) : Set (Γ → A) :=
  {u | ∃ f ∈ (canon z d).sects, ∀ r, (atPoint (tor r)).comap f = c (u r)}

def readAt (x : Y ⟶ M) (f : (X).Fn) : A :=
  Spec.coeff ((atPoint x).comap f)

lemma readAt_spec {L : Line X} {x : Y ⟶ M}
    (hx : L.pull (atPoint x) = 0) {f} (hf : f ∈ L.sects) :
    (atPoint x).comap f = c (readAt x f) := by
  have h := L.comap_mem (atPoint x) hf
  rw [hx, Line.mem_zero] at h
  exact (Spec.coord_coeff h).symm

variable [CubeLaw]
open Finset

lemma separate_extend (hz : Avoids z) (D : Finset Γ) (hd : D.card = d) (v : D → A) :
    ∃ f ∈ (canon z d).sects, ∀ r : D, (atPoint (tor r)).comap f = c (v r) := by
  classical
  have one (r : D) : ∃ f ∈ (canon z d).sects, ∀ t : D,
      (atPoint (tor t)).comap f = if r=t then c (v r) else 0 := by
    obtain ⟨f,hf,hfD,hu⟩ := separate hz (D.erase r)
    rw [card_erase_add_one r.property, hd] at hf
    have hu := hu r (notMem_erase _ _)
    rw [readAt_spec (canon_pull hz _ _) hf, Spec.isUnit_coord_iff] at hu
    refine ⟨_,mul_scalar_mem hf (↑hu.unit⁻¹ * v r), fun t => ?_⟩
    rw [map_mul, scalar_at]
    split
    · subst t
      rw [readAt_spec (canon_pull hz _ _) hf, ← map_mul, ← mul_assoc,
        show readAt (tor r) f * ↑hu.unit⁻¹ = 1 from hu.unit.mul_inv, one_mul]
    · rename_i hne
      rw [hfD t (mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), t.property⟩), zero_mul]
  choose f hf h using one
  refine ⟨_, Submodule.sum_mem _ (fun i (_ : i ∈ univ) => hf i), fun r => ?_⟩
  simp [map_sum,h]

lemma separate_ext (hz : Avoids z) (hb : Generated (canon z d) d)
    (D : Finset Γ) (hd : D.card = d)
    {f g} (hf : f ∈ (canon z d).sects) (hg : g ∈ (canon z d).sects)
    (h : ∀ r ∈ D, (atPoint (tor r)).comap f = (atPoint (tor r)).comap g) :
    f = g := by
  obtain ⟨j,hj,gen⟩ := hb
  let e := (equivFinOfCardEq hd).symm
  let m := Matrix.of fun i k => readAt (tor (e i)) (j k)
  have ev (a) (i) :
      (atPoint (tor (e i))).comap (∑ k, j k * scalar (a k)) = c (m.mulVec a i) := by
    simp only [m, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul, scalar_at]
    simp_rw [readAt_spec (canon_pull hz _ _) (hj _)]
  have surj : Function.Surjective m.mulVec := by
    intro b
    obtain ⟨v,hv,h⟩ := separate_extend hz D hd (b ∘ e.symm)
    obtain ⟨a,rfl⟩ := gen v hv
    refine ⟨a,funext fun i => Spec.coord_injective KB A ?_⟩
    rw [← ev,h]
    simp
  obtain ⟨a,rfl⟩ := gen f hf
  obtain ⟨b,rfl⟩ := gen g hg
  have : a = b := by
    apply Matrix.mulVec_injective_of_isUnit (Matrix.mulVec_surjective_iff_isUnit.mp surj)
    ext i
    apply Spec.coord_injective KB A
    rw [← ev, ← ev]
    exact h _ (e i).property
  rw [this]

lemma code_canon (hz : Avoids z) (hb : Generated (canon z d) d) :
    Code d (canonCode z d) where
  ext := by
    rintro u v ⟨f,hf,ef⟩ ⟨g,hg,eg⟩ D hd h
    obtain rfl := separate_ext hz hb D hd hf hg (fun r hr => by rw [ef,eg,h _ hr])
    exact funext fun r => Spec.coord_injective KB A (by rw [← ef,← eg])
  onto {D} hd a := by
    obtain ⟨f,hf,e⟩ := separate_extend hz D hd (fun r => a r)
    have h r := readAt_spec (canon_pull hz r _) hf
    exact ⟨_, ⟨f,hf,h⟩, fun r hr =>
      Spec.coord_injective KB A ((h r).symm.trans (e ⟨r,hr⟩))⟩
  zero := ⟨0,(canon z d).sects.zero_mem, by simp⟩
  add := by
    rintro u v ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨_,(canon z d).sects.add_mem hf hg,fun _ => by rw [map_add,Pi.add_apply,map_add,ef,eg]⟩
  mul := by
    rintro u ⟨f,hf,ef⟩ a
    exact ⟨_, mul_scalar_mem hf a,
      fun _ => by rw [map_mul,scalar_at,ef,rm_apply,map_mul]⟩

lemma canon_normal [CodeFacts] (hz : Avoids z)
    (hb : ∀ d, 1 ≤ d → Generated (canon z d) d) :
    Normal ecBase (canonCode z) where
  code hd := code_canon hz (hb _ hd)
  one := ⟨_,sectionOne_mem, fun _ => by rw [sectionOne_tor hz,Pi.one_apply,map_one]⟩
  mult := by
    rintro d n u h _ ⟨f,hf,ef⟩ hm
    obtain ⟨g,hg,rfl⟩ := mem_code.mp hm
    refine ⟨_,canon_mul hg hf,fun r => ?_⟩
    rw [map_mul, comap_chain, atPoint_fst, (twist_theta n).comap_tor hg, ef,
        sm_apply, Algebra.smul_def, map_mul, AlgHom.commutes]

/-- Code augmented by reading at the moving point. -/
def Tracks (z : Y ⟶ M) (d : ℕ) (u : Γ → A) (a : A) : Prop :=
  ∃ f ∈ (canon z d).sects,
    (∀ r, r ≠ 0 → (atPoint (tor r)).comap f = c (u r)) ∧
    (atPoint (-z)).comap f = c a

namespace Tracks

omit [CubeLaw] in
lemma exists_of_mem (hz : Avoids z) {u} (h : u ∈ canonCode z d) :
    ∃ a, Tracks z d u a := by
  obtain ⟨_,hf,ef⟩ := h
  exact ⟨_, _, hf, fun r _ => ef r, readAt_spec (canon_pull_neg hz _) hf⟩

variable {u v : Γ → A} {a b : A}

lemma unique (h : Tracks z d u a) (k : Tracks z d v b)
    (hz : Avoids z) (hb : Generated (canon z d) d) (e : ∀ r, r ≠ 0 → u r = v r) :
    a = b := by
  obtain ⟨f,hf,ef,tf⟩ := h
  obtain ⟨g,hg,eg,tg⟩ := k
  obtain ⟨D,hd,d0⟩ := exists_avoiding (0 : Γ) d
  apply Spec.coord_injective KB A
  rw [←tf, ←tg, separate_ext hz hb D hd hf hg (fun r hr => by
    have hn := ne_of_mem_of_not_mem hr d0
    rw [ef r hn, eg r hn, e r hn])]

omit [CubeLaw]
local notation "ι" => algebraMap KB A

lemma add (h : Tracks z d u a) (k : Tracks z d v b) :
    Tracks z d (fun r => u r + v r) (a + b) := by
  obtain ⟨f,hf,ef,tf⟩ := h
  obtain ⟨g,hg,eg,tg⟩ := k
  exact ⟨_, (canon z d).sects.add_mem hf hg, fun r hr => by rw [map_add, ef r hr, eg r hr, map_add],
    by rw [map_add,tf,tg,map_add]⟩

lemma mul (h : Tracks z d u a) (b : A) :
    Tracks z d (fun r => u r * b) (a * b) := by
  obtain ⟨f,hf,ef,tf⟩ := h
  exact ⟨_, mul_scalar_mem hf b, fun r hr => by rw [map_mul,scalar_at,ef r hr,map_mul],
    by rw [map_mul,scalar_at,tf,map_mul]⟩

lemma const (hz : Avoids z) (a : A) : Tracks z 1 (fun _ => a) 0 :=
  ⟨_, mul_scalar_mem sectionOne_mem a,
    fun _ _ => by rw [map_mul,scalar_at,sectionOne_tor hz,one_mul],
    by rw [map_mul,sectionOne_neg,zero_mul,map_zero]⟩

lemma up (h : Tracks z d u a) (hz : Avoids z) {e} (he : d ≤ e) :
    Tracks z e u a := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ e he ih =>
    obtain ⟨f,hf,ef,tf⟩ := ih
    refine ⟨_, canon_mul (f := sz) (by rw [one_smul]; exact sz_mem) hf, fun r hr => ?_, ?_⟩
    · rw [map_mul,comap_chain,atPoint_fst,isTwist_theta.comap_tor sz_mem,
        show evalT sz r = 1 from tz_one hr,map_one,one_mul,ef r hr]
    · rw [map_mul,comap_chain,atPoint_fst,(finite_neg hz.finite).comap_sz,one_mul,tf]

lemma x (h : Tracks z d u a) (hz : Avoids z) :
    Tracks z (d+2) (fun r => ι (tx r) * u r) (xcoord (-z) * a) := by
  obtain ⟨f,hf,ef,tf⟩ := h
  refine ⟨_,canon_mul sx_mem hf, fun r hr => ?_, ?_⟩
  · rw [map_mul,comap_chain,atPoint_fst,(twist_theta 2).comap_tor sx_mem, ef r hr,
      map_mul,AlgHom.commutes]
  · rw [map_mul,comap_chain,atPoint_fst,map_mul,(finite_neg hz.finite).coord_x,tf]

lemma y (h : Tracks z d u a) (hz : Avoids z) :
    Tracks z (d+3) (fun r => ι (ty r) * u r) (ycoord (-z) * a) := by
  obtain ⟨f,hf,ef,tf⟩ := h
  refine ⟨_,canon_mul sy_mem hf, fun r hr => ?_, ?_⟩
  · rw [map_mul,comap_chain,atPoint_fst,(twist_theta 3).comap_tor sy_mem, ef r hr,
      map_mul,AlgHom.commutes]
  · rw [map_mul,comap_chain,atPoint_fst,map_mul,(finite_neg hz.finite).coord_y,tf]

end Tracks

lemma canon_root [CodeFacts] (hz : Avoids z)
    (hb : ∀ d, 1 ≤ d → Generated (canon z d) d) :
    ∃ r : Root ecBase (canonCode z), r.X = xcoord z ∧ r.Y = -ycoord z := by
  obtain ⟨r⟩ := (canon_normal hz hb).root
  obtain ⟨a,ha⟩ := Tracks.exists_of_mem hz r.mem
  have ua : IsUnit a := by
    obtain ⟨f,hf,hu⟩ := separate_neg hz
    let v (r) := readAt (tor r) f
    have ev (r) : (atPoint (tor r)).comap f = c (v r) := readAt_spec (canon_pull hz r _) hf
    have mv : v ∈ canonCode z 2 := ⟨_,hf,ev⟩
    have mt : Tracks z 2 v (readAt (-z) f) :=
      ⟨_,hf,fun r _ => ev r, readAt_spec (canon_pull_neg hz _) hf⟩
    obtain ⟨b,e⟩ := r.normal.span₂ r.mem r.at_zero mv
    have ee := mt.unique ((ha.mul (v 0)).add ((Tracks.const hz b).up hz (by decide)))
      hz (hb 2 (by decide)) (fun t ht => by
        simpa [ecBase.s1 _ ht] using congrFun e t)
    rw [readAt_spec (canon_pull_neg hz _) hf, Spec.isUnit_coord_iff, ee, add_zero] at hu
    exact isUnit_of_mul_isUnit_left hu
  rw [← xcoord_neg, ← ycoord_neg hz.finite]
  have one := Tracks.const hz 1
  refine ⟨r, ?_, ?_⟩
  · have h := (ha.x hz).unique
      ((((ha.mul r.X).up hz (by decide)).add (one.y hz)).add
        ((Tracks.const hz r.Y).up hz (by decide))) hz (hb _ (by decide))
        (fun t ht => by rw [mul_one]; exact r.x_eq t ht)
    rw [mul_zero,add_zero,add_zero,mul_comm a] at h
    exact ua.mul_right_cancel h.symm
  · have h := (ha.y hz).unique
      (((ha.mul r.Y).up hz (by decide)).add
        ((((one.x hz).x hz).add (((Tracks.const hz r.X).x hz).up hz (by decide))).add
          ((Tracks.const hz (r.X ^ 2 - 1)).up hz (by decide)))) hz (hb _ (by decide))
          (fun t ht => by rw [mul_one, ←sq]; exact r.y_eq t ht)
    rw [mul_zero,mul_zero,add_zero,add_zero,add_zero,mul_comm a] at h
    exact ua.mul_right_cancel h.symm

end OAI.NumberTheory.BSD.RADCOM.C11.XY
