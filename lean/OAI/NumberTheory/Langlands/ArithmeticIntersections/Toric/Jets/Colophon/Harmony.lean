module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon.Mesh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.ExactGeometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site.SiteDictionary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpSat
import OAI.NumberTheory.Langlands.RankMonoHom

/-!
# Geometry of packets on subboxes and quotients
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon
open scoped Ac

variable {B : Base} {L : ℝ} {J : Jets B L} (h : J.Laws)
  {a : Shape} {I K : Box L} {w : ℝ}
include h

lemma packet_rank (a I w i p d) :
    rk (J.pkt a I w i p d) = (J.S a I w).rank * a.frac i d := by
  simpa [rect] using! h.rank a I w {i} (fun _ => p) (fun _ => d)

lemma under_box (A : (J.S a I w).Cut) (ok : J.Part A)
    (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    rk (A ⊓ J.rect a I w s P d) = rk A * ∏ i ∈ s, a.frac i (d i) := by
  rcases ok with rfl|⟨K,hk,rfl⟩
  · simp [Sb.rk_bot]
  let f := (J.tape a).resG I K w
  have mf : f.Monic :=
    ((J.S a K w).monic_map_iff _ _).mpr ((h.tape a).res_sat w hk).monic
  have e : f.pull (J.rect a I w s P d) = J.rect a K w s P d := by
    unfold rect
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.inf_insert, f.pull_inf,ih,Finset.inf_insert,h.res _ _ _ _ _ hk]
  rw [part,inf_comm,←f.push_pull,e]
  have push z : rk (f.push z) = rk z := (len B.R.G).sb_push_monic mf _
  rw [push,←f.push_top,push,Sb.rk_top]
  exact h.rank ..

lemma ordinary (A : (J.S a I w).Cut) (ok : J.Part A) :
    Mesh a (J.pkt a I w) A (fun _ => True) (· ≠ ·) (RankMono.id _) where
  zero := Sb.rk_bot _
  mono := h.mono a I w
  product s p d := by rw [Sb.rk_top]; exact h.rank ..
  under := under_box h A ok
  sym n := ⟨n,Ne.symm n⟩
  peer {p} _ := by obtain ⟨q,n⟩ := exists_ne p; exact ⟨q,trivial,Ne.symm n⟩
  full i s d _ _ e := by
    apply eq_of_le_of_rk_ge le_top
    have f := h.mds a I w i s d e.le
    rw [e,mul_one] at f
    rw [Sb.rk_top]
    exact f.ge

lemma harmonic (A : (J.S a I w).Cut) (ok : J.Part A) :
    Harmony (fun u => B.R.rank u.obj) (fun _ => True) (· ≠ ·) a (J.pkt a I w) A :=
  (ordinary h A ok).harmony _ 1 fun _ => (one_mul _).symm

lemma part_inf (i p d) (hk : K ≤ I) :
    J.part a I w K ⊓ J.pkt a I w i p d =
      ((J.tape a).resG I K w).push (J.pkt a K w i p d) := by
  rw [part, inf_comm, ← Mor.push_pull,h.res _ _ _ _ _ hk]

open Filter Topology

lemma packet_cont (a I w i p) : Continuous (J.pkt a I w i p) := by
  let f := J.pkt a I w i p
  have c : Continuous (fun x => rk (f x)) := by
    simp only [f, packet_rank h, Shape.frac]
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε pos
  obtain ⟨δ,d,t⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x:=x)) ε pos
  refine ⟨δ,d,fun {y} hy => ?_⟩
  have e := t hy
  dsimp [f] at e
  rw [Real.dist_eq, abs_lt] at e
  rcases le_total y x with le|le
  · rw [dist_eq_rdist,rdist_of_le (h.mono _ _ _ _ _ le)]
    linarith
  rw [dist_comm,dist_eq_rdist,rdist_of_le (h.mono _ _ _ _ _ le)]
  exact e.2

variable [B.Valid] [Arith.HaveCanSpec] {F : LField} (v : FinPlace F) {x y : ℝ}

omit h [Arith.HaveCanSpec] in
private lemma peer {p : Site} (hp : p.Over F) :
    ∃ q, Site.Over q F ∧ Site.dist v p q = 1 := by
  have norm := (Site.dictionary.cols hp).2.2.2.1 v
  rcases max_choice (v.toPlace.abv (p.num' F)) (v.toPlace.abv (p.den' F)) with e|e
  · refine ⟨.origin, Site.over_origin, ?_⟩
    simp only [Site.dist, Site.det', Site.den', Site.num',mul_one,zero_mul,sub_zero]
    exact e.symm.trans norm
  refine ⟨.infinity, Site.over_infinity, ?_⟩
  rw [Site.dist_comm]
  simp only [Site.dist, Site.det', Site.den', Site.num',one_mul,mul_zero,sub_zero]
  exact e.symm.trans norm

abbrev spec (x y : ℝ) (J : Jets B L) (a I w) :=
  (B.place F (.finite v)).canSpec.spMono x y (J.S a I w)


variable (hp : 5 ≤ v.p.val) (xy : x ≤ y)
include hp xy

lemma specialized (A : (J.S a I w).Cut) (ok : J.Part A) :
    Mesh a (J.pkt a I w) A (Site.Over · F) (fun p q => Site.dist v p q = 1) (spec v x y J a I w) where
  zero := Sb.rk_bot _
  mono := h.mono a I w
  product := (ordinary h _ ok).product
  under := under_box h A ok
  sym {p q} n := ⟨by rintro rfl; simp at n,(Site.dist_comm _ _ _).trans n⟩
  peer := peer v
  full i s d g n e := by
    apply eq_of_le_of_rk_ge le_top
    let u := B.place F (.finite v)
    let r := spec v x y J a I w
    rw [← r.map_top,r.rk_apply,Sb.rk_top]
    have t := h.sp_mds v a I w i s d hp xy g n e.le
    rw [e,mul_one,Arith.Place.len,div_eq_iff u.weight_pos.ne'] at t
    change u.weight * max (y-x) 0 * _ ≤ _
    rw [max_eq_left (sub_nonneg.mpr xy),mul_assoc,mul_comm]
    exact t.ge

lemma sp_harmonic (A : (J.S a I w).Cut) (ok : J.Part A) :
    Harmony (fun u => (B.place F (.finite v)).len u.obj) (Site.Over · F)
      (fun p q => Site.dist v p q = 1) a (fun i p d => J.sp v x y (J.pkt a I w i p d)) (J.sp v x y A) :=
  (specialized h v hp xy A ok).harmony _ _ fun _ => (inv_mul_eq_div ..).symm

lemma joint (A : (J.S a I w).Cut) (ok : J.Part A) : J.JointRule v x y A := by
  let r := spec v x y J a I w
  have m := specialized h v hp xy A ok
  have meet (s : Finset ℕ) (P : ℕ → Site) (d) (g : ∀ i ∈ s, (P i).Over F) :
      r (A ⊓ J.rect a I w s P d) = r A ⊓ r (J.rect a I w s P d) := by
    have top := (specialized h v hp xy (⊥ : (J.S a I w).Cut) (.inl rfl)).intersections s P d g
    simp only [RankMono.map_bot,bot_sup_eq] at top
    rw [rect,← top]
    exact m.restrict s P d g
  exact
    { interpolation := fun i s d g n le => (m.joints i s d g n le).1.symm
      intersections := fun s P d g => (m.intersections s P d g).symm
      restrict := meet
      quotient := fun s P d g => (r.map_sup_iff_map_inf ..).mpr (meet s P d g) }

lemma sp_part_inf (i p d) (hk : K ≤ I) (ov : p.Over F) :
    J.sp v x y (J.part a I w K) ⊓ J.sp v x y (J.pkt a I w i p d) =
      (J.resLocal v x y a I K w).push (J.sp v x y (J.pkt a K w i p d)) := by
  refine ((specialized h v hp xy _ (.inr ⟨K,hk,rfl⟩)).inf_base i d ov).symm.trans ?_
  rw [part_inf h i p d hk]
  exact ((B.place F (.finite v)).canSpec.push_sp_sat x y _ _ ((h.tape a).res_sat w hk) _).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon
