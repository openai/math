module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast.Array
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Grouping places

Closes the grouping theorem on any arithmetic. First form the product place
and check the comparison hypotheses of `Array`, using twists away from the
sector in question. Then use uniqueness.

Also record some facts on the part functor for gluing evaluations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

open scoped Ac

variable {R : Arith} {ι : Type} {u v : R.Place}

private theorem compare {x y : R.Place} {t} {D : R.Twist}
    (d : D.Away v) (eq : D + x.twist t = y.twist t) :
    ∃ f : Mor (x.line t) (y.line t), UnitAt v f ∧
      (x.lineBundle t).map (y.lineBundle t) f = aid _ := by
  let A := x.lineBundle t
  let B := y.lineBundle t
  let C := A.twist D
  have h : C.form = B.form := by
    unfold C
    rw [Bundle.form_twist]
    rw (transparency := .instances) [x.form_lineBundle, y.form_lineBundle]
    exact congrArg Twist.form eq
  have ij : C.Integral B (IsoA.refl _).hom := by
    rw [← Bundle.integral_form, h]
    exact Form.integral_aid _
  have ji : B.Integral C (IsoA.refl _).inv := by
    rw [← Bundle.integral_form, h]
    exact Form.integral_aid _
  let i := ij.liftIso ji
  refine ⟨A.grow d.nonneg ≫ₐ i.hom, fun r => ?_, ?_⟩
  · rw (transparency := .instances) [AF.map_seq]
    exact Mor.IsIso.seq (d.iso A _ _) ((v.tail _).map_isIso i.hom_isIso)
  · change A.map B _ = _
    rw (transparency := .instances) [Bundle.map_seq _ C, Bundle.map_grow, Mor.aid_seq]
    exact ij.map_liftIso_hom ji

private theorem crosses
    (a : ∀ t, 0 ≤ t → ∃ D : R.Twist, D.Away v ∧ D + v.twist t = u.twist t) :
    Crosses u v := by
  have ida (X) : UnitAt v (aid X) := fun _ => AF.map_isIso _ (.aid _)
  intro t
  rcases le_total 0 t with ht|ht
  · obtain ⟨D,d,h⟩ := a t ht
    obtain ⟨f,hf,eq⟩ := compare d h
    exact ⟨v.lineBundle t, f, aid _, eq.trans (Bundle.map_aid _).symm,
      hf, ida _, .inr (.aid _)⟩
  · obtain ⟨D,d,h⟩ := a (-t) (neg_nonneg.mpr ht)
    have e : D + u.twist t = v.twist t := by
      rw [twist_neg, twist_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at h
      rw [h, add_comm (-u.twist t), neg_add_cancel_right]
    obtain ⟨f,hf,eq⟩ := compare d e
    exact ⟨u.lineBundle t, aid _, f, (Bundle.map_aid _).trans eq.symm,
      ida _, hf, .inl (.aid _)⟩

private theorem add_deg (x y : R.Twist) : (x+y).deg = x.deg + y.deg := by
  change ((x.form.tensor y.form).reframe (tLUnit _)).deg = _
  rw [Form.deg_reframe, Form.deg_tensor, R.rank_unit, one_mul, mul_one, add_comm]
  rfl

private theorem product [fi : Fintype ι] [Nonempty ι] {v : ι → R.Place}
    (cop : Pairwise fun i j => (v i).Coprime (v j)) :
    ∃ u, Aligned u v ∧ ∀ t, u.twist t = ∑ i, (v i).twist t := by
  classical
  let δ : R.Twist →+ ℝ := AddMonoidHom.mk' Twist.deg add_deg
  let u : R.Place := {
    path := fun t => (∑ i, (v i).twist t).form
    weight := ∑ i, (v i).weight
    weight_pos := Finset.sum_pos (fun i _ => (v i).weight_pos) Finset.univ_nonempty
    path_mono := fun _ _ e =>
      Finset.sum_le_sum fun i _ => (v i).twist_mono e
    path_zero := by simp only [twist_zero, Finset.sum_const_zero]; rfl
    path_add := fun a b => by simp only [twist_add, Finset.sum_add_distrib]; rfl
    path_deg := fun t => by
      change δ (∑ i, (v i).twist t) = _
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => (v i).path_deg t)
  }
  have p (t) : u.twist t = ∑ i, (v i).twist t := Twist.ext rfl
  refine ⟨u, ⟨⟨inferInstance, ?_, cop, ?_⟩, ?_⟩, p⟩
  · intro i t ht
    change (v i).twist t ≤ ∑ j, (v j).twist t
    exact Finset.single_le_sum (fun j _ => (v j).twist_nonneg ht) (Finset.mem_univ i)
  · intro fi'
    cases Subsingleton.elim fi fi'
    rfl
  · intro i
    apply crosses
    intro t ht
    rw [p]
    refine ⟨_, ?_, Finset.sum_erase_add Finset.univ (fun j => (v j).twist t) (Finset.mem_univ i)⟩
    exact Finset.sum_induction _ (fun D => Twist.Away D (v i)) (fun _ _ => Twist.Away.add)
      Twist.away_zero (fun j hj => (cop (Finset.mem_erase.mp hj).1.symm).twist_away ht)

theorem aligned {v : ι → R.Place} (g : u.Groups v) : Aligned u v := by
  have := g.finite
  let := Fintype.ofFinite ι
  have : Nonempty ι := by
    by_contra! h
    have eq := g.sum_weight
    simp at eq
    exact u.weight_pos.ne eq
  obtain ⟨w, hw, _⟩ := product g.coprime
  rwa [← hw.unique g]

theorem Crosses.slide (h : Crosses u v) (a b c d) :
    u.windowSlide a b c d ≫ₐ u.sectorProj v c d =
    u.sectorProj v a b ≫ₐ v.windowSlide a b c d := by
  by_cases ok : a ≤ c ∧ b ≤ d
  · obtain ⟨l⟩ := h b
    apply (u.windowProj_epic _ _).cancel.mp
    apply (l.left.bijective (v.isLocal_window ..)).1
    show l.a ≫ₐ _ = l.a ≫ₐ _
    rw [← Mor.seq_assoc (u.windowProj ..), ← Mor.seq_assoc (u.windowProj ..),
      u.windowProj_slide ok.1 ok.2, Mor.seq_assoc (u.step ..),
      ← Mor.seq_assoc l.a, h.sector _ _ _ _ _ (l.step_twin ok.2), ← Mor.seq_assoc l.a,
      h.sector _ _ _ _ _ l.twin, Mor.seq_assoc, Mor.seq_assoc, v.windowProj_slide ok.1 ok.2]
  · simp [windowSlide, ok]

theorem Aligned.sectorLaw [Fintype ι] {v : ι → R.Place}
    (h : Aligned u v) (i) : SectorLaw u (v i) where
  part hx := h.part hx i
  tensor_left hx Y := h.via_functor hx (tRight Y) (fun _ _ ha => ha.tensor_right Y) i
  tensor_right hy X := h.via_functor hy (tLeft X) (fun _ _ ha => ha.tensor_left X) i
  killed_part hx := h.killed_part hx i
  iff_sectorProj := (h.cross i).criterion
  proj_in a b := ((h.windowSplit a b).partProj i).symm
  in_proj a b := (h.windowSplit a b).diag i
  out_in a b X := ((h.reduceSplit a b X).partProj i).symm
  in_out a b X := (h.reduceSplit a b X).diag i
  slide := (h.cross i).slide
  slide_out a b c d X := by
    unfold partOut slide
    rw (transparency := .instances) [← wl_seq, ← wl_seq, (h.cross i).slide]
  out_test A B := (h.cross i).out_test A B
  out_ext B := (h.cross i).out_ext B

theorem grouping (R) : Grouping R where
  exists_groups {ι} _ _ _ cop := by
    let := Fintype.ofFinite ι
    obtain ⟨u,h,_⟩ := product cop
    exact ⟨u,h.group⟩
  onGroup g := (aligned g).law
  onSector h := by
    obtain ⟨ι,v,g,i,rfl⟩ := h
    have := g.finite
    let := Fintype.ofFinite ι
    exact (aligned g).sectorLaw i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {ι : Type} {u v : R.Place}

theorem Groups.nonempty {v : ι → R.Place} (g : u.Groups v) : Nonempty ι := by
  have := g.finite
  let := Fintype.ofFinite ι
  by_contra! h
  have eq := g.sum_weight
  simp at eq
  exact u.weight_pos.ne eq

theorem Groups.twist [Fintype ι] {v : ι → R.Place} (g : u.Groups v) (t) :
    u.twist t = ∑ i, (v i).twist t := by
  have := g.nonempty
  obtain ⟨w,h,eq⟩ := Cast.product g.coprime
  rw [← h.unique g, eq]

namespace SectorOf

attribute [local instance] Cast.grouping

variable (s : v.SectorOf u) {X Y : R.C}

structure Factor (v : R.Place) (X Y : R.C) where
  p : Mor X Y
  q : Mor Y X
  pq : p ≫ₐ q = v.partProj X
  qp : q ≫ₐ p = aid _

def factor (hx : u.IsLocal X) : Factor v X (v.part X).obj where
  p := (v.partProj X).factor
  q := (v.part X).incl
  pq := Mor.factor_incl _
  qp := by
    apply (v.part X).incl_monic.cancel.mp
    have h := s.api.part hx
    unfold part
    rw (transparency := .instances) [Mor.seq_assoc, Mor.factor_incl, Mor.aid_seq,
      h.in_proj h.isLocal]

def Factor.iso {Z} (F : Factor v X Y) (G : Factor v X Z) : IsoA Y Z where
  hom := F.q ≫ₐ G.p
  inv := G.q ≫ₐ F.p
  hom_inv := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc G.p, G.pq, ← F.pq, Mor.seq_assoc, F.qp,
      Mor.seq_aid, F.qp]
  inv_hom := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc F.p, F.pq, ← G.pq, Mor.seq_assoc, G.qp,
      Mor.seq_aid, G.qp]

def part_self (hx : v.IsLocal X) : IsoA (v.part X).obj X :=
  let h := s.under.isLocal hx
  (s.factor h).iso {
    p := aid _
    q := aid _
    qp := Mor.aid_seq _
    pq := by simpa only [Mor.aid_seq] using
      ((s.api.part h).in_proj hx (aid X)).symm
  }

def part_window (a b) : IsoA (v.part (u.window a b)).obj (v.window a b) :=
  (s.factor (u.isLocal_window ..)).iso
    ⟨_, _, s.api.proj_in a b, s.api.in_proj ..⟩

def part_tensor (hx : u.IsLocal X) (Y : R.C) :
    IsoA (v.part (Y ⊗ₒ X)).obj (Y ⊗ₒ (v.part X).obj) :=
  let F := s.factor hx
  (s.factor (hx.tensor_left Y)).iso {
    p := (tLeft Y).map F.p
    q := (tLeft Y).map F.q
    pq := by rw [← AF.map_seq, F.pq, s.api.tensor_right hx]; rfl
    qp := by rw [← AF.map_seq, F.qp, AF.map_aid]; rfl
  }

namespace Factor

variable {Z A B C : R.C} (F : Factor v X A) (G : Factor v Y B)
  (H : Factor v Z C)

theorem qp_apply (x) : F.p (F.q x) = x := by rw [← Mor.seq_apply, qp, Mor.aid_apply]

theorem monic : F.q.Monic :=
  Function.LeftInverse.injective F.qp_apply

def transfer (f : Mor X Y) : Mor A B := F.q ≫ₐ f ≫ₐ G.p

theorem transfer_p {f : Mor X Y} (h : v.partProj X ≫ₐ f = f ≫ₐ v.partProj Y)
    (x) : F.transfer G f (F.p x) = G.p (f x) := by
  rw [← Mor.seq_apply, transfer, ← Mor.seq_assoc, pq, ← Mor.seq_assoc, h,
    ← G.pq, Mor.seq_assoc, Mor.seq_assoc, qp, Mor.seq_aid, Mor.seq_apply]

theorem q_transfer {f : Mor X Y} (h : v.partProj X ≫ₐ f = f ≫ₐ v.partProj Y)
    (x) : G.q (F.transfer G f x) = f (F.q x) := by
  rw [← Mor.seq_apply, transfer, Mor.seq_assoc, Mor.seq_assoc, pq, ← h, ← F.pq,
    Mor.seq_assoc, ← Mor.seq_assoc, qp, Mor.aid_seq, Mor.seq_apply]

theorem short {f : Mor X Y} {g : Mor Y Z}
    (hf : v.partProj X ≫ₐ f = f ≫ₐ v.partProj Y)
    (hg : v.partProj Y ≫ₐ g = g ≫ₐ v.partProj Z)
    (h : ShortExactA f g) :
    ShortExactA (F.transfer G f) (G.transfer H g) where
  monic := by
    intro x y e
    have := congrArg G.q e
    rw [F.q_transfer G hf, F.q_transfer G hf] at this
    exact F.monic (h.monic this)
  epic := by
    intro z
    obtain ⟨y,hy⟩ := h.epic (H.q z)
    exact ⟨G.p y, by rw [G.transfer_p H hg, hy, qp_apply]⟩
  exact := by
    intro y
    rw [← H.monic.eq_iff, Mor.map_zero, G.q_transfer H hg, h.exact]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨F.p x, by rw [F.transfer_p G hf, hx, qp_apply]⟩
    · rintro ⟨x,hx⟩
      exact ⟨F.q x, by rw [← F.q_transfer G hf, hx]⟩

end Factor

include s

theorem part_local (hx : u.IsLocal X) : v.IsLocal (v.part X).obj :=
  (s.api.part hx).isLocal

theorem part_short {Z} {f : Mor X Y} {g : Mor Y Z} (hy : u.IsLocal Y)
    (h : ShortExactA f g) :
    ∃ (i : Mor (v.part X).obj (v.part Y).obj) (p : Mor (v.part Y).obj (v.part Z).obj),
      ShortExactA i p := by
  have hx := hy.of_monic h.monic
  have hz := hy.of_epic h.epic
  exact ⟨_, _, (s.factor hx).short (s.factor hy) (s.factor hz)
    ((s.api.part hx).natural (s.api.part hy) f)
    ((s.api.part hy).natural (s.api.part hz) g) h⟩

end SectorOf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
