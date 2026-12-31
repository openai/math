module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Radii.Radial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Gusset

/-! Quotient tape/spine. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ}

variable {G : Type} {Y : Yard B L}

namespace Yard

abbrev reel (Y : Yard B L) : Radii B := ⟨Y.bolt.T,Y.bolt.radT⟩

lemma spine (Y : Yard B L) (σ) : Y.reel.Spine σ 1 where
  neutral h := (Y.valid 1).neutral h
  rank h := by rw [one_mul]; simpa [Sb.rk_top] using! Shirt.tape_rk Y h
  refl _ h := by
    unfold Radii.gen reel
    dsimp
    rw [(Y.valid 1).radT_self _ h,Bundle.map_aid]
  trans _ h l k := by
    unfold Radii.gen reel
    dsimp
    rw [←Bundle.map_seq,(Y.valid 1).radT_trans _ h l k]
  comm _ _ h l r e := by
    unfold Radii.gen reel
    dsimp
    rw [←Bundle.map_seq,←Bundle.map_seq,(Y.valid 1).radT_comm _ _ h l r e]
  pair _ _ d u v e := by
    obtain ⟨a,x,y,_⟩ := twin_int _ _ _ ((Y.valid 1).twoPrime d u v e)
    exact (y ▸ x ▸ a.split.disjoint.symm)

end Yard

lemma Lucid.epic {A : B.R.Bundle} {X} (h : Lucid A X) :
    ∃ (Q : B.R.Bundle) (f : Mor A.obj Q.obj), f.Epic ∧
      (A.map Q f).ker = X ∧ Q.Neutral :=
  ⟨_,_,(A.sat X).proj_epic,by rw [h.rational.quotBundle_map,Sb.ker_proj],h.quotient⟩


lemma descend {R : Arith} (A C D : R.Bundle) {q : Mor A.obj C.obj}
    (m : q.Epic) (r : Mor A.obj D.obj)
    (k : (A.map C q).ker ≤ (A.map D r).ker) :
    ∃ f : Mor C.obj D.obj, A.map D r = A.map C q ≫ₐ C.map D f := by
  obtain ⟨d,e⟩ := (A.epic_map C m).exists_desc _ k
  have l : C.Integral D d := Bundle.integral_of_epic A C D _ m _ ⟨_,e.symm⟩
  obtain ⟨f,rfl⟩ := l
  exact ⟨_,e.symm⟩

namespace Shirt
variable {s : Shirt Y G} {N : ℝ} {A : Y.Core}

structure Spool (Y : Yard B L) (N : ℝ) extends Radii B where
  q (w) : Mor (Y.bolt.T (N+w)).obj (obj w).obj

abbrev Spool.Q (t : Spool Y N) (w) :=
  (Y.bolt.T (N+w)).map _ (t.q w)

structure Spun (s : Shirt Y G) (A : Y.Core) (t : Spool Y N) : Prop extends
    t.Spine s.split 1 where
  epic {w} : 0 ≤ w → (t.Q w).Epic
  ker {w} : 0 ≤ w → (t.Q w).ker = A (N+w)
  track : (Y.reel.shift N).Tracks t.toRadii s.split t.Q

variable [Fintype G] [Nonempty G] [Full B.R]

lemma Insert.spool (n : 0 ≤ N) (h : s.Insert N A) :
    ∃ t : Spool Y N, s.Spun A t := by
  let x := Y.reel.shift N
  choose F q ok using show ∀ w, ∃ (F : B.R.Bundle) (q : Mor (x.obj w).obj F.obj),
      0 ≤ w → q.Epic ∧ ((x.obj w).map F q).ker = A (N+w) ∧ F.Neutral from by
    intro w
    by_cases p : 0 ≤ w
    · obtain ⟨F,q,g⟩ := (h.lucid (le_add_of_nonneg_right p)).epic
      exact ⟨_,_,fun _ => g⟩
    · exact ⟨B.R.unit,0,fun i => (p i).elim⟩
  let Q w := (x.obj w).map _ (q w)
  have m w (a : 0 ≤ w) : (Q w).Epic := Bundle.epic_map _ _ (ok w a).1
  have k w (a : 0 ≤ w) : (Q w).ker = A (N+w) := (ok w a).2.1
  have keep {p u w} (i : p ∈ s.split) (a : 0 ≤ u) (l : u ≤ w) :
      (x.gen p u w).push (Q w).ker = (Q u).ker := by
    rw [k u a,k w (a.trans l)]
    exact h.rad i (by linarith) (by linarith)
  choose r e using show ∀ p u w, ∃ f, p ∈ s.split → 0 ≤ u → u ≤ w →
      x.gen p u w ≫ₐ Q u = Q w ≫ₐ (F w).map (F u) f from by
    intro p u w
    by_cases good : p ∈ s.split ∧ 0 ≤ u ∧ u ≤ w

    · obtain ⟨i,a,l⟩ := good
      refine (descend _ _ _ (ok w (a.trans l)).1 (x.rad p u w ≫ₐ q u) ?_).imp ?_
      · rw [Bundle.map_seq _ (x.obj u),Mor.ker_seq, ←Mor.push_le_iff]
        exact (keep i a l).le
      · rw [Bundle.map_seq _ (x.obj u)]
        exact fun _ g _ _ _ => g
    · exact ⟨0,fun i a l => (good ⟨i,a,l⟩).elim⟩
  let t : Spool Y N := ⟨⟨F,r⟩,q⟩
  have rnk w (a : 0 ≤ w) : rk (Q w).ker = N := by
    rw [k w a]; exact h.rank n (by linarith)
  have tr : x.Tracks t.toRadii s.split Q := fun i a l => e _ _ _ i a l
  have sp := Y.spine s.split
  have sq := sp.toSquare.shift n
  refine ⟨t,⟨tr.quot m sq,?_,fun a => (ok _ a).2.2,?_⟩,fun a => m _ a,fun a => k _ a,tr⟩
  · intro w a
    have v : rk ((Q w).push ⊤) + rk (⊤ ⊓ (Q w).ker) = rk (⊤ : (Y.bolt.T (N+w)).Cut) :=
      (len _).sb_push_add ..
    rw [top_inf_eq, rnk w a,tape_rk Y (add_nonneg n a), Mor.push_top,
      (m w a).range, Sb.rk_top] at v
    rw [one_mul]
    exact add_left_cancel ((add_comm ..).trans v)
  · intro p q u v w i j d a b z
    exact tr.quot_pair m sq keep rnk i j a b z (sp.disjoint i j d (add_nonneg n a)
      (by linarith) (by linarith) (by linarith))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
