module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Spot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gap

/-!
# Building an atlas on the paid cap by gap refinement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local
open Near

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]

abbrev Spot.proj (s : Spot p V) := s.act 1

lemma Spot.idem (s : Spot p V) : s.proj * s.proj = s.proj := by
  rw [proj,← map_mul,one_mul]

namespace Pan

variable (m : Mesh (Torch p) V) (P : Spot p V → Prop)

structure Frame (a : AddMonoid.End V) where
  I : Type
  [finite : Fintype I]
  spot : I → Spot p V
  ok (i) : (spot i).Ok m
  accept (i) : P (spot i)
  sum : ∑ i, (spot i).proj = a
  orth (i j) : i ≠ j → (spot i).proj * (spot j).proj = 0

attribute [instance] Frame.finite

abbrev Built (a) := Nonempty (Frame m P a)

lemma zero : Built m P 0 := by
  exact ⟨Empty,Empty.elim,fun i => i.elim, fun i => i.elim, by simp,fun i => i.elim⟩

variable {m P} {a b : AddMonoid.End V}

lemma single (s : Spot p V) (ok : s.Ok m) (accept : P s) (proj : s.proj = a) :
    Built m P a :=
  ⟨Unit,fun _ => s,fun _ => ok,fun _ => accept,by simpa,
    fun _ _ ne => (ne rfl).elim⟩

lemma Frame.disjoint (X : Frame m P a) (Y : Frame m P b)
    (h : a * b = 0) (i j) : (X.spot i).proj * (Y.spot j).proj = 0 := by
  have x : (X.spot i).proj * a = (X.spot i).proj := by
    refine Eq.trans (congrArg (_ * ·) X.sum.symm) ?_
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Spot.idem]
    exact fun _ _ ne => X.orth _ _ (Ne.symm ne)
  have y : b * (Y.spot j).proj = (Y.spot j).proj := by
    refine Eq.trans (congrArg (· * _) Y.sum.symm) ?_
    rw [Finset.sum_mul,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Spot.idem]
    exact fun _ _ => Y.orth _ _
  rw [← x,← y,mul_assoc,← mul_assoc a,h,zero_mul,mul_zero]

lemma join (ha : Built m P a) (hb : Built m P b) (ab : a * b = 0) (ba : b * a = 0) :
    Built m P (a+b) := by
  obtain ⟨X⟩ := ha
  obtain ⟨Y⟩ := hb
  refine ⟨X.I ⊕ Y.I, Sum.elim X.spot Y.spot,
    Sum.rec X.ok Y.ok, Sum.rec X.accept Y.accept, ?_,?_⟩
  · simp [Fintype.sum_sum_type,X.sum,Y.sum]
  · rintro (i|i) (j|j) ne
    · exact X.orth _ _ (ne ∘ congrArg _)
    · exact X.disjoint Y ab _ _
    · exact Y.disjoint X ba _ _
    · exact Y.orth _ _ (ne ∘ congrArg _)

lemma atlas (h : Built m P 1) : ∃ A : Atlas m, ∀ i, P (A.atSpot i) := by
  obtain ⟨X⟩ := h
  exact ⟨⟨X.I, X.spot,X.ok,X.sum,X.orth⟩,X.accept⟩

variable (m P)

abbrev shineX := m.x.action.comp (ignite p)
abbrev shineY := m.y.action.comp (ignite p)

def beam (I J : Gap p) : AddMonoid.End V :=
  shineX m I.zone.ind * shineY m J.zone.ind

lemma commute (f g) : shineY m g * shineX m f = shineX m f * shineY m g :=
  AddMonoidHom.ext fun v => (m.commute _ _ v).symm

lemma beam_mul (I J I' J') :
    beam m I J * beam m I' J' =
    shineX m (I.zone ⊓ I'.zone).ind * shineY m (J.zone ⊓ J'.zone).ind := by
  unfold beam
  rw [Sector.ind_inf,Sector.ind_inf,map_mul,map_mul,mul_assoc,← mul_assoc (shineY m _),
    commute,mul_assoc,mul_assoc]

lemma x_join (J) : ∀ I K L, Cell.Join I K L →
    Built m P (beam m I J) → Built m P (beam m K J) → Built m P (beam m L J) := by
  intro I K L h hi hk
  rw [show beam m L J = beam m I J + beam m K J from by
    unfold beam; rw [h.zone_ind,map_add,add_mul]]
  apply join hi hk
  · rw [beam_mul,h.zone_disjoint.eq_bot,Sector.ind_bot,map_zero,zero_mul]
  · rw [beam_mul,h.zone_disjoint.symm.eq_bot,Sector.ind_bot,map_zero,zero_mul]

lemma y_join (I) : ∀ J K L, Cell.Join J K L →
    Built m P (beam m I J) → Built m P (beam m I K) → Built m P (beam m I L) := by
  intro J K L h hj hk
  rw [show beam m I L = beam m I J + beam m I K from by
    unfold beam; rw [h.zone_ind,map_add,mul_add]]
  apply join hj hk
  · rw [beam_mul,h.zone_disjoint.eq_bot,Sector.ind_bot,map_zero,mul_zero]
  · rw [beam_mul,h.zone_disjoint.symm.eq_bot,Sector.ind_bot,map_zero,mul_zero]

lemma stitch (fine : Gap p → Prop)
    (induct : ∀ Q : Gap p → Prop, (∀ I J K, Cell.Join I J K → Q I → Q J → Q K) →
        (∀ I, fine I → Q I) → ∀ I, Q I)
    (small : ∀ I J, fine I → fine J → Built m P (beam m I J)) :
    ∃ A : Atlas m, ∀ i, P (A.atSpot i) := by
  let K : Gap p := Cell.full (Real.log_pos
    (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have frame : Built m P (beam m K K) :=
    induct (fun I => Built m P (beam m I K)) (x_join m P K)
      (fun I i => induct (fun J => Built m P (beam m I J)) (y_join m P I)
        (fun J j => small I J i j) K) K
  have : beam m K K = 1 := by simp [beam,K]
  rw [this] at frame
  exact atlas frame

end Pan

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
