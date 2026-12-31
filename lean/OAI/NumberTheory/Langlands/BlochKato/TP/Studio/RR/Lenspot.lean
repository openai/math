module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Booth

/-!
# Second comparison at one z probe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

structure Token (p : Seam K) (e m : ℝ) (D G I : Pole K) : Prop where
  nn : 0 ≤ D
  width : mass D = p.flip.mass
  disj : Apart I G
  i : mass I = m
  g : mass G = p.mass
  hit : ∃ j ≤ D, p.Grip I j ∧ mass j = p.flip.mass - e

theorem token {p : Seam K} {e m : ℝ} {D}
    (ha : 0 ≤ p.mass) (wd : mass D = p.flip.mass) (hs : Spot p e m D) :
    ∃ G I, Token p e m D G I := by
  obtain ⟨I,j,h,w,l,c⟩ := hs
  obtain ⟨G,ap,m⟩ := fresh h.left ha
  exact ⟨G,I,h.right.trans l,wd,ap,w,m,j,l,h,c⟩

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L]
namespace Booth
variable {R : Rates K} {t : Weight} {W : Box (Pole K) → L}
  {p : Seam K} {e m : ℝ} {A S : Pole K} {F : Profile K} {x y z : ℕ}
  (b : Booth R t W x y z p e m A S F)
variable {B : Box (Pole K)} {r s : ℝ}

abbrev N (_ : Booth R t W x y z p e m A S F) (D G : Pole K) (B) :=
  W (cut (cut (cut B x A) y D) z G)

abbrev den (_ : Booth R t W x y z p e m A S F) (I : Pole K) (B) :=
  W (cut (cut B x A) z I)

theorem mono_n (D G) : Monotone (b.N D G) :=
  fun _ _ le => b.rect.mono (cut_mono (cut_mono (cut_mono le)))

theorem mono_den (I) : Monotone (b.den I) :=
  fun _ _ le => b.rect.mono (cut_mono (cut_mono le))

variable {D G I : Pole K}

private theorem rank_formula (ht : b.Height B r s) (wg : mass G = p.mass)
    {c} (eq : s + p.flip.mass - mass D = c) (nc : 0 ≤ c) :
    rk (b.N D G B) = m * (r*c) * (t.atBox B).coeff {y,z,x} := by
  unfold N
  rw [b.rect.len,b.toAx.vol,t.w_cut,t.w_away b.zy.symm,t.w_away b.zx.symm,
    t.w_away b.zx,t.w_away b.xy.symm,t.w_cut,t.w_away b.zy,t.w_cut,t.w_away b.xy,
    ht.wx,ht.wy,ht.wz,eq,b.widthA,wg,add_sub_cancel_left,add_sub_cancel_right,
    max_eq_left nc,max_eq_left ht.rn,max_eq_left b.disc.pos.le,
    t.coeff_cut (by simp), t.coeff_cut (by simp), t.coeff_cut (by simp)]
  ring

theorem rank_n (ht : b.Height B r s) (c : Token p e m D G I) :
    rk (b.N D G B) = m * (r*s) * (t.atBox B).coeff {y,z,x} :=
  rank_formula b ht c.g (by rw [c.width,add_sub_cancel_right]) ht.sn

variable [OrderBot L] [Valley L]

theorem inj_n (w : (t.atBox B).w z = p.mass + m) (c : Token p e m D G I) :
    Disjoint (b.N D G B) (b.den I B) :=
  Disjoint.mono_left (b.rect.mono (cut_mono (cut_le c.nn)))
    (b.rect.disjoint c.disj.symm (by rw [c.i,c.g,t.w_away b.zx.symm,w]))

theorem spot_v [Fine K] [HaveEdgeGeometry] (w : (t.atBox B).w z = p.mass + m)
    (c : Token p e m D G I) : Disjoint (b.V B) (b.den I B) := by
  unfold V den
  rw [disjoint_comm,disjoint_iff,b.price.soak_pull b.zy b.hush (cut_le c.disj.left)]
  apply (b.price.soak_rect b.zy b.hush).zero
  rw [t.drench_atBox,Weight.drench_i _ b.zy,t.w_away b.zx.symm,w,c.i,add_sub_cancel_left]

theorem one_cost (ht : b.Height B r s) (c : Token p e m D G I) :
    gap (b.V B ⊔ b.N D G B) (b.den I B) ≤
      m * (r*(s+e)) * (t.atBox B).coeff {y,z,x} := by
  obtain ⟨j,l,g,v⟩ := c.hit
  have le : b.V B ⊔ b.N D G B ≤ b.N j G B ⊔ b.den I B := by
    apply sup_le
    · refine (sieve_hit g).trans (sup_le le_sup_right ?_)
      refine (b.rect.crt (i := z) c.disj.symm ?_).ge.trans
        (sup_le_sup le_rfl (b.rect.mono (cut_mono (cut_le g.right))))
      rw [c.g,c.i,t.w_away b.zy.symm,t.w_away b.zx.symm, ht.wz]
    · exact (b.rect.mono (cut_mono (cut_anti l))).trans le_sup_left
  rw [← rank_formula b (D := j) ht c.g (by rw [v]; ring) (add_nonneg ht.sn b.pos.le)]
  exact (gap_le le).trans (sub_le_self _ (rk_nn _))

end Booth
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
