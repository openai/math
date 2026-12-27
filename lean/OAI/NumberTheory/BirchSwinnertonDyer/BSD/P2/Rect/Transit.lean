module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Anchor


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type} [Finite I]

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable [Length C] [Length.Complete C]
variable {V : Net (I → Pole) C} {o : I → ℝ} {c : ℝ}
variable {B D E : I → Pole} {i j : I} {P Q : Pole} {q : Seam}
variable {τ : ℝ} {r : Rig τ}
variable {x z y : I} {p : Packet q} {s : ℝ}

theorem Loaded.disjoint (l : Loaded o c V) (h : i ≠ j) (hp : 0 ≤ q) (hn : q ∈ nulls Seam)
    (g : 0 ≤ P) (w : wd o B i - q.mu ≤ mass P) :
    Disjoint (pairKernel V B i j q) (cut V B i g) := by
  classical
  rw [disjoint_iff,inf_comm,cut,← push_pull,l.pullback h hp hn,
      ← seamKernel_pair _ _ h q]
  suffices seamKernel V (lower B i P) (SeamTuple.pair i j q) = ⊥ by rw [this,push_bot]
  rw [← size_eq_zero,l.full h hp hn _,vol_zero i, mul_zero]
  rw [lower_self,Pi.sub_apply,SeamTuple.offset_pair h,_root_.ite_eq_left rfl,map_sub]
  change mass (B i) - mass P + (o i - q.mu) ≤ 0
  unfold wd at w
  linarith

lemma Loaded.cross (l : Loaded o c V) (h : i ≠ j)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (wp : mass P ≤ wd o B i) (wq : mass Q ≤ wd o B j) :
    dirDist (query V B i j hp hq) (cut V B i hp) =
      coeff o c B i j * (mass P * (wd o B j - mass Q)) := by
  rw [query,sup_comm,dirDist_sup_of_le _ le_rfl,dirDist,inf_comm,← vessel,
      l.box.vessel_image _ h,cut,l.toMeasured.size_image,l.toMeasured.size_image]
  have wi : 0 ≤ wd o (lower B j Q) i := by
    rw [wd_lower_ne _ _ _ h]; exact (map_nonneg mass hp).trans wp
  have wi' : 0 ≤ wd o (lower (lower B i P) j Q) i := by
    rw [wd_lower_ne _ _ _ h,wd_lower]; exact sub_nonneg.mpr wp
  rw [vol_coeff h wi (by rw [wd_lower]; exact sub_nonneg.mpr wq),
      vol_coeff h wi' (by rw [wd_lower,wd_lower_ne _ _ _ h.symm]; exact sub_nonneg.mpr wq),
      coeff_lower', coeff_lower', coeff_lower,
      wd_lower_ne _ _ _ h,wd_lower,
      wd_lower_ne _ _ _ h,wd_lower,wd_lower,wd_lower_ne _ _ _ h.symm]
  ring

namespace Rig.Deck

lemma plain (d : r.Deck p s) (l : Loaded o c V) (h : z ≠ y)
    (wz : wd o B z = r.m) (wy : 1 ≤ wd o B y) :
    CloseLegs
      (cut V (B+p.shift z y) z (r.Z 0).nonneg)
      (leg V B (le_refl (p.shift z y)) (SeamTuple.pair z y q))
      (leg V B (p.nonneg z y) 0)
      τ (c * vol o B) := by
  rw [leg_same,seamKernel_pair _ _ h]
  have rz : wd o (B+p.shift z y) z = r.m + q.mu := by
    rw [wd_add,p.shift_left h,p.wa,wz]
  have ry : wd o (B+p.shift z y) y = wd o B y + q.transpose.mu := by
    rw [wd_add,p.shift_right h,p.wh]
  have wm : mass (r.Z 0).pole = r.m := r.wid 0
  constructor
  · apply l.disjoint h p.nn p.nul
    rw [rz,wm,add_sub_cancel_right]
  · apply leg_disjoint
    have oz : Off ((B+p.shift z y) z - (B+0) z) (r.Z 0).pole := by
      simpa [h] using d.clear.off 0
    rw [l.box.pull_cut _ _ oz.trims,l.box.cut_bot _ (by
      change wd o (B+0) z ≤ _; rw [add_zero,wz,wm])]
    exact disjoint_bot_right
  · refine (dirDist_mono (sup_le (l.box.le_query h q.continuous (d.back 0)
      (r.Z 0).nonneg (d.off 0).left) ?_) le_rfl).trans ?_
    · rw [leg_zero]
      refine (image_le_cut V _ ?_).trans le_sup_right
      rw [le_sub_iff_add_le,add_zero,Pi.add_apply,p.shift_right h]
      exact add_le_add le_rfl d.extendsR
    have ez := mu_nonneg p.nn
    have er := loss (transpose_mu_nonneg p.nn) r.pos
    have stat : coeff o c (B+p.shift z y) z y = coeff o c B z y :=
      coeff_congr (fun k kz ky => by simp [wd_add,kz,ky])
    rw [l.cross h _ _ (by rw [wm,rz]; linarith) (by rw [d.wr,ry]; linarith),
        stat,ry,d.wr,wm,
        vol_coeff h (wz.symm ▸ r.mpos.le) (by linarith),wz,
        mul_left_comm (1+τ),mul_left_comm (1+τ)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ r.mpos.le) (l.cnn ..)
    linarith [le_posPart (q.transpose.mu - τ),mul_le_mul_of_nonneg_left wy r.pos.le]

end Rig.Deck

namespace Packet

variable (p)

def roof (p : Packet q) (x z y : I) : I → Pole :=
  p.shift x y + oneAx z p.A

lemma roof_eq {I : Type} [Finite I] {q : Seam} (p : Packet q) (x z y : I) :
    p.roof x z y = p.shift z y + oneAx x p.A := by
  unfold roof shift
  ac_rfl

lemma base (x z y : I) : p.shift x y ≤ p.roof x z y :=
  le_add_of_nonneg_right (oneAx_nn _ p.na)

lemma spare (x z y : I) : p.shift z y ≤ p.roof x z y :=
  (p.roof_eq x z y).symm ▸ le_add_of_nonneg_right (oneAx_nn _ p.na)

def jointLeg (p : Packet q) (V : Net (I → Pole) C) (x z y : I) (B) :
    Subobject (V.obj (B+p.roof x z y)) :=
  leg V B (p.base x z y) (SeamTuple.pair x y q) ⊔
  leg V B (p.spare x z y) (SeamTuple.pair z y q)

end Packet

namespace Rig.Deck

variable (d : r.Deck p s) (l : Loaded o c V)
variable (xz : x ≠ z) (xy : x ≠ y) (zy : z ≠ y)
include d l xz xy zy

omit xy zy in
lemma disjoint_base :
    (xy : x ≠ y) → (zy : z ≠ y) → (wz : wd o B z = r.m) →
    Disjoint (leg V B (p.base x z y) (SeamTuple.pair x y q))
      (r.fog V x z (B+p.roof x z y)) := by
  intro _ zy wz
  apply disjoint_leg l.box xz
  · simp [Packet.roof,xz,Clear.zero]
  · simpa [Packet.roof] using d.clear
  · rw [r.fog_bot l.box _ (by simp [wd_add,xz.symm,zy,wz])]
    exact disjoint_bot_right

lemma disjoint_spare (wz : wd o B z = r.m) :
    Disjoint (leg V B (p.spare x z y) (SeamTuple.pair z y q))
      (r.fog V x z (B+p.roof x z y)) := by
  apply disjoint_leg l.box xz
  · simpa [p.roof_eq] using d.clear
  · simp [p.roof_eq,xz.symm,Clear.zero]
  rw [seamKernel_pair _ _ zy,disjoint_iff]
  apply r.x_detect l.box x
  intro k
  refine (inf_le_inf le_rfl (r.fog_le _ _ _ _ k)).trans ?_
  apply (avoids_pairKernel V _ xz xy _).of_disjoint (avoids_cut V _ xz _) l.box
  apply l.disjoint zy p.nn p.nul
  rw [wd_add,wz,p.shift_left zy,p.wa,add_sub_cancel_right]
  exact (r.wid k).ge

omit xz xy zy in
lemma le_shadow :
    (xz : x ≠ z) → (xy : x ≠ y) → (zy : z ≠ y) → ∀ (B : I → Pole) (k : ℕ),
    p.jointLeg V x z y B ≤
      query V _ x z (r.X k).nonneg (r.Z k).nonneg ⊔ cut V _ y (d.off k).left := by
  intro _ xy zy B k
  rw [Packet.jointLeg,leg,leg,seamKernel_pair _ _ xy,seamKernel_pair _ _ zy]
  apply sup_le
  · refine (push_mono _ (l.box.le_query xy q.continuous (d.backX k)
      (r.X k).nonneg (d.off k).left)).trans ?_
    exact (query_go ..).push_le.trans (sup_le_sup le_sup_left le_rfl)
  · refine (push_mono _ (l.box.le_query zy q.continuous (d.back k)
      (r.Z k).nonneg (d.off k).left)).trans ?_
    exact (query_go ..).push_le.trans (sup_le_sup le_sup_right le_rfl)

/-- Detector budgeting. -/
lemma detect (w : wd o (B+p.roof x z y) y ≤ s + q.transpose.mu) :
    dirDist (p.jointLeg V x z y B) (r.fog V x z _) ≤
      ∑ k, dirDist (p.jointLeg V x z y B)
        (r.fog V x z _ ⊔ cut V _ y (d.run.tick k).nonneg) := by
  apply dir_sum
  intro U hu t
  apply le_iInf
  intro k
  have test := l.box.query_meet_sum xz xy zy (r.X k).nonneg (r.Z k).nonneg
    (fun i => (d.run.tick i).nonneg) d.run.disj
    (fun i => (t i).trans (sup_le_sup (r.fog_le _ _ _ _ k) le_rfl))
  have full := le_inf (hu.trans (d.le_shadow l xz xy zy B k)) test
  rw [l.box.query_meet _ xz xy zy, l.box.cut_bot _ ?_,sup_bot_eq] at full
  · exact full
  · refine w.trans ?_
    change _ ≤ mass (d.R k ⊔ d.run.pole)
    rw [(d.off k).sup_eq_add,map_add,d.wr,d.length]
    linarith only [le_posPart (q.transpose.mu - τ)]

omit xz xy zy in
lemma le_vessel :
    (xz : x ≠ z) → (xy : x ≠ y) → (zy : z ≠ y) → ∀ (B : I → Pole) (k : Fin d.run.n),
    p.jointLeg V x z y B ≤
      (vessel V _ x z p.na (d.moves k).nonneg ⊔ vessel V _ x z (d.moves k).nonneg p.na) ⊔
        cut V _ y (d.run.tick k).nonneg := by
  intro _ xy zy B k
  rw [Packet.jointLeg,leg,leg,seamKernel_pair _ _ xy,seamKernel_pair _ _ zy]
  apply sup_le
  · refine (push_mono _ (l.box.le_query xy q.continuous (d.covers k)
      (d.moves k).nonneg (d.run.tick k).nonneg)).trans ?_
    rw [query,push_sup]
    refine sup_le_sup (le_trans ?_ le_sup_right) (cut_go ..)
    refine le_inf (cut_go ..) ((push_le_image ..).trans (image_le_cut V _ ?_))
    simp [← add_assoc, Packet.roof]
  · refine (push_mono _ (l.box.le_query zy q.continuous (d.covers k)
      (d.moves k).nonneg (d.run.tick k).nonneg)).trans ?_
    rw [query,push_sup]
    refine sup_le_sup (le_trans ?_ le_sup_left) (cut_go ..)
    refine le_inf ((push_le_image ..).trans (image_le_cut V _ ?_)) (cut_go ..)
    simp [← add_assoc, p.roof_eq]

lemma close (wx : q.mu + 1 ≤ wd o B x) (wz : wd o B z = r.m)
    (hy : 1 ≤ s) (wy : wd o B y = s) :
    CloseLegs (r.fog V x z (B+p.roof x z y))
      (leg V B (p.base x z y) (SeamTuple.pair x y q))
      (leg V B (p.spare x z y) (SeamTuple.pair z y q))
      (42*τ) (c * vol o B) := by
  refine ⟨d.disjoint_base l xz xy zy wz, d.disjoint_spare l xz xy zy wz, ?_⟩
  let T := B + p.roof x z y
  have tx : wd o T x = wd o B x + mass p.A := by
    simp [T, wd_add, Packet.roof, xy, xz]
  have tz : wd o T z = r.m + mass p.A := by
    simp [T, wd_add, Packet.roof, xz.symm, zy, wz]
  have ty : wd o T y = s + q.transpose.mu := by
    rw [wd_add,wy]
    rw [← p.wh]
    simp [Packet.roof,zy.symm,xy]
  have pos : 0 < wd o T y := by rw [ty]; linarith [transpose_mu_nonneg p.nn]
  let n := c * rest o B {y}
  have nn : 0 ≤ n := mul_nonneg l.toMeasured.nonneg (rest_nonneg ..)
  -- Base volume and exchange unit
  have v1 : c * vol o B = n * s := by
    rw [vol_one o B y,← mul_assoc]
    change n * (wd o B y)⁺ = _
    rw [wy,posPart_eq_self.mpr (by linarith : 0 ≤ s)]
  have v2 : coeff o c T x z * (wd o B x * r.m) = n * wd o T y := by
    let U := B + oneAx y p.H
    have xx : wd o U x = wd o B x := by simp [U,wd_add,xy]
    have zz : wd o U z = r.m := by simp [U,wd_add,zy,wz]
    have yy : wd o U y = wd o T y := by rw [wd_add,oneAx_self,p.wh,ty,wy]
    have ct : coeff o c T x z = coeff o c U x z :=
      coeff_congr (fun k hx hz => by simp [wd_add,T,U,Packet.roof,Packet.shift,hx,hz])
    have cu : rest o U {y} = rest o B {y} :=
      rest_congr (fun k h => by
        have ne : k ≠ y := h
        simp [U,ne])
    rw [ct,← xx,← zz,← vol_coeff xz
        (by rw [xx]; linarith [mu_nonneg p.nn]) (by rw [zz]; exact r.mpos.le),
        vol_one o U y,← mul_assoc,cu]
    change n * (wd o U y)⁺ = _
    rw [yy,posPart_eq_self.mpr pos.le]
  have one (k) :
      dirDist (p.jointLeg V x z y B) (r.fog V x z T ⊔ cut V T y (d.run.tick k).nonneg) ≤
        (1+40*τ)*n * mass (d.run.tick k).pole := by
    refine (dirDist_mono (d.le_vessel l xz xy zy B k) le_rfl).trans ?_
    rw [dirDist_sup_of_le _ le_sup_right]
    have av : ∀ {P Q} (hp : 0 ≤ P) (hq : 0 ≤ Q), Avoids V T y (vessel V T x z hp hq) :=
      fun hp hq => (avoids_cut V T xy.symm hp).inf (avoids_cut V T zy.symm hq)
    refine ((av _ _).sup (av _ _)).gap_le (r.fog_avoids _ _ xy.symm zy.symm)
      l.box _ pos ?_
    rw [mul_assoc,← wd,← v2,mul_left_comm,← mul_assoc (1+40*τ)]
    apply exchange l xz d.mobile (d.moves k) _ _ _ tx tz
    · rw [p.wa]; exact wx
    · rw [p.wa,d.wp]; exact le_posPart _
    · rw [p.wa,d.wp]; exact loss (mu_nonneg p.nn) r.pos
  refine (d.detect l xz xy zy ty.le).trans ((Finset.sum_le_sum (fun k _ => one k)).trans ?_)
  rw [← Finset.mul_sum, ← map_sum, ← TickRun.pole,d.length,v1,
      mul_assoc,mul_left_comm,mul_left_comm (1+42*τ)]
  refine mul_le_mul_of_nonneg_left ?_ nn
  linarith only [r.pos,mul_le_mul_of_nonneg_left r.small r.pos.le,
    mul_le_mul_of_nonneg_left hy r.pos.le]

end Rig.Deck

/-- Region for single-seam comparisons. -/
def Zone (o : I → ℝ) (x z y : I) (q : Seam) (S m : ℝ) (B : I → Pole) : Prop :=
  Strip o x z q.mu m B ∧ 1 ≤ wd o B y ∧ wd o B y ≤ S

theorem Loaded.transit (l : Loaded o c V)
    (xz : x ≠ z) (xy : x ≠ y) (zy : z ≠ y)
    (hτ : 0 < τ) (ht : τ ≤ 1/100) (hp : 0 ≤ q) (hn : q ∈ nulls Seam)
    (hs : 0 ≤ s) :
    ∃ m, 0 < m ∧ ∃ p : Packet q,
      NearRanks o c (Zone o x z y q s m) (43*τ) (p.mark V x y) (ranks V) := by
  obtain ⟨r,p,⟨d⟩⟩ := Rig.prepare hτ ht hp hn hs
  refine ⟨_,r.mpos,p,?_⟩
  rw [show 43*τ = 42*τ + τ by ring]
  apply NearRanks.trans (S := p.mark V z y)
  · refine nearRanks_of_close l.toMeasured (by positivity) (p.ready l xy) (p.ready l zy)
      (p.base x z y) (p.spare x z y) (fun g => r.fog_go V x z g) ?_
    rintro B ⟨⟨wx,wz⟩,wy,we⟩
    obtain ⟨u⟩ := d.smaller (by linarith) we
    exact u.close l xz xy zy wx wz wy rfl
  · rw [← imprint_zero]
    refine nearRanks_of_close l.toMeasured hτ.le (p.ready l zy)
      (.zero l.toMeasured (fun i => by simp)) le_rfl (p.nonneg z y)
      (fog := fun B => cut V B z (r.Z 0).nonneg) (fun g => cut_go ..) ?_
    rintro B ⟨⟨-,wz⟩,wy,-⟩
    exact d.plain l zy wz wy

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
