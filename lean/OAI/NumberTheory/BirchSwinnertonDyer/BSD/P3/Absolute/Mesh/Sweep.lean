module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Arm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

/-!
# Sweep: triangularity and global strip interpolation

Move from the corner along the slope −1 line. At each step, modulo the
kernel, interpolation on a new subcorner returns us to the previous
arm — except for a thin error region. Its rank cost tends to zero
(after cutting to bounded spectator windows). This reaches the whole
high region.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}

namespace Mesh
open Shape
variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}
variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

variable (M : Mesh I L) {q r : Shape I} {Z Z' : Zone I} {x y : I → ℝ}
variable {e f : Edge I} {i j : I} {a b s t u δ : ℝ}
variable {A B : Band}


lemma advance (hd : δ ≤ A.width) (low : A.lo + t + A.width < s) :
    M.paint (arm e A s t) ≤
      M.K e A.width ⊔ (M.paint (arm e A s (t+δ)) ⊔
        M.paint (arm e A s t ⊓ (high e.pair (s+δ))ᶜ)) := by
  let B := A.move (s-t-A.width)
  have eq : s = B.lo + t + B.width := by dsimp [B,Band.move]; ring
  have bw : B.width = A.width := rfl
  have le : A.lo ≤ B.lo := by linarith
  have cover : arm e A s t ≤ arm e A s (t+δ) ⊔ arm e B s t := by
    apply Zone.le_def.mpr
    intro x hx
    rw [Zone.mem_sup,mem_arm,mem_arm]
    obtain ⟨high,xi,xj⟩ := mem_arm.mp hx
    rcases le_total (t+δ) (x e.j) with h|h
    · exact .inl ⟨high,xi,h⟩
    · exact .inr ⟨high,by linarith,xj⟩
  refine M.paint_unite cover (le_sup_left.trans le_sup_right)
    ((M.arm_corner eq.le).trans (sup_le_sup le_rfl ?_))
  rw [← paint_sup]
  apply M.paint_mono
  apply Zone.le_def.mpr
  simp only [Zone.mem_inf,Band.mem_cut,ax_apply,Band.mem,mem_arm,Zone.mem_sup,
    Zone.mem_compl, mem_high, Edge.pair_apply,not_le]
  rintro x ⟨⟨_,xi⟩,high,bi,bj⟩
  rcases le_total (t+δ) (x e.j) with h|h
  · exact .inl ⟨high,le.trans bi,h⟩
  · exact .inr ⟨⟨high,le.trans bi,bj⟩,by linarith⟩

lemma sweep (h0 : 0 < δ) (hd : δ ≤ A.width) :
    M.paint (arm e A s t) ≤ M.landing e A s ⊔
        M.paint (arm e A s t ⊓ (high e.pair (s+δ))ᶜ) := by
  have base {t} (h : s ≤ A.lo + t + A.width) :
      M.paint (arm e A s t) ≤ M.landing e A s :=
    (M.arm_corner h).trans (sup_le_sup le_rfl (M.paint_mono (inf_le_inf le_rfl inf_le_left)))
  obtain ⟨n,hn⟩ := exists_lt_nsmul h0 (s-(A.lo+t+A.width))
  induction n generalizing t with
  | zero =>
    rw [zero_smul] at hn
    exact (base (by linarith)).trans le_sup_left
  | succ n ih =>
    rcases le_or_gt s (A.lo+t+A.width) with h|h
    · exact (base h).trans le_sup_left
    rw [succ_nsmul] at hn
    refine (M.advance hd h).trans (sup_le (le_sup_left.trans le_sup_left)
      (sup_le ((ih (t := t+δ) (by linarith)).trans ?_) le_sup_right))
    apply sup_le_sup le_rfl
    exact M.paint_mono (inf_le_inf (fun _ hx =>
      ⟨hx.1,hx.2.1,(le_add_of_nonneg_right h0.le).trans hx.2.2⟩) le_rfl)

lemma error_bdd (k : q.Short) :
    (arm e A s t ⊓ (high e.pair u)ᶜ ⊓ wing e q).Bdd := by
  intro i
  simp only [Zone.mem_inf,Zone.mem_compl,mem_high,mem_arm,Edge.pair_apply,not_le,mem_wing]
  by_cases hi : i = e.i
  · subst i
    refine ⟨A.lo,u-t,?_⟩
    rintro x ⟨⟨⟨_,xi,xj⟩,h⟩,_⟩
    exact ⟨xi,by linarith⟩
  by_cases hj : i = e.j
  · subst i
    refine ⟨t,u-A.lo,?_⟩
    rintro x ⟨⟨⟨_,xi,xj⟩,h⟩,_⟩
    exact ⟨xj,by linarith⟩
  refine ⟨(q i).lo,(q i).lo+(q i).width,fun x hx => ?_⟩
  rw [← Span.range_short (k i)]
  exact hx.2 i ⟨hi,hj⟩

lemma error_small (k : q.Short) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ δ, 0 < δ ∧ δ ≤ A.width ∧
      esize (M.paint (arm e A s t ⊓ (high e.pair (s+δ))ᶜ ⊓ wing e q)) < c := by
  let Z := arm e A s t ⊓ (high e.pair (s+A.width))ᶜ ⊓ wing e q
  obtain ⟨b,hb,small⟩ := M.paint_cont (show Z.Bdd from error_bdd k) (-e.pair) (-s) hc
  let δ := min A.width (-s-b)
  have d : δ ≤ A.width := min_le_left ..
  have d' : δ ≤ -s-b := min_le_right ..
  refine ⟨δ,lt_min A.pos (sub_pos.mpr hb),d,(esize_mono ?_).trans_lt small⟩
  change _ ≤ M.paint (Z ⊓ (high (-e.pair) b ⊓ (high (-e.pair) (-s))ᶜ))
  have nz : e.pair ≠ 0 := by
    intro z
    have h := DFunLike.congr_fun z (fun _ => 1)
    norm_num [Edge.pair_apply] at h
  simp only [paint_inf,(M.paint_neg nz s).2]
  simp only [← paint_inf]
  apply M.paint_mono
  apply Zone.le_def.mpr
  simp only [Z,Zone.mem_inf,Zone.mem_compl,mem_high,LinearMap.neg_apply,not_le]
  rintro x ⟨⟨arm,lo⟩,wing⟩
  exact ⟨⟨⟨arm,by linarith⟩,wing⟩,by linarith,arm.1⟩

lemma sweep_local (k : q.Short) :
    (M.paint (arm e A s t)).push (M.cuts.P (wing e q)) ≤ M.landing e A s := by
  apply (edefect_eq_zero ..).mp
  by_contra nz
  obtain ⟨δ,h0,d,sm⟩ := M.error_small (A := A) (e := e) (s := s) (t := t) k
    (pos_iff_ne_zero.mpr nz)
  refine sm.not_ge ((edefect_mono_left (Subobject.push_mono _ (M.sweep h0 d)) _).trans ?_)
  have le : (M.landing e A s).push (M.cuts.P (wing e q)) ≤ M.landing e A s := by
    rw [landing,Subobject.push_sup,push_paint_cut]
    exact sup_le_sup (M.K_wing e A.pos q) (M.paint_mono inf_le_left)
  rw [Subobject.push_sup,push_paint_cut,sup_comm,edefect_sup_of_le _ le]
  exact edefect_le_esize ..

lemma sweep_exact :
    M.paint (arm e A s t) ≤ M.landing e A s := by
  let T := M.paint (A.cut (ax e.i))
  let H := M.paint (A.cut (ax e.i) ⊓ high e.pair s)
  let U := M.K e A.width ⊔ M.paint (arm e A s t)
  have le : U ≤ M.K e A.width ⊔ T :=
    sup_le le_sup_left ((M.paint_mono (inf_le_right.trans inf_le_left)).trans (M.interp_ray e A))
  suffices T ⊓ U ≤ H by
    refine le_sup_right.trans ((show U ≤ M.K e A.width ⊔ (T ⊓ U) from ?_).trans
      (sup_le_sup le_rfl this))
    rw [← sup_inf_assoc_of_le _ (show _ ≤ U from le_sup_left)]
    exact le_inf le le_rfl
  refine M.wing_test e fun q k => ?_
  refine le_trans (b := (H ⊔ M.K e A.width) ⊓ T) (le_inf ?_ ?_) ?_
  · refine (Subobject.push_mono _ inf_le_right).trans ?_
    unfold U
    rw [Subobject.push_sup,sup_comm H]
    exact sup_le ((M.K_wing e A.pos q).trans le_sup_left) (M.sweep_local k)
  · refine (Subobject.push_mono _ inf_le_left).trans ?_
    unfold T
    rw [push_paint_cut]
    exact M.paint_mono inf_le_left
  · rw [sup_inf_assoc_of_le _ (show H ≤ T from M.paint_mono inf_le_left)]
    exact sup_le le_rfl ((M.strip_disjoint e A).symm.le_bot.trans bot_le)

lemma sweep_ray (e : Edge I) (A : Band) (s : ℝ) :
    M.paint (high e.pair s ⊓ high (ax e.i) A.lo) ≤ M.landing e A s := by
  refine M.paint_orthants 0 fun x _ => (M.paint_mono ?_).trans
    (M.sweep_exact (t := x e.j))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2 e.j⟩

/-- High pair-total admits representatives in any strip still high. -/
public theorem land (e : Edge I) (A : Band) (s : ℝ) :
    M.paint (high e.pair s) ≤
      M.K e A.width ⊔ M.paint (A.cut (ax e.i) ⊓ high e.pair s) := by
  let B := A.move (s-A.lo-A.width)
  have k := M.sweep_ray e.rev B s
  rw [landing, Edge.rev_pair, Edge.rev_i, M.rev] at k
  refine M.paint_unite ?_ (M.sweep_ray e A s)
    (k.trans (sup_le le_sup_left ((M.paint_mono ?_).trans (M.sweep_ray e A s))))
  · apply Zone.le_def.mpr
    simp only [B,Band.move,Zone.mem_sup, Zone.mem_inf,mem_high,ax_apply, Edge.pair_apply]
    intro x hx
    rcases le_total A.lo (x e.i) with h|h
    · exact .inl ⟨hx,h⟩
    · exact .inr ⟨hx,by linarith [A.pos]⟩
  · apply Zone.le_def.mpr
    simp only [Zone.mem_inf, Band.mem_cut,Band.mem,mem_high,ax_apply,
      Edge.pair_apply,B,Band.move]
    rintro x ⟨⟨_,j⟩,high⟩
    exact ⟨high,by linarith⟩

public theorem strip_compl (e : Edge I) (A : Band) :
    IsCompl (M.paint (A.cut (ax e.i))) (M.K e A.width) := by
  refine ⟨M.strip_disjoint e A, codisjoint_iff.mpr (top_unique (M.cover.ge.trans
    (iSup_le fun x => ?_)))⟩
  rw [sup_comm]
  refine (M.box_paint ?_).trans ((M.land e A (x e.i+x e.j)).trans
    (sup_le_sup le_rfl (M.paint_mono inf_le_left)))
  exact fun y hy => add_le_add (mem_rays.mp hy e.i) (mem_rays.mp hy e.j)

end Mesh
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
