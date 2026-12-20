module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Fill
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointPull
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Row
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tools

/-! # Change of curve via link identity with spectator -/

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Desk.Travel

open Eul
open scoped Quaternion RealInnerProductSpace

variable {T : Tower} {W : Coh} [T.Laws]
  [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB]
  [Pen.Laws] [Pen.FamilyService] [GramTheory]

variable {y : Desk T W} (l : y.Travel)
variable {u : HMat ℕ} {f g : T.A}

variable {J K : Pen T W.C}

/-- Calculate Gram of the family via SES, with spectator carried throughout. -/
private lemma ses_gram (j : J.Based) (c : J.CokerOf l.P l.D f)
    (k : K.Based) (d : Disjoint l.P.supp K.supp) :
    (l.P.prod K).gram y.Y.c W.d l.D = y.hg (l.P.prod K) + y.hg (J.prod K) := by
  let B := (l.P.shift l.D).over l.P.dom
  have sub : l.P.dom ⊆ (l.P.shift l.D).dom :=
    fun _ h => ⟨l.sound.width h, c.shift h⟩
  have b : B.Sound W.Bundle := (l.sound.shift l.step_width).over sub
    l.sound.toDomain l.sound.nonempty
  have d' : Disjoint J.supp K.supp := c.supp.symm ▸ d
  have pk := l.sound.prod_bundle k.sound d
  have bk := b.prod_bundle k.sound d
  have jk := j.sound.prod_bundle k.sound d'
  -- Middle term equals shift at the level of Grams.
  have jt : ((l.P.prod K).shift l.D).Joint B K :=
    ((l.sound.product_bundle k.sound d).vary_slice d k.toWidths l.D).vary_over sub
  have w : l.D.Width (l.P.prod K).supp := l.step_width.mono Finset.subset_union_left
  rw [← zero_add l.D, ← y.good.tuned_bundle.gram_shift pk w (HMat.on_zero _),
    y.gram_joint b k.sound (pk.shift w) jt]
  -- Morphisms on product domains
  obtain ⟨p,hp,se⟩ := c.sequence
  have i := (Pen.Iso.refl K).toHom
  have inclOn : l.P.HomOn B (fun u => l.P.map u (u+l.D) f) l.P.dom :=
    (l.sound.homOn_map (fun _ h => ⟨h,sub h⟩) c.mem).over _ _
  have projOn : B.HomOn J p l.P.dom := hp.over _ _
  have rb := b.ready_bundle k.sound d
  obtain ⟨a,ea⟩ := (inclOn.hom Set.inter_subset_left).prodMap i
    (l.sound.ready_bundle k.sound d) rb rfl rfl
  obtain ⟨z,ez⟩ := (projOn.hom Set.inter_subset_left).prodMap i rb
    (j.sound.ready_bundle k.sound d') c.supp.symm rfl
  apply y.good.tuned_bundle.gram_ses pk bk jk rfl (by rw [Pen.prod_supp, c.supp]; rfl) a z
  -- SES on split grid, hence domain
  have inc : (l.P.prod K).dom ⊆ (J.prod K).dom := by
    rw [Pen.prod_dom, Pen.prod_dom, c.supp]
    rintro u ⟨w,v,⟨h,hp,x,hx,rfl⟩,le⟩
    exact ⟨w,_,⟨h,c.dom hp,x,hx,rfl⟩,le⟩
  intro u hu _ _
  refine (a.mono (fun _ h => ⟨h,h⟩)).shortExact_of_grid
    (z.mono (fun _ h => ⟨h,inc h⟩)) pk.lex bk.lex jk.ex (fun _ h => ⟨⟨h,h⟩,inc h⟩)
    (l.sound.domain.grid.boxDom k.fine.domain.grid d) rfl ?_ u hu
  rintro _ ⟨x,hx,v,hv,rfl⟩
  rw [ea ⟨hx,hx⟩ ⟨hv,hv⟩, ez ⟨hx,c.dom hx⟩ ⟨hv,hv⟩]
  exact (k.bun hv).flat.shortExact_mul_id (se x hx)

open QMat

def R := l.e.matrix l.F.supp (unitRow l.i)

/-- Link with spectator. -/
private lemma link (k : K.Based) (d : Disjoint l.P.supp K.supp) :
    (l.P.prod K).gram y.Y.c W.d l.D =
      y.hg (l.P.prod K) + (y.hg (l.F.prod K)).push (l.R + diagId K.supp) := by
  have fk : Disjoint l.F.supp K.supp := d.mono_left l.old
  have ek : Disjoint l.e.supp K.supp := d.mono_left l.fresh
  have ke : Disjoint K.supp l.E.supp := by rw [l.E_supp]; exact ek.symm
  let A := K.prod l.F
  have a : A.Based := k.prod l.based fk.symm
  have ae : Disjoint A.supp l.e.supp := by simp [A, ek.symm, l.disj]
  have fr : Fresh A.supp {l.e} := by simpa using ae
  have eq (u) : (l.P.prod K).gram y.Y.c W.d u =
      gram (A.supp ∪ l.e.supp) ((A.extSys y.Y.c W.d).bind {l.e}) u := by
    rw [y.gram_comm l.sound k.sound d, P,
      ← y.gram_assoc k.sound l.based.sound l.E_sound fk.symm ke l.E_disjoint]
    simpa only [footprint_singleton] using! y.good.tuned_bundle.gram_bind a.sound fr u
  have mat : l.R + diagId K.supp = l.e.matrix A.supp (unitRow l.i) := by
    rw [R, Edge.matrix, Edge.matrix, diagId_prod fk.symm]; abel
  have ray : (unitRow l.i).RealRay (color l.e.a) A.supp := by
    rw [← l.hc]
    exact .unit (Finset.mem_union_right _ l.hi)
  rw [y.hg_comm l.based k fk, hg, eq, eq, mat]
  simpa only [one_smul, zero_add] using!
    (y.good.tuned_bundle.tensorial a.sound).gram_bind_line y.good.test
      (y.good.positive_d a.sound a.zero_mem a.neutral) (HMat.on_zero _) ae ray 1

lemma transform (j : J.Based) (c : J.CokerOf l.P l.D f) :
    y.Transform l.F J l.R where
  left := l.based
  right := j
  rows := by rw [c.supp, l.supp]; exact Edge.rows_matrix ..
  cols := l.e.cols_matrix (cols_unitRow l.hi)
  spect {K} k _ d := by
    rw [c.supp] at d
    exact add_left_cancel ((l.ses_gram j c k d).symm.trans (l.link k d))

end OAI.NumberTheory.BSD.RADCOM.C12.Desk.Travel
