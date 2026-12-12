module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.UnipotentRadical
import OAI.NumberTheory.Transcendence.Groups.Structure.JordanGroup
import OAI.NumberTheory.Transcendence.Groups.Structure.Reductive

/-!
# Unipotent radical and morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable {G H J : QGrp} {S : G.QSub} {T : H.QSub}

lemma QSub.conn_of_le_rind (hs : S ≤ G.unipRad) : S.Conn :=
  Unipotent.connected (fun _ hg => G.rind_drop.unip ((QSub.le_iff _ _).mp hs hg)) S.closed

namespace Hom
variable (f : G.Hom H)

lemma push_mono : Monotone f.push := GaloisConnection.monotone_l f.push_le

lemma pull_mono : Monotone f.pull := GaloisConnection.monotone_u f.push_le

lemma mem_push (S) (y) :
    y ∈ (f.push S).inside ↔ ∃ x ∈ S.inside, f x = y := by
  rw [inside_push]; rfl

lemma push_top : f.push ⊤ = f.im :=
  QSub.ext_mem _ _ fun y => by
    rw [mem_push,mem_im]
    exact exists_congr fun x => and_iff_right x.property

lemma push_bot : f.push ⊥ = ⊥ :=
  bot_unique ((f.push_le ..).mpr bot_le)

lemma push_pull (T) : f.push (f.pull T) = f.im ⊓ T :=
  QSub.ext_mem _ _ fun y => by
    change _ ↔ y ∈ f.im.inside ∧ y ∈ T.inside
    rw [mem_push,mem_im]; simp only [mem_pull]
    exact ⟨by rintro ⟨x,h,rfl⟩; exact ⟨⟨x,rfl⟩,h⟩,
      by rintro ⟨⟨x,rfl⟩,h⟩; exact ⟨x,h,rfl⟩⟩

lemma push_le_im (S) : f.push S ≤ f.im :=
  (f.push_mono le_top).trans_eq f.push_top

lemma push_comp (g : H.Hom J) (S) : (g.comp f).push S = g.push (f.push S) := by
  apply QSub.ext_mem
  simp only [inside_push,Subgroup.map_map]; intros; rfl

lemma pull_comp (g : H.Hom J) (T) : (g.comp f).pull T = f.pull (g.pull T) :=
  QSub.ext_mem _ _ fun x => by rw [mem_pull, mem_pull, mem_pull]; rfl

lemma im_comp (g : H.Hom J) : (g.comp f).im = g.push f.im := by
  rw [← push_top,push_comp,push_top]

lemma im_top : f.im = ⊤ ↔ Function.Surjective f := by
  rw [eq_top_iff]
  exact ⟨fun h y => (f.mem_im _).mp (h y.property), fun h y _ => (f.mem_im _).mpr (h y)⟩

lemma pull_push (hf : Function.Injective f) (S) : f.pull (f.push S) = S :=
  QSub.ext_mem _ _ fun x => by simp [mem_pull,mem_push,hf.eq_iff]

lemma pull_push_iff (S) (T) : S ≤ f.pull T ↔ ∀ x ∈ S.inside, f x ∈ T.inside :=
  ⟨fun h _ hx => (f.mem_pull ..).mp (h hx),fun h x hx => (f.mem_pull ..).mpr (h x hx)⟩

lemma mem_plus (hle : f.push S ≤ T) {g} (hg : g ∈ S.plus) : f g ∈ T.plus := by
  suffices S.plus ≤ T.plus.comap f.hom from this hg
  exact sup_le (fun _ h => T.real_le_plus (f.mem_pts h))
    (fun x hx => T.le_plus (hle ((f.mem_push ..).mpr ⟨x,hx,rfl⟩)))

lemma push_rind (hf : Function.Surjective f) :
    f.push G.unipRad = H.unipRad := by
  apply QSub.ext; rw [push_eq]; exact f.map_W hf

lemma push_normal (hf : Function.Surjective f) (hs : S.Normal) :
    (f.push S).Normal := by
  rw [QSub.normal_iff,f.inside_push]
  exact (QSub.normal_iff.mp hs).map f.hom hf

lemma push_drop (hf : Function.Surjective f) (hs : S.Drop) : (f.push S).Drop :=
  ⟨f.push_normal hf hs.normal,(f.push_mono hs.le).trans_eq (f.push_rind hf)⟩

lemma isUnip_iff (hf : Function.Injective f) (x : G) :
    IsUnip (f x).val ↔ IsUnip x.val := by
  refine ⟨fun hx => ?_, G.closed.map_isUnip f.rep f.regular_rep⟩
  obtain ⟨g,hg,-⟩ := f.toIm.inverse ⟨fun _ _ e => hf (congrArg f.im.inc.hom e), f.surj_toIm⟩
  rw [← hg x]
  exact f.im.closed.map_isUnip g.rep g.regular_rep (g := f.toIm x) hx

lemma pull_drop (hf : Function.Injective f) (ht : T.Drop) : (f.pull T).Drop := by
  have hn := QSub.normal_pull f ht.normal
  refine ⟨hn,(QSub.le_iff ..).mpr (le_unipotentRadical (f.pull T).le hn ?_)⟩
  intro x hx
  exact (f.isUnip_iff hf ⟨x,(f.pull T).le hx⟩).mp
    (ht.unip ((f.mem_pull ..).mp hx))

lemma pull_rind_le (hf : Function.Injective f) :
    f.pull H.unipRad ≤ G.unipRad :=
  (f.pull_drop hf H.rind_drop).le

lemma red_im : f.im.group.Red ↔ G.unipRad ≤ f.kernel :=
  (reductive_range_iff G.closed f.rep f.regular_rep).trans
    ⟨fun h g hg => (f.mem_kernel g).mpr (Subtype.ext (h g hg)),
     fun h g hg => congrArg Subtype.val ((f.mem_kernel g).mp (h hg))⟩

lemma kernel_comp (g : H.Hom J) :
    (g.comp f).kernel = f.pull g.kernel := f.pull_comp g _

lemma pull_rind (hf : Function.Injective f) {q : H.Hom J} (hq : q.QuotientBy H.unipRad.sub)
    (hr : (q.comp f).im.group.Red) : f.pull H.unipRad = G.unipRad :=
  le_antisymm (f.pull_rind_le hf) (by rw [← hq.ker, ← kernel_comp,← red_im]; exact hr)
