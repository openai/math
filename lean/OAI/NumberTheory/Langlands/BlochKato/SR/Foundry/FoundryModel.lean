module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Tame
import OAI.Analysis.Langlands.Age.Support

/-!
# The loaded slate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory TimeGroup Section Fam
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}

/-- Raw admissible modification at (nonnegative) age f. -/
structure On (f : Age G) (M : F.Model) : Prop extends Modifies f M where
  age : 0 ≤ f

namespace On

lemma nonneg (hm : On f M) : 0 ≤ B.rel f :=
  B.rel_nonneg.mpr hm.age

lemma mono (hm : On f M) (le : f ≤ g) : On g M :=
  ⟨⟨hm.near.mono (B.rel.monotone le), hm.adm⟩, hm.age.trans le⟩

lemma smul (hm : On f M) {c : ℝ} (hc : 0 < c) : On (c • f) M := by
  refine ⟨⟨?_, hm.adm⟩, smul_nonneg hc.le hm.age⟩
  obtain ⟨a,ha,p,q⟩ := hm.near.bound hm.nonneg
  refine Near.of_bound (div_nonneg ha hc.le) ?_ ?_ <;>
    rw [map_smul,smul_smul,div_mul_cancel₀ _ hc.ne']
  · exact p
  · exact q

lemma glue (hm : On f M) (hn : On g N) :
    Glue (B.rel f) (B.rel g) M N (Section.glue (B.rel f) (B.rel g) M N) :=
  hm.near.glue_spec hn.near hm.nonneg hn.nonneg

lemma tame (hm : On f M) (hc : f.Compact) : M.Tame :=
  ⟨hm.adm, _,hm.nonneg,by simpa, hm.near⟩

end On

/-- Overlay in an arbitrary valid slot, with fallback to an arbitrary slot. -/
def loaded (S : Foundry F L) (M : F.Model) : Slate F L :=
  S.overlay (Classical.epsilon (On · M)) M

def price (S : Foundry F L) (M : F.Model) : ℝ := (S.loaded M).chi

namespace Valid

variable (h : S.Valid)

include h

lemma sep (hf : 0 ≤ f) (k) : B.rel f ⊓ S.wall k = 0 := by
  apply B.extDiv
  · rw [map_inf, h.wall_age, Surface.age_rel, inf_of_le_right hf, map_zero]
  · intro i
    rw [map_inf, Surface.side_rel, map_zero]
    exact inf_of_le_left ((B.side i).nonneg (h.wall_nonneg k))

lemma free (hf : 0 ≤ f) : On f F.free :=
  ⟨⟨.refl _, h.radar.affine.free⟩,hf⟩

lemma inf (hm : On f M) (hn : On f N) : On f (M ⊓ N) :=
  ⟨⟨by simpa using hm.near.inf hn.near hm.nonneg,
    h.radar.affine.inf hm.adm hn.adm⟩,hm.age⟩

lemma sup (hm : On f M) (hn : On f N) : On f (M ⊔ N) :=
  ⟨⟨by simpa using hm.near.sup hn.near hm.nonneg,
    h.radar.affine.sup hm.adm hn.adm⟩,hm.age⟩

lemma twist_on (hm : On f M) (a : ℝ) : On f (twist (a • B.rel f) M) :=
  ⟨⟨hm.near.trans (.step hm.nonneg a M),
    h.radar.affine.twist hm.adm _⟩,hm.age⟩

lemma glued (hm : On f M) (hn : On g N)
    (sep : B.rel f ⊓ B.rel g = 0) {P} (p : Glue (B.rel f) (B.rel g) M N P) :
    On (f+g) P :=
  ⟨⟨by rw [map_add]; exact p.near hm.nonneg hn.nonneg hm.near,
    h.radar.affine.glue hm.adm hn.adm sep p⟩,add_nonneg hm.age hn.age⟩

lemma overlay_glue (hm : On f M) (k) :
    Glue (B.rel f) (S.wall k) M (S.base.model k) ((S.overlay f M).model k) :=
  hm.near.glue_spec (h.near k) hm.nonneg (h.wall_nonneg k)

private lemma overlay_mono (hm : On f M) (le : f ≤ g) :
    S.overlay g M = S.overlay f M := by
  unfold overlay
  congr 1
  funext k
  refine Glue.eq ?_ (h.sep (hm.age.trans le) k)
  exact ⟨(h.overlay_glue hm k).1,
    (h.overlay_glue hm k).2.mono (B.rel.monotone le)⟩

lemma overlay_eq (hm : On f M) : S.overlay f M = S.loaded M := by
  let g := Classical.epsilon (On · M)
  have hg : On g M := Classical.epsilon_spec (show ∃ a, On a M from ⟨_,hm⟩)
  exact (h.overlay_mono hm (le_sup_left (b:=g))).symm.trans (h.overlay_mono hg le_sup_right)

lemma load (hm : On f M) (k) :
    Glue (B.rel f) (S.wall k) M (S.base.model k) ((S.loaded M).model k) := by
  rw [← h.overlay_eq hm]
  exact h.overlay_glue hm k

lemma eq_of_glue (hm : On f M) {k A}
    (w : Glue (B.rel f) (S.wall k) M (S.base.model k) A) :
    (S.loaded M).model k = A :=
  (h.load hm k).unique w (h.sep hm.age k)

lemma loaded_free : S.loaded F.free = S.base := by
  have e : (S.loaded F.free).model = S.base.model :=
    funext fun k => h.eq_of_glue (h.free le_rfl) ⟨h.near k,.refl _⟩
  exact congrArg Slate.mk e

lemma price_free : S.price F.free = S.base.chi := congrArg Slate.chi h.loaded_free

lemma loaded_inf (hm : On f M) (hn : On f N) (k) :
    (S.loaded (M ⊓ N)).model k = (S.loaded M).model k ⊓ (S.loaded N).model k :=
  h.eq_of_glue (h.inf hm hn) (by
    simpa using (h.load hm k).inf (h.load hn k) hm.nonneg (h.wall_nonneg k))

lemma loaded_sup (hm : On f M) (hn : On f N) (k) :
    (S.loaded (M ⊔ N)).model k = (S.loaded M).model k ⊔ (S.loaded N).model k :=
  h.eq_of_glue (h.sup hm hn) (by
    simpa using (h.load hm k).sup (h.load hn k) hm.nonneg (h.wall_nonneg k))

lemma loaded_twist (hm : On f M) (a : ℝ) (k) :
    (S.loaded (twist (a • B.rel f) M)).model k =
      twist (a • B.rel f) ((S.loaded M).model k) :=
  h.eq_of_glue (h.twist_on hm a) ((h.load hm k).tw_left hm.nonneg a)

lemma base_tame (k) : (S.base.model k).Tame :=
  ⟨h.adm k, _,h.wall_nonneg k,by rw [h.wall_age]; exact .zero,h.near k⟩

lemma loaded_adm (hm : On f M) (k) : ((S.loaded M).model k).Admissible :=
  h.radar.affine.glue hm.adm (h.adm k) (h.sep hm.age k) (h.load hm k)

lemma loaded_tame (hm : On f M) (hc : f.Compact) (k) : ((S.loaded M).model k).Tame :=
  (hm.tame hc).glue h.radar.affine.toAdmFacts (h.base_tame k)
    (h.sep hm.age k) (h.load hm k)

lemma loaded_spectral (hm : On f M) (k) {x} (hx : F.Regular x) :
    ((S.loaded M).model k).spectral x = M.spectral x :=
  h.radar.affine.spectral_axis (h.loaded_adm hm k) hm.adm (h.wall_nonneg k)
    (h.wall_age k) (h.load hm k).1.symm hx

lemma price_sort [F.Sound] [AxisAPI] (hm : On f M) (hn : On f N) :
    S.price M + S.price N ≤ S.price (M ⊔ N) + S.price (M ⊓ N) := by
  unfold price Slate.chi
  rw [← Lottery.avg_add, ← Lottery.avg_add]
  refine Lottery.avg_le _ (fun k => ?_)
  have e {P} (hp : On f P) :
      ((((S.loaded P).model k).chi.toReal) : EReal) = ((S.loaded P).model k).chi :=
    EReal.coe_toReal (F.ax.chi_ne_top _) (h.loaded_adm hp k).finite
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add,
      e hm, e hn, e (h.sup hm hn), e (h.inf hm hn),
      h.loaded_sup hm hn, h.loaded_inf hm hn]
  exact F.ax.chi_super ..

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
