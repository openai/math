module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.BuildTrack
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Building the sheet of diagrams: all arrows via graph inclusions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.DiagramBuilder

open Table Ob Arr
variable {C : Sheet} {N : Net}

variable {X Y : (cat C N).Ob} {a : (cat C N).Arr} {f : N.V → C.Arr}

lemma Track.inv (ha : Track a X Y f) (h : a.Iso) :
    Track a.inv Y X fun i => (f i).inv := by
  have iso := ha.iso_iff.mp h
  have ih := ha.hom.inv (lab X).property (lab Y).property iso
  have e : a ⊚ arr Y X ih = a.tgt.id := by
    rw [ha.on.tgt]
    apply (ha.comp (track_arr ih)).inj
    simp only [fun i => (iso i).comp_inv, fun i => (ha.typed i).tgt]
    exact Track.id Y
  rw [h.inv_eq_of_right ((track_arr ih).on.tgt.trans ha.on.src.symm) e]
  exact track_arr ih

variable [C.Ab]

def subOb (X : (cat C N).Ob) (U : (cat C N).Cut) : (cat C N).Ob :=
  ob ⟨_, (lab X).property.sub (cuts X U)⟩

def iota (X : (cat C N).Ob) (U : (cat C N).Cut) :=
  arr (subOb X U) X ((cut_cuts X U).isHom_incl (lab X).property)

lemma track_iota (X : (cat C N).Ob) (U : (cat C N).Cut) :
    Track (iota X U) (subOb X U) X fun i => (obj X i).incl (cuts X U i) :=
  track_arr _

def quotOb (X : (cat C N).Ob) (U : (cat C N).Cut) : (cat C N).Ob :=
  ob ⟨_, (lab X).property.quot (cuts X U)⟩

def rho (X : (cat C N).Ob) (U : (cat C N).Cut) :=
  arr X (quotOb X U) ((cut_cuts X U).isHom_proj (lab X).property)

lemma track_rho (X : (cat C N).Ob) (U : (cat C N).Cut) :
    Track (rho X U) X (quotOb X U) fun i => (obj X i).proj (cuts X U i) :=
  track_arr _

instance : (cat C N).Ab where
  incl X U _ := iota X U
  incl_tgt X U _ := (track_iota X U).on.tgt
  incl_mono X U _ := (track_iota X U).mono_iff.mpr (fun _ => mono_incl ..)
  incl_im X U h := by
    have := (track_iota X U).on
    apply cuts_ext (by wt) h
    rw [(track_iota X U).cuts_im]
    exact funext fun i => im_incl ((cut_cuts X U).le i)
  proj X U _ := rho X U
  proj_src X U _ := (track_rho X U).on.src
  proj_epi X U _ := (track_rho X U).epi_iff.mpr (fun _ => epi_proj ..)
  proj_ker X U h := by
    have := (track_rho X U).on
    apply cuts_ext (by wt) h
    rw [(track_rho X U).cuts_ker]
    exact funext fun i => ker_proj ((cut_cuts X U).le i)

lemma track_incl {U} (h : U ≤ X.full) :
    Track (X.incl U) (X.sub U) X fun i => (obj X i).incl (cuts X U i) := by
  change Track (iota X (U ⊓ X.full)) (subOb X (U ⊓ X.full)) X _
  rw [inf_eq_left.mpr h]
  exact track_iota X U

lemma track_proj {U} (h : U ≤ X.full) :
    Track (X.proj U) X (X.quot U) fun i => (obj X i).proj (cuts X U i) := by
  change Track (rho X (U ⊓ X.full)) X (quotOb X (U ⊓ X.full)) _
  rw [inf_eq_left.mpr h]
  exact track_rho X U

private lemma factor {D : Sheet} (f : D.Arr) {i : D.Arr}
    (t : i.tgt = f.src ⊞ f.tgt) (m : i.Mono) (r : i.im = f.graph) :
    (f.src.fst f.tgt ⊚ i).Iso ∧
      (f.src.snd f.tgt ⊚ i) ⊚ (f.src.fst f.tgt ⊚ i).inv = f := by
  let g := f.src.id.pair f
  have gm : g.Mono := mono_of_left_inv (fst_comp_pair (f := f.src.id) (g := f) rfl rfl)
  have k := iso_into m gm t r
  have e := comp_into gm t (show i.im ≤ g.im from r.le)
  have a : f.src.fst f.tgt ⊚ i = i.into g := by
    conv => lhs; rw [← e, ← comp_assoc]
    unfold g
    rwₒ [fst_comp_pair, id_comp]
  rw [a]
  refine ⟨k, ?_⟩
  conv => lhs; lhs; rw [← e]
  rwₒ [comp_assoc, comp_assoc, k.comp_inv, comp_id]
  exact snd_comp_pair rfl rfl rfl

lemma exists_track (a : (cat C N).Arr) : ∃ f, Track a a.src a.tgt f := by
  have j := track_incl a.graph_le_full
  obtain ⟨k,e⟩ := factor a j.on.tgt (mono_incl ..) (im_incl a.graph_le_full)
  have h := ((Track.snd ..).comp j).comp (((Track.fst ..).comp j).inv k)
  rw [e] at h
  exact ⟨_, h⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.DiagramBuilder
