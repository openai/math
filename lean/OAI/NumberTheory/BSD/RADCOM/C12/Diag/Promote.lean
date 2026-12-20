module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bake
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Persist.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral

/-!
# Promotion

In diagram witnesses change the base (W) to the next system (V).
Needs preservation of core action to push interval presentations.
No renewal or pen transformation here; the objects that carry
witnesses stay the same.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here]
variable {F : W.Strong V} {L : Joint U V D} {G : QGroup}
variable {Φ : CoreAction W G} {Ψ : CoreAction V G}

omit [UPTheory] [Small.{1} ι] in
lemma Dancing.promote {A x} {y : ZSeq G ι → ι → V.G.Cut}
    (h : Dancing Φ U A x) (pres : F.PreserveCore Φ Ψ)
    (map : ∀ z, ∀ᶠ i in U, y z i = F.g.cut (x z i)) :
    Dancing Ψ U (fun i => F.c.ob (A i)) y where
  code z := by
    filter_upwards [h.code z, map z] with i hi eq
    rw [eq]
    exact pres.code hi
  tr z := by
    filter_upwards [h.tr z, map z, map 1, h.code 1] with i hi eq eq1 h1
    rw [eq1, pres.tr h1.core, hi, eq]

variable [FreeUl U] [D.Here] [Pack.Theory.{u}]

namespace Pack

def promote (P : Pack F L) : Pack (Strong.id V) L where
  b := P.b
  n i := F.c.ob (P.n i)
  fit := .of_ae (P.ae.mono fun _ h => ⟨F.neutral h.1, h.2.trans (F.eta_ob _).symm⟩)

variable {P Q : Pack F L}

lemma promote_plus (P Q : Pack F L) : (P + Q).promote = P.promote + Q.promote :=
  ext rfl (funext fun _ => F.c.ob_plusT ..)

lemma promote_mul (P Q : Pack F L) : (P * Q).promote = P.promote * Q.promote :=
  ext rfl (funext fun _ => F.c.ob_mulT ..)

lemma NL.promote (h : P.NL) : P.promote.NL := ⟨h.eq⟩

lemma Wit.promote {x} (h : P.Wit x) : P.promote.Wit x := by
  obtain ⟨xs,hx,hxs⟩ := wit_iff.mp h
  exact wit_iff.mpr ⟨fun i => F.g.cut (xs i), hx.mono fun _ hi => F.clear hi, hxs⟩

lemma Graph.promote {g} (h : P.Graph Q g) : P.promote.Graph Q.promote g :=
  ⟨h.integral, promote_plus P Q ▸ h.wit.promote⟩

lemma Same.promote (h : P.Same Q) : P.promote.Same Q.promote :=
  ⟨h.eq, h.graph.promote⟩

end Pack

namespace Slide

def promote (s : Slide F L G) : Slide (Strong.id V) L G where
  host i := F.c.ob (s.host i)
  clear i := F.c.slice (s.clear i)
  slice z i := F.c.slice (s.slice z i)
  shadow := s.shadow.promote
  link := s.link

variable (s : Slide F L G)

lemma pale_promote (i) : s.promote.pale i = F.g.slice (s.pale i) :=
  F.eta_slice _

lemma interval_promote (z i) : s.promote.interval z i = F.g.slice (s.interval z i) :=
  F.eta_slice _

lemma terms_promote [F.Here] (c z i) : F.c.ob (s.terms c z i) = s.promote.terms c z i := by
  unfold terms rotated Place.shift
  rw [F.c.ob_mulT, (F.place none).line]
  rfl

lemma Shows.promote [F.Here] {s : Slide F L G} {c P B} (h : s.Shows Φ c P B)
    (pres : F.PreserveCore Φ Ψ) :
    s.promote.Shows Ψ c P.promote B where
  toPlaced := ⟨h.nl.promote, h.bundle, h.eta⟩
  shadow_nl := h.shadow_nl.promote
  shadow_same := h.shadow_same.promote
  clear_host := h.clear_host.mono fun _ => congrArg F.c.ob
  clear_sat := h.clear_sat.mono fun _ => F.sat
  clear_obj := h.clear_obj.mono fun _ => congrArg F.c.ob
  clear_lo := by
    filter_upwards [h.clear_lo, h.clear_sat] with i hi hs
    have hv : (s.pale i).Valid := hs.valid.map _
    rw [pale_promote, hv.lo_map F.g]
    exact F.clear hi
  clear_hi := by
    filter_upwards [h.clear_hi, h.clear_sat] with i hi hs
    have hv : (s.pale i).Valid := hs.valid.map _
    rw [pale_promote, hv.hi_map F.g]
    exact F.clear hi
  host z := (h.host z).mono fun _ => congrArg F.c.ob
  sat z := (h.sat z).mono fun _ => F.sat
  lo := h.lo.promote pres <| by
    intro z
    filter_upwards [h.sat z] with i hs
    have hv : (s.interval z i).Valid := hs.valid.map _
    rw [Slide.lo, interval_promote]
    exact hv.lo_map _
  hi := h.hi.promote pres <| by
    intro z
    filter_upwards [h.sat z] with i hs
    have hv : (s.interval z i).Valid := hs.valid.map _
    rw [Slide.hi, interval_promote]
    exact hv.hi_map _
  src z := (h.src z).mono fun _ e => e.trans (s.terms_promote ..)
  tgt := h.tgt
  align z := by
    simp only [pale_promote, interval_promote]
    exact h.align z

end Slide

lemma Bare.promote [F.Here] {P : Pack F L} {c B}
    (h : Bare Φ c P B) (pres : F.PreserveCore Φ Ψ) :
    Bare Ψ c P.promote B :=
  let ⟨_,hs⟩ := h.exists_slide
  (hs.promote pres).bare

lemma Rig.exists_promote [F.Here] (M : Rig F L Φ) (pres : F.PreserveCore Φ Ψ) :
    ∃ M' : Rig (Strong.id V) L Ψ, ∀ ⦃c P B⦄, M.Ready c P B → M'.Ready c P.promote B := by
  let S : System (Strong.id V) L G :=
    fun c Q B => ∃ P, M.Ready c P B ∧ P.promote = Q
  have h : Admissible Ψ S := by
    constructor
    · rintro c Q B ⟨_,h,rfl⟩
      exact h.bare.promote pres
    · rintro c d Q Q' B C ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
      exact ⟨_,h.mul k,Pack.promote_mul ..⟩
  obtain ⟨M',hM⟩ := h.exists_rig
  exact ⟨M',fun _ _ _ h => hM ⟨_,h,rfl⟩⟩

variable {T : Tower}

def Lens.promote {Z : Type*} (x : Lens F L Z) : Lens (Strong.id V) L Z where
  pack := x.pack.promote
  obj := x.obj
  i := x.i

lemma Bake.promote {Z : Type*} [One Z] {S : Flavor F L Z}
    {S' : Flavor (Strong.id V) L Z} {K : Z → Pen T D.C}
    (h : Bake S K) (valid : ∀ ⦃c P B⦄, S.valid c P B → S'.valid c P.promote B) :
    Bake S' K := by
  obtain ⟨c,b,hb⟩ := h.lenses
  refine ⟨h.supp,h.dom,c,fun u => (b u).promote, ?_, ?_⟩
  · intro u hu
    have hf := hb.fits hu
    exact ⟨valid hf.valid,hf.on,hf.iso⟩
  · intro u v s hu hv hs
    obtain ⟨g,hg,he⟩ := (hb.witness hu hv hs).seen
    exact ⟨g,hg.promote,he⟩

lemma BakeH.promote {K : Pen T D.C} (h : BakeH F L K) :
    BakeH (Strong.id V) L K :=
  Bake.promote h (fun _ _ _ x => x)

end OAI.NumberTheory.BSD.RADCOM.Diag
