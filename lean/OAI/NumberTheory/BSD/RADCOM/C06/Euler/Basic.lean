module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Sunny
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Eul

variable {T : Tower} {C : Sheet} {F G H : Pen T C}
variable {P : C.Ob → Prop} {ν : C.Ob → ℝ}
variable {W : HMat ℕ} {X Y Z : C.Ob}

lemma kClosed_true : KClosed (C := C) (fun _ => True) :=
  ⟨trivial, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

lemma additiveOn_charge (q : C.Charge) : AdditiveOn (fun _ => True) q.obj :=
  ⟨kClosed_true, fun h _ _ _ => q.shortExact h⟩

lemma additiveOn_rank [C.Length] : AdditiveOn (C := C) (fun _ => True) Ob.rk :=
  additiveOn_charge (Length.charge C)

namespace AdditiveOn

variable (h : AdditiveOn P ν)
include h

lemma restrict {R : C.Ob → Prop} (hr : KClosed R) (hle : ∀ ⦃X⦄, R X → P X) :
    AdditiveOn R ν :=
  ⟨hr, fun ses hx hy hz => h.shortExact ses (hle hx) (hle hy) (hle hz)⟩

lemma add {f g : C.Arr} (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Y ⟶ Z)
    (hs : ShortExact f g) (hx : P X) (hy : P Y) (hz : P Z) :
    ν Y = ν X + ν Z := by
  rcases hf with ⟨rfl,rfl⟩
  rcases hg with ⟨-,rfl⟩
  exact h.shortExact hs hx hy hz

lemma eval_plus (hx : P X) (hy : P Y) : ν (X ⊞ Y) = ν X + ν Y :=
  h.shortExact (X.shortExact_inl_snd Y) hx (h.plus hx hy) hy

private lemma add_zero_of_iso {f : C.Arr} (hi : f.Iso)
    (hx : P f.src) (hy : P f.tgt) : ν f.tgt = ν f.src + ν 0 := by
  refine h.shortExact (g := f.tgt.zero 0) ?_ hx hy h.zero
  exact ⟨⟨rfl, by rw [hi.epi.im]; simp⟩, hi.mono, by simp [Arr.Epi]⟩

lemma eval_zero : ν 0 = 0 := by
  simpa using (h.add_zero_of_iso (Ob.iso_id 0) h.zero h.zero).symm

lemma iso_eq {f : C.Arr} (hf : f :ₒ X ⟶ Y) (hi : f.Iso)
    (hx : P X) (hy : P Y) : ν X = ν Y := by
  rcases hf with ⟨rfl,rfl⟩
  simpa [h.eval_zero] using (h.add_zero_of_iso hi hx hy).symm

end AdditiveOn

lemma Domain.cone {s : Finset ℕ} {D : Set (HMat ℕ)} (h : Domain s D) (hne : D.Nonempty) :
    IsCone s D :=
  ⟨h.width,h.upper,hne⟩

lemma Fine.cone [C.Linear KB] (h : F.Fine) : IsCone F.supp F.dom :=
  h.domain.cone h.nonempty

variable [T.Laws]

namespace Ex
variable (h : F.Ex) (ha : F.All P) (hν : AdditiveOn P ν)
include h ha hν

lemma stepMid : StepMid F.supp F.dom (fun W => ν (F.obj W)) := by
  intro W X hw hx hxs
  obtain ⟨s,t,hp⟩ := T.exists_pencil hx
  have hv := h.add_step hw hxs hx
  rw [← hν.eval_plus (ha hv) (ha hv)]
  exact hν.add (F.col_on ..) (F.row_on ..) (h.exAt hw hxs hx hp) (ha hw)
    (hν.plus (ha hv) (ha hv)) (ha (h.add_step hv hxs hx))

lemma ep_eq (hw : W ∈ F.dom) : F.ep ν W = ν (F.obj W) :=
  ((h.cone ⟨_,hw⟩).fit_spec (h.stepMid ha hν)).2 hw

lemma shell_ep : (F.ep ν).Shell F.supp := by
  by_cases he : F.dom.Nonempty
  · exact ((h.cone he).fit_spec (h.stepMid ha hν)).1
  let p (q : Poly (HMat ℕ)) := q.Shell F.supp ∧ Set.EqOn q (fun W => ν (F.obj W)) F.dom
  exact (Classical.epsilon_spec (p := p) ⟨0,.zero,fun _ hw => (he ⟨_,hw⟩).elim⟩).1

lemma sunny_ep (hw : W ∈ F.dom)
    (hn : ∀ V ∈ F.dom, W ≤ V → 0 ≤ ν (F.obj V)) :
    (F.ep ν).Sunny W :=
  .of_mem (h.shell_ep ha hν).pins (h.cone ⟨_,hw⟩) hw fun V hv le =>
    h.ep_eq ha hν hv ▸ hn V hv le

omit ha hν
variable [C.Length]

lemma shell_rank : (F.ep Ob.rk).Shell F.supp :=
  h.shell_ep (fun _ _ => trivial) additiveOn_rank

lemma ep_rank (hw : W ∈ F.dom) : F.ep Ob.rk W = (F.obj W).rk :=
  h.ep_eq (fun _ _ => trivial) additiveOn_rank hw

lemma sunny_rank (hw : W ∈ F.dom) : (F.ep Ob.rk).Sunny W :=
  h.sunny_ep (fun _ _ => trivial) additiveOn_rank hw (fun _ _ _ => Ob.rk_nonneg _)

lemma rk_mono {V : HMat ℕ} (hw : W ∈ F.dom) (hv : V ∈ F.dom) (le : W ≤ V) :
    (F.obj W).rk ≤ (F.obj V).rk := by
  rw [← h.ep_rank hw, ← h.ep_rank hv]
  exact (h.sunny_rank hw).le h.shell_rank le

end Ex

variable [C.Linear KB]

namespace Sound
variable (h : F.Sound P) (hν : AdditiveOn P ν)
include h hν

lemma ep_eq (hw : W ∈ F.dom) : F.ep ν W = ν (F.obj W) :=
  h.ex.ep_eq h.all hν hw

lemma shell_ep : (F.ep ν).Shell F.supp := h.ex.shell_ep h.all hν

lemma pins_ep : (F.ep ν).Pins F.supp := (h.shell_ep hν).pins

lemma ink_ep : IsInk (F.ep ν) := (h.pins_ep hν).ink

lemma sunny_ep (hn : ∀ X, P X → 0 ≤ ν X) (hw : W ∈ F.dom) :
    (F.ep ν).Sunny W :=
  h.ex.sunny_ep h.all hν hw fun _ hv _ => hn _ (h.all hv)

lemma ep_eq_of {p : Poly (HMat ℕ)} (hp : p.Pins F.supp)
    (he : ∀ W ∈ F.dom, ν (F.obj W) = p W) : F.ep ν = p :=
  h.cone.ext (h.pins_ep hν) hp fun _ hw =>
    (h.ep_eq hν hw).trans (he _ hw)

lemma ep_congr (g : G.Sound P) (he : F.supp = G.supp)
    (hc : ∀ W ∈ F.dom ∩ G.dom, ν (F.obj W) = ν (G.obj W)) :
    F.ep ν = G.ep ν :=
  (h.cone.inter (he.symm ▸ g.cone)).ext (h.pins_ep hν) (he.symm ▸ g.pins_ep hν)
    fun _ hw => (h.ep_eq hν hw.1).trans ((hc _ hw).trans (g.ep_eq hν hw.2).symm)

lemma iso_ep (g : G.Sound P) (he : F.supp = G.supp)
    {a} (hi : F.Iso G a) : F.ep ν = G.ep ν :=
  h.ep_congr hν g he fun _ hw =>
    hν.iso_eq (hi.on hw) (hi.isIso hw) (h.all hw.1) (g.all hw.2)

lemma ses_ep (g : G.Sound P) (k : H.Sound P)
    (hs : F.supp = G.supp) (hs' : G.supp = H.supp)
    {a b} (ha : F.Hom G a) (hb : G.Hom H b)
    (he : ∀ u ∈ F.dom ∩ G.dom ∩ H.dom, ShortExact (a u) (b u)) :
    G.ep ν = F.ep ν + H.ep ν := by
  have hD : IsCone G.supp (F.dom ∩ G.dom ∩ H.dom) :=
    .inter (.inter (hs ▸ h.cone) g.cone) (hs'.symm ▸ k.cone)
  refine hD.ext (g.pins_ep hν)
    (.add (hs ▸ h.pins_ep hν) (hs'.symm ▸ k.pins_ep hν)) ?_
  rintro u ⟨⟨hf,hg⟩,hh⟩
  rw [Poly.add_apply, h.ep_eq hν hf, g.ep_eq hν hg, k.ep_eq hν hh]
  exact hν.add (ha.on ⟨hf,hg⟩) (hb.on ⟨hg,hh⟩)
    (he u ⟨⟨hf,hg⟩,hh⟩) (h.all hf) (g.all hg) (k.all hh)

lemma eq_zero_ep (hz : ∀ W ∈ F.dom, ν (F.obj W) = 0) : F.ep ν = 0 :=
  h.ep_eq_of hν .zero (by simpa using hz)

lemma ep_const {r : ℝ} (hz : ∀ W ∈ F.dom, ν (F.obj W) = r) :
    F.ep ν = algebraMap _ _ r :=
  h.ep_eq_of hν ⟨fun _ => by simp⟩ (by simpa using hz)

end Sound

omit [T.Laws] [C.Linear KB]

/-- Congruence on fixed domain; no hypotheses on lengths. -/
lemma ep_congr {μ : C.Ob → ℝ} (h : ∀ W ∈ F.dom, ν (F.obj W) = μ (F.obj W)) :
    F.ep ν = F.ep μ := by
  unfold ep fit
  congr 1
  funext p
  have he : Set.EqOn (fun W => ν (F.obj W)) (fun W => μ (F.obj W)) F.dom := fun _ hw => h _ hw
  exact propext (and_congr_right fun _ => ⟨fun hx => hx.trans he, fun hx => hx.trans he.symm⟩)

lemma ep_push {C' : Sheet} (F : Pen T C) (L : C.Map C') (μ : C'.Ob → ℝ) :
    (F.push L).ep μ = F.ep (μ ∘ L.ob) := rfl

lemma ep_push_of {C' : Sheet} {L : C.Map C'} {μ : C'.Ob → ℝ}
    (h : ∀ W ∈ F.dom, μ (L.ob (F.obj W)) = ν (F.obj W)) :
    (F.push L).ep μ = F.ep ν :=
  (ep_push ..).trans (ep_congr h)

end OAI.NumberTheory.BSD.RADCOM.Pen
