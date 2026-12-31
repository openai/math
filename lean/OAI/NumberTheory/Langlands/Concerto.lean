module

public import OAI.CategoryTheory.Langlands.AmpSolo
public import OAI.NumberTheory.Langlands.Stock.Pull
public import OAI.NumberTheory.Langlands.Tandem
public import OAI.NumberTheory.Langlands.PackOn.Stitch
public import OAI.NumberTheory.Langlands.Reamp
import OAI.NumberTheory.Langlands.WireSys.Amplifier.TandemAmp
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Two amplifications with compatible controllers

Assume single-amplification stock production. Amplify `P` along
the first store's slots, possibly change wires (with no compatibility
hypotheses), then amplify along the second store's slots. Obtain not
only a stock at the end, but compatible motion for both stores on it.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
attribute [local instance_reducible] PackOn.after PackOn.tandem ChartBook.Morphism.id
open WireSys Amplifier
variable {S T : Store.{0}} {B : ChartBook S} {D : ChartBook T} {C : Ac.{0}} [Tensor C]
variable {A : Ac.{0}} [Tensor A]


@[expose] public section

/-- The PP action. -/
abbrev Stock.slide (W : Stock C S) (m : S.Move) : W.sys.Hom W.sys := W.ctrl.run m

theorem Stock.slide_one (W : Stock C S) {X} (p : W.sys.pred X) :
    W.slide 1 p = p := W.ctrl.one _

theorem Stock.slide_lcyl (W : Stock C S) (m) (Y) {X} (p : W.sys.pred X) :
    W.slide m (W.sys.ten.lcyl Y p) = W.sys.ten.lcyl Y (W.slide m p) := by
  rw [TensorPP.lcyl,TensorPP.lcyl,(W.slide m).app_map]
  exact congrArg _ (W.ctrl.compat m Y p)

namespace WireSys.Amplifier


section
variable (L : PackOn D A) (J : TFun A C)

/-- Canonical transport to the pushed-forward pack. -/
def onward : L.Transport (L.after J) (.id _) J where
  bat _ := .refl _
  join h := by
    change ((J.mul ..).hom ≫ₐ J.map (L.join h).hom) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ (J.mul ..).hom ≫ₐ J.map (L.join h).hom
    simp
  ren h := by
    change J.map (L.ren h).hom ≫ₐ aid _ = aid _ ≫ₐ _
    simp

variable {L J} [Reamp.{0}] {P Q : WireSys C}
    (H : P.Amplifier (L.after J) Q)

abbrev upstream : (P.pull J).Amplifier L (Q.pull J) := H.pull (onward L J)

theorem upstream_base {X} (p : (P.pull J).pred X) :
    H.upstream.base p = H.base p := (H.pull_spec _).base _

theorem upstream_close (i) {X} (p : (P.pull J).pred (L.bat i ⊗ₒ X)) :
    H.upstream.close i p = H.close i (P.map (J.mul _ _).inv p) := by
  rw [upstream, (H.pull_spec _).close]
  change H.close i (P.map
    ((J.mul (L.bat i) X).inv ≫ₐ aid _ ⊗ₐ aid _) p) = _
  rw [tMap_aid, Mor.seq_aid]

theorem upstream_full (h : H.Full) : H.upstream.Full := by
  intro X q
  obtain ⟨i,p,e⟩ := h q
  refine ⟨i, P.map (J.mul _ _).hom p, ?_⟩
  rw [upstream_close,P.toPP.map_inv_hom,e]


omit [Reamp.{0}] in
theorem relocate_up {m i j} (h : D.Sends m i j) {X} (p : (P.pull J).pred (L.bat i ⊗ₒ X)) :
    P.map (J.mul _ _).inv (L.relocate (P.pull J) h p) =
    (L.after J).relocate P h (P.map (J.mul _ _).inv p) := by
  apply (P.toPP.iso (J.mul ..)).injective
  rw [PP.iso_apply,PP.iso_apply,P.toPP.map_hom_inv]
  change P.map (J.map ((L.ren h).hom ▷ₐ X)) p =
    P.map (J.mul ..).hom (P.map (J.map (L.ren h).hom ▷ₐ J X) _)
  rw [← P.toPP.map_seq,J.mul_nat_right,P.toPP.map_seq,P.toPP.map_hom_inv]

end

variable {L : PackOn D C} {W : Stock C S} {Z : Stock C (S.tandem T)}

def Concert (H : W.sys.Amplifier L Z.sys) : Prop :=
  ∀ (m) {n i j} (h : D.Sends n i j) {X} (p : W.sys.pred (L.bat i ⊗ₒ X)),
    Z.slide (m,n) (H.close i p) = H.close j (L.relocate W.sys h (W.slide m p))

theorem Concert.base {H : W.sys.Amplifier L Z.sys} (c : H.Concert)
    (m n) {X} (p : W.sys.pred X) :
    Z.slide (m,n) (H.base p) = H.base (W.slide m p) := by
  rw [← H.close_lcyl D.empty, c m (D.sends_empty n), PackOn.relocate, L.ren_empty,
    tMap_aid, PP.map_aid, Stock.slide_lcyl,H.close_lcyl]

end WireSys.Amplifier
end


variable {W : Stock C S} {Z : Stock C (S.tandem T)}

private theorem upstream_concert [Reamp.{0}]
    {J : TFun A C} {L : PackOn D A}
    (H : W.sys.Amplifier (L.after J) Z.sys) (c : H.Concert) :
    Concert (W := W.pull J) (Z := Z.pull J) H.upstream := by
  intro m n i j h X p
  change Z.slide (m,n) (H.upstream.close i p) =
    H.upstream.close j (L.relocate (W.sys.pull J) h (W.slide m p))
  rw [upstream_close,c m h,upstream_close,relocate_up,(W.slide m).app_map]

open ChartBook
variable {P : WireSys C} {K : PackOn B C}

private theorem concert {L : PackOn D C} (G : P.Amplifier K W.sys)
    (a : G.Full) (d : G.Dances (.id S) W.ctrl.storage)
    (H : W.sys.Amplifier L Z.sys)
    (c : (G.tandem H).Dances (.id _) Z.ctrl.storage) :
    H.Concert := by
  intro m n i j h X p
  obtain ⟨u,q,rfl⟩ := a p
  obtain ⟨v,hv⟩ := B.exists_sends m u
  have h₂ : (B.tandem D).Sends (m,n) (u,i) (v,j) := tandem_sends.mpr ⟨hv,h⟩
  rw [G.close_close]
  rw [show W.slide m (G.close u q) = _ from d.equiv hv q]
  trans (G.tandem H).close (v,j)
      ((K.tandem L).relocate P h₂ (P.map (tAssoc ..).inv q))
  · exact c.equiv h₂ _
  rw [PackOn.relocate, PackOn.relocate, ← close_map, close_close]

  rw [PackOn.relocate, ← P.toPP.map_seq, ← P.toPP.map_seq, ← P.toPP.map_seq,
      ← Mor.seq_assoc ( (K.ren hv).hom ▷ₐ _), wr_seq_wl, tAssoc_inv_nat]
  rfl

variable [AmpSolo]
variable (G : P.Amplifier K W.sys) (a : G.Full) (d : G.Dances (.id S) W.ctrl.storage)

include a d

private theorem concert_on {L : PackOn D C}
    (M : P.Amplifier (K.tandem L) Z.sys) (b : M.Full)
    (c : M.Dances (.id _) Z.ctrl.storage)
    (small : L.Small P.mass) :
    ∃ H : W.sys.Amplifier L Z.sys, H.Full ∧ H.Concert := by
  obtain ⟨Q,F,f⟩ := AmpSolo.full W.sys L fun i =>
    (G.base.mass_eq _).symm.trans (small i)
  let z := (a.tandem f).lift M
  let H := F.post z
  have e : G.tandem H = M := by
    refine Eq.trans ?_ ((a.tandem f).post_lift M)
    ext i X p
    rw [post_close,tandem_close,tandem_close]
    rfl
  refine ⟨H, ?_, concert G a d H (by rw [e]; exact c)⟩
  rw [← e] at b
  intro X p
  obtain ⟨i,q,rfl⟩ := b p
  rw [tandem_close]
  exact ⟨_,_,rfl⟩

/-- Second stock over the tandem store, amplifying a change of wires of
the first stock. -/
public theorem concerto [QLinear C] [Reamp.{0}] [P.Independent] [P.HasTransverse]
    (cof : K.Cofinal P.mass)
    (J : TFun A C) (rich : ∀ r, 0 ≤ r → ∃ X, P.mass (J X) = r)
    (L : PackOn D A) (small : ∀ i, P.mass (J (L.bat i)) = 1) :
    ∃ (Z : Stock A (S.tandem T))
      (H : (W.pull J).sys.Amplifier L Z.sys), Z.Sound ∧ H.Full ∧ H.Concert := by
  let R := L.after J
  have sm : R.Small P.mass := small
  have sm₂ : (K.tandem R).Small P.mass := by
    intro i
    change P.mass (K.bat _ ⊗ₒ R.bat _) = _
    rw [P.mass_tensor,G.small,sm,one_mul]
  have cf : (K.tandem R).Cofinal P.mass := by
    intro X hx
    obtain ⟨i,Y,⟨e⟩⟩ := cof X hx
    exact ⟨(i,D.empty), Y,
      ⟨((tLeft _).iso R.unit.symm).trans ((tRUnit _).trans e)⟩⟩
  obtain ⟨Z,M,_,b,c⟩ := AmpSolo.stock P _ sm₂ cf
  obtain ⟨H,h,k⟩ := concert_on G a d M b c sm
  refine ⟨Z.pull J,H.upstream,Z.sound_pull J ?_,H.upstream_full h,upstream_concert H k⟩
  intro r hr
  obtain ⟨X,e⟩ := rich r hr
  exact ⟨X,(Z.port.mass_eq _).symm.trans ((M.base.mass_eq _).symm.trans e)⟩

end OAI.NumberTheory.Langlands
