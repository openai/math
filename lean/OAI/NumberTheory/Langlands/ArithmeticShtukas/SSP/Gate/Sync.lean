module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Paired
public import OAI.NumberTheory.Langlands.GenerationAPI
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AbelPi
import OAI.NumberTheory.Langlands.WideA.AbelWide
import OAI.NumberTheory.Langlands.AI.AIRank
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AFExact

public section

noncomputable section

/-!
## Rank pairing ⟹ Sync

Jointly generate from the coefficients and actions. Equal ranks guarantee
the length function agrees throughout this abelian heart.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Gate
open scoped Ac
variable {A B : Ac.{0}} [Tensor A] [Tensor B]
  {S T : Store.{0}} {W : Stock A S} {V : Stock B T} {Λ : Type}
  (g : Gate W V) (z : Bool → Λ → Shelf V)

private abbrev pair : AF W.wired (Ac.pi (fun _ : Bool => V.C)) := AF.pi fun _ => g.see

private abbrev evalB (b : Bool) : AF g.pair.Image V.C :=
  g.pair.fromImage.seq (Ac.eval _ b)

private def Printed {X Y : g.pair.Image} (p : Mor X Y) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → List Λ)
    (f : I → W.arr (W.off X) (W.off Y)),
    ∀ b, (g.evalB b).map p = g.run (z b) w f

private theorem printed {X Y : W.wired} (f : Mor X Y) :
    Printed g z (g.pair.toImage.map f) :=
  ⟨Unit, inferInstance, _, fun _ => f, fun _ =>
    (g.run_const _ (X := W.off X) (Y := W.off Y) f).symm⟩

variable (hz : ∀ b, g.Natural (z b))

set_option backward.isDefEq.respectTransparency.types false in
private def archive (hz : ∀ b, g.Natural (z b)) : WideA g.pair.Image where
  allows := Printed g z
  zero X Y := by
    have h := g.printed z (X := X) (Y := Y) 0
    rw [AF.map_zero] at h; exact h
  id X := by
    have h := g.printed z (aid (C := W.wired) (X : W.wired))
    rw [AF.map_aid] at h; exact h
  fst X Y := g.printed z (bip.fst (C := W.wired) (X := X) (Y := Y))
  snd X Y := g.printed z (bip.snd (C := W.wired) (X := X) (Y := Y))
  inl X Y := g.printed z (bip.inl (C := W.wired) (X := X) (Y := Y))
  inr X Y := g.printed z (bip.inr (C := W.wired) (X := X) (Y := Y))
  neg := by
    rintro X Y p ⟨I,d,w,f,h⟩
    exact ⟨I,d,w,fun i => - f i, fun b => by rw [AF.map_neg,h,run_neg]⟩
  add := by
    rintro X Y p q ⟨I,d,w,f,h⟩ ⟨J,d',w',f',h'⟩
    exact ⟨_,inferInstance,Sum.elim w w',Sum.elim f f',
      fun b => by rw [AF.map_add,h,h',run_sum]⟩
  seq := by
    rintro X Y Z p q ⟨I,d,w,f,h⟩ ⟨J,d',w',f',h'⟩
    exact ⟨I × J, inferInstance, fun a => w a.1 ++ w' a.2,
      fun a => f a.1 ≫ₐ f' a.2, fun b => by rw [AF.map_seq,h,h',g.run_prod _ (hz b)]⟩

private def enter : AF W.wired (g.archive z hz).cat :=
  (g.archive z hz).lift g.pair.toImage (fun _ _ f => g.printed z f)

private def leave (b : Bool) : AF (g.archive z hz).cat V.C :=
  (g.archive z hz).incl.seq (g.evalB b)

private def letter (l : Λ) (X : W.wired) :
    Mor (g.pair.toImage X) (g.pair.toImage X) :=
  Ac.piMor (X := g.pair X) (Y := g.pair X)
    fun b => action V (z b l) (g.j (W.off X))

private def letterT (l : Λ) : AT (g.enter z hz) (g.enter z hz) where
  app X := (g.archive z hz).arrow (f := g.letter z l X)
    (show Printed g z _ from
      ⟨Unit, inferInstance, _, _, fun _ => (g.run_letter _ (W.off X) l).symm⟩)
  natural {X Y} f := by
    apply (g.archive z hz).faithful
    apply g.pair.fromImage_faithful
    apply Mor.pi_ext
    exact fun b => (hz b l (X := W.off X) (Y := W.off Y) f).symm

private theorem leave_rk (hp : g.Paired (z false) (z true)) {X Y : (g.archive z hz).cat}
    (f : Mor X Y) :
    (len V.C).rk ((g.leave z hz false).map f) = (len V.C).rk ((g.leave z hz true).map f) := by
  let p := (g.archive z hz).incl.map f
  have h : Printed g z p := (g.archive z hz).allows_incl f
  obtain ⟨I,d,w,a,e⟩ := h
  change (len V.C).rk ((g.evalB false).map p) = (len V.C).rk ((g.evalB true).map p)
  rw [e,e,hp.test]

private theorem projects {E : Ac} [Abel E] [Measured E]
    (i : AF (g.archive z hz).cat E) (b)
    (q : AF E V.C) (hq : q.Scales 1) (e : AI (i.seq q) (g.leave z hz b)) :
    g.Projects ((g.enter z hz).seq i) (fun l => (g.letterT z hz l).post i) (z b) :=
  ⟨q, e.pre (g.enter z hz), hq,
    fun l X => e.natural ((g.letterT z hz l).app (W.on X))⟩

private theorem via_q {E : Ac} [Abel E] [Measured E]
    (q : AF E V.C) (hq : q.Scales 1) : QLinear E := by
  constructor
  intro X n hn
  apply hq.faithful_one.of_map_isIso
  have he : q.map (n • aid X) = n • q.map (aid X) :=
    map_nsmul (q.mapHom X X) _ _
  rw [he,q.map_aid]
  exact QLinear.isIso_nsmul_aid _ _ hn

variable [W.Sound] [V.Sound] [GenerationAPI]

private theorem sync (hp : g.Paired (z false) (z true)) : g.Sync (z false) (z true) := by
  have h : ∀ b, g.Natural (z b) := fun | false => hp.left | true => hp.right
  obtain ⟨E,a,m,i,q,hi,hq,⟨e⟩⟩ := GenerationAPI.factor (g.leave z h false)
  obtain ⟨r,hr,⟨e'⟩⟩ := hi.lift_one (g.leave z h true) (by
    intro X Y f
    rw [← g.leave_rk z h hp, ← e.rk_eq]
    exact hq.rk_eq (i.map f))
  refine ⟨E,a,m,via_q q hq,_,_,?_,g.projects z h i false q hq e,g.projects z h i true r hr e'⟩
  have em : AI (((g.enter z h).seq i).seq q) g.see := e.pre (g.enter z h)
  exact (g.see_scales.of_iso em.symm).of_seq_one hq

theorem Paired.sync {g : Gate W V} {x y : Λ → Shelf V}
    (h : g.Paired x y) : g.Sync x y :=
  Gate.sync g (fun | false => x | true => y) h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Gate
