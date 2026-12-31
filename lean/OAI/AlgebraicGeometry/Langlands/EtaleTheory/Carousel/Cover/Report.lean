module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adjunction
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover

/-!
# A carousel packet is the pushforward of the constant sheaf
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Carousel.Cover

set_option autoImplicit false

open CategoryTheory Site

variable {X : Spc} {p : etale.Pt X} {I : Type 1} [Finite I]
    {c : Carousel p I} {h : etale.PathBase X}
    (D : c.Cover h) (M : Type 1) [AddCommGroup M] [Finite M]

/-- Evaluation at the tautological label. -/
def report : ((c.packet h M).pull D.f).Hom (Sh.const etale D.Y (Ab.of M)) where
  pt y := .mk' (fun v => v (D.taut y)) fun _ _ => rfl
  mem {_ u _} hs := Sh.const_mem_iff .. |>.mpr fun y => Pt.eventually_iff.mp
    (c.evaluation h M ((c.tickets h).pull D.mem u) hs y)

private lemma receive {B : Sh etale X}
    (a : (B.pull D.f).Hom (Sh.const etale D.Y (Ab.of M))) :
    ∃ b : B.Hom (c.packet h M), (D.report M).comp (b.pull D.f) = a := by
  have ex (q) (i) : ∃ g : B.pt q →+ M, ∀ y, ∀ e : Pt.map y D.f = q,
      D.taut y = i → g = e ▸ a.pt y := by
    obtain ⟨y,rfl,rfl⟩ := D.probe q i
    exact ⟨a.pt y,fun z e t => by obtain rfl := D.probe_ext e t;rfl⟩
  choose g hg using ex
  have eq (y) : g (Pt.map y D.f) (D.taut y) = a.pt y := hg _ _ y rfl rfl
  have vg {V : Spc} (u : V ⟶ X) (s : etale.Pt V → I)
      (hs : (c.tickets h).Mem u s) (t) (ht : B.Mem u t) :
      (Sh.const etale V (Ab.of M)).Global (fun y => g _ (s y) (t y)) := by
    obtain ⟨v,rfl,l⟩ := D.lift hs
    have e := a.mem (u := v) ht
    have k : (fun y => g _ (s y) (t y)) = (fun y => a.pt (y.map v) (t y)) := by
      funext y
      rw [← l y]
      exact congrArg (fun z : _ →+ M => z (t y)) (eq (y.map v))
    rw [k]
    exact e
  refine ⟨⟨fun q => AddMonoidHom.pi (g q), ?_⟩, Sh.Hom.ext (funext fun y => AddMonoidHom.ext fun v =>
    congrArg (fun z : _ →+ M => z v) (eq y))⟩
  intro U u t ht
  refine (c.packet_mem_iff h M u _).mpr fun V v s hs y =>
    Pt.eventually_iff.mpr ((Sh.const_mem_iff ..).mp (vg _ s hs _ (B.mem_pull ht v)) y)

lemma report_iso : ((c.packet h M).adjoint D.f (D.report M)).Bijective := by
  let A := Sh.const etale D.Y (Ab.of M)
  let e := (c.packet h M).adjoint D.f (D.report M)
  have rev : (A.review D.f).comp (e.pull D.f) = D.report M := Sh.review_adjoint ..
  obtain ⟨b,hb⟩ := D.receive M (A.review D.f)
  have eb : e.comp b = (A.image D.f 0).id := by
    rw [← A.adjoint_review, Sh.eq_adjoint, Sh.Hom.pull_comp, ← Sh.Hom.comp_assoc, rev, hb]
  intro q
  constructor
  · intro x y k
    funext i
    obtain ⟨t,rfl,rfl⟩ := D.probe q i
    change (D.report M).pt t x = (D.report M).pt t y
    rw [← rev]
    exact congrArg ((A.review D.f).pt t) k
  · exact fun x => ⟨b.pt q x, congrArg (fun z => Sh.Hom.pt z q x) eb⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Carousel.Cover
