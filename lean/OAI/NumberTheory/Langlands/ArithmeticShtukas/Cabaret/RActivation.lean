module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.RProgram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Dock

/-!
Regular double appointment concert via Fleet-persistence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Supply PIT Anchor Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {B : Backdrop} {R Fw : WireSys B.N}
  {T : Orchard.Tree g K B R}
  {S : Dawnfold.Fleet T Fw} {D : Daylight g.setup}
  {I : Type} {U : UFrame I} {E : U.Epoch}
  {b : Pins} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

open Dawnfold

structure ClimateDesk (good : Customs g.setup B) : Prop where
  spin {p} (l : g.setup.Scope p) : (g.slotNest l).Shines (g.lids p)
  rule (o l) : good o l → SlotRule o

namespace CardR

variable {good : Customs g.setup B} {t : Tuner} {a a' : CardR T I}
    (prep : S.Prepared good t)

omit [Serre.Available] in
include prep in
lemma sings (h : a.v.Swing U x) (h' : a'.v.Swing U x)
    (w : a.v.Duet a'.v U) (b : Pins) :
    Sings good (a.far S b x) (a'.far S b x) U x.shape := by
  obtain ⟨p,guild⟩ := prep.guild h
  have l := guild h
  have r := guild h'
  obtain ⟨_,c⟩ := l.calm
  obtain ⟨_,c'⟩ := r.calm
  exact ⟨_,_,_,_,_,_,l.pitch c, r.pitch c', prep.duet h h' w, prep.duet h' h w.symm⟩


variable (desk : ClimateDesk good)
include prep desk

lemma aims (h : a.v.Swing U x)
    (hx : b.x ∈ x.shape) (hv : Velocity (a.far S b x) U) :
    (a.far S b x).Aims U := by
  obtain ⟨_,guild⟩ := prep.guild h
  have l := guild h
  obtain ⟨u,c⟩ := l.calm
  refine ⟨?_, hv _ (.inl rfl), hv _ (.inr rfl), _, desk.spin _, fun H => ?_⟩
  · rfl
  exact eventually_all.mpr fun i => (l.pitch c).climate.venue _ (Finset.mem_image_of_mem _ hx) i H

lemma dock (h : a.v.Swing U x) (b : Pins) (E : U.Epoch) :
    Dock (a.far S b x) (a.near b x).run (fun _ => S.tie) E x.shape := by
  obtain ⟨_,guild⟩ := prep.guild h
  have l := guild h
  refine ⟨desk.rule _ _ l.welcome, ?_,
    _,_,?_,rfl,guild.raises h, Eventually.of_forall l.floats, Eventually.of_forall l.docked⟩
  · filter_upwards [h.cascade E.cascade] with i hi
    obtain ⟨_,guild'⟩ := prep.guild hi
    obtain ⟨u,c⟩ := (guild' hi).calm
    exact ⟨u,(guild' hi).fair c⟩
  · rw [Cyc.v_base, zpow_zero, one_mul]
    exact Real.log_pos (by exact_mod_cast Nat.Prime.one_lt (Subtype.property _))


end CardR

theorem governsR [Fw.Attained] [Fw.Independent]
    {good : Customs g.setup B} {t : Tuner}
    (k : Club D good) (desk : ClimateDesk good) (prep : S.Prepared good t) :
    GovernsR D S := by
  intro I U w s b x E C wide a a' μ μ' sub hx hy h l r d
  have c : Concert good (a.far S b x) (a'.far S b x) E C.f x.shape := by
    refine ⟨sub,hx,hy,
      CardR.aims prep desk l.swing hx l.velocity,
      CardR.aims prep desk r.swing hx r.velocity,
      CardR.sings prep l.swing r.swing d b,?_⟩
    filter_upwards [l.swing.cascade E.cascade, r.swing.cascade E.cascade, d.cascade E.cascade]
      with i i₁ i₂ hi
    exact CardR.sings prep i₁ i₂ hi b
  exact c.land k h (CardR.dock prep desk l.swing b E)
    (CardR.dock prep desk r.swing b E) l.near r.near l.far r.far (fun _ => prep.repeats)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
