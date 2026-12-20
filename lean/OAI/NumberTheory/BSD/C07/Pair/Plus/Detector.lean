module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Chorus
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Coordinates

/-!
# Coupled detection

Reindexed `Chorus` detector. For any two section systems on domain J,
naturality of a family of maps on a tail of the fitted diagonal can be
tested on individual steps. This proves existence and uniqueness of
extensions.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)


namespace Coupled

variable (p : (κ → ℚ) → (η → ℚ) → Prop)
variable {T : Stage} (X Y' : LexMod (widthChart E J) T)

abbrev Family := ∀ a c, p a c → (X.eval (C.wt a c) ⟶ₒ Y'.eval (C.wt a c))

/-- Naturality test. -/
structure Intertwines (f : C.Family p X Y') : Prop where
  vert {a b c} (ha : p a c) (hb : p b c) {y : Y}
    (hab : AxisStep (C.view.e y) a b)
    {s} (hs : s ∈ BSD.marks E (y.val.w (b (C.view.e y) - a (C.view.e y)))) :
    f b c hb ∘ₒ X.act _ _ s = Y'.act _ _ s ∘ₒ f a c ha
  horiz {a c d} (hc : p a c) (hd : p a d) {j : η}
    (hcd : AxisStep j c d)
    {s} (hs : s ∈ BSD.marks E ((C.z j).val.w (d j - c j))) :
    f a d hd ∘ₒ X.act _ _ s = Y'.act _ _ s ∘ₒ f a c hc

variable {C p X Y'}

theorem intertwines_eval (g : X.Hom Y') :
    C.Intertwines p X Y' (fun a c _ => g.eval (C.wt a c)) where
  vert _ _ _ _ _ _ := g.naturality_act ..
  horiz _ _ _ _ _ _ := g.naturality_act ..

theorem Valid.extend_wt (h : C.Valid) (hp : C.IsTail p)
    {R : Width → Sort*} (defaultFn : ∀ W, R W)
    (f : ∀ a c, p a c → R (C.wt a c)) :
    ∃ g : ∀ W, R W, ∀ a c ha, g (C.wt a c) = f a c ha := by
  have hx (W : Width) : ∃ x : R W, ∀ a c ha (e : C.wt a c = W), x = e ▸ f a c ha := by
    by_cases hw : ∃ a c, p a c ∧ C.wt a c = W
    · obtain ⟨a,c,ha,rfl⟩ := hw
      refine ⟨f a c ha,fun b d hb e => ?_⟩
      obtain ⟨rfl,rfl⟩ := h.wt_inj (hp.fit hb) (hp.fit ha) e
      rfl
    exact ⟨defaultFn W, fun a c ha e => (hw ⟨a,c,ha,e⟩).elim⟩
  choose g hg using hx
  exact ⟨g, fun a c ha => hg _ a c ha rfl⟩

namespace Intertwines

variable {f : C.Family p X Y'}

theorem reindex (hf : C.Intertwines p X Y' f)
    (h : C.Valid) (hp : C.IsTail p) :
    ∃ g : ∀ W, X.eval W ⟶ₒ Y'.eval W,
      (X.chorus.Intertwines Y'.chorus E (h.region p) (fun d => g (diagW d))) ∧
      ∀ a c ha, g (C.wt a c) = f a c ha := by
  obtain ⟨g,hg⟩ := h.extend_wt hp (R := fun W => X.eval W ⟶ₒ Y'.eval W) (fun _ => 0) f
  refine ⟨g, ?_, hg⟩
  intro i d e hd he step s hs
  change g (diagW e) ∘ₒ X.act _ _ s = Y'.act _ _ s ∘ₒ g (diagW d)
  change p _ _ at hd he
  rw [← h.wt_diag, ← h.wt_diag]
  obtain ⟨y,rfl⟩ | ⟨j,rfl⟩ := h.axes i
  · obtain ⟨hy,hz⟩ := h.step_y step
    rw [hz] at hd ⊢
    rw [hg _ _ he, hg _ _ hd]
    apply hf.vert hd he hy
    rw [Valid.vert_e, Valid.vert_e]
    exact hs
  · obtain ⟨hz,hy⟩ := h.step_z step
    rw [hy] at hd ⊢
    rw [hg _ _ he, hg _ _ hd]
    exact hf.horiz hd he hz hs

end Intertwines

variable [ChorusAPI]

theorem IsTail.detector (hp : C.IsTail p) (h : C.Valid) :
    Chorus.Detector (h.region p) :=
  Chorus.detector h.allDiv (hp.region_nonempty h) (hp.region_upper h)

theorem Valid.hom_ext (h : C.Valid) (hp : C.IsTail p) {t t' : X.Hom Y'}
    (he : ∀ a c, p a c → t.eval (C.wt a c) = t'.eval (C.wt a c)) :
    t = t' := by
  refine (hp.detector h).ext (fun d hd => ?_)
  rw [← h.wt_diag]
  exact he _ _ hd

namespace Intertwines

variable {f : C.Family p X Y'}

theorem lift (hf : C.Intertwines p X Y' f) (h : C.Valid) (hp : C.IsTail p)
    (hk : J = ∅ → ∃ K : T.Scalars Kalg, X.IsLinear K ∧ Y'.IsLinear K) :
    ∃ t : X.Hom Y', ∀ a c ha, t.eval (C.wt a c) = f a c ha := by
  obtain ⟨g,hg,e⟩ := hf.reindex h hp
  obtain ⟨t,ht⟩ := (hp.detector h).lift hk hg
  refine ⟨t, fun a c ha => ?_⟩
  rw [← e a c ha, h.wt_eq_diagW]
  exact ht _ (hp.join_mem h ha)

theorem iso (hf : C.Intertwines p X Y' f) (h : C.Valid) (hp : C.IsTail p)
    (hk : J = ∅ → ∃ K : T.Scalars Kalg, X.IsLinear K ∧ Y'.IsLinear K)
    (hb : ∀ a c ha, Function.Bijective (f a c ha)) :
    ∃ t : X.Iso Y', ∀ a c ha, t.hom.eval (C.wt a c) = f a c ha := by
  obtain ⟨g,hg,e⟩ := hf.reindex h hp
  have hb' (d) (hd : d ∈ h.region p) : Function.Bijective (g (diagW d)) := by
    rw [← h.wt_diag, e _ _ hd]
    exact hb ..
  obtain ⟨t,ht⟩ := (hp.detector h).iso hk hg hb'
  refine ⟨t, fun a c ha => ?_⟩
  rw [← e a c ha, h.wt_eq_diagW]
  exact ht _ (hp.join_mem h ha)

end Intertwines
end Coupled
end OAI.NumberTheory.BSD.C07
