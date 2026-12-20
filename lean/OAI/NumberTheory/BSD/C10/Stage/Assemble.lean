module

public import OAI.NumberTheory.BSD.C10.Stage.System
public import OAI.NumberTheory.BSD.C10.Stage.Saturation
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.XSystem.Build

/-! ## Hypotheses on single-site stages -/

structure Requests (Ω : Sample) where
  Code : Type
  Hit : Code → ∀ {X Y : XStage .unit Ω}, X.Emb Y → Prop
  cover : ∀ {X Y} (f : XStage.Emb X Y),
    ∃ d, ∀ {Z} (g : X.Emb Z), Hit d g → ∃ h : Y.Emb Z, f.trans h = g

@[implicit_reducible] def Requests.cat {Ω} (R : Requests Ω) : Demand where
  Obj := XStage .unit Ω
  Hom := XStage.Emb
  id := XStage.Emb.refl
  seq := XStage.Emb.trans
  id_seq _ := rfl
  seq_id _ := rfl
  assoc _ _ _ := rfl
  Code := R.Code
  Hit := R.Hit

def Soluble (C : Demand) : Prop :=
  ∀ X d, ∃ F : C.Patch X, C.Hit d (F.η (C.id _))

/-- Splitting lemma: a demand on words is subsumed by a family of
single-site demands. -/
def Splitting (Ω : Sample) : Prop :=
  ∀ (X : XStage .unit Ω) (I : Idx) [Nonempty I]
    {Y : XStage I (Ω.pow I)} (f : (X.pow I).Emb Y) (loc : Y.A → I),
    Y.Split (.pow I Ω) loc → (∀ a, loc (f.anc a) = Prod.fst a) →
    ∃ (U : I → XStage .unit Ω) (u : ∀ k, X.Emb (U k)),
      ∀ {Z} (g : X.Emb Z), (∀ k, ∃ v, (u k).trans v = g) →
        ∃ h, f.trans h = g.pow I

end OAI.NumberTheory.BSD.C10.XSystem.Build
end

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C10.XSystem.Build

open ShaFiniteness.Stage.Transport External

variable {e : Engine} {Ω : Sample}

lemma stage_single {R : Requests Ω} (D : R.cat.Diagram)
    (i : D.Node) {Y} (f : XStage.Emb (D.obj i) Y) :
    ∃ (j : D.Node) (h : i ≤ j), ∃ v, f.trans v = D.step h := by
  obtain ⟨d, hd⟩ := R.cover f
  obtain ⟨j,h,hh⟩ := D.hit i d
  exact ⟨j,h, hd _ hh⟩

lemma stage_pow (split : Splitting Ω)
    {R : Requests Ω} (D : R.cat.Diagram)
    (i : D.Node) (I : Idx) [Nonempty I] {Y}
    (f : (XStage.pow (D.obj i) I).Emb Y) (loc : Y.A → I)
    (hY : Y.Split (.pow I Ω) loc)
    (hf : ∀ a, loc (f.anc a) = Prod.fst a) :
    ∃ (j : D.Node) (h : i ≤ j), ∃ v, f.trans v = XStage.Emb.pow (D.step h) I := by
  obtain ⟨U,u,hu⟩ := split (D.obj i) I f loc hY hf
  choose j h v hv using fun k => stage_single D i (u k)
  obtain ⟨l,hl⟩ := Finite.exists_le j
  obtain ⟨k₀⟩ := ‹Nonempty I›
  refine ⟨l, (h k₀).trans (hl k₀), hu _ (fun k => ⟨(v k).trans (D.step (hl k)), ?_⟩)⟩
  rw [← XStage.Emb.trans_assoc, hv]
  exact D.step_trans (h k) (hl k)

/-! ## Amplifiers -/

variable {s : Supply e}

structure Amp (s : Supply e) where
  X : e.External
  mem : s.Has X
  vol : X.lim.vol = 1

def ampUnit (s : Supply e) : Amp s :=
  ⟨_, s.unit, by simp⟩

@[implicit_reducible] def Amp.tens (A B : Amp s) : Amp s :=
  ⟨_, A.mem.tens B.mem, by simp [A.vol, B.vol]⟩

variable {J : Type}

@[implicit_reducible] def ampDemand (A : J → Amp s) : Demand where
  Obj := Amp s
  Hom X Y := X.X.Slot Y.X
  id _ := Slot.id _
  seq f g := g.comp f
  id_seq := Slot.comp_id
  seq_id := Slot.id_comp
  assoc f g h := (Slot.comp_assoc h g f).symm
  Code := J
  Hit d {X Y} f := ∃ p : (X.X ⊗ₓ (A d).X).Slot Y.X, p.comp (.left _ _) = f

lemma ampSoluble (A : J → Amp s) : Soluble (ampDemand A) := by
  intro X d
  let F : (ampDemand A).Patch X := {
    obj := fun {Y} _ => Amp.tens Y (A d)
    η := fun _ => Slot.left _ _
    map := fun h _ => Slot.tens h (.id _)
    natural := fun h _ => Slot.tens_comp_left h _
    map_id := fun _ => Slot.tens_id_id ..
    map_seq := by
      intro _ _ _ _ _ _ a b _ _
      simpa only [Slot.id_comp] using!
        (Slot.tens_comp b a (Slot.id (A d).X) (Slot.id (A d).X)).symm
  }
  exact ⟨F, Slot.id _, Slot.id_comp _⟩

lemma supply_small (hs : s.EssentiallySmall) :
    ∃ (K : Type) (A : K → Amp s), ∀ B : Amp s, ∃ k, Nonempty (B.X ≅ₓ (A k).X) := by
  obtain ⟨I,X,hX,h⟩ := hs
  refine ⟨{i // (X i).lim.vol = 1}, fun i => ⟨_, hX i.val, i.property⟩, ?_⟩
  intro B
  obtain ⟨i, ⟨f⟩⟩ := h B.X B.mem
  exact ⟨⟨i, f.lim.vol_eq.trans B.vol⟩, ⟨f.symm⟩⟩

/-! ## Product system -/

public theorem of_requests
    (req : ∀ Ω, ∃ R : Requests Ω, Soluble R.cat)
    (split : ∀ Ω, Splitting Ω) : XSystem.Existence := by
  constructor
  intro e Ω s hs r
  obtain ⟨R,hR⟩ := req Ω
  obtain ⟨D,hD⟩ := R.cat.exists_diagram r hR
  obtain ⟨K,A,hA⟩ := supply_small hs
  obtain ⟨M,_⟩ := (ampDemand A).exists_diagram (ampUnit s) (ampSoluble A)
  let S : XSystem e Ω := {
    supply := s
    Sel := D.Node × M.Node
    pre := inferInstance
    directed := by
      constructor
      intro i j
      obtain ⟨x,hx,kx⟩ := exists_ge_ge i.1 j.1
      obtain ⟨y,hy,ky⟩ := exists_ge_ge i.2 j.2
      exact ⟨(x,y), ⟨hx,hy⟩, kx,ky⟩
    stage i := D.obj i.1
    amp i := Amp.X (M.obj i.2)
    amp_mem _ := Amp.mem _
    amp_vol _ := Amp.vol _
    step h := D.step h.1
    slot h := M.step h.2
    step_refl i := D.step_refl _
    slot_refl i := M.step_refl _
    step_trans h g := D.step_trans _ _
    slot_comp h g := M.step_trans _ _
    saturate i _ f := by
      obtain ⟨j,h,v,hv⟩ := stage_single D i.1 f
      exact ⟨(j,i.2), ⟨h,le_rfl⟩, v,hv⟩
    saturate_pow i I _ _ f loc ht hf := by
      obtain ⟨j,h,v,hv⟩ := stage_pow (split Ω) D i.1 I f loc ht hf
      exact ⟨(j,i.2), ⟨h,le_rfl⟩, v,hv⟩
    amplify i F hF hv := by
      obtain ⟨k, ⟨f : F ≅ₓ (A _).X⟩⟩ := hA ⟨F,hF,hv⟩
      obtain ⟨j,h,p,hp⟩ := M.hit i.2 k
      refine ⟨(i.1,j), ⟨le_rfl,h⟩, p.comp ((Slot.id _).tens (.iso f)), ?_⟩
      rw [Slot.comp_assoc, Slot.tens_comp_left, Slot.comp_id]
      exact hp
  }
  have hr : S.stage ⊥ = r := hD
  exact ⟨S, rfl, by rw [hr]; exact ⟨.refl _⟩⟩

end OAI.NumberTheory.BSD.C10.XSystem.Build
