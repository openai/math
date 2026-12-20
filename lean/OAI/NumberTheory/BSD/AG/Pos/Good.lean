module
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.Coh.VB
import OAI.NumberTheory.BSD.AG.Pos.Movement
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.AG.Pos.Serre
import OAI.NumberTheory.BSD.AG.Pos.Embed
import OAI.NumberTheory.BSD.AG.VB.Bicart
import OAI.NumberTheory.BSD.AG.VB.Pi

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Line.Setup

open VB Filter

variable {X : Space} {P I : Type}
variable {U V W : VB X} {S : Setup X P} {L : I → Line X}

-- Can embed, with positive quotient, into something satisfying Q.
private def Efface (L : I → Line X) (Q : VB X → Prop) (U : VB X) : Prop :=
  ∃ (V W : VB X) (f : U ⟶ᵥ V) (g : V ⟶ᵥ W), SES f g ∧ W.Positive L ∧ Q V

variable {Q : VB X → Prop}

private theorem Efface.refl (hne : Nonempty I) (h : Q U) : Efface L Q U :=
  ⟨U,_,U.id,0,(isZero_zero X).right_iff.mpr U.bij_id,.zero hne (isZero_zero X),h⟩

private theorem Efface.pre {f : U ⟶ᵥ V} {g : V ⟶ᵥ W} (e : Efface L Q V)
    (s : SES f g) (hw : W.Positive L) : Efface L Q U := by
  obtain ⟨_,_,_,_,t,hv,h⟩ := e
  obtain ⟨_,_,_,_,c,a,-⟩ := s.comp_coker t
  exact ⟨_,_,_,_,c,.extension a hw hv,h⟩

-- A positive-middle sequence can be pushed out to arrange an effacement
-- condition on its left term.
private theorem Efface.push {f : U ⟶ᵥ V} {g : V ⟶ᵥ W} (e : Efface L Q U)
    (s : SES f g) (hv : V.Positive L) :
    ∃ (U V : VB X) (f : U ⟶ᵥ V) (g : V ⟶ᵥ W), SES f g ∧ Q U ∧ V.Positive L := by
  obtain ⟨_,_,i,_,t,hq,h⟩ := e
  obtain ⟨_,_,_,_,sq,s',-⟩ := s.pushout i
  obtain ⟨_,t',-⟩ := sq.flip.coker t
  exact ⟨_,_,_,_,s',h,.extension t' hv hq⟩

-- Effacement of Ext¹ for the kernel suffices for positivity of the cokernel.
private theorem Efface.finish {f : U ⟶ᵥ V} {g : V ⟶ᵥ W}
    (e : Efface L (W.HomVanish 1) U) (s : SES f g) (hv : V.Positive L) :
    W.Positive L := by
  obtain ⟨_,_,_,_,s,h,hv⟩ := e.push s hv
  obtain ⟨r,hr⟩ := s.split_iff.mp (h.noExt s)
  exact .retract _ _ hr hv

variable [Fintype P]

section

variable (hL : S.Stable L) (h : (∑ i, S.d i).Ample)
include hL h

private theorem embed (V : VB X) :
    ∃ (i : I) (n : ℕ) (f : V ⟶ᵥ VB.pi (fun _ : Fin n => (L i).vb)), f.Inj := by
  obtain ⟨i⟩ := hL.nonempty
  obtain ⟨n,k,f,hf⟩ := (h.embed_add V (L i)).exists
  obtain ⟨j,⟨e⟩⟩ := hL.add_forward (.nsmul .total n) i
  let p := VB.Iso.pi (fun _ : Fin k => e.vb)
  exact ⟨j,k,p.hom.comp f,p.bij.inj.comp hf⟩

private theorem cover
    (back : ∀ i p, ∃ j, Nonempty (Iso (L i - S.d p) (L j))) (W : VB X) :
    ∃ (U V : VB X) (f : U ⟶ᵥ V) (g : V ⟶ᵥ W), SES f g ∧ V.Positive L := by
  obtain ⟨i⟩ := hL.nonempty
  obtain ⟨n,k,g,hg⟩ := (h.cover_add W (L i)).exists
  obtain ⟨_,_,s⟩ := hg.ker
  exact ⟨_,_,_,_,s,.pi hL.nonempty (fun _ => .of_exists_line_iso
    (Stable.sub_forward back (.nsmul .total n) i))⟩

variable (ha : ∀ᶠ n : ℕ in atTop, (n • ∑ i, S.d i).Acyclic)
include ha

private theorem reach (A : VB X) (Q : I → Prop)
    (split : ∀ i, A.NoExt (L i).vb → Q i)
    (step : ∀ i p j, Iso (L i + S.d p) (L j) → Q j → Q i)
    (i : I) : Q i := by
  obtain ⟨n,hn⟩ := (h.homVanish ha A (L i).vb 0).exists
  rw [line_twist] at hn
  obtain ⟨j,⟨e⟩,hj⟩ := hL.propagate_line Q step (.nsmul .total n) i
  exact hj (split j (hn.iso e.vb).noExt)

-- For positive bundles, efface by forward pencil moves.
private theorem efface_pos (A : VB X) (i : ℕ) (hu : U.Positive L) :
    Efface L (A.HomVanish (i+1)) U := by
  obtain ⟨n,hn⟩ := (h.homVanish ha A U i).exists
  exact hL.propagate (Efface L (A.HomVanish _)) (A.HomVanish (i+1))
    (fun s _ hw e => e.pre s hw) (fun _ r => r.prod r)
    (fun _ _ => .refl hL.nonempty) (.nsmul .total n) hu hn

-- When also stable backwards, efface all bundles by downward induction.
private theorem efface_all
    (back : ∀ i p, ∃ j, Nonempty (Iso (L i - S.d p) (L j))) (A : VB X) :
    ∀ (i : ℕ) (W : VB X), Efface L (A.HomVanish (i+1)) W := by
  have := h.qcs
  refine VB.cd_induction X ?_ ?_
  · intro i hi W
    exact .refl hL.nonempty (hi (i+1) (Nat.le_succ i) _)
  intro i ih W
  obtain ⟨_,_,_,_,s,hv⟩ := cover hL h back W
  obtain ⟨_,_,_,_,s',left,hv'⟩ := (ih _).push s hv
  obtain ⟨_,_,_,_,t,right,mid⟩ := efface_pos hL h ha A i hv'
  obtain ⟨_,_,_,_,c,a,-⟩ := s'.comp_coker t
  exact ⟨_,_,_,_,a,right,mid.coker c left⟩

end

public theorem good (S : Setup X P) (h : (∑ i, S.d i).Ample)
    (ha : ∀ᶠ n : ℕ in atTop, (n • ∑ i, S.d i).Acyclic) : S.Good := by
  intro I L hL
  refine ⟨hL,embed hL h,reach hL h ha,?_,?_⟩
  · intro U V W f g s hu hv
    exact (efface_pos hL h ha W 0 hu).finish s hv
  · intro back W
    obtain ⟨_,_,_,_,s,hv⟩ := cover hL h back W
    exact (efface_all hL h ha back W 0 _).finish s hv

end OAI.NumberTheory.BSD.AG.Line.Setup
