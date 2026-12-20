module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.EmbedDegree
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferDefs
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length

/-!
# Grade embedding as a degree Transfer
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet Set OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete]
  {γ : Type} [Finite γ] [LinearOrder γ] {f : C.Fil γ} (hf : f.Chain)
  {A : Type*} [AddCommGroup A] [Module ℝ A]

theorem gradeFil_transfer_of_eq (d : Deg C.Cut A) (s : γ → A)
    {g : Deg hf.fchain.Gr A}
    (heq : ((d.gradeFil f s).comap Subtype.val).comap hf.embed = g) :
    g.Transfer ((d.gradeFil f s).comap Subtype.val) 1 hf.embed := by
  subst g
  exact {
    toEmbed := hf.embed_embed
    pos := one_pos
    iff := fun _ => .rfl
    deg := fun _ => (one_smul ℝ _).symm
    range := fun hx => gradeFil_range hf d s hx
  }

theorem gradeFil_transfer (d : Deg C.Cut A) (s : γ → A) :
    (((d.comap Subtype.val).grade hf.fchain).plus
      (fun W => ∑ i : hf.fchain.ι, len (W i) • s i)).Transfer
      ((d.gradeFil f s).comap Subtype.val) 1 hf.embed :=
  gradeFil_transfer_of_eq hf d s (gradeFil_embed ..)

theorem gradeFil_transfer_zero (d : Deg C.Cut A) :
    ((d.comap Subtype.val).grade hf.fchain).Transfer
      ((d.gradeFil f 0).comap Subtype.val) 1 hf.embed :=
  gradeFil_transfer_of_eq hf d _ (gradeFil_embed_zero ..)

theorem gradeFil_transfer_charge (d : Deg C.Cut ℝ) (s : γ → ℝ) :
    (((d.comap Subtype.val).grade hf.fchain).charge (hf.fchain.center s) 1).Transfer
      ((d.gradeFil f s).comap Subtype.val) 1 hf.embed :=
  gradeFil_transfer_of_eq hf d _ (gradeFil_embed_charge ..)

end OAI.NumberTheory.BSD.RADCOM.Deg
