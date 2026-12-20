module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit.Tiles
import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Ten

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon
open Coh Sheet

variable [BackAPI]

private lemma lens_stacks {W : Coh} [W.Zonal] {σ : Type} {Z : σ → Zone none}
    {G : Type} [AddCommGroup G] {D d : ℕ} {c : σ → Chart G D}
    {J w : ℝ} {l : Fin d → Lamp W G} (hl : ∀ i, Shines J Z c w (l i)) :
    (lens l).Stacks D w where
  grid e hn t := Sector.even_ten (fun i => (hl i).grid e hn (t i))

public theorem lit [Affordable.API] [Arch] : Lit where
  illuminates {W} _ {G} _ _ {D} _ {σ} _ _ {J} hJ Z orth sup c shines := by
    obtain ⟨P,hP⟩ := Arch.fold (W := W) Z orth sup
    let p : Polar W G D σ := ⟨c,P⟩
    have h {d : ℕ} (hd : 0 < d) {w : ℝ} (hw : 1 ≤ w) (l : Fin d → Lamp W G)
        (hl : ∀ i, Shines J Z c w (l i)) : (lens l).Illuminates J w p :=
      (lens_panel hl hd orth).illuminates (lens_stacks hl) hP hJ hw
    refine ⟨p, ⟨hP.toValid, hJ, ?_⟩, fun {_} hd {_} hw l hl =>
      (h hd hw l hl).lights hP.toValid hJ hw⟩
    intro w hw
    obtain ⟨l,hl⟩ := shines w hw
    exact (h (d := 4) (by decide) hw (fun _ => l) (fun _ => hl)).motion hP.toValid hJ hw

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
