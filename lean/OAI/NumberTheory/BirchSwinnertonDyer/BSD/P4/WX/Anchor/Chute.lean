module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor.Canopy

/-!
# Step kernel geometry

The kernel of lowering height on scalar step sections is the image of
multiplication by the shorter root band power from the adjusted twist.
Split the full band cut n into m + l:
* shrinking to m has kernel the l-cut slot at degree e = d − m copies;
* shrinking to l at e is epic, by concentration at d − n copies;
* followed by that kernel inclusion, it is the multiplication map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace WX.Anchor

open Rect _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {i : W.α} {D : Backdrop C} {s : Scene} {I : Slab}
variable {ps qs rs : List (Cut W.T)} {x : W.I}
variable {n m l : ℕ} {a : Rect.Caps} {d e : W.T}

private lemma add_band (nml : m+l = n) (b : W.b.Light) (x : W.I) (I : Slab) :
    legBand m b x I + legBand l b x I = legBand n b x I := by
  subst n
  simp only [legBand_eq, add_nsmul]

private lemma step_segment
    (h : W.Anchor i D n (.step s I) ps x)
    (k : W.Anchor i D m (.step s I) qs x)
    (u : W.Anchor i D l (.step s I) rs x)
    (nml : m+l = n)
    (eq : e + (legBand m h.light x I).val = d) :
    Box.Segment ((W.shelf rs 1).box e) ((W.shelf ps 1).box d) ((W.shelf qs 1).box d) := by
  have := h.one
  obtain ⟨p,L⟩ := Covers.legLays (s := s) h.covers 1
  obtain rfl := h.root_eq (L.legging i n I)
  refine .shrink ((W.shelf L.box.ps 1).box d)
    (legBand m h.light p.root I) (legBand l h.light p.root I) ?_ ?_ ?_
  · exact ⟨⟨rfl, (L.pants_perm I u).symm⟩,
      show e = d + -_ from (eq_sub_iff_add_eq.mpr eq).trans (sub_eq_add_neg ..)⟩
  · rw [add_band nml]; exact ⟨⟨rfl,(L.pants_perm I h).symm⟩,rfl⟩
  · exact ⟨⟨rfl,(L.pants_perm I k).symm⟩,rfl⟩

theorem step_exact (h : W.Anchor i D n (.step s I) ps x)
    (k : W.Anchor i D m (.step s I) qs x) (g : Glass C.R) (le : m ≤ n)
    (hd : W.Deck i D (.step s I) a d) (ed : e ≤ d)
    (eq : e + (m • W.bandCut h.light x I.bottom_hi).val = d) :
    let v := (Γmap (QSlot.res _ _ _ (h.restr k g (.lower _ le) 1))).app d
    ExactPair ((Γ (W.stage g ps 1)).map (homOfLE ed)) v ∧ Epi v := by
  obtain ⟨l,t⟩ := Nat.exists_eq_add_of_le le
  rw [← legBand_eq] at eq
  obtain ⟨rs,y,u⟩ := h.covers.anchor (p := .step s I) l
  obtain rfl := h.root_eq u
  let z := d - (legBand n h.light x I).val
  have eq' : z + (legBand l h.light x I).val = e := by
    unfold z
    rw [←eq, ←add_band t.symm]
    change e + _ - (_ + _) + _ = _
    abel
  have sound : ((W.shelf qs 1).box z).SoundG g := by
    apply Box.SoundG.push
    have rz : z = d + LegTwist.oneLeg x (-(legPiece n h.light I).val) := by
      rw [map_neg]; exact sub_eq_add_neg ..
    rw [rz]
    exact k.canopy_sound hd (by simp) _
  have one := W.valid_singleton h.one 1
  have bp := h.orderly.blank one g
  have br := u.orderly.blank one g
  have A := h.step_segment k u t.symm eq
  have B := h.step_segment u k ((add_comm ..).trans t.symm) eq'
  have := (B.sesG sound bp br).epi
  have v : ExactPair ((B.snd.sendsG g).hom ≫ (A.fst.sendsG g).hom) (A.snd.sendsG g).hom :=
    (exactPair_epi_comp_iff _).mpr (A.exactG br bp sound.blank).1
  rw [Box.SendsG.hom_comp,Box.SendsG.hom_eq_map,
    (A.snd.sendsG g).hom_eq_res_same] at v
  refine ⟨v,?_⟩
  have good : ((W.shelf rs 1).box e).SoundG g := by
    apply Box.SoundG.push
    have re : e = d + LegTwist.oneLeg x (-(legPiece m h.light I).val) := by
      rw [map_neg,←sub_eq_add_neg]
      exact eq_sub_iff_add_eq.mpr eq
    rw [re]
    exact u.canopy_sound hd (by simp) _
  have epi := (A.sesG good bp sound.blank).epi
  rw [(A.snd.sendsG g).hom_eq_res_same] at epi
  exact epi

end WX.Anchor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
