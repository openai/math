module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Check
import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

/-!
# Cable morphisms and extension to representing pens
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid.Cable

open Sheet Arr Ob

variable {T : Tower} {C : Sheet} {X Y Z U : Cable T C} {b : ℚ} {f g : Widths → C.Arr}

theorem epic_id (X : Cable T C) (b) : X.Epic X b X.id where
  on _ := ⟨rfl,rfl⟩
  natural _ _ _ := by rw [id,id, comp_id (X.src_map ..), id_comp (X.tgt_map ..)]
  epi _ := epi_id _

theorem hom_id (X : Cable T C) (b) : X.Hom X b X.id := (X.epic_id b).toHom

theorem Hom.comp (hg : Y.Hom Z b g) (hf : X.Hom Y b f) :
    X.Hom Z b (fun c => g c ⊚ f c) where
  on hc := (hg.on hc).comp (hf.on hc)
  natural hc hq hs := by
    rw [← comp_assoc, hg.natural hc hq hs, comp_assoc, hf.natural hc hq hs, comp_assoc]

theorem Epic.comp (hg : Y.Epic Z b g) (hf : X.Epic Y b f) :
    X.Epic Z b (fun c => g c ⊚ f c) where
  toHom := hg.toHom.comp hf.toHom
  epi hc := (hg.epi hc).comp (hf.epi hc) ((hf.on hc).tgt.trans (hg.on hc).src.symm)

section
variable [C.Tensor]

theorem epic_swap (X Y : Cable T C) (b) : (X*Y).Epic (Y*X) b (X.swap Y) where
  on _ := swap_on ..
  natural _ _ _ := (swap_nat_on (X.map_on ..) (Y.map_on ..)).symm
  epi _ := epi_swap ..

theorem Hom.mul (hf : X.Hom Y b f) (hg : Z.Hom U b g) :
    (X*Z).Hom (Y*U) b (f*g) where
  on hc := (hf.on hc).mul (hg.on hc)
  natural hc hq hs := by
    rw [map_mul, Pi.mul_apply, map_mul, Pi.mul_apply,
      ← comp_mul_comp, hf.natural hc hq hs, hg.natural hc hq hs, comp_mul_comp]
    · rw [tgt_map, (hf.on (hc.step _ hq.le)).src]
    · rw [tgt_map, (hg.on (hc.step _ hq.le)).src]
    · rw [(hf.on hc).tgt, src_map]
    · rw [(hg.on hc).tgt, src_map]

theorem Epic.mul [C.RightExact] (hf : X.Epic Y b f) (hg : Z.Epic U b g) :
    (X*Z).Epic (Y*U) b (f*g) where
  toHom := hf.toHom.mul hg.toHom
  epi hc := (hf.epi hc).mul (hg.epi hc)

end

section

variable [C.Linear KB] {F G : Pen T C} {S : Finset ℕ}

theorem Hom.of_rep (hx : X.Rep S b F) (hy : Y.Rep S b G)
    {a} (ha : F.HomOn G a (grid S b))
    (hf : ∀ {c}, Above b c → a (diag S c) = f c) :
    X.Hom Y b f where
  on hc := by
    rw [← hf hc, ← hx.obj hc, ← hy.obj hc]
    exact ha.on (hc.mem_grid _)
  natural {c i q s} hc hq hs := by
    rw [← hf hc, ← hf (hc.step _ hq.le)]
    by_cases hi : i ∈ S
    · rw [← hx.map hc hq hs hi, ← hy.map hc hq hs hi, diag_step hi]
      exact ha.natural (hc.mem_grid _)
        (diag_step hi c q ▸ (hc.step _ hq.le).mem_grid _) (by simpa using hs)
    · rw [diag_step' hi, hx.off hc hq hs hi, hy.off hc hq hs hi, ← hx.obj hc, ← hy.obj hc,
        comp_id (ha.on (hc.mem_grid _)).src, id_comp (ha.on (hc.mem_grid _)).tgt]

theorem Rep.over (h : X.Rep S b F) {D}
    (hd : Pen.Domain S D) (hl : grid S b ⊆ D) (hu : D ⊆ F.dom) :
    X.Rep S b (F.over D) where
  toEx := h.ex.over hu (by rwa [h.supp])
  toLinear := h.linear.over hu
  nonempty := (grid_nonempty ..).mono hl
  supp := h.supp
  mem hc := hl (hc.mem_grid _)
  obj hc := h.obj hc
  map hc := h.map hc
  off hc := h.off hc

theorem Rep.over_hull (h : X.Rep S b F) : X.Rep S b (F.over (hull S b)) :=
  h.over (hull_domain ..) grid_subset_hull h.hull_subset

variable [T.Laws] {base : Widths}

theorem Hom.diagLift (hf : X.Hom Y b f) (hx : X.Rep S b F) (hy : Y.Rep S b G)
    (hb : Above b base) :
    F.HomOn G (fun A => f (diagLift S base A)) (grid S b) := by
  refine (grid_grid ..).homOn (fun _ => grid_diag)
    hx.act hx.linear hx.grid_subset hy.act hy.linear hy.grid_subset ?_ ?_
  · intro A h
    simpa only [← hx.obj (hb.diagLift h), ← hy.obj (hb.diagLift h), diag_diagLift h]
      using hf.on (hb.diagLift h)
  · intro A i q s h hi hq hs
    simpa only [← hx.map (hb.diagLift h) hq hs hi, ← hy.map (hb.diagLift h) hq hs hi,
      diag_diagLift h, diagLift_step h hi] using hf.natural (hb.diagLift h) hq hs

theorem Hom.extend [Pen.Laws] (hf : X.Hom Y b f) (hx : X.Rep S b F) (hy : Y.Rep S b G)
    (hb : Above b base) :
    ∃ a, F.Hom G a ∧ ∀ A ∈ grid S b, a A = f (Braid.diagLift S base A) := by
  obtain ⟨h,e⟩ := (hf.diagLift hx hy hb).extend hx.act hy.lex
    (Set.subset_inter hx.grid_subset hy.grid_subset) (by rw [hy.supp]; exact grid_cofinal _ _)
  exact ⟨_,h,fun _ ha => e ha⟩

end
end OAI.NumberTheory.BSD.RADCOM.Braid.Cable
