module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Model
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.NameInvariance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Octave

/-!
# Spectral assembly theorem
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

namespace Data.Name

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Nontrivial N] (d : Data p N L) [Law d]

private def model : Model d where
  A := d.Name
  bit := flag
  cuts _ _ := cuts
  rel := Rel
  map := map
  val := val

private theorem model_good : (model d).Good where
  norm_one_le := one_le
  normOne := normOne
  spectral := spectral
  bit_empty := flag_empty _
  bit_univ := flag_univ _
  bit_compl := flag_compl
  bit_inter := flag_inter
  proj_smul := project_smul
  norm_proj_le a c X :=
    le_of_exp (norm_nonneg X) (fun _ g => project_grade a c g)
  glue := glue
  half_iff := half_iff
  copy := copy
  copied h k _ _ _ hb := copied h k hb
  rel_bit := rel_flag
  rel_scalar _ _ := rel_scalar
  rel_add := Rel.add
  rel_mul := Rel.mul
  rel_proj a c h := rel_project a c h
  rel_symm := Rel.symm
  secant h a _ _ _ _ le g := secant h a le g
  val_add := val_add
  val_mul := val_mul
  val_sc := val_sc
  grade_val hx _ := (grade_val hx).trans (and_iff_right hx)
  val_bit := val_bit
  rel_val := rel_val
  map_refl := map_refl
  map_trans := map_trans
  map_val h _ _ hx := map_val h hx
  map_bit h _ _ he := map_flag h he
  map_cuts := map_project
  norm_map_le := norm_map_le
  norm_map_free := norm_map_free
  represent X := by
    obtain ⟨u,k,x,h⟩ := realize X
    exact ⟨u,k,x,h.live,h.map_eq⟩
  on_val := on_val
  on_right := on_right
  on_left := on_left
  on_band := on_band
  read_iff := read_iff
  upgrade _ _ _ hc h _ g r _ hk := upgrade hc h g r hk
  rename_rep hv hx he _ hf hr := invariance hv hx he hf hr
  total := by
    intro w a c s x hc hx t
    -- Using compactVert for the name with itself
    -- gives projected related to itself, hence Bound.
    obtain ⟨_,k,_,h⟩ := realize (d := d) x
    have b := (rel_compactVert k h h a hc).bound
    change project a c x = x at hx
    rw [hx] at b
    exact b.rel t
  unique := Rel.unique
  trans h k := by
    obtain ⟨_,c,_,hx,hy⟩ := h
    exact ⟨_,c,_,hx,Rel.transfer k hy⟩
  map k h := by
    obtain ⟨_,c,_,hx,hy⟩ :=
      free_get ((Rel.eventually h).filter_mono (generic_le k))
    exact ⟨_,c,_,hx.image k c.le,hy.image k c.le⟩
  common hs ht a _ hc :=
    rel_compactVert (BaseLaw.cost_refl) (rep_val hs) (rep_val ht) a hc

end Data.Name

/-- Spectral assembly over any raw valuation world satisfying the input laws. -/
public theorem theorem_assembly : Theorem := by
  constructor
  intro p hp N L hN d hd
  exact ⟨_, Data.Name.model_good d⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
