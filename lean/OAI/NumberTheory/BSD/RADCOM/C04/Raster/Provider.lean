module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Signature
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Sandwich
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Costs
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Weak
import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Triangle
import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Chart
import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Fees
import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Separation

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First

variable [GeometryAPI] [LocalAPI] [ProjectionAPI] [AngleAPI.{1,0}]

namespace Study
variable (s : Study) {t : Tariff s.E} {C : ℝ}
variable (ht : Covers C t) (hc : ∀ n, (s.T n).Price C)
include ht hc

theorem here {x} (hx : s.p.Live s.E x) :
    s.D.Here s.p s.X.cost s.X.delta s.Z t x where
  ua hv := by
    obtain ⟨h, j, hf⟩ := s.focus hx hv
    exact {
      path _ c := fun hp hw => hf.path hw c hp
      bare_join k := fun hw => h.bare_join hw k
      bare_rank := h.bare_rank
      bare_mono := h.bare_mono
      cone_join _ := hf.cone_join
      cone_mono := hf.cone_mono
      cost := hf.costs ht hc
      loc v hp := hf.unaryLocal hp v
    }
  tagged_bare _ c := fun hw =>
    s.swatchC_tagged hx.index hw Query.test_empty one_pos c
  tagged_cone _ c := fun hv hw hp hb =>
    s.swatchC_tagged hx.index hw (Query.inks_column hv hp).test hb c
  profile_bare hw _ := by
    obtain ⟨h⟩ := s.hatch_nonempty hx
    exact h.profile_bare hw
  profile_cone hv hw hp hb _ := by
    obtain ⟨_, _, hf⟩ := s.focus hx hv
    exact hf.profile_cone hw hp hb
  pair {i j} _ c := by
    intro P Q B n hd hi hj hij hw hp hq hn
    obtain ⟨h, hr, _⟩ := s.hatch_diag hx hd
    exact h.pair_path (i := ⟨i, Finset.mem_range.mp hi⟩) (j := ⟨j, Finset.mem_range.mp hj⟩)
      hw c hr (fun e => hij (congrArg Fin.val e)) hp hq hn
  triangle := s.triangle hx
  local_wall v := fun hv hp hm hP hb hr ht' ha =>
    s.wall hx hp v hm hb hr ht' hv hP ha.le

theorem diagram_valid : s.D.Valid s.p s.X.cost s.X.delta s.Z t where
  stem_zero := s.stem_zero
  stem_tagged := s.stem_tagged
  stem_sup := s.stem_sup
  stem_cost := s.stem_cost
  stem_len := s.stem_len
  here := s.here ht hc
  bare_le hx hy h _ := s.swatch_le hx.index hy.index h _ _ _
  cone_le hx hy h _ _ _ _ := s.swatch_le hx.index hy.index h _ _ _

end Study

public theorem firstDiagramThm [SandwichThm] [CostsAPI] :
    FirstDiagramThm where
  success hC := by
    choose t ht using fun E => CostsAPI.tariff E hC
    refine ⟨t, fun E => (ht E).valid, fun s hc => ⟨s.source, s.initial, ?_⟩⟩
    intro Ω U k n hk hl X
    obtain ⟨plans, geo⟩ := SandwichThm.spec s.E _ _ s.p.gpos s.p.Rpos
    let u : Study := ⟨s, Ω, U, k, n, hk, hl, X, plans, geo⟩
    exact ⟨u.D, u.diagram_valid (ht u.E) hc⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
