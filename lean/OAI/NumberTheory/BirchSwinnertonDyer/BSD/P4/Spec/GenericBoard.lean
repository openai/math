module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.GenericAlphabet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bpi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth

/-!
# The analytic Board over any site

See `Board` for the specialization over a Context.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

open P3.Spec P3.Vol Probe RAb

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} (q : B.Privacy)
  {k : Type} [RCLike k]

section
variable {X : P.RAb}

/-- External Banach gauge from `Banach`. -/
abbrev gridBan (G : Banach k X) : BanGauge (gAlphabet q) k X where
  scalar := G.scalar.ringHom
  ball r _ x := G.ball r x
  restrict a := (G.ball _).res a
  local_ _ _ _ _ h he :=
    (G.ball _).of_loc (((mem_top _).mp h).mono fun a ha => he _ a ha)
  zero r _ := (G.ball r).zero
  nonpos {r} {U} x hr := by
    rw [G.ball_nonpos hr]; exact id
  neg := G.neg_mem
  add := G.add_mem
  scale c := G.scalar_mem c
  closed _ _ _ := ⟨fun h _ h' => G.mono_mem h'.le h, G.rightCont.mem⟩
  exhaust x := loc_sieve (P := P) _ ((G.loc x).mono fun _ ⟨r, _, h⟩ => ⟨r, h⟩)
  complete x := G.complete x

variable (G : BanGauge (gAlphabet q) k X)

abbrev translate (r : ℝ) : X.Part where
  has := G.ball r
  zero := G.zero _ _
  res a := G.restrict a
  of_loc h := by
    obtain ⟨s, hs, e⟩ := loc_sieve _ h
    exact G.local_ _ _ s hs e

theorem translate_nonpos {r : ℝ} (hr : r ≤ 0) :
    translate q G r = ⊥ :=
  le_bot_iff.mp fun _ x => G.nonpos x hr

theorem translate_inter (r : ℝ) :
    (⨅ s, ⨅ (_ : r < s), translate q G s) = translate q G r := by
  ext U x
  simp only [Part.iInf_apply]
  exact (G.closed r x).symm

/-- All Banach gauges of the spec are realized. -/
def fromGrid : Banach k X where
  scalar := Scalars.ofRingHom G.scalar
  ball := translate q G
  ball_nonpos := translate_nonpos _ _
  neg_ball r := by
    ext U x
    exact ⟨fun h => neg_neg (x : Sec (gAlphabet q) X U) ▸ G.neg h, G.neg⟩
  add_ball hr hs := Part.add_le_iff.mpr fun _ _ _ => G.add hr hs
  sep := (translate_inter _ _ 0).trans (translate_nonpos _ _ le_rfl)
  exhaust := by
    refine top_unique fun U x _ => (Part.iSup_apply ..).mpr ?_
    obtain ⟨s, hs, he⟩ := G.exhaust x
    exact ((mem_top _).mp hs).mono fun a ha => he _ a ha
  complete _ x := G.complete x
  rightCont := translate_inter _ _
  scalar_ball a _ := fun _ _ => G.scale a

end

def gridBanEquiv :
    Ban k P ≃ Σ X : (gPlaza P).Δ, BanGauge (gAlphabet q) k X where
  toFun X := ⟨X.obj, gridBan q X.gauge⟩
  invFun x := ⟨x.1, fromGrid q x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mapCost_gridBan {X Y : Ban k P} (f : X ⟶ Y) (t : ℝ) :
    mapCost (gridBan q X.gauge) (gridBan q Y.gauge) f.hom t = ocost f t := by
  rw [Ban.ocost_preimage]
  unfold h
  simp only [Part.cost_preimage]
  rfl

variable (k) in
abbrev gBoard : Board (gAlphabet q) k where
  C := Ban k P
  draw := Ban.forget _ _
  gauge X := gridBan q X.gauge
  draw_scalar X c := Category.id_comp (X.scalar c)
  lift _ _ f hf := ⟨⟨f, hf⟩, rfl⟩
  display := (gridBanEquiv q).bijective
  cost := ocost
  cost_eq f t := (mapCost_gridBan q f t).symm
  converges _ _ := tendsto_id'.symm.trans tendsto_iff_ocost
  rank := Ban.rank
  rank_eq _ := by simp only [Ban.ocost_preimage]; rfl
  basket := Ban.bpi
  proj := Ban.bπ
  separates _ _ _ _ h := Subtype.ext (funext h)
  ball_basket X r _ x := Ban.bpi_ball X r x
  pack X r _ x h :=
    ⟨Bounded.sectionMk (fun i => (X i).gauge.toBalls) x
      (Bounded.mem_part _ (r := r) h), fun _ => rfl⟩

abbrev gChamber : Chamber (gAlphabet q) where
  R := gBoard q ℝ
  Z := gBoard q ℂ
  cplx := Ban.complexify _
  linear f r := Ban.smul_complex r f
  ofRe := {
    app X := (Ban.ofRe X).hom
    naturality _ _ f := congrArg Ban.Hom.hom (Ban.ofRe_complex f).symm
  }
  ofIm := {
    app X := (Ban.ofIm X).hom
    naturality _ _ f := congrArg Ban.Hom.hom (Ban.ofIm_complex f).symm
  }
  re := {
    app X := (Ban.re X).hom
    naturality _ _ _ := rfl
  }
  im := {
    app X := (Ban.im X).hom
    naturality _ _ _ := rfl
  }
  re_re _ := rfl
  re_im _ := rfl
  im_re _ := rfl
  im_im _ := rfl
  total X := congrArg Ban.Hom.hom (Ban.complex_total X)
  scalar_re _ _ := rfl
  scalar_im _ _ := rfl
  ball X _ _ _ := Ban.cBall_mem X

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι : Type*} {u v : ι → ℝ}

theorem polyOver_iff : PolyOver u v ↔ Poly u v := by
  constructor
  · rintro ⟨n, h⟩
    exact ⟨(2 + Growth.id)^n, fun i => by simpa [abs_nonneg] using h i⟩
  · rintro ⟨P, h⟩
    obtain ⟨n, hn⟩ := P.power
    exact ⟨n, fun i => (h i).trans (hn _ (abs_nonneg _))⟩

theorem slowOver_iff : SlowOver u v ↔ Moderate u v := polyOver_iff

theorem gWeigh_iff {X Y : ι → Ban k P} {f : ∀ i, X i ⟶ Y i} :
    (gBoard q k).Weigh u v f ↔ Weight u v f := by
  rw [weight_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨(2 + Growth.id)^n, fun i r hr => ?_⟩
    have hh : 0 ≤ |u i| + r := by positivity
    simpa [hh] using h i r hr
  · rintro ⟨P, h⟩
    obtain ⟨n, hn⟩ := P.power
    exact ⟨n, fun i r hr =>
      (ocost_mono _ (by gcongr; exact hn _ (by positivity))).trans (h i r hr)⟩

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
