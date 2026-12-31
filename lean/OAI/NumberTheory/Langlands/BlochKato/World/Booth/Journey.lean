module

public import OAI.NumberTheory.Langlands.BlochKato.World.SkyLift
public import OAI.NumberTheory.Langlands.BlochKato.World.Data.AxLabel

/-!
# Solid-capped trajectory at one pole, carrying an arithmetic label
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

variable (b : W.Booth T) (i : Bool) (p : T.Bad)

local notation "J" => Chart (C.G k) Early
local notation "L" => Arith.Place.Lat (W.locality p.val) W.mega.hub

structure Journey (u : Set Wire) (d : ℝ) (M : b.F.Model)
    (v : J → Cut W.fresh.space) (y : L) : Prop
    extends b.FilmPath i u d (T.solid p.val d) M v where
  label {P : Pack} {H : ℝ} :
    Sky u d (P.chart : J) → d ≤ H → H < P.size →
    b.AxLabel p.val P H (W.high (v P.chart)) y ∧ rk y = (W.high (v P.chart)).rk

def Visits [LMS.CompletionTheory.{0}] (M : b.F.Model) (z : W.Sea p.val) : Prop :=
  ∃ u d v y, b.Journey i p u d M v y ∧ Arith.Place.Lat.pt (A := W.mega.hubRow) y = z.pt

omit [HaveMarker] in
theorem far_solid (t : ℝ) :
    t • T.far i p = T.axis i (T.solid p.val (t * logPrime p.val)) := by
  simp [T.far_eq, ← map_smul, T.solid_def, (logPrime_pos p.val).ne']

namespace Journey

variable {b i p} {u : Set Wire} {d : ℝ} {M N : b.F.Model}
  {v w : Chart (C.G k) Early → Cut W.fresh.space}
  {y z : Arith.Place.Lat (W.locality p.val) W.mega.hub} (f : b.Journey i p u d M v y)
include f

theorem cube : Cube i p (d / logPrime p.val) M := by
  rw [Cube, far_solid, div_mul_cancel₀ _ (logPrime_pos p.val).ne']
  exact f.glass

theorem extend [W.slots.DivisorAlgebra] {u' d'}
    (h : u ⊆ u') (l : d ≤ d') (near : Local u') :
    b.Journey i p u' d' M v y where
  toFilmPath := f.toFilmPath.extend h l ((T.solid p.val).monotone l) near (by simp)
  label x h' := f.label (FilmPath.restrict h l x) (l.trans h')

theorem range : y.Between 0 d := by
  obtain ⟨P,x⟩ := exists_zenith (C := C) (k := k) f.near d
  exact (f.label x le_rfl (sky_pack_iff.mp x).2).1.range

variable [b.F.Sound] [AxisAPI]

theorem rank : rk y = -M.charges i := by
  obtain ⟨P,x⟩ := exists_zenith (C := C) (k := k) f.near d
  rw [(f.label x le_rfl (sky_pack_iff.mp x).2).2, f.high_rank x]

variable (g : b.Journey i p u d N w z) (l : b.ShadowLaw)
include g l

theorem inf : b.Journey i p u d (M ⊓ N) (v ⊔ w) (y ⊔ z) where
  toFilmPath := f.toFilmPath.inf g.toFilmPath
  label x h t := by
    obtain ⟨a,e⟩ := f.label x h t
    obtain ⟨c,j⟩ := g.label x h t
    rw [Pi.sup_apply, high_sup]
    exact ⟨a.sup c, (a.reads.tight l c.reads e j t).2⟩

theorem sup : b.Journey i p u d (M ⊔ N) (v ⊓ w) (y ⊓ z) where
  toFilmPath := f.toFilmPath.sup g.toFilmPath
  label x h t := by
    obtain ⟨a,e⟩ := f.label x h t
    obtain ⟨c,j⟩ := g.label x h t
    rw [Pi.inf_apply, high_inf]
    exact ⟨a.inf c (f.high_in x) (g.high_in x), (a.reads.tight l c.reads e j t).1⟩

end Journey

namespace Visits

variable [LMS.CompletionTheory.{0}]
  {b i p} {M N : b.F.Model} {y z : W.Sea p.val}
  (f : b.Visits i p M y)
include f

theorem cube : ∃ t, Cube i p t M := by
  obtain ⟨_,_,_,_,h,_⟩ := f
  exact ⟨_, h.cube⟩

variable [b.F.Sound] [AxisAPI]

theorem label : rk y = -M.charges i := by
  obtain ⟨_,_,_,_,h,e⟩ := f
  rw [← Mega.Cell.rk_pt, ← e, Arith.Place.Lat.rank_pt]
  simp [h.rank]

variable [W.slots.DivisorAlgebra]

theorem pair (l : b.ShadowLaw) (g : b.Visits i p N z) :
    b.Visits i p (M ⊓ N) (y ⊔ z) ∧ b.Visits i p (M ⊔ N) (y ⊓ z) := by
  obtain ⟨_,d,_,_,h,e⟩ := f
  obtain ⟨_,d',_,_,j,k⟩ := g
  have n := h.near.union j.near
  have F := h.extend Set.subset_union_left (le_max_left d d') n
  have G := j.extend Set.subset_union_right (le_max_right d d') n
  refine ⟨⟨_, _, _, _, F.inf G l, ?_⟩, _, _, _, _, F.sup G l, ?_⟩
  · rw [Arith.Place.Lat.pt_sup, e, k, Mega.Cell.pt_sup]
  · rw [Arith.Place.Lat.pt_inf, e, k, Mega.Cell.pt_inf]

end Visits
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
