module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Travel
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato.LocalVibrato

/-!
# Hit test at a translated read
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Music
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  (m : Music s)

open _root_.NumberField Real

variable {L : GField}

private lemma lens_ge {q : ℕ} [Fact q.Prime] (v : FinPlace L)
    {a : L} (z : Intpt) (eq : L.emb a = z)
    {n i : ℕ} {u : ℝ} (h : v.toPlace.abv (a + n - i) ≤ exp (-u * log q)) (d) :
    ((Spot.cell (p:=q) L v).lens d).ge (z + n - i) u := by
  intro f hf
  rw [← Spot.mem_cell.mp hf, f.abv_loc, map_sub,map_add,map_natCast,map_natCast,eq] at h
  simpa using h

private lemma dist_y (σ : L.G) (v : FinPlace L) (a : L) (n i : ℕ) :
    (σ⁻¹ • v).toPlace.abv (a + n - i) = v.toPlace.abv (σ a + n - i) := by
  change (σ⁻¹ • v.toPlace).abv _ = _
  rw [Place.abv_smul, map_sub,map_add,map_natCast,map_natCast]
  rfl

/-- At a hit, Taylor applies through x-depth x (and accordingly in y). -/
lemma at_hit {e} (he : s.zone e) {σ : L.G} (hue : e.MonoHue L σ)
    (a : 𝓞 L) (T : Tile)
    {n i : ℕ} (v : FinPlace L) {u : ℝ} (hu : 0 ≤ u)
    (hit : v.toPlace.abv (σ a + n - i) ≤ exp (-u * log v.p.val))
    {x : ℝ} (hx : 0 ≤ x) (bx : x ≤ T.w/2*u) (by_ : s.duration x ≤ T.w/2*u)
    {c b : ℝ} (pay : m.Pays (sample T i) c) (fee : m.Pays (travel T σ a n) b)
    (d : Paint K) (z : Sec F (s.edge e) d)
    (zero : m.paid _ _ pay z = 0) :
    (F.cut (s.edge e) (mark s.x (stud K v x)) _).f (m.paid _ _ fee z).val = 0 := by
  let q := v.p.val
  have : Fact q.Prime := ⟨v.p.property⟩
  have over : v.restrict (algebraMap ℚ L) = rat q :=
    FinPlace.p_injective (by erw [FinPlace.p_restrict,rat,FinPlace.p_ratEquiv_symm]; rfl)
  let U := Spot.cell (p:=q) L v
  let V := Spot.cell (p:=q) L (σ⁻¹ • v)
  rw [show mark s.x (stud K v x) = U.stepper (tack K s.x) x by
    rw [Spot.stepper_apply,Spot.tick_apply,Spot.pin_cell L v over]; rfl]
  let k := insert (U.stepper (tack K s.x) x) (s.edge e)
  have cv : F.Covers (s.edge e) k := F.covers_subset (Set.subset_insert ..)
  have gx : F.Guard k (U.stepper (tack K s.x) x) :=
    F.guard_mem (Set.mem_insert ..) (map_nonneg _ hx)
  have gy : F.Guard k (V.stepper (tack K s.y) (s.duration x)) := by
    rw [Scene.duration,Scene.fee,← mul_add]
    dsimp only [k]
    rw [Scene.edge,Set.pair_comm]
    exact s.vibrato.cell_flip q s.ne he hue v over hx
  have vw : View s k U V := ⟨⟨_,hx,gx⟩,⟨_,s.duration_nn hx,gy⟩⟩
  have e' :
      m.readAt vw d (travel T σ a n) * m.readAt vw d (sample T i) =
        m.readAt vw d (travel T σ a n) := by
    apply m.taylor_pair vw _ hx (s.duration_nn hx) gx gy hu
    · exact lens_ge v _ rfl hit _
    · exact lens_ge (σ⁻¹ • v) (ypt a) (a := a) rfl ((dist_y σ v a n i).le.trans hit) _
    · rwa [show T.w - T.w/2 = T.w/2 by ring]
    · rwa [show T.w - T.w/2 = T.w/2 by ring]
    · linarith only [T.pos]
  have van := (m.paid_zero cv vw d pay z).mp (by rw [zero,map_zero])
  exact congrArg Subtype.val ((m.paid_zero cv vw d fee z).mpr (by
    rw [←e',Module.End.mul_apply,van,map_zero]))

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
