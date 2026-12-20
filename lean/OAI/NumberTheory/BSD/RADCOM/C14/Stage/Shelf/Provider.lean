module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf.Cost
public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf.Transfer
import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Layer

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
open Sheet OAI.NumberTheory.ShaFiniteness Mix Translation Terrain OAI.NumberTheory.HeckeWeil.AR
open Finset (univ)

section
variable {W : Coh} {p : Param} {Λ R : Type} [AddCommGroup Λ]
         [W.Core]
         {H J : Hz W p Λ} {K : R → W.G.Back.Cut}
         {S : W.G.Back.Ob} (atSite : R → Sites p Λ) (e : ℝ)

open Ob Cut

/-- Transfer layer lengths via rectangle identity, allowing auxiliary factor. -/
theorem layer_transfer (h : H.Good) (j : J.Good) (k : ∀ r, K r ≤ S.full) (t u)
    {B : W.G.Back.Ob} {f : W.G.Back.Arr}
    (onf : f :ₒ (W.H H.E * B) ⟶ W.H J.E) (iso : f.Iso)
    (eq : ∀ r x, f.map (H.rect (t + atSite r) x * B.full) = J.rect (u + atSite r) x) :
    len (layer J K atSite u e) = len (layer H K atSite t e) * B.rk := by
  have gen r x :
      (S.id * f).map (K r * H.rect (t + atSite r) x * B.full) =
        K r * J.rect (u + atSite r) x := by
    rw [mul_assoc, Arr.map_id_mul (k r), eq]
    rw [onf.src]
    exact mul_le_full (h.le _ _) le_rfl
  have lyr := ((layer_spans h k atSite t e).mul B.full).map (S.id * f)
  have lyr' := layer_spans j k atSite u e
  have cmp : layer J K atSite u e =
      (S.id * f).map (layer H K atSite t e * B.full) :=
    eq_of_forall_ge_iff fun _ => by rw [lyr'.le_iff, lyr.le_iff]; simp only [gen]
  have le := layer_le h k atSite t e
  rw [cmp, (S.iso_id.mul iso).mono.len_map, len_mul le le_rfl, len_full]
  rw [Arr.src_mul, src_id, onf.src, ← mul_assoc]
  exact mul_le_full le le_rfl

end

open Coh
section
variable {W : Coh} [W.Coords] [BackAPI] {p : Param} {E : Curve}
  {L : Lodge W (Labels E p)} {pr : Nat.Primes}

theorem pure_same [JetShortenAPI] (lg : L.Good (W.place pr))
    (t : Fin p.d → ℝ) (u e) :
    let H := pure W p E t (A p)
    len (layer H L.K (E.stageSites p) u e) =
      len (layer H L.K (E.stageSites p) 0 e) := by
  dsimp only
  have h := pure_good W p E t (A_pos p)
  obtain ⟨f, onf, iso, eq⟩ := pure_shift W p E t (.natCast _) (A_pos p) u
  have tr := layer_transfer (E.stageSites p) e h h (K_le lg) 0 u (B := 1)
    (by rw [mul_one]; exact onf) iso (fun r x => by
      rw [Ob.full_one, mul_one, zero_add]; exact eq ..)
  rwa [Ob.rk_one, mul_one] at tr

theorem pure_rank [JetLaw] [Affordable.API] (lg : L.Good (W.place pr))
    (t : Fin p.d → ℝ) (hn : Noon E p L) :
    let H := pure W p E t (A p)
    len (layer H L.K (E.stageSites p) 0 (gate p)) ≤
      W.r (L.pkt * L.sep * H.E) * (L.theta + 1 / p.L ^ 5) := by
  have h := pure_good W p E t (A_pos p)
  obtain ⟨Y, len, bound⟩ := pure_lit t hn lg ⟨le_rfl, by linarith only [A_pos p]⟩
  refine le_trans (len_mono ((layer_spans h (K_le lg) _ _ _).le ?_)) len
  intro r x _ hx
  rw [zero_add]
  exact (bound r x hx).2

theorem site [JetLaw] [BackLocal] [Affordable.API] [JetShortenAPI]
    (hp : E.Good pr) (hn : Noon E p L)
    {J : Hz W p E.dyadic} {B f} {t}
    (hz : L.Z = sectors p E J) (j : J.Good)
    (r : ∀ r, W.Regular J.E ((sectors p E J).part r))
    (d : Transport (pure W p E t (A p)) J B f) :
    L.Good (W.place pr) ∧ Site L J (E.stageSites p) := by
  have h := pure_good W p E t (A_pos p)
  obtain ⟨ev, here⟩ := pure_sectors W p E t hp
  have actual_even := d.even ev j r
  have lg := hn.good (W.place pr) (hz.symm ▸ actual_even)
    (hz.symm ▸ d.here ev here actual_even)
  have tr u e := layer_transfer (E.stageSites p) e h j (K_le lg) u u
    d.on_back d.back_iso (fun _ _ => d.rect ..)
  have eq : J.E = L.Z.E := by rw [hz]; rfl
  refine ⟨lg, j, eq, fun _ => by rw [hz]; rfl, fun u e => ?_, ?_⟩
  · rw [tr, pure_same lg, tr]
  rw [tr, rk_H, Lodge.U, ← eq, W.r_mul, d.rank, ← mul_assoc, mul_right_comm _ (W.r B) (_ + _),
      ← W.r_mul]
  exact mul_le_mul_of_nonneg_right (pure_rank lg t hn) (W.r_nonneg B)

end

public theorem supply
    [BackAPI] [Mix.PacketAPI] [Mix.MarkerAPI] [Mix.DisplaceAPI]
    [JetLaw] [BackLocal] [Affordable.API] [JetShortenAPI] : Shelf where
  secure M _ _ _ sat p k hk t pr hp L hz hn := by
    obtain ⟨_, _, d⟩ := exists_transport M p sat hk t
    rw [← actual_sectors M p hk] at hz
    obtain ⟨lg, s⟩ := site hp hn hz (actual_good M p hk t) (actual_regular M p hk t) d
    exact ⟨lg, s, budget M hk hn lg⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
