module

public import OAI.NumberTheory.Langlands.BlochKato.World.Stage
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow.Mix
public import OAI.NumberTheory.Langlands.BlochKato.World.Data.ShadowLaw
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow.ShadowCost

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Glow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Lamp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.WindowPays
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMore

/-!
# D5 comparison law for arithmetic booth data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

open Spines Spines.Shadow
open scoped Pointwise

attribute [local instance] World.good
variable {W} {T : Surface (C.G k)} {d : W.Data T} {p : Nat.Primes} {P : Pack}

lemma Data.flat_axis (d : W.Data T) (x) (P : Pack) :
    (W.stage.gauge 0).Flat (d.ambient.axis x P.chart) := by
  rw [show d.ambient.axis x P.chart = _ from d.extends_axis x P.chart]
  obtain ⟨_,_,f,eq⟩ := (d.spines.axis x P.chart).exists_place
  rw [eq,Cut.map_place,RawPP.Height.Flat,RawPP.Height.cut_place]
  exact (W.fresh_mem _).mp (W.fresh.emb_mem f)

lemma reward (weight : (W.portPlace p).weight = 1) (H) :
    Reward W.stage (W.mega.window (W.spec p) 0 H) := by
  intro X U hx
  have h := RawPP.Height.Pays.pay_cut (W.full.realizes.window_pay (W.spec p) 0 H) X U
  rw [show (W.stage.gauge 0).cut X = 0 from hx,zero_add,Fintype.sum_unique,weight,one_mul] at h
  exact (add_le_add_left (le_self_add) _).trans h

variable [LengthComplete B.R.G]

open _root_.Filter

lemma Data.trip (a : W.Aligned) (ds : d.Shows) (g : W.GlassCover p)
    (mix : Mix W.mega (W.spec p)) {A : Cut W.mega.space} (apart : Apart A P.wire)
    {t H} (pos : 0 ≤ t) (hw : t ≤ P.size) (ht : t ≤ H) :
    ∀ᶠ u in rightProbe,
      depths W.mega (W.spec p) H A t ⊗ᵤ
        (W.mega.window (W.spec p) 0 H).cut (probe W.stage P u) ≤
        (W.mega.window (W.spec p) 0 H).cut (A ⊗ᵤ d.ambient.solid p t P.chart) := by
  rcases pos.eq_or_lt with rfl | hp
  · unfold depths
    rw [Mega.floor_lower _ _ ht]
    exact Eventually.of_forall fun _ => by rw [Cut.bot_tensor]; exact bot_le
  filter_upwards [a.aperture g P hp hw] with u see
  have sc := d.stagePayload.toScene
  have ap := (apart_singleton.mpr apart).of_support (.singleton _) (probe_supp sc P u)
  have bp := probe_bare sc P u
  have ay := (apart_singleton.mpr apart).of_support (.singleton _)
    ((d.ambient.solid p t).supports P.chart)
  have by' := (W.stage.slots.bare_obj _).has ((d.ambient.solid p t).has P.chart)
  rw [mix.floor_tensor t ap bp,depths,Mega.floor_le_cut_iff _ _ pos ht,
    mix.rect t ap bp,mix.rect t ay by',ds _ _ _ pos hw]
  exact Cut.tensor_mono le_rfl (see 0 t pos (by simp))

theorem Data.comparison [ColumnLaw] (a : W.Aligned) (ds : d.Shows)
    (g : ∀ p, W.GlassCover p)
    (mix : ∀ p, Mix W.mega (W.spec p))
    (weight : ∀ p, (W.portPlace p).weight = 1)
    (cover : ∀ (P : Pack) (A), Apart A P.wire → Cover W.stage P A) :
    d.ShadowLaw := by
  intro p P H pos lt A flat apart
  let w := W.mega.window (W.spec p) 0 H
  have scale : w.scale = H := by
    change max (H - 0) 0 = _
    rw [sub_zero,max_eq_left pos]
  have sc := d.stagePayload.toScene
  apply Engine.bounds (l := rightProbe)
  exact {
    apart := apart
    neBot := inferInstance
    thin := rightProbe_le
    pos := ((tiny_rank sc P).filter_mono rightProbe_le).mono fun t e => e ▸ t.mass_pos
    depth_le _ _ := W.mega.floor_le_cut ..
    depth_eq := by rw [scale,W.mega.floor_upper]
    flat := fun {t} _ _ => flat.tensor (d.flat_axis _ P)
    exact := fun hx hy => ⟨hx.sup hy,hx.inf hy,
        (W.full.realizes.window_flatExact (W.spec p) 0 H).cut_inf hx hy⟩
    mix := fun safe u => (mix p).rank apart (probe_bare sc P u) (probe_supp sc P u) safe
    mixed_sup := fun h k u => (mix p).join apart (probe_bare sc P u) (probe_supp sc P u) h k
    rect := fun h u =>
      ((mix p).rect H ((apart_singleton.mpr h).of_support (.singleton _) (probe_supp sc P u))
        (probe_bare sc P u)).ge
    aperture := fun h k => Data.trip a ds (g p) (mix p) apart h
      (k.trans (scale.le.trans lt.le)) (k.trans scale.le)
    cap := fun hx hle _ hε =>
      (cap_active (D := d.ambient.solid p w.scale) (reward (weight p) H) (cover P A apart)
        flat apart sc (d.active _) (by rw [scale,d.ambient.deg_solid p pos]; exact lt)
        hx hle hε).filter_mono rightProbe_le
  }

end OAI.NumberTheory.Langlands.BlochKato.World
