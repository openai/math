module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Rim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.HighTide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Plate.Front
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Reef
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Estimate on patches
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

open Border

abbrev circle : Set c.T.Z := (fun g => (1,g)) '' (c.d.good : Set c.T.K)

lemma compact : IsCompact c.circle :=
  c.d.good_closed.isCompact.image (continuous_const.prodMk continuous_id)

variable {c} {I : Type} {U : UFrame I} {r : I → c.Ribbon}

lemma shadow (hf : Focus U r)
    {S : Set c.T.Z} (ho : IsOpen S) (hi : c.circle ⊆ S) :
    ∀ᶠ i in U.f, ∀ z ∈ (r i).b.cell, z ∈ S := by
  have h : ({1} : Set c.T.Z) ×ˢ c.circle ⊆ (fun p => p.1*p.2) ⁻¹' S := by
    rintro ⟨_,v⟩ ⟨rfl,hv⟩
    change 1*v ∈ S
    exact (one_mul v).symm ▸ hi hv
  obtain ⟨A,B,ha,_,ha',hb',hs⟩ := generalized_tube_lemma
    isCompact_singleton c.compact (ho.preimage (continuous_fst.mul continuous_snd)) h
  filter_upwards [hf.near (ha.mem_nhds (ha' rfl))] with i he z hz
  obtain ⟨u,hu,g,hg,rfl⟩ := he z hz
  exact hs (show (u,(1,g)) ∈ A ×ˢ B from ⟨hu,hb' ⟨g,hg,rfl⟩⟩)

variable {x : c.S.pred (bip X Y)} {u : c.Loop (c.G X) (c.G Y)}

def notch (c : Trio) {X Y : c.B.R.N} (f : Mor (c.G X) (c.G Y)) :
    Mor (c.G (bip X Y)) (c.G Y) :=
  c.G.map bip.snd - (c.G.map bip.fst ≫ₐ f)

lemma Tracks.kill (h : c.Tracks x u) (z) {t} (ht : 0 < t) :
    c.post (c.notch (u z)) (c.sp z ht x) = ⊥ := by
  rw [post,notch,(c.EV t).map_sub,(c.EV t).map_seq,h.sp, AF.graphSb_as_ker,
    ← Mor.ker_neg,neg_sub]
  exact Mor.push_ker _

lemma Tracks.rock (h : c.Tracks x u) {n} (hx : (c.rung n).mem x) (g : c.spin) :
    ∃ y, rk x = rk y ∧ c.Tracks y (fun z => u (c.D.rot g z)) ∧
      (c.circle ∩ c.zone n g).Nonempty ∧
      ∀ z ∈ c.circle ∩ c.zone n g, c.lvl.D.action.act z x = y := by
  obtain ⟨g,hg,rfl⟩ := c.v.lifts g
  refine ⟨_, ?_, h.turn hg, ⟨_,⟨_, c.d.good.inv_mem hg,rfl⟩,map_inv _ _⟩, ?_⟩
  · exact ((c.T.D.action.act _).rk_app x).symm
  rintro _ ⟨⟨i,hi,rfl⟩,he⟩
  have rung : i*g ∈ c.d.rung n := by
    refine ⟨c.d.good.mul_mem hi hg, ?_⟩
    change c.d.chip n (i*g) = 1
    rw [map_mul,show c.d.chip n i = (c.d.chip n g)⁻¹ from he,inv_mul_cancel]
  change c.T.D.action.act (1,i) x = _
  rw [show ((1,i) : c.T.Z) = (1,i*g)*(1,g⁻¹) by simp]
  rw [c.T.D.action.act_mul_app,c.T.mem_atLevel.mp hx _ rung]

lemma Tracks.glint [HavePrior] [WindowCore] (h : c.Tracks x u) {n} (hx : (c.rung n).mem x)
    (hf : Focus U r) (g : c.spin) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ i in U.f,
      let P := (r i).patch n g a
      ∀ V, c.A.W.rank V = (r i).b.mass⁻¹ →
        ∀ z {t} (ht : 0 < t), rk (c.post (P.slot V ◁ₐ c.notch (u (c.D.rot g z)))
          (P.front V z ht x)) ≤ ε * t * a := by
  obtain ⟨y,eq,track,ne,act⟩ := h.rock hx g
  obtain ⟨S,o,s,d,hd,fee⟩ := c.neighborhood_fee x y _
    (c.compact.inter_right (c.closed_zone n g)) ne act (ε/2) (half_pos he)
  have incl : c.circle ⊆ S ∪ (c.zone n g)ᶜ :=
    fun z hz => or_iff_not_imp_right.mpr fun e => s ⟨hz,not_not.mp e⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)]
    with a (ha : 0 < a) (had : a ≤ d)
  filter_upwards [shadow hf (o.union (c.closed_zone n g).isOpen_compl) incl] with i hi
  intro P V hv z t ht
  refine (P.front_miss V z ht x y track.cover _ (track.kill z ht)).trans ?_
  have loc : Function.support P.f ⊆ S := by
    intro z hz
    obtain ⟨inCell, inZone⟩ := (r i).support n g a z hz
    exact (hi z inCell).resolve_right (not_not.mpr inZone)
  have lesser : P.f ≤ (r i).b.layer a := (r i).lesser n g a
  have cap (z) : P.f z ≤ d := (lesser z).trans (le_trans (by
    by_cases e : z ∈ (r i).b.cell
    · rw [(r i).b.inside ha.le e]
    rw [(r i).b.outside e]; exact ha.le) had)
  have bill : c.fee P.size P.f x y ≤ ((r i).b.layer a).mass * (ε/2) :=
    (fee le_rfl loc cap).trans
      (mul_le_mul_of_nonneg_right (Profile.mass_le_mass lesser) (half_pos he).le)
  rw [(r i).b.layer_mass,max_eq_right ha.le] at bill
  rw [hv,Plate.jet,c.tight_bill rfl eq, ← div_eq_mul_inv, div_le_iff₀ (r i).b.mass_pos]
  calc
    _ ≤ t * (2 * (a * (r i).b.mass * (ε/2))) := by gcongr
    _ = _ := by ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
