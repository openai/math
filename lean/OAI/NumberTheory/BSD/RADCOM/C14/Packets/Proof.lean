module
public import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Bank
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Primitive
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction
import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Local
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Split

/-!
# Proof of vertical packet API
-/

namespace OAI.NumberTheory.BSD.RADCOM.C14.Packets
open Sheet Ob Arr Coh OAI.NumberTheory.HeckeWeil.AR Duo Drum Finset

variable {W : Coh} [W.Zonal] {E : Curve} {d : ℕ} {P : Packets W d E}

private structure Basic (P : Packets W d E) (a : ℝ) : Prop where
  pos : 0 < a
  drum : P.D.Good
  fam (B w) :
    IsDFanFam (W.H (P.D.S B w)).full Set.univ (fun _ => a) (P.pkt B w)
  bar_fan {r : Nat.Primes} : r ∈ P.D.primes → ∀ {h : ℝ}, 0 ≤ h → ∀ B w i,
    IsDFan ((W.place r).bred h (P.D.S B w)).full a (P.bar r h B w i)
  reg (B w i g x) : W.Regular (P.D.S B w) (P.pkt B w i g x)
  low (i g x) : P.D.Low (P.thread i g x)
  up (A B w i g x) : (P.D.up A B w).map (P.pkt A w i g x) ≤ P.pkt B w i g x
  del (r B w u i g x) : (P.D.del r B w u).map (P.pkt B w i g x) ≤ P.pkt B u i g x
  cross {r h A B} : P.D.Down r h A B →
    ∀ {S : Zone r} {g g' : E.dyadic}, S.Sends 1 g g' → ∀ w i x,
      (P.D.cross r h A B w).map ((W.bpjt S ((W.place r).bred h (P.D.S A w))).map
          (P.bar r h A w i g x)) ≤ P.bar r h B w i g' x

namespace Basic
variable {a : ℝ} (p : Basic P a)
include p

private theorem fan (B w i) : IsDFan (W.H (P.D.S B w)).full a (P.pkt B w i) :=
  (p.fam B w).fan (Set.mem_univ i)

variable [BackAPI]

private theorem stable (B i g x) : P.D.Stable B (P.thread i g x B) := by
  have del {r u w} (hr : r ∈ P.D.primes) (hu : u ≤ w) :=
    (p.fan ..).map_iso (p.fan ..) (p.drum.del_on r B w u)
      (p.drum.iso_del hr B hu) (p.del _ _ _ _ i) g x
  exact ⟨⟨(fun w => p.reg ..), fun hu => del p.drum.q_mem hu⟩, fun hu => del p.drum.p_mem hu⟩

private theorem stitched (i g x) :
    P.D.Stitched (P.thread i g x) (min a (max 0 x) / a) where
  stable B := p.stable B i g x
  up _ w := p.up _ _ w i g x
  len B w := by
    rw [thread, (p.fan B w i).rank (.ofLen bot_le) Cut.len_bot, ← Ob.rk, rk_H]

section
variable [DrumAPI]

private theorem tight (i g x) : P.D.Tight (P.thread i g x) :=
  fun {A B} hab w =>
    (p.fan ..).comap (p.fan ..) (p.drum.up_on A B w) (p.drum.mono_up hab w) (p.up A B w i) g x

private theorem calm_tight (g x) : P.D.Calm (P.rect g x) ∧ P.D.Tight (P.rect g x) := by
  let U (s : Finset (Fin d)) (B w) :=
    fmeet (W.H (P.D.S B w)).full s (fun i => P.pkt B w i (g i) (x i))
  suffices h : ∀ s, P.D.Calm (U s) ∧ P.D.Tight (U s) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p.drum.calm_full, p.drum.tight_full⟩
  | @insert i s _ ih =>
    let T := P.thread i (g i) (x i)
    have ht : P.D.Calm T := ⟨fun B => p.stable .., p.low _ _ _⟩
    rw [show U (insert i s) = T ⊓ U s from funext fun _ => funext fun _ => fmeet_insert ..]
    refine ⟨ht.inf p.drum ih.1, fun {A B} hab w => ?_⟩
    rw [Pi.inf_apply, Pi.inf_apply, comap_inf, ih.2 hab]
    rw [show (P.D.up A B w).comap (T B w) = T A w from p.tight _ _ _ hab w]
    rfl

private theorem stitched_rect (g x) :
    P.D.Stitched (P.rect g x) (∏ i, min a (max 0 (x i)) / a) where
  stable := (p.calm_tight g x).1.stable
  up hab w := by
    rw [map_le_iff_inf_le_comap, (p.calm_tight g x).2 hab]
    exact inf_le_left
  len B w := by
    rw [rect, (p.fam B w).rank_rect (.ofLen bot_le) Cut.len_bot (p.fam B w).stable_hi
      (Set.subset_univ _) g x, ← Ob.rk, rk_H]

private theorem vert : P.vert.Good where
  drum := p.drum
  mono g _ _ he B w := (p.fam B w).rect_mono (Set.subset_univ _) g (fun i _ => he i)
  stitched g x := ⟨_, p.stitched_rect g x⟩
  tight g x := (p.calm_tight g x).2

end

variable [BackLocal]

private theorem bar_fam {r} (hr : r ∈ P.D.primes) {h} (hh : 0 ≤ h) (B w) :
    IsDFanFam ((W.place r).bred h (P.D.S B w)).full Set.univ (fun _ => a) (P.bar r h B w) :=
  (p.fam B w).bar (W.extended r) hh (p.drum.bundle_S ..) (fun i _ => p.bar_fan hr hh B w i)

private theorem bar_rect {r} (hr : r ∈ P.D.primes) {h} (hh : 0 ≤ h) (B w g x) :
    P.D.bar r h B w (P.rect g x B w) =
      fmeet ((W.place r).bred h (P.D.S B w)).full univ (fun i => P.bar r h B w i (g i) (x i)) :=
  (p.fam B w).bar_rect (W.extended r) hh (p.drum.bundle_S ..)
    (p.bar_fam hr hh B w) (Set.subset_univ _) g x

private theorem good [DrumAPI] : P.Good a where
  pos := p.pos
  vert := p.vert
  fam := p.fam
  bar_fam := p.bar_fam
  stitched := p.stitched
  tight := p.tight
  low := p.low
  stitched_rect := p.stitched_rect
  low_rect g x := (p.calm_tight g x).1.low
  bar_rect := p.bar_rect
  cross := p.cross
  cross_rect hc _ _ _ he w x := by
    rw [p.bar_rect hc.mem hc.nonneg, p.bar_rect hc.mem hc.nonneg]
    refine le_fmeet ?_ fun i hi => le_trans ?_ (p.cross hc (he i) w i (x i))
    · exact (map_le_full ..).trans (by rw [P.D.tgt_cross])
    · exact map_mono _ (map_mono _ (fmeet_le _ _ hi))

end Basic

open Translation Filter

variable [BackAPI] {b : Bank W E} {Ps : GoodSet} {a : ℚ} {p q : Nat.Primes}

local notation "PK" => b.packets Ps p q d

private theorem bar_pkt (hb : b.Vertical Ps d a) (r h B w i g x) :
    (PK).bar r h B w i g x =
      ((W.place r).red h (b.R.S B w)).perp
        (b.R.specPacket r h (b.σ (y i)) B w g x) := by
  have le := (((hb.packets.packet (y_mem i)).fan B w).mem g x).2
  change (W.place r).bar h (b.R.S B w)
    ((W.η.ob (b.R.S B w)).perp (b.σ _ B w g x)) = _
  rw [Place.bar, orth_perp le]

private theorem cross_pkt (hb : b.Vertical Ps d a) {r h A B}
    (hc : (PK).D.Down r h A B) {S : Zone r} {g g' : E.dyadic}
    (he : S.Sends 1 g g') (w i x) :
    ((PK).D.cross r h A B w).map
      ((W.bpjt S ((W.place r).bred h ((PK).D.S A w))).map
          ((PK).bar r h A w i g x)) ≤ (PK).bar r h B w i g' x := by
  rw [bar_pkt hb, bar_pkt hb, ← map_comp, Place.bred, W.bpjt_back]
  have hf := b.R.cross_on r h B A w
  have hm := W.project_on S ((W.place r).red h (b.R.S A w))
  rw [show (PK).D.S A w = b.R.S A w from rfl,
    show (PK).D.cross r h A B w = (b.R.cross r h B A w).back from rfl,
    ← back_comp, (hm.comp hf).back_map_le_iff,
    W.project_natural S ((W.place r).local_red hc.nonneg _) ((W.place r).local_red hc.nonneg _) hf]
  have he' : S.Sends (-1) g' g := by
    intro v hv
    rw [← he v hv, ← E.gal_mul]
    simp
  exact (hb.packets.packet (y_mem i)).map_cross hc.mem hc.nonneg hc.align
    (by simpa using hc.eq) he' w x

private theorem basic (hb : b.Vertical Ps d a) (ha : 0 < a)
    (hp : p ∈ Ps) (hq : q ∈ Ps) (hne : p ≠ q) :
    Basic PK a where
  pos := by exact_mod_cast ha
  drum := by
    have hpos : 0 < b.R.ρ := hb.mult.symm ▸ pow_pos (by exact_mod_cast ha) _
    exact ⟨hb.rf.toWeakRF, hpos, hp, hq, hne⟩
  fam B w := ((hb.packets.fam B w).reindex y
    (fun i _ => y_mem i) y_injective.injOn).perp
  bar_fan := by
    intro r hr h hh B w i
    rw [show (PK).bar r h B w i = _ from funext fun g => funext fun x =>
      bar_pkt hb _ _ B w i g x]
    exact ((hb.packets.packet (y_mem i)).spec_fan hr hh B w).perp
  reg B w i g x := (hb.reg (y_mem i) B w g x).regular_perp
  cross hc _ _ _ he := cross_pkt hb hc he
  low i g x B := by
    refine (hb.cheap (y_mem i) B g x).congr' (Eventually.of_forall fun t => ?_)
    simp only [Box.mass_translate]
    exact (hb.reg (y_mem i) _ _ _ _).cost_perp.symm
  up A B w i g x := by
    rw [Drum.up, Drum.bup, Harr_back]
    have hf := W.η.arr_on (hb.rf.valid.res B A w)
    exact (hf.back_map_le_iff ..).mpr ((hb.packets.packet (y_mem i)).map_res B A w g x)
  del r B w u i g x := by
    rw [Drum.del, Drum.bdel, Harr_back]
    have hf := W.η.arr_on ((hb.rf.valid.slot B).rad r u w)
    exact (hf.back_map_le_iff ..).mpr ((hb.packets.packet (y_mem i)).map_rad B r u w g x)

public theorem providePacketAPI [DrumAPI] [BackLocal] : PacketAPI :=
  ⟨fun hb ha hp hq hn => (basic hb ha hp hq hn).good⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Packets
