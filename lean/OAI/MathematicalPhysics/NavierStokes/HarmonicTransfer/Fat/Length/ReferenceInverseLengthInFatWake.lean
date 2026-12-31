module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Price
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AlgebraAndCalculusOfFatProfiles
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScreeningInAxialCoordinate
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.Offset
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.GeometryAndJets


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Fat.Length

open Analysis.AsymptoticField HarmonicTransfer.Frame Packet Set Filter Topology
open scoped FastPack

variable [Scale]

@[expose] public section

abbrev tiny := Real.exp (-Ex.dd)
abbrev slope := Real.exp (-0.2881)

/-- A narrow axial proxy: real play, amplitude grows at most with the
indicated axial slope; zero-mode coefficient uniformly tiny. -/
structure Input (f : Qpkt) : Prop where
  sym : CompactSym .narrow f
  rate : Qpkt.YRate f
  real : Star.star (playQ f) = playQ f
  coeff : ∀ x ∈ qSlab.dom, ∀ i, ‖f i x‖ ≤ max tiny (slope * ‖z x‖)
  core : ∀ x ∈ qSlab.dom, ‖f 0 x‖ ≤ tiny

/-- Inverse length of the proxy. -/
def ratio (a : 𝓡) := (csqrt (a ^ 2 + 1))⁻¹

/-- Pointwise description. No control by `f` needed at negative z. -/
def Output (f : Qpkt) (k : PhysQ) : Prop :=
  ∀ x ∈ physQ.dom, ∃ a : 𝓡, k x = ratio a ∧
    (0 < z x → ‖playQ f x - a‖ ≤ tiny) ∧ (z x ≤ 0 → a = 0)

end

variable {f : Qpkt} {x : Pt} {l : Line}

/-! ## Calculus of inverse length -/

def len (a : 𝓡) := csqrt (a ^ 2 + 1)

theorem positive (a : 𝓡) : 0 < a ^ 2 + 1 := by positivity

theorem len_pos (a) : 0 < len a := csqrt_pos.mpr (positive _)

public theorem ratio_pos (a) : 0 < ratio a := inv_pos.mpr (len_pos _)

theorem len_sq (a) : len a ^ 2 = a ^ 2 + 1 := sq_csqrt (positive _).le

theorem norm_len (a) : ‖len a‖ = max ‖a‖ 1 := by
  rw [len, norm_csqrt (positive _).le, um_add_nonneg (sq_nonneg _) zero_le_one,
    norm_one, norm_pow, Real.sqrt_monotone.map_max, Real.sqrt_sq (norm_nonneg _), Real.sqrt_one]

public theorem norm_ratio (a) : ‖ratio a‖ = (max ‖a‖ 1)⁻¹ :=
  (norm_inv _).trans (congrArg Inv.inv (norm_len _))

public theorem normalize (a) : ratio a ^ 2 * (a ^ 2 + 1) = 1 := by
  rw [← len_sq, ← mul_pow, show ratio a * len a = 1 from inv_mul_cancel₀ (len_pos _).ne',
    one_pow]

theorem ratio_reg {u : Pt → 𝓡} {P} (hu : RegularOn u P) :
    RegularOn (fun x => ratio (u x)) P :=
  (((hu.pow 2).add (.const 1)).csqrt (fun _ _ => positive _)).inv
    (fun _ _ => (len_pos _).ne')

/-- For inverse length we only need *positive-order* derivatives controlled. -/
theorem ratio_jet {P} {u : Pt → 𝓡} (hu : CJetOffset P u x 1) :
    JetBound P (fun x => ratio (u x)) x 1 := by
  have h : JetBound P (fun x => len (u x)) x ‖len (u x)‖ := by
    refine ((hu.cjet_max.pow 2).add (.const 1)).csqrt (positive _) ?_
    rw [← len_sq, norm_pow, norm_len, max_comm 1, norm_one]
    exact max_le le_rfl (one_le_pow₀ (le_max_right ..))
  refine (h.inv (len_pos _).ne' le_rfl).mono ?_
  rw [norm_len]
  exact inv_le_one_of_one_le₀ (le_max_right ..)

/-! ## Going from lift rates to fat profile rates -/

open Wake.Axis.Replay (broad broad_of_jet tile_cap)

def amp (a : 𝓡) := max 1 (slope * ‖a‖)

theorem cover (h : Tube (activity l) x.1) {v} (hv : v ∈ (broad x).full) {c : 𝓡}
    (hc : ‖c‖ ≤ amp (z x)) : c • v ∈ dirs 1 x := by
  change ((((‖t v‖ ≤ ‖Om‖⁻¹ ∧ ‖z v‖ ≤ 1) ∧ ‖v.1.1.2‖ ≤ yBand.margin) ∧
    ‖v.1.2‖ ≤ (zSpan (z x))⁻¹) ∧ ‖v.2‖ ≤ ‖fatK‖⁻¹) at hv
  obtain ⟨⟨⟨⟨ht, hz⟩, hy⟩, hq⟩, hφ⟩ := hv
  have hn : zSpan (z x) = ‖z x‖ := h.late.span
  rw [hn] at hq
  have hu : ‖z x‖ ≤ ‖emissionTimescale‖ := h.late.2
  have hl : ‖Bc‖ ≤ ‖z x‖ := h.late.1.1.le
  unfold amp at hc
  simp only [dirs, mem_ofPred, map_smul, Prod.smul_fst, Prod.smul_snd, norm_smul, hn]
  replace hy := hy.trans (by tfast : yBand.margin ≤ ‖fatK‖⁻¹)
  exact ⟨by trop [hc, ht, hu], by trop [hc, hz, hl],
    by trop [hc, hy, hu], by trop [hc, hq, hl], by trop [hc, hφ, hu]⟩

/-- On the tube, shrinking to the directions in the profile table
pays for the growing amplitude of the lift. -/
theorem pay {u : Pt → 𝓡} (h : Tube (activity l) x.1)
    (hu : CJetOffset (dirs 1 x) u x (amp (z x))) :
    CJetOffset (broad x).full u x 1 := by
  have ha : 0 < amp (z x) := lt_max_of_lt_left zero_lt_one
  obtain ⟨c, hc⟩ := exists_norm_col_eq ha
  have hn := norm_pos_iff.mp (ha.trans_eq hc.symm)
  refine (hu.shrink hn ?_ (fun _ hv => cover h hv hc.le)).mono ?_
  · intro v hv
    rw [← one_smul 𝓡 v]
    exact cover h hv (norm_one.trans_le (le_max_left ..))
  · rw [hc, div_self ha.ne']

/-! ## Selecting the signal

At line `l`, use just non-small labels on that line. To put the
profiles in tubes we also cut to downstream points.
-/

abbrev start := cpowN 0.143

def cut (a : 𝓡) := 1 - shutter start a

theorem cut_jet (x : Pt) : JetBound (dirs 1 x) (fun x => cut (z x)) x 1 := by
  refine ((JetBound.const _).sub ((shutter_jet (by tfast) _).comp
    (.of_clm z (by simp) (fun v hv => hv.2.1.trans ?_)))).mono (by simp)
  exact (div_lt_self (zSpan_pos _) Zone.bp).le.trans <|
    min_le_of_right_le <| max_le (le_max_of_le_right (by tfast)) (le_max_left ..)

theorem cut_supp {a} (h : cut a ≠ 0) : ZRight ‖Bc‖ a :=
  not_not.mp fun hn => h (by rw [cut, shutter_near (by tfast) (by tfast) hn, sub_self])

theorem cut_one {a} (h : ZRight (Real.exp 0.145) a) : cut a = 1 := by
  rw [cut, shutter_far (by tfast) (by tfast) h, sub_zero]

def keep (f : Qpkt) (l : Line) (i : Label) :=
  Label.pitch i = l ∧ ¬ ‖f i‖ ≤ tiny

theorem finite (f : Qpkt) : Set.Finite {i | ¬ ‖f i‖ ≤ tiny} := by
  have h : Tendsto (fun i => ‖f i‖) cofinite (𝓝 0) := by simpa using f.tendsto.norm
  exact h.eventually (ge_mem_nhds (Real.exp_pos _))

def lines (f : Qpkt) : Finset Line := ((finite f).image Label.pitch).toFinset

def pick (f l) := Pack.part (keep f l) f

/-- A lifted, localized real signal on this line. -/
def signal (f : Qpkt) (l : Line) (x : Pt) : 𝓡 :=
  cut (z x) * cre (Packet.lift (pick f l) x)

theorem signal_reg (f l) : RegularOn (signal f l) fatTile.dom :=
  ((RegularOn.const _).sub ((regular_shutter _).comp (RegularOn.id.clm z) (mapsTo_univ ..))).mul
    (Packet.lift (pick f l)).reg.cre

namespace Input

variable (h : Input f)
include h

theorem small : ‖f 0‖ ≤ tiny := TrigonometricField.norm_le h.core

theorem zero (l) : pick f l 0 = 0 :=
  Pack.part_neg _ _ fun hi => hi.2 h.small

theorem lift_bound (hx : x ∈ fatTile.dom) (l) :
    ‖Packet.lift (pick f l) x‖ ≤ max tiny (slope * ‖z x‖) := by
  classical
  refine Packet.norm_lift_apply_le hx fun i => ?_
  rw [pick, Pack.part_apply]
  split
  · exact h.coeff _ hx.1 _
  · rw [TrigonometricField.zero_apply, norm_zero]
    exact le_max_of_le_left (Real.exp_pos _).le

theorem picked (l) : CompactSym .narrow (pick f l) := h.sym.part _

theorem support (hx : x ∈ fatTile.dom) (hn : signal f l x ≠ 0) :
    Tube (activity l) x.1 ∧ l ∈ lines f := by
  obtain ⟨i, hi, he⟩ : ∃ i ≠ 0, pick f l i x.1 ≠ 0 := by
    by_contra! ht
    exact hn (by simp [signal, lift_trivial hx ht, h.zero])
  have hk : keep f l i :=
    by_contradiction fun ht => he (by rw [pick, Pack.part_neg _ _ ht]; rfl)

  have hz := cut_supp (left_ne_zero_of_mul hn)
  have hb : ‖B‖ < ‖z x.1‖ := lt_trans (by tfast) hz.1
  have ha := active_of_coeff (h.picked _) hx.1 hb hi he
  refine ⟨⟨⟨hz, ?_⟩, hk.1 ▸ ha⟩, Set.Finite.mem_toFinset _ |>.mpr ⟨i, hk.2, hk.1⟩⟩
  exact le_of_not_gt fun ht => hn (by simp [signal, lift_far (h.picked _) hx ht, h.zero])

theorem offset (hx : x ∈ fatTile.dom) (ht : Tube (activity l) x.1) :
    CJetOffset (broad x).full (signal f l) x 1 := by
  have hy : Qpkt.YRate (pick f l) := h.rate.part _
  refine pay ht (((cut_jet x).mul ((h.picked l).lift_promote le_rfl hy hx
    (A := amp (z x)) ?_).cre).mono (one_mul _).le).toOffset
  intro y hy hc
  have hz := hc.2.1.trans (div_lt_self (zSpan_pos _) Zone.bp)
  rw [show zSpan (z x) = ‖z x‖ from ht.late.span] at hz
  exact (h.lift_bound hy l).trans (max_le_max (by tfast) (by rw [um_eq_of_near hz]))

variable {y : Space}

/-- At a wake point this selection loses only small terms. -/
theorem missing (hy : y ∈ physQ.dom) (hl : l.Valid y.2) (hz : ‖B‖ < ‖z y‖) :
    ‖playQ f y - playQ (pick f l) y‖ ≤ tiny := by
  classical
  rw [← TrigonometricField.sub_apply, ← map_sub]
  refine deckQ.norm_play_apply_le hy fun i => ?_
  rw [Pack.sub_apply, pick, Pack.part_apply]
  split
  · simpa using (show 0 ≤ tiny by tfast)
  rename_i hn
  rw [sub_zero]
  by_contra! hbig
  have hkeep := (hbig.trans_le (TrigonometricField.norm_apply_le ..)).not_ge
  have hi : i ≠ 0 := fun hi => hkeep (hi ▸ h.small)
  have he := norm_pos_iff.mp ((Real.exp_pos _).trans hbig)
  have ha := active_of_coeff h.sym (deckQ.dom hy) hz hi he
  exact hn ⟨ha.valid.uniq hl, hkeep⟩

/-- At physical samples, downstream, the lift gives play to
the required precision. For moderate z this is just the amplitude bound;
at large z use online-label selection and exact sampling. -/
theorem close (hy : y ∈ physQ.dom) (hl : l.Valid y.2) (hp : 0 < z y) :
    ‖playQ f y - signal f l (arg l y)‖ ≤ tiny := by
  rcases le_or_gt ‖z y‖ (Real.exp 0.145) with hz | hz
  · have low : max tiny (slope * ‖z y‖) ≤ tiny := by trop [hz]
    apply um_sub
    · exact deckQ.norm_play_apply_le hy fun i => (h.coeff _ (deckQ.dom hy) i).trans low
    rw [norm_algebraMap']
    exact um_mul_left (cut_jet _).norm ((norm_cre_le _).trans
      ((h.lift_bound (arg_mem l hy) _).trans low))

  have hb : ‖B‖ < ‖z y‖ := lt_trans (by tfast) hz
  have hc : cut (z (arg l y)) = 1 := cut_one ⟨hz, hp⟩
  have he : Packet.lift (pick f l) (arg l y) = playQ (pick f l) y :=
    lift_sample (h.picked l) hy hb hl
  rw [signal, hc, one_mul, he, ← TrigonometricField.ofReal_cre_apply h.real, ← map_sub,
    norm_algebraMap', ← map_sub]
  exact (norm_cre_le _).trans (h.missing hy hl hb)

end Input

/-! ## Profile construction -/

/-- The raw profile: independent-phase inverse length, minus 1
so that we have the required tube support. -/
def raw (f : Qpkt) (l : Line) (x : Pt) : 𝓒 :=
  ratio (signal f l x) - (1 : 𝓒)

def profile (f : Qpkt) (l : Line) : Field :=
  TrigonometricField.build _ (raw f l)

def field (f : Qpkt) : PhysQ :=
  1 + ∑ l ∈ lines f, sample l 0 0 (profile f l)

namespace Input

variable (h : Input f)
include h

theorem locate (hx : x ∈ fatTile.dom) (hn : raw f l x ≠ 0) :
    Tube (activity l) x.1 ∧ l ∈ lines f :=
  h.support hx (fun e => hn (by simp [raw, ratio, e]))

theorem outside (hx : x ∈ fatTile.dom) (ht : ¬ Tube (activity l) x.1) :
    raw f l x = 0 :=
  not_not.mp fun hn => ht (h.locate hx hn).1

theorem raw_jet (l) (hx : x ∈ fatTile.dom) :
    JetBound (broad x).full (raw f l) x 1 := by
  by_cases ht : Tube (activity l) x.1
  · exact ((ratio_jet (h.offset hx ht)).ofReal.sub (.const 1)).mono (by simp)
  refine ((JetBound.const 0).mono (by simp)).congr ?_
  filter_upwards [fatTile.isOpen.mem_nhds hx,
    Wake.Axis.Replay.outside x ht] with y hy he using h.outside hy he

theorem profile_eq (l) (hx : x ∈ fatTile.dom) :
    profile f l x = raw f l x :=
  TrigonometricField.build_apply
    ⟨(ratio_reg (signal_reg _ _)).ofReal.sub (.const _),
      1, fun x hx => (h.raw_jet l hx).mono_set (tile_cap x)⟩ hx

theorem phase {x} (hx : x ∈ qSlab.dom) {φ ψ}
    (same : Tube (activity l) x →
      Packet.lift (pick f l) (x, φ) = Packet.lift (pick f l) (x, ψ)) :
    profile f l (x, φ) = profile f l (x, ψ) := by
  refine (h.profile_eq l ⟨hx, trivial⟩).trans (Eq.trans ?_ (h.profile_eq l ⟨hx, trivial⟩).symm)
  by_cases ht : Tube (activity l) x
  · exact congrArg (fun w : 𝓒 => (ratio (cut (z x) * cre w) : 𝓒) - 1) (same ht)
  · exact (h.outside ⟨hx, trivial⟩ ht).trans (h.outside ⟨hx, trivial⟩ ht).symm

theorem prof (l) : Profile l 0 (profile f l) := by
  have b : Broad (activity l) (profile f l) := by
    refine broad_of_jet (fun _ hx => (h.raw_jet l hx).congr ?_) ?_
    · filter_upwards [fatTile.isOpen.mem_nhds hx] with y hy using h.profile_eq l hy
    · intro x hx hn
      rw [h.profile_eq l hx] at hn
      exact (h.locate hx hn).1
  refine ⟨b, ?_, ?_⟩
  · intro x hx φ d hd
    exact h.phase hx fun _ => lift_periodic _ x hx φ d hd
  · intro x hx φ d hd
    rw [Rat.cast_zero, zero_mul, wave_zero, one_mul]
    exact h.phase hx fun ht => lift_cov (h.picked l) hx ht.late.big ht.active.valid φ hd

/-! ## The physical estimate -/

variable {y : Space}

/-- Only the profile at the valid line can contribute. -/
theorem value (hy : y ∈ physQ.dom) (hl : l.Valid y.2) :
    field f y = 1 + raw f l (arg l y) := by
  have e l : sample l 0 0 (profile f l) y = raw f l (arg l y) := by
    rw [((h.prof l).emit 0).eval hy, eval, h.profile_eq l (arg_mem l hy)]
    simp [shift_apply]
  simp only [field, TrigonometricField.add_apply,
    TrigonometricField.one_apply, TrigonometricField.sum_apply, e]
  rw [Finset.sum_eq_single l]
  · intro m _ hn
    by_contra he
    exact hn ((h.locate (arg_mem m hy) he).1.active.valid.uniq hl)
  · exact fun hn => not_not.mp fun he => hn (h.locate (arg_mem l hy) he).2

theorem output : Output f (field f) := by
  intro y hy
  obtain ⟨l, hl⟩ := Line.exists_valid y.2
  rw [h.value hy hl, raw, add_sub_cancel]
  refine ⟨_, rfl, h.close hy hl, fun hz => ?_⟩
  by_contra hn
  exact (h.support (arg_mem l hy) hn).1.late.1.2.not_ge hz

theorem front (hy : y ∈ physQ.dom) (hy' : Train.front .wide (z y)) : field f y = 1 := by
  obtain ⟨l, hl⟩ := Line.exists_valid y.2
  rw [h.value hy hl, h.outside (arg_mem l hy) (fun ht => hy' (ht.late.1.mono (by tfast))), add_zero]

/-- Reference inverse length from finitely many independent-phase profiles. -/
public theorem inverse : ∃ k, TrainBound .wide k pWeight 1 ∧ Output f k := by
  refine ⟨_, ⟨?_, ?_, fun hm => ?_⟩, h.output⟩
  · exact Train.one.add (Train.space.sum_mem fun l _ => ((h.prof l).fat 0).train)
  · intro y hy
    obtain ⟨a, e, _⟩ := h.output y hy
    rw [e, norm_algebraMap', norm_ratio]
    exact inv_le_one_of_one_le₀ (le_max_right ..)
  · exact TrainBound.one.over ⟨hm.compact, fun x hx hz =>
      (hm.eq x hx hz).trans (h.front hx hz)⟩

end Input
end HarmonicTransfer.Fat.Length

end

end OAI.MathematicalPhysics.NavierStokes
