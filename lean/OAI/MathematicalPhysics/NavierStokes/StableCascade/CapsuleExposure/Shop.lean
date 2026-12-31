module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Ignite
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp

/-!
# The lookup desk

Paper IV, §GM. The open ignition (restoration with given proxy)
doubles as an oracle: we can ask for a dial, say, by running at
*nominal* commands (exact signs; we don't even need all of them).

* Lookup gates and charges for growth, variation, calibration.
* Erasure with weather held fixed (in Main in the sense of
  `Post`, i.e. fixed for the duration of ignition): dials and
  other lookup data don't even depend on the whole proxy;
  a **suffix** suffices. And on a fixed digital branch the
  closed-loop ignition's own proxy stabilizes on
  that suffix, to rapid accuracy.
  (`Stain` wraps the raw error of size `0.9^K`.)
* Thus we'll also have the right to read off the *actual*
  ignition goods as representatives, given the actual proxy.
  See `EncoreGoods`, `Album`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open ResponseSwitch (Phase)
open scoped FastCol
open Packet LocalizedVorticity.SDK MemoryGeometry Cabin
open scoped FastVector Arrow.RawVS RawVS
open Studio (current)
open Grimoire (desk)
open Booth Slate Armor
open Forge (Goods Preset Smudge)

section Lookup

lemma lens_re {S : ℝ} {F : ℂ → ℂ} (h : Test .hol F) (b : ∀ z ∈ disk, ‖F z‖ ≤ S) :
    Lens S (fun t => (F t).re) := by
  have k := Lens.hol h b
  exact ⟨fun ht => (Complex.abs_re_le_norm _).trans (k.value ht),
    fun ht => (Complex.abs_re_le_norm (_ - _)).trans (k.lip ht),
    fun ht hr => by
      simpa [Complex.real_smul] using (Complex.abs_re_le_norm (_ - _)).trans (k.bend ht hr)⟩

lemma re_close {z r : ℂ} {K : ℝ} (h : ‖z - r‖ ≤ K) : ‖z.re - r.re‖ ≤ K :=
  (Complex.abs_re_le_norm _).trans h

lemma two_of_close {z w : ℂ} {ε : ℝ} (h : ‖z - w‖ ≤ ε) (k : ε ≤ 1) (g : ‖w‖ ≤ 1) :
    ‖z‖ ≤ 2 :=
  (norm_le_norm_sub_add _ w).trans ((add_le_add (h.trans k) g).trans (by norm_num))

lemma test_issue {d : Dim} (s : Preset d) (a) {m} :
    Forge.TestInput m (fun _ => s.issue a) := fun _ => Test.real _

variable [Scale] [p : Params] [Width] [Rental] [Roster] [Fleet] [Grimoire]
variable {i : ℕ}

local notation "T" => current i
local notation "D" => desk i

variable {a : Phase}

/-- Bounds on the goods. -/
abbrev Assured (i) (a) :=
  Forge.Trusted ((current i).forgeBudget a) ((current i).active a) (p := a)
    (d := Width.table i)

namespace Floor

variable (f : Floor i) {s : Paintpot i} {g : Goods (Width.table i) a}
include f

lemma tiny (a) : Studio.active T a ^ (-0.012 : ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (f.active a) (by norm_num)

lemma ε_le (a) : ((T).forgeBudget a).ε ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (f.active a) (by norm_num)

lemma cord_le (h : Assured i a s g) (j) : ‖g.cord j‖ ≤ 2 :=
  two_of_close (h.cord j) (f.tiny a) (by simp)

lemma copy_le (h : Assured i a s g) (j) : ‖g.copy j‖ ≤ 2 := by
  refine two_of_close (h.copy j) (f.tiny a) ?_
  rw [Preset.copy, Complex.norm_real]
  unfold ResponseSwitch.sign
  split <;> simp

lemma dr_le (h : Assured i a s g) (j) : ‖g.bill.dr j‖ ≤ 2 :=
  two_of_close (h.bill.dr j) (f.ε_le a) (by simp)

lemma dv_le (h : Assured i a s g) (j) : ‖g.bill.dv j‖ ≤ 2 :=
  two_of_close (h.bill.dv j) (f.ε_le a) (by simp)

end Floor

/-! ## Goods at a request -/

/-- Complex call to the lookup desk. -/
def sell (i) (a) (s : Paintpot i) (e : LocalizedVorticity.Env) (q : Tape) :=
  (report (current i) (desk i) a e (some q) (s.issue a)).data

lemma assured (f : Floor i) {e q} (h : Suit T a e) (k : ProxyOK i a q) (s) :
    Assured i a s (sell i a s e q) :=
  (f.license.forge a).trusted (h.pass f.license k.proxy) (s.paid a)

lemma WeatherTest.test_sell {m e} {q : ℂ → Tape} (h : WeatherTest i a m e) (f : Floor i)
    (k : Coil i a m (fun z => some (q z))) (s) :
    Forge.TestGoods m (fun z => sell i a s (e z) (q z)) :=
  (h.ignite f k (fun _ _ => Forge.ready_issue s a) (test_issue s a)).2

/-- Real callers at the desk. -/
structure DeskPoint (i) (a) (w : (Weather a).raw i) (x : Fax.raw i) : Prop where
  weatherPoint : WeatherPoint i a w
  clear : ProxyOK i a (tape i x)

namespace DeskPoint

variable {w x} (h : DeskPoint i a w x) (f : Floor i)
include h f

lemma assured (s) : Assured i a s (shop i a s w x) :=
  CapsuleExposure.assured f h.weatherPoint.suit h.clear s

lemma real (s) : (shop i a s w x).Real :=
  (h.weatherPoint.real.test_sell f h.clear.coil s).real origin_disk

lemma pass : Pass T D a (env i a w) (some (tape i x)) :=
  h.weatherPoint.suit.pass f.license h.clear.proxy

lemma localize (s t : Paintpot i) :
    Forge.Locality ((D).forge a).owner (s.issue a) (t.issue a)
      (fire i a w (some (tape i x)) (s.issue a))
      (fire i a w (some (tape i x)) (t.issue a)) :=
  (f.license.forge a).locality (h.pass f) (Forge.ready_issue s a) (Forge.ready_issue t a)

lemma panel (s t : Paintpot i) :
    (shop i a s w x).bill.toPublic = (shop i a t w x).bill.toPublic :=
  (h.localize f s t).panel (Preset.share trivial)

lemma table (s) : Booth.table i a (shop i a s w x) = tray i a (w, x) := by
  cases a <;> simp only [Booth.table, tray, plate, h.panel f s (fresh i)]

lemma dial (s : Paintpot i) :
    lit i a (shop i a s w x) = Booth.dial i a (s.bank a) (w, x) := by
  let t := ask i (.bank a) (s.bank a)
  have e : s.bank a = t.bank a := (asked (k := .bank a) _).symm
  have d : (shop i a s w x).bill = (shop i a t w x).bill :=
    (h.localize f s t).dial (Preset.share trivial) (fun b => Preset.share (congrFun e b))
  rw [Booth.dial, lit, d]; rfl

lemma deck :
    ResponseSwitch.Deck
      (plate i a (shop i a (fresh i) w x)).1
      (plate i a (shop i a (fresh i) w x)).2
      (fun σ => (Booth.dial i a σ (w, x)).1)
      (fun σ => (Booth.dial i a σ (w, x)).2) := by
  let σ := (fresh i).bank a
  unfold plate
  rw [h.panel f (fresh i) (ask i (.bank a) σ)]
  exact (f.license.forge a).deck (h.pass f) (ask i (.bank a))
    (fun _ => asked (k := .bank a) _) (fun _ => (h.real f _).bits) σ

end DeskPoint

def wandOf (i) (g : Goods (Width.table i) .early) : (Qty .data).raw i :=
  fun j => (g.copy j).re

lemma DeskPoint.wand {w x} (h : DeskPoint i .early w x) (f : Floor i) (s : Paintpot i) :
    wandOf i (shop i .early s w x) = Booth.wand i s.data (w, x) := by
  funext j
  apply congrArg Complex.re
  exact (h.localize f s _).copy j (request_share (k := .data) (asked _).symm j)

lemma DeskPoint.corn {w x} (h : DeskPoint i .late w x) (f : Floor i)
    (s : Paintpot i) (a) {k} (j : Idx k i) :
    (shop i .late s w x).copy (corn i a k j) =
      (shop i .late (ask i k (request s k)) w x).copy (corn i a k j) := by
  apply (h.localize f s _).copy
  rw [cornBadge]
  exact request_share (asked _).symm j

/-! ## Desk pencils -/

abbrev goodsLine (i) (a) (s) (w v : (Weather a).raw i) (x y : Fax.raw i) (z) :=
  sell i a s (fieldLine i a w v z) (tapeLine i x y z)

lemma goodsLine_real (s w v x y) (r : ℝ) :
    goodsLine i a s w v x y r = shop i a s (w + r • v) (x + r • y) := by
  rw [goodsLine, fieldLine_real, real_tapeLine]; rfl

structure DeskDisk (i) (a) (w v : (Weather a).raw i) (x y : Fax.raw i) : Prop where
  weatherDisk : WeatherDisk i a w v
  proxyDisk : ProxyDisk i a x y

namespace DeskDisk
variable {w v x y} (h : DeskDisk i a w v x y) (f : Floor i) (s : Paintpot i)

include h f

lemma assured {z} (hz : z ∈ disk) :
    Assured i a s (goodsLine i a s w v x y z) :=
  CapsuleExposure.assured f (h.weatherDisk.suit z hz) (h.proxyDisk z hz) s

lemma test : Forge.TestGoods .hol (goodsLine i a s w v x y) :=
  h.weatherDisk.hol.test_sell f h.proxyDisk.coil s

omit f [Grimoire] in
lemma real {r : ℝ} (hr : (r : ℂ) ∈ disk) :
    DeskPoint i a (w + r • v) (x + r • y) :=
  ⟨h.weatherDisk.real hr, h.proxyDisk.real hr⟩

lemma plate_lens : Lens (10 ^ 8) (fun t => plate i a (goodsLine i a s w v x y t)) := by
  have k := (h.test f s).bill
  apply Lens.prod
  · refine Lens.pi (by norm_num) fun j => Lens.pi (by norm_num) fun u =>
      lens_re (k.table j u) (fun _ hz => ((h.assured f s hz).bill.table j u).trans (by norm_num))
  · refine Lens.pi (by norm_num) fun j => Lens.pi (by norm_num) fun u =>
      lens_re (k.target j u) (fun _ hz => ((h.assured f s hz).bill.target j u).trans (by norm_num))

lemma table_lens : Lens (10 ^ 8) (fun t => table i a (goodsLine i a s w v x y t)) := by
  cases a
  · have k := (h.test f s).bill
    refine (h.plate_lens f s).prod (Lens.prod ?_ ?_)
    · exact Lens.pi (by norm_num) fun j =>
        lens_re (k.dr j) (fun _ hz => (f.dr_le (h.assured f s hz) j).trans (by norm_num))
    · exact Lens.pi (by norm_num) fun j =>
        lens_re (k.dv j) (fun _ hz => (f.dv_le (h.assured f s hz) j).trans (by norm_num))
  · exact h.plate_lens f s

lemma lit_lens : Lens (10 ^ 8) (fun t => lit i a (goodsLine i a s w v x y t)) := by
  have k := (h.test f s).bill
  apply Lens.prod
  · exact Lens.pi (by norm_num) fun j =>
      lens_re (k.lit j) (fun _ hz => (h.assured f s hz).bill.lit j)
  · exact Lens.pi (by norm_num) fun j =>
      lens_re (k.knob j) (fun _ hz => ((h.assured f s hz).bill.knob j).trans (by norm_num))

lemma copy_lens (j) : Lens (10 ^ 8) (fun t => ((goodsLine i a s w v x y t).copy j).re) :=
  lens_re ((h.test f s).copy j) (fun _ hz => (f.copy_le (h.assured f s hz) j).trans (by norm_num))

end DeskDisk

namespace Opera
variable [Funding]

lemma deskPoint_ev {x X} (h : deskOk a x) (hx : Represents X x) :
    Ev i, DeskPoint i a (X i).1 (X i).2 := by
  filter_upwards [weatherPoint_ev h.1 hx.fst, proxyOK_ev a h.2 hx.snd] with _ g k
  exact ⟨g, k⟩

abbrev DeskQuote (a) (B : VS) [∀ i, SeminormedAddCommGroup (B.raw i)]
    [∀ i, NormedSpace ℝ (B.raw i)] (g : ∀ i, (Desk a).raw i → B.raw i) :=
  Quote (Desk a) B (deskOk a) g (DoseFee a ×ₜ ProxyFee) counter 0

lemma desk_quote {B : VS} [∀ i, SeminormedAddCommGroup (B.raw i)]
    [∀ i, NormedSpace ℝ (B.raw i)] {g : ∀ i, (Desk a).raw i → B.raw i}
    (h : ∀ {i}, Floor i → ∀ {w v x y}, DeskDisk i a w v x y →
      Lens (10 ^ 8) (fun t => g i (w + t • v, x + t • y))) :
    DeskQuote a B g where
  tariff := (weather_tariff a).prod proxy_tariff
  safe := (weather_safe a).prod proxy_safe
  lens ok hx d hv := by
    refine ⟨fun _ => 10 ^ 8, ?_, ?_⟩
    · rw [scalePower_zero]
      exact Growth.const _
    filter_upwards [Funding.floor, weatherDisk_ev ok.1 hx.fst d.1 hv.fst,
      proxyDisk_ev a ok.2 hx.snd d.2 hv.snd] with i f k l
    exact h f ⟨k, l⟩

lemma tray_quote (a) : DeskQuote a (Tray a) (fun i => Booth.tray i a) := by
  refine desk_quote fun f _ _ _ _ h => (h.table_lens f (fresh _)).congr fun t _ => ?_
  rw [goodsLine_real]; rfl

lemma dial_quote (a) (s : Setting a) :
    DeskQuote a (Dial a) (fun i => Booth.dial i a (reprSeq s i)) := by
  apply desk_quote
  intro i f _ _ _ _ h
  refine (h.lit_lens f (ask i (.bank a) (reprSeq s i))).congr fun t _ => ?_
  rw [goodsLine_real]; rfl

lemma wand_quote (s : Data) :
    DeskQuote .early (Qty .data) (fun i => Booth.wand i (reprSeq s i)) := by
  apply desk_quote
  intro i f _ _ _ _ h
  refine Lens.pi (by norm_num) fun j =>
    (h.copy_lens f (ask i .data (reprSeq s i)) j).congr fun t _ => ?_
  rw [goodsLine_real]; rfl

/-! ## Console receipts -/

open Cost

lemma tray_represents {x X} (h : (tray a).Ok x) (hx : Represents X x) :
    Represents (fun i => Booth.tray i a (X i)) ((tray a).out x) :=
  (tray_quote a).rep h hx

lemma dial_represents {s x X} (h : (dial a s).Ok x) (hx : Represents X x) :
    Represents (fun i => Booth.dial i a (reprSeq s i) (X i)) ((dial a s).out x) :=
  (dial_quote a s).rep h hx

lemma wand_represents {s x X} (h : (wand s).Ok x) (hx : Represents X x) :
    Represents (fun i => Booth.wand i (reprSeq s i) (X i)) ((wand s).out x) :=
  (wand_quote s).rep h hx

lemma wand_close {s x} (h : (wand s).Ok x) :
    ‖(wand s).out x - tint .data s‖ ≤ e 0.012 := by
  obtain ⟨X, hx⟩ := exists_represents x
  apply ((wand_represents h hx).sub (represents_tint (represents_reprSeq s))).norm_le_exp_iff.mpr
  apply Growth.of_le_scalePower
  filter_upwards [Funding.floor, deskPoint_ev h hx] with i f c
  refine (pi_norm_le_iff_of_nonneg (scalePower_pos _ _).le).mpr fun j => ?_
  have d := (c.assured f (ask i .data (reprSeq s i))).copy j
  rw [wand_copy] at d
  exact (re_close d).trans (by bursar f)

/-- Receiver and actuator gains near one. -/
lemma gains {x} (h : (tray .late).Ok x) :
    (∀ j, ‖cget ((tray .late).out x).2.1 j - 1‖ ≤ e 0.0109) ∧
    (∀ j, ‖cget ((tray .late).out x).2.2 j - 1‖ ≤ e 0.0109) := by
  obtain ⟨X, hx⟩ := exists_represents x
  have r := (tray_represents h hx).snd
  have aux {z : 𝓡} {Z : RepresentativeSequence ℝ} (rep : Represents Z z)
      (d : ∀ {i}, DeskPoint i .late (X i).1 (X i).2 → Floor i →
        ‖Z i - 1‖ ≤ ((current i).forgeBudget .late).ε) :
      ‖z - 1‖ ≤ e 0.0109 := by
    apply (rep.sub Represents.one).norm_le_exp_iff.mpr
    apply Growth.of_le_scalePower
    filter_upwards [Funding.floor, deskPoint_ev h hx] with i f c
    exact (d c f).trans (by bursar f)
  exact ⟨
    fun j => aux (r.fst.cget (represents_reprSeq j))
      (fun c f => re_close ((c.assured f _).bill.dr _)),
    fun j => aux (r.snd.cget (represents_reprSeq j))
      (fun c f => re_close ((c.assured f _).bill.dv _))⟩

attribute [local instance] gates

lemma badge_represents {x X} (h : (tray a).Ok x) (hx : Represents X x) :
    Represents (fun i => plate i a (shop i a (fresh i) (X i).1 (X i).2)) (badge a x) := by
  cases a
  · exact (tray_represents h hx).fst
  · exact tray_represents h hx

lemma valid {x} (h : (tray a).Ok x) :
    ResponseSwitch.Valid (badge a x).1 (badge a x).2
      (fun s => ((dial a s).out x).1) (fun s => ((dial a s).out x).2) := by
  obtain ⟨X, hx⟩ := exists_represents x
  refine ⟨_, _, (fun i s => (Booth.dial i a s (X i)).1),
    (fun i s => (Booth.dial i a s (X i)).2),
    (badge_represents h hx).fst, (badge_represents h hx).snd,
    (fun s => (dial_represents (s := s) h hx).fst),
      (fun s => (dial_represents (s := s) h hx).snd), ?_⟩
  filter_upwards [Funding.floor, deskPoint_ev h hx] with i f c
  exact c.deck f

lemma boost {x} (h : (tray .late).Ok x) : LaneUnit (((tray .late).out x).2.2) := by
  exact fun j => um_eq_one (((gains h).2 j).trans_lt (by trop))

/-- Calibrated console. -/
lemma deskLaw : DeskLaw where
  dial h _ := h
  valid := valid
  boost := boost

end Opera
end Lookup

/-! ## Erasure -/

variable [Width]

abbrev dust (i : ℕ) := (0.9 : ℝ) ^ (Width.table i).K

lemma dust_nn (i) : 0 ≤ dust i := by unfold dust; positivity

variable [Scale] {i : ℕ} {a : Phase}

abbrev Stain (i) (a) (g g' : Goods (Width.table i) a) := Smudge g g' (dust i)

namespace Stain

variable {g g' : Goods (Width.table i) a}

lemma plate (h : Stain i a g g') : ‖Booth.plate i a g - Booth.plate i a g'‖ ≤ dust i := by
  apply max_le
  · exact (pi_norm_le_iff_of_nonneg (dust_nn _)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (dust_nn _)).mpr fun k => re_close (h.table j k)
  · exact (pi_norm_le_iff_of_nonneg (dust_nn _)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (dust_nn _)).mpr fun k => re_close (h.target j k)

lemma tray (h : Stain i a g g') : ‖table i a g - table i a g'‖ ≤ dust i := by
  cases a
  · exact max_le h.plate (max_le
      ((pi_norm_le_iff_of_nonneg (dust_nn _)).mpr fun j => re_close (h.dr j))
      ((pi_norm_le_iff_of_nonneg (dust_nn _)).mpr fun j => re_close (h.dv j)))
  · exact h.plate

lemma dial (h : Stain i a g g') : ‖lit i a g - lit i a g'‖ ≤ dust i :=
  max_le ((pi_norm_le_iff_of_nonneg (dust_nn _)).mpr fun j => re_close (h.lit j))
    ((pi_norm_le_iff_of_nonneg (dust_nn _)).mpr fun j => re_close (h.knob j))

lemma wand {g g'} (h : Stain i .early g g') : ‖wandOf i g - wandOf i g'‖ ≤ dust i :=
  (pi_norm_le_iff_of_nonneg (dust_nn _)).mpr fun j => re_close (h.copy j)

end Stain

variable [p : Params] [Rental] [Roster] [Fleet] [Grimoire]

lemma dust_rapid [Funding] : Rapid dust := by
  apply (PhysicalCascade.rapid_exp_neg (p.S_pos 401)).mono
  filter_upwards [Funding.floor] with i f
  rw [Real.norm_of_nonneg (dust_nn i)]
  refine le_trans ?_ (le_abs_self _)
  rw [dust, ← Real.rpow_natCast, f.pins.K,
    Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp, ← neg_le_neg_iff, neg_neg, ← neg_mul]
  have k : 0.1 ≤ -Real.log 0.9 := by
    rw [← neg_le_neg_iff, neg_neg]
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 0.9)).trans (by norm_num)
  exact le_trans (by bursar f) (mul_le_mul_of_nonneg_right k (by bursar f))

/-! ## Late erasure, actual proxy and oracle lookups -/

namespace Floor
variable (f : Floor i)
include f

lemma forget {w v} (h : WeatherPoint i a w) (g : WeatherPoint i a v)
    (e : window i a .forge w = window i a .forge v)
    {s : Paintpot i} {x y} (hx : s.Paid (shout i a x)) (hy : s.Paid (shout i a y)) :
    ∀ t ∈ shade a, ‖flash i a (w, x) t - flash i a (v, y) t‖ ≤ (Root.system i).V * dust i := by
  intro t ht
  refine (f.feedback a).compare (h.emit f .closed ⟨_, hx⟩).dispatch.cadence
    (g.emit f .closed ⟨_, hy⟩).dispatch.cadence (dust_nn _) (fun _ => ?_)
  have p := (h.suit.closed f.license)
  have q := (g.suit.closed f.license)
  unfold Pass at p
  unfold window at e
  dsimp only [report]
  rw [e] at p ⊢
  exact (f.license.forge a).forget p q hx hy t (Ico_subset_Icc_self ht)

lemma erase {w v x y} (h : DeskPoint i a w x) (g : DeskPoint i a v y)
    (e : window i a .forge w = window i a .forge v)
    (q : EqOn x y (shade a)) (s) :
    Stain i a (shop i a s w x) (shop i a s v y) := by
  have p := h.pass f
  unfold Pass at p
  unfold shop report
  unfold window at e
  rw [e] at p ⊢
  have z : EqOn (tape i x) (tape i y) (shade a) := by
    intro t ht; unfold tape; rw [q ht]
  exact (f.license.forge a).erase p (g.pass f) (s.paid a) (s.paid a) z

end Floor

namespace Opera
variable [Funding]

lemma flash_suffix {s x y} (h : (flash a s).Ok x) (g : (flash a s).Ok y)
    (e : Fixed a x.1 y.1) :
    Suffix a ((flash a s).out x) ((flash a s).out y) := by
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨v, hv, k⟩ := fixed_patch hx.fst e
  obtain ⟨u, hu⟩ := exists_represents y.2
  refine suffix_rapid ((flash_quote a s).rep h hx)
    ((flash_quote a s).rep g (hv.prod hu))
    ((polyGrowth_scalePower Expo.visc).mul_rapid dust_rapid) ?_
  filter_upwards [Funding.floor, weatherPoint_ev h.1 hx.fst, weatherPoint_ev g.1 hv,
      shout_paid h.2 hx.snd, shout_paid g.2 hu] with i f l r j m
  exact f.forget l r (k i) j m

lemma flash_return {s x x' y y'} (h : (flash a s).At x y)
    (g : (flash a s).At x' y') (e : FixedDot a x.l x'.l) :
    SuffixDot a y y' := by
  refine ⟨by rw [← h.val, ← g.val]; exact flash_suffix h.ok g.ok e.1, ?_⟩
  intro t ht
  let u := flash_stable a s
  let L := (MCad.eval t).comp (show Fax.X →L[𝓡] _ from SmTime.trace)
  apply congrArg Prod.snd (((u.shoots h).clm L).eq ((u.shoots g).clm L) ?_)
  filter_upwards [u.near h.ok, u.near g.ok] with z hz gz
  exact flash_suffix hz gz (fixed_beam e z) ht

lemma DeskQuote.indelible {B : VS} [∀ i, SeminormedAddCommGroup (B.raw i)]
    [∀ i, NormedSpace ℝ (B.raw i)] [ModelNorm B.X B.raw]
    {u} (h : DeskQuote a B u)
    (compare : ∀ {i w v x y},
      (∀ s, Stain i a (shop i a s w x) (shop i a s v y)) →
      ‖u i (w, x) - u i (v, y)‖ ≤ dust i) :
    Indelible a (Arrow.rising _ _ (deskOk a) u) := by
  refine h.regular.indelible fun x y h₁ h₂ e q => ?_
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨v, hv, k⟩ := fixed_patch hx.fst e
  obtain ⟨z, hz, l⟩ := suffix_patch hx.snd q
  refine ((h.rep h₁ hx).eq_iff (h.rep h₂ (hv.prod hz))).mpr (dust_rapid.mono ?_)
  filter_upwards [Funding.floor, deskPoint_ev h₁ hx, deskPoint_ev h₂ (hv.prod hz)] with i f c d
  exact (compare (f.erase c d (k i) (l i))).trans (le_abs_self _)

lemma tray_return (a) : Indelible a (tray a) :=
  (tray_quote a).indelible fun h => (h (fresh _)).tray

lemma dial_return (a s) : Indelible a (dial a s) :=
  (dial_quote a s).indelible fun h => (h (ask _ (.bank a) (reprSeq s _))).dial

lemma wand_return (s) : Indelible .early (wand s) :=
  (wand_quote s).indelible fun h => (h (ask _ .data (reprSeq s _))).wand

end Opera

/-! ## Substitution of actual goods at a lookup -/

/-- Oracle receipts at the actual proxy, comparing actual goods
to nominal. Cords are exact; the other outputs are rapidly close. -/
structure EncoreGoods (i) (a) (s : Paintpot i)
    (w : (Weather a).raw i) (x : Fax.raw i) (g : Goods (Width.table i) a) : Prop where
  deskPoint : DeskPoint i a w x
  real : g.Real
  assured : Assured i a s g
  stain : Stain i a g (shop i a s w x)
  cord : g.cord = (shop i a (fresh i) w x).cord

lemma WeatherPoint.exchange {w y} (h : WeatherPoint i a w) (f : Floor i)
    {s : Paintpot i} (hy : s.Paid (shout i a y)) :
    EncoreGoods i a s w (flash i a (w, y)) (fire i a w none (shout i a y)).data := by
  have ready : Forge.Ready (shout i a y) := ⟨_, hy⟩
  have n := h.ignite f .closed ready (shout_test y)
  have q := n.encore.dispatch
  have c : DeskPoint i a w (flash i a (w, y)) := ⟨h, by
    rw [Booth.flash, send_post]; exact q.eqn ▸ q.clear⟩
  refine ⟨c, n.reality, (f.license.forge a).trusted (h.suit.closed f.license) hy, ?_, ?_⟩
  · rw [← h.plug f ready]
    exact (f.license.forge a).erase (c.pass f) (c.pass f) hy (s.paid a) (fun _ _ => rfl)
  · rw [← h.plug f ready]
    exact ((f.license.forge a).locality (c.pass f) ready (Forge.ready_issue (fresh i) a)).cord

variable [Funding]

/-- An episode at the actual preset. -/
structure Album (a) (s : Tags a) (x : (Desk a).X) (X : ∀ i, (Desk a).raw i)
    (g : ∀ i, Goods (Width.table i) a) : Prop where
  rep : Represents X x
  replay : Ev i, EncoreGoods i a (preset i a s) (X i).1 (X i).2 (g i)

namespace Album

variable {s : Tags a} {x X g} (h : Album a s x X g)
include h

lemma tray (ok : (Opera.tray a).Ok x) :
    Represents (fun i => table i a (g i)) ((Opera.tray a).out x) := by
  refine (Opera.tray_represents ok h.rep).congr_rapid (dust_rapid.mono ?_)
  filter_upwards [Funding.floor, h.replay] with i f c
  simpa only [c.deskPoint.table f] using! c.stain.tray.trans (le_abs_self _)

lemma dial (ok : (Opera.dial a (setting a s)).Ok x) :
    Represents (fun i => lit i a (g i)) ((Opera.dial a (setting a s)).out x) := by
  refine (Opera.dial_represents ok h.rep).congr_rapid (dust_rapid.mono ?_)
  filter_upwards [Funding.floor, h.replay] with i f c
  simpa only [c.deskPoint.dial f, preset_bank] using! c.stain.dial.trans (le_abs_self _)

end Album

lemma Album.wand {s x X g} (h : Album .early s x X g)
    (ok : (Opera.wand s.2).Ok x) :
    Represents (fun i => wandOf i (g i)) ((Opera.wand s.2).out x) := by
  refine (Opera.wand_represents ok h.rep).congr_rapid (dust_rapid.mono ?_)
  filter_upwards [Funding.floor, h.replay] with i f c
  simpa only [c.deskPoint.wand f] using! c.stain.wand.trans (le_abs_self _)

end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes
