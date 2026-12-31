module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfCompression
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfAc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint

/-!
# Playability of local beam data

Both half-wave constructions (radiation field and right solution)
pass through this interface. `Play` describes a deck with symbol estimates
and support assumptions.

* Ambient estimates from the bank-controlled metric (`Cloud`).
* Symbol estimates for all parts of the beam symbols and their
  stamp expansions, including supports (`Hum`).
* Defect estimates given transport accuracy, through second order
  (see `lead_zero`, `err1_sym`, `err2_sym`).
* Joint regularity (`JDeck.reel` etc.).

The successor files Press and Turns concern
rigorous expansions and variations, respectively.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

set_option autoImplicit false

open Roll
open scoped Accelerate
set_option synthInstance.maxSize 512 -- products of normed spaces

attribute [local instance] Run.curr
open Function Gauge
variable [Run]

/-! ### Seats with symbol bounds -/

def windy (r : ℋ ℝ) (x : ℋ Aux) (p : ℋ Phase) : Seat Unit :=
  ⟨(), x, p, r, True⟩

def calm (p : ℋ Phase) := windy 1 0 p

variable {r : ℋ ℝ} {x : ℋ Aux} {p : ℋ Phase}

namespace Ac

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Bool}

lemma ofWind {f : ℋ (Aux → Phase → E)}
    (hf : N.g.Sym ⊤ (uncurry f) (x, p) (costs r) (gain (windy r x p) b)) :
    Ac (windy r x p) b (fun _ => f) :=
  ⟨fun n => (hf.uc n le_top).mono fun h => joint_const_param h, fun _ => hf⟩

lemma focus {f : ℋ (Phase → E)} (hf : Ac (calm p) b (fun _ _ => f)) :
    Air p (gain (calm p) b) f :=
  (hf.sym trivial).comp (x := p) (f := fun y => (0, y)) ((Fits.const _).prodMk Fits.id)

lemma unit {f : ℋ (Phase → E)} (hf : Ac (calm p) b (fun _ _ => f)) :
    Air p 1 f := (hf.weaken (show false ≤ b by cases b <;> decide)).focus

end Ac

lemma centered_wind {g : ℋ (Aux → Met)}
    (hp : Ev (Large p.1)) (hb : InBank (center (g x) p))
    (hg : N.g.Sym ⊤ (uncurry g) (x, pun p.1) (rawCosts r (pun p.1)) 1) :
    Centered (windy r x p) (fun _ => g) := by
  obtain ⟨hc, hj⟩ := fetch_sym hp hg
  exact ⟨hb, Ac.ofWind hc, Ac.ofWind hj, hj.val⟩

/-! ### Ambient conditions -/

/-- Metric bounds in punctured coordinates (no need to retain all
conditions on the background). -/
structure Cloud (g : ℋ Met) : Prop where
  metric (x : ℋ (X 4)) : Ev (x ≠ 0) → N.g.Sym ⊤ g x (fun _ => (len x)⁻¹) 1
  bank (x : ℋ (X 4)) : Ev (x ≠ 0) → InBank (g x)

lemma cloud_climate {g : ℋ Met} (hg : Climate g) : Cloud g where
  metric x hx := by simpa only [one_div] using hg.metric x hx
  bank _ hx := hg.banked hx

namespace Cloud
variable {g : ℋ Met} (hg : Cloud g)
include hg

lemma centered (hp : Ev (Large p.1)) : Centered (windy r x p) (fun _ _ => g) := by
  have hn := hp.mono fun h => h.ne
  exact centered_wind (g := fun _ => g) hp (hg.bank _ hn)
    ((hg.metric _ hn).comp (x := (x, pun p.1)) (f := Prod.snd)
      (fits_second (c := rawCosts r (pun p.1))))

lemma temporal : Ev (∀ x, x ≠ 0 → Temporal (g x)) :=
  Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => (hg.bank x hx).temporal

lemma good (hp : Active p) : Ev (Good g p) := by
  have hl := hp.large
  have hn := hl.mono fun h => h.ne
  evt [hn, hg.temporal, (hg.metric _ hn).uc 2 le_top,
    (u_mag hl).2.ne_zero, hp.hard.2.ne_zero] with hn ht hr hu hv
  refine ⟨?_, hr, hu, hv⟩
  exact ((pun_contDiff.continuous.comp continuous_fst).continuousAt
    (x := p) |>.eventually_ne hn).mono fun _ h => ht _ h

end Cloud

/-- Local data, before testing transport equations.
Amplitude-carrying quantities are supported in the scene. -/
structure Play (R : ℋ ℝ) (d : ℋ Deck) : Prop where
  radius : Radius R
  g : Cloud d.g
  bg : Cloud d.bg
  amp : Damped d.a 1 1
  mass : Damped d.m 1 1
  spin : Damped d.r 1 1
  quiet : Ev (∀ p, ¬scene R p → d.Quiet p)

variable {R : ℋ ℝ} {d : ℋ Deck}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℋ (Phase → E)}

lemma ac_damped (hf : Damped f 1 1) (p : ℋ Phase) :
    Ac (windy r x p) true (fun _ _ => f) := by
  apply Ac.fixedPhase
  simpa only [gain, windy, mul_one] using! hf p

/-- A bounded symbol supported in the scene. -/
structure Hum (R : ℋ ℝ) (f : ℋ (Phase → E)) : Prop where
  sym (p : ℋ Phase) : Air p 1 f
  quiet : Ev (∀ p, ¬scene R p → Muted p f)

lemma Hum.ac (hf : Hum R f) (p : ℋ Phase) : Ac (calm p) false (fun _ _ => f) :=
  Ac.fixedPhase (hf.sym p)

lemma Radius.unmask (h : Radius R) (hq : Ev (∀ p, ¬scene R p → Muted p f)) :
    Ev ((fun p => Deck.curtain R p • f p) = f) := by
  evt [hq, h.curtain_eq] with hq hc
  funext p
  by_cases hp : scene R p
  · rw [(hc p hp.1 hp.2).self_of_nhds, Pi.one_apply, one_smul]
  rw [(hq p hp).val, smul_zero]

lemma Radius.air_of_muted (h : Radius R)
    (hf : Active p → Air p r f) (hq : Ev (∀ p, ¬scene R p → Muted p f)) : Air p r f := by
  by_cases hp : Ev (scene R p)
  · exact hf (h.active_scene hp)
  rw [← Ev.not_iff] at hp
  apply Sym.zero.congr
  evt [hq, hp]
  exact hq p hp

lemma Hum.make {b : Bool} (hr : Radius R)
    (ha : ∀ {p : ℋ Phase}, Active p → Ac (calm p) b (fun _ _ => f))
    (hq : Ev (∀ p, ¬scene R p → Muted p f)) :
    Hum R f where
  quiet := hq
  sym _ := hr.air_of_muted (fun hp => (ha hp).unit) hq

end

namespace Play

variable (h : Play R d)
include h

lemma ready (hp : Active p) : Ready (calm p) (fun _ _ => d) :=
  ⟨hp, h.g.centered hp.large, h.bg.centered hp.large, ac_damped h.amp p,
   ac_damped h.mass p, ac_damped h.spin p⟩

lemma B : Hum R d.B :=
  .make h.radius (fun hp => (h.ready hp).B_ac) (h.quiet.mono fun h _ hn => (h _ hn).front0)

lemma b : Hum R d.b :=
  .make h.radius (fun hp => (h.ready hp).b_ac) (h.quiet.mono fun h _ hn => (h _ hn).b0)

lemma j : Hum R d.j :=
  .make h.radius (fun hp => (h.ready hp).j_ac) (h.quiet.mono fun h _ hn => (h _ hn).j0)

lemma last : Hum R d.last :=
  .make h.radius (fun hp => (h.ready hp).last_ac) (h.quiet.mono fun h _ hn => (h _ hn).end0)

section
variable {f : ℋ Field} (hf : Hum R f)
include hf

lemma stamp0 (w : List D) : Hum R (A₀ d.g f w) :=
  .make h.radius (fun hp => (h.ready hp).g.A0_ac hp (hf.ac _) w)
    (hf.quiet.mono fun h _ hn => (h _ hn).a0 _ w)

lemma stamp1 (w : List D) : Hum R (A₁ d.g d.K f w) :=
  .make h.radius (fun hp => (h.ready hp).g.A1_ac hp (hf.ac _) (h.ready hp).K_ac w)
    (hf.quiet.mono fun h _ hn => (h _ hn).a1 _ _ w)

lemma stamp2 (w : List D) : Hum R (A₂ d.g d.K f w) :=
  .make h.radius (fun hp => (h.ready hp).g.A2_ac hp (hf.ac _) (h.ready hp).K_ac w)
    (hf.quiet.mono fun h _ hn => (h _ hn).a2 _ _ w)

end

lemma reel_sym {ε : ℋ ℝ} (he : N.g.Dom ε 1) (p : ℋ Phase) :
    Air p 1 (d.reel R ε) :=
  (h.radius.reel_ac (s := calm p) (d := fun _ _ => d) (fun hp => h.ready hp) he).focus

lemma source_quiet : Ev (∀ p, ¬scene R p → Muted p d.source) :=
  h.quiet.mono fun h _ hn => (h _ hn).src

lemma source_damped : Damped d.source 1 1 := by
  intro p
  simp only [mul_one]
  exact h.radius.air_of_muted (fun hp => (h.ready hp).source_ac.focus) h.source_quiet

lemma reel_song (ε : ℋ ℝ) : Ev ((d.reel R ε).b = d.song ε) :=
  h.radius.unmask (h.quiet.mono fun h _ hn => (h _ hn).song0 ε)

lemma axle_sym (hp : Active p) :
    Air p 1 d.K := (h.ready hp).K_ac.focus

/-! ### Defect via transport -/

lemma lead_zero : Ev (R₀ d.bg d.g d.B = 0) := by
  suffices Ev (∀ x, R₀ d.bg d.g d.B x = 0) from this.mono fun h => funext h
  refine Ev.forall_iff.mpr fun p => ?_
  by_cases hp : Ev (scene R p)
  · exact (h.g.good (h.radius.active_scene hp)).mono fun G => Deck.lead_ok G
  rw [← Ev.not_iff] at hp
  evt [h.B.quiet, hp] with hq hp
  exact ((hq p hp).r0 _ _).val

lemma proj_sym (hp : Active p) :
    Air p 1 (proj d.g) :=
  ((h.ready hp).g.proj_ac hp).focus

lemma relay_sym (hp : Active p) {s : ℋ Spinning} (hs : Air p r s) :
    Air p r (fun x => relay d.g x (s x)) := by
  have hc : Air p 1 (fun _ => c⁻¹) :=
    Sym.const cinv_soft
  have hz (i : Polar) : Air p 1 (fun x =>
      send (center d.g x) (rootP d.g x) 0 (F d.g x i)) :=
    ((h.ready hp).g.send_ac hp i).focus
  have ht : Air p r (fun x => load (s x) (fun i =>
      send (center d.g x) (rootP d.g x) 0 (F d.g x i))) := by
    unfold load
    refine Sym.pi fun i => Sym.sum _ fun j _ => ?_
    simpa only [mul_one] using ((hs.apply i).apply j).smul (hz j)
  simpa only [one_mul] using! hc.smul ht

lemma err1_sym (ht : Active p → Air p r d.bad1) :
    Air p r d.err1 := by
  refine h.radius.air_of_muted (fun hp => ?_) (h.quiet.mono fun h _ hn => (h _ hn).e1)
  have hs := (ht hp).smul (h.proj_sym hp)
  simp only [mul_one] at hs
  apply (h.relay_sym hp hs).congr
  evt [h.g.good hp, (h.amp p).uc.ev_one le_top] with G ha
  filter_upwards [G.localize, ha.eventually (by decide)]
    with x G ha using Deck.first_ok G ha

lemma err2_sym (ht : Active p → Air p r d.bad2) :
    Air p r d.err2 := by
  refine h.radius.air_of_muted (fun hp => ?_) (h.quiet.mono fun h _ hn => (h _ hn).e2)
  have hs : Air p r (fun x => mm (d.bad2 x) (proj d.g x)) := by
    unfold mm
    refine Sym.pi fun i => Sym.pi fun j => Sym.sum _ fun k _ => ?_
    simpa only [mul_one] using
      (((ht hp).apply i).apply k).mul (((h.proj_sym hp).apply k).apply j)
  apply (h.relay_sym hp hs).congr
  evt [h.g.good hp, (h.spin p).uc.ev_one le_top] with G hr
  filter_upwards [G.localize, hr.eventually (by decide)]
    with x G hr using Deck.second_ok G hr

lemma bad2_sym (hp : Active p) : Air p 1 d.bad2 :=
  (h.ready hp).bad_ac.unit

lemma reel_support (ε : ℋ ℝ) :
    Ev (∀ p ∈ tsupport (d.reel R ε), p.1 ∈ tsupport (zone 0) ∧ p.2 ∈ band (4*R)) := by
  evt [h.radius.curtain_support] with hs
  have sub : tsupport (d.reel R ε) ⊆ tsupport (Deck.curtain R) :=
    closure_mono (fun _ hp hc => hp (by rw [Deck.reel, hc, zero_smul]))
  exact fun p hp => hs _ (sub hp)

end Play

/-! ### Families -/

section

variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A]

abbrev Pack {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (A → Phase → E)) : Prop :=
  Family (fun _ => Set.univ) f

/-- Joint regularity of a family of decks. Used with `Play` separately for
each parameter sequence. See `JDeck.reel`, `JDeck.poke`. -/
structure JDeck (D : ℋ (A → Deck)) : Prop where
  bg : JMet (fun a => (D a).bg)
  g : JMet (fun a => (D a).g)
  amp : Pack (fun a => (D a).a)
  mass : Pack (fun a => (D a).m)
  spin : Pack (fun a => (D a).r)

def still (a : ℋ A) (p : ℋ Phase) : Seat A :=
  ⟨a, 0, p, 1, False⟩

variable {a : ℋ A}

lemma Ac.gather {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (A → Phase → E)}
    (hf : Pack f) (b : Bool) : Ac (still a p) b (fun a _ => f a) where
  joint n := by
    evt [hf n] with h
    exact (h a p trivial).comp (f := fun _ => Prod.snd) (x := (0, p))
      (joint_const_param contDiffAt_snd)
  sym := False.elim

lemma centered_still {g : ℋ (A → Aux → Met)}
    (hp : Ev (Large p.1))
    (hg : Cloud (g a 0))
    (hj : ∀ n : ℕ, Ev (Joint n (fun a => uncurry (g a)) a (0, pun p.1))) :
    Centered (still a p) g :=
  let k := hg.centered (r := 1) (x := 0) hp
  let h := fetch_joint (g := g) (s := still a p) hp hj
  ⟨k.bank, ⟨fun n => (h n).1, False.elim⟩, ⟨fun n => (h n).2, False.elim⟩, k.jet_val⟩

lemma centered_cool {g : ℋ (A → Met)}
    (hp : Ev (Large p.1))
    (hg : Cloud (g a))
    (hj : JMet g) :
    Centered (still a p) (fun a _ => g a) := by
  refine centered_still hp hg fun n => ?_
  evt [hj n, hp] with h hp
  exact (h a _ hp.ne).comp (f := fun _ => Prod.snd) (x := (0, pun p.1))
    (joint_const_param contDiffAt_snd)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Ac.bracket {b : Bool} {f : ℋ (A → Phase → E)}
    (hf : Ac (still a p) b (fun a _ => f a)) (n : ℕ) : Ev (Joint n f a p) := by
  evt [hf.joint n] with h
  exact h.comp (f := fun _ p => (0, p)) (x := p)
    (joint_const_param (contDiffAt_const.prodMk contDiffAt_id))

lemma packed [∀ [Cur], Nonempty A] {b : Bool} {f : ℋ (A → Phase → E)}
    (hf : ∀ (a : ℋ A) (p : ℋ Phase), Ac (still a p) b (fun a _ => f a)) :
    Pack f := by
  intro n
  simp only [Set.mem_univ, forall_const]
  exact Ev.forall_dep.mpr fun a => Ev.forall_iff.mpr fun p => (hf a p).bracket n

namespace JDeck

variable {D : ℋ (A → Deck)}

lemma ready (h : JDeck D) (ha : Play R (D a)) (hp : Active p) :
    Ready (still a p) (fun a _ => D a) :=
  ⟨hp, centered_cool hp.large ha.g h.g, centered_cool hp.large ha.bg h.bg,
    Ac.gather h.amp _, Ac.gather h.mass _, Ac.gather h.spin _⟩

lemma K_joint (h : JDeck D) (ha : Play R (D a)) (hp : Active p) (n : ℕ) :
    Ev (Joint n (fun a => (D a).K) a p) :=
  (h.ready ha hp).K_ac.bracket n

variable [∀ [Cur], Nonempty A] (h : JDeck D) (hd : ∀ a : ℋ A, Play R (D a))
include h hd

lemma source : Pack (fun a => (D a).source) := by
  have h_eq : Ev (∀ a, (fun p => Deck.curtain R p • (D a).source p) = (D a).source) :=
    Ev.forall_dep.mpr fun a => (hd a).radius.unmask (hd a).source_quiet
  have h_cut : Pack (fun a p => Deck.curtain R p • (D a).source p) :=
    packed fun a p => (hd a).radius.cut (s := still a p) (f := fun a _ => (D a).source)
      (fun hp => (h.ready (hd a) hp).source_ac)
  intro n
  evt [h_eq, h_cut n] with he hk
  rwa [funext he] at hk

lemma reel {ε : ℋ ℝ} (he : N.g.Dom ε 1) : Pack (fun a => (D a).reel R ε) :=
  packed fun a p => (hd a).radius.reel_ac (s := still a p)
    (d := fun a _ => D a) (fun hp => h.ready (hd a) hp) he

end JDeck

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path
