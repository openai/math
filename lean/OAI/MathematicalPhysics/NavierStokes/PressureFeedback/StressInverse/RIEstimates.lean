module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.World
public import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.Analysis.AsymptoticField.MovingDomain.ChebyshevExchange
import OAI.Analysis.AsymptoticField.ChartIntegration
import OAI.Analysis.AsymptoticField.NI


open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Moving linear operators -/

section Moving
variable {X Y E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {f : X → E} {F : X → E → Y}

include E₀

variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace Y Y₀]
  {S : MovingDomain.Sheet X} {u : X} {r A B : ℝ}

/-- Analogue of `LineExtensionBound.moving_of_linear`, through one derivative. -/
lemma Post.linear (hf : Post S u r f A) (hl : ∀ x, IsLinearMap 𝓡 (F x))
    (hF : ∀ y, ‖y‖ ≤ 1 → Post S u r (fun x => F x y) B) :
    Post S u r (fun x => F x (f x)) (A * B) :=
  resolve_moving (Post S u r · (A * B)) hl (fun _ _ => Post.add_same)
    fun _ hy l h => ((hf.clm l).mono (mul_le_of_le_one_left hf.nonneg h)).smul (hF _ hy)

end Moving

/-! ## Courier -/

section WithSecond
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Pay through two derivatives in direction `v`, with allowance factor
`max r 0` on the second. -/
structure Courier (S : MovingDomain.Sheet X) (v : X) (r : ℝ) (f : X → Y) (A : ℝ) : Prop where
  post : Post S v 1 f A
  dot : Post S v r (dirDerivWithin univ v f) A

namespace Courier
variable {S : MovingDomain.Sheet X} {v : X} {r A B : ℝ} {f : X → Y}

lemma mono (h : Courier S v r f A) (hle : A ≤ B) : Courier S v r f B :=
  ⟨h.post.mono hle, h.dot.mono hle⟩

lemma rate {s} (h : Courier S v r f A) (hle : r ≤ s) : Courier S v s f A :=
  ⟨h.post, h.dot.rate hle⟩

lemma restrict {T : MovingDomain.Sheet X}
    (h : Courier S v r f A) (hs : T.Sub S) : Courier T v r f A :=
  ⟨h.post.restrict hs, h.dot.restrict hs⟩

lemma clock {L : MovingDomain.Ledger AsymptoticVector3}
    {g : 𝓡 → Y} (h : Courier L.clock 1 r g A) (hok : L.OK) :
    Courier L.sheet (1, 0) r (fun p => g p.1) A :=
  ⟨h.post.from_clock hok, (h.dot.from_clock hok).congr hok.open_dom fun p hp =>
    ((h.post.cdAt (hok.time hp)).comp (x := p) HasRegularDerivAlongAt.id.fst).eqn⟩

variable [ModelVectorSpace Y Y₀]

lemma smul {a : X → 𝓡} (ha : Courier S v r a A) (hf : Courier S v r f B)
    (ho : IsOpen S.dom) (hr : 1 ≤ r) :
    Courier S v r (fun x => a x • f x) (A * B) :=
  ⟨ha.post.smul hf.post, ((ha.dot.smul (hf.post.rate hr)).add_same
    ((ha.post.rate hr).smul hf.dot)).congr ho fun _ hx =>
    ((ha.post.cdAt hx).smul (hf.post.cdAt hx)).eqn⟩

lemma add_same {g : X → Y} (hf : Courier S v r f A) (hg : Courier S v r g A)
    (ho : IsOpen S.dom) :
    Courier S v r (f + g) A :=
  ⟨hf.post.add_same hg.post, (hf.dot.add_same hg.dot).congr ho fun _ hx =>
    ((hf.post.cdAt hx).add (hg.post.cdAt hx)).eqn⟩

private lemma row [FiniteDimensional 𝓡 Y] (h : Courier S v r f A) (ho : IsOpen S.dom)
    {l : Y →L[𝓡] 𝓡} (hl : ‖l‖ ≤ 1) :
    Courier S v r (fun x => l (f x)) A := by
  refine mono ⟨h.post.clm l, (h.dot.clm l).congr ho fun _ hx =>
    ((h.post.cdAt hx).clm l).eqn⟩ (mul_le_of_le_one_left h.post.nonneg hl)

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

lemma linear {f : X → E} {F : X → E → Y}
    (hf : Courier S v r f A) (ho : IsOpen S.dom) (hr : 1 ≤ r)
    (hl : ∀ x, IsLinearMap 𝓡 (F x))
    (hF : ∀ y, ‖y‖ ≤ 1 → Courier S v r (fun x => F x y) B) :
    Courier S v r (fun x => F x (f x)) (A * B) :=
  resolve_moving (Courier S v r · (A * B)) hl (fun _ _ a b => a.add_same b ho)
    fun _ hy _ h => (hf.row ho h).smul (hF _ hy) ho hr

end Courier

end WithSecond

/-! ## Probe -/

section Probes
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Target ledger for moment profiles. -/
def site (X : Type) [NormedAddCommGroup X] [NormedSpace 𝓡 X] (c : MovingDomain.Clock) (b : ℝ) :
    MovingDomain.Ledger X where
  clock := c
  cap _ x := Geo.rod b • x
  dom := c.dom ×ˢ univ

variable {b G : ℝ} {c : MovingDomain.Clock}

lemma site_cap (hb : 0 < b) (t) (x : X) :
    ‖(site X c b).cap t x‖ = b * ‖x‖ := by
  rw [site]; dsimp; rw [norm_smul, Geo.norm_rod hb]

lemma site_ok (hc : c.OK) (hb : 0 < b) :
    (site X c b).OK where
  clock := hc
  time hp := hp.1
  mem hp hr := ⟨hc.mem hp.1 hr.1, mem_univ _⟩
  cap_eq _ _ := rfl
  linear _ := ⟨smul_add _, fun _ _ => smul_comm ..⟩
  upper := ⟨b, fun _ _ _ => (site_cap hb ..).le⟩
  lower := ⟨b⁻¹, fun _ _ _ => by rw [site_cap hb, inv_mul_cancel_left₀ hb.ne']⟩

variable {X₀ : ℕ → Type} [Model X X₀]

/-- A position `g` that can probe a ledger of (spatial) resolution `b`.

We have a price `G` on position through one time derivative,
so the time movements are small even at resolution `b` by the
narrowness assumption. And spatial movement is small on source
directions, by the assumed spatial derivative bound. -/
structure Probe (L : MovingDomain.Ledger AsymptoticVector3) (g : ST → X) (b G : ℝ) : Prop where
  ok : L.OK
  big : 1 ≤ b
  high : 1 ≤ G
  narrow : ∀ t ∈ L.clock.dom, b * (L.clock.span t * G) < 1
  post : Post L (1, 0) 1 g G
  step : ∀ p ∈ L.dom, ∀ v, ‖L.cap p.1 v‖ ≤ 1 → ‖dirDerivWithin univ (0, v) g p‖ ≤ b⁻¹

namespace Probe

variable {L : MovingDomain.Ledger AsymptoticVector3} {g : ST → X} (h : Probe L g b G)
include h

lemma bpos : 0 < b := zero_lt_one.trans_le h.big

lemma okSite : (site X L.clock b).OK := site_ok h.ok.clock h.bpos

lemma domain {p : ST} (hp : p ∈ L.dom) :
    (p.1, g p) ∈ (StressInverse.site X L.clock b).dom := ⟨h.ok.time hp, mem_univ _⟩

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

private lemma radSpace {p : ST} (hp : p ∈ L.dom)
    {v} (hv : ‖L.cap p.1 v‖ < 1) :
    ∃ a, b * a < 1 ∧ Fare (fun s => dirDerivWithin univ (0, v) g (p + s • (0, v))) a := by
  obtain ⟨c, hc, hw⟩ := MovingDomain.exists_dilator hv
  have ht := h.ok.time hp
  have hv' : ‖L.cap p.1 (c • v)‖ ≤ 1 := by rw [(h.ok.linear ht).map_smul, norm_smul]; exact hw.le
  -- Dilate for strict inequality; slice improvement gives full fare
  -- from the bound on real spatial derivatives.
  let a := ‖c‖⁻¹ * b⁻¹
  refine ⟨a, by unfold a; trop [hc, h.bpos], ?_⟩
  have hs : MovingDomain.LineExtensionBound (L.slice p.1)
    (fun x => dirDerivWithin univ (0, v) g (p.1, x)) a :=
    ((h.post.loan.filed.cd h.ok.sheet _).slice h.ok ht).improve_slice h.ok ht
      (mul_nonneg (by positivity) (inv_nonneg.mpr h.bpos.le))
      fun x hx => by
        unfold a
        rw [le_inv_mul_iff₀ (zero_lt_one.trans hc),
          ← norm_smul, ← dirDerivWithin_smul_dir]
        simpa using h.step (p.1, x) hx _ hv'
  exact (hs.fare ((h.ok.slice ht).ray hp hv)).congr fun _ _ => by cases p; simp

/-- On a ray, movements cost strictly less than site resolution allows. -/
lemma ray_shift {p v : ST} (r : MovingDomain.Ray L.sheet p v) :
    ∃ a, b * a < 1 ∧ Fare (fun s => g (p + s • v) - g p) a := by
  have hv := r.mem_dir h.ok.sheet
  have der : ∃ a, b * a < 1 ∧ Fare (fun s => dirDerivWithin univ v g (p + s • v)) a := by
    obtain ⟨t, v⟩ := v
    rcases hv with ⟨hv, ht⟩ | ⟨ht, hv⟩
    · cases (show v = 0 from hv)
      have hp := h.ok.time r.mem
      refine ⟨‖t‖ * G, ?_, ((LineExtensionBound.const MovingDomain.solo t).smul
        (h.post.one_dot.fare r)).congr ?_⟩
      · trop [h.ok.clock.norm_le hp ht, h.big, h.high, h.narrow _ hp]
      intro s _
      simp [← dirDerivWithin_smul_dir]
    · cases (show t = 0 from ht)
      exact h.radSpace r.mem hv
  obtain ⟨a, ha, hd⟩ := der
  refine ⟨a, ha, (hd.fare_of_deriv ((h.post.loan.fare r).ni.sub (.const _)) ?_).mono ?_⟩
  · intro s hs
    exact (hasDerivAt_dirDerivWithin_comp (h.post.germ (r.stays s hs)).diff
      (dc_affine ..)).sub_const _
  · simpa using hd.nonneg

/-- Pullback through a Probe preserves the full prices. -/
lemma carries : MovingDomain.Carries L.sheet (site X L.clock b) (fun p => (p.1, g p)) := by
  refine Carries.of_rays (NearlyInternalOn.id.fst.prod h.post.loan.ni)
    fun p v r => ?_
  obtain ⟨a, ha, hs⟩ := h.ray_shift r
  have ht := h.ok.time r.mem
  have hv : v.1 ∈ L.clock.width p.1 := by
    rcases r.mem_dir h.ok.sheet with h' | h'
    · exact h'.2
    · exact h'.1.symm ▸ h.ok.clock.zero ht
  have hr := (h.okSite.day ht).time_ray (h.okSite.day_mem (h.domain r.mem)) hv
  have hg : Fare (fun s => (site X L.clock b).cap p.1 (g (p + s • v) - g p)) (b * a) :=
    ((LineExtensionBound.const MovingDomain.solo (Geo.rod b)).smul hs).mono
      (by rw [Geo.norm_rod h.bpos])
  refine (Ledger.day_sub _ p.1).carries.comp
    ((hr.carries.shift_day h.okSite ht hg ha).congr ?_)
  exact fun s _ => by simp

end Probe

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma label_linear {f : 𝓡 × X → E} (p : 𝓡 × X) :
    IsLinearMap 𝓡 (fun v => dirDerivWithin univ (0, v) f p) :=
  ⟨fun _ _ => by rw [dirDerivWithin, dirDerivWithin, dirDerivWithin, ← map_add]; simp,
   fun _ _ => by rw [← dirDerivWithin_smul_dir]; simp⟩

variable {E₀ : ℕ → Type} [Model E E₀]

namespace Probe
variable {L : MovingDomain.Ledger AsymptoticVector3} {g : ST → X} (h : Probe L g b G)
include h

lemma prod {g' : ST → E} (h' : Probe L g' b G) :
    Probe L (fun p => (g p, g' p)) b G :=
  { h with
    post := (h.post.prod h'.post).mono (max_le le_rfl le_rfl)
    step := fun p hp v hv => by
      rw [(((h.post.germ hp).cdat _).prod ((h'.post.germ hp).cdat _)).eqn]
      exact max_le (h.step p hp v hv) (h'.step p hp v hv) }

lemma clock {f : 𝓡 → E} (hf : Post L.clock 1 1 f G) :
    Probe L (fun p => f p.1) b G :=
  { h with
    post := hf.from_clock h.ok
    step := fun p hp v _ => by
      rw [(((hf.germ (h.ok.time hp)).cdat _).comp
        (x := p) HasRegularDerivAlongAt.id.fst).eqn, dirDerivWithin]
      simpa using (inv_pos.mpr h.bpos).le }

private lemma dirDerivWithin_pull {f : 𝓡 × X → E} {r A : ℝ}
    (hf : Post (site X L.clock b) (1, 0) r f A)
    {p} (hp : p ∈ L.dom) :
    MovingDomain.dot (fun p => f (p.1, g p)) p =
      dirDerivWithin univ (1, 0) f (p.1, g p) + dirDerivWithin univ
        (0, MovingDomain.dot g p) f (p.1, g p) :=
  (((hf.germ (h.domain hp)).cdat _).comp (x := p) (f := fun t => (t.1, g t))
    (HasRegularDerivAlongAt.id.fst.prod (h.post.cdAt hp))).eqn.trans
    (by simp [MovingDomain.dot, dirDerivWithin, ← map_add])

end Probe

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] {A r : ℝ}

lemma Post.dirDerivWithin_price {S : MovingDomain.Sheet X} {u v : X} {f : X → E}
    (hf : Post S u r f A) (hs : S.OK) (hb : 0 ≤ b)
    (hv : ∀ t : 𝓡, ‖t‖ * b < 1 → ∀ x ∈ S.dom, t • v ∈ S.dir x) :
    Post S u r (dirDerivWithin univ v f) (A * b) where
  loan := hf.loan.dirDerivWithin_price hs hb hv
  dot := mul_assoc (max r 0) A b ▸
    (hf.dot.dirDerivWithin_price hs hb hv).congr fun _ hx => (hf.germ hx).dirDerivWithin_comm u v
  germ hx := (hf.germ hx).cd v

variable {f : 𝓡 × X → E}

lemma Post.site_dirDerivWithin
    (hf : Post (site X c b) (1, 0) r f A) (hc : c.OK) (hb : 0 < b)
    {v} (hv : ‖v‖ ≤ 1) :
    Post (site X c b) (1, 0) r (dirDerivWithin univ (0, v) f) (A * b) :=
  hf.dirDerivWithin_price (site_ok hc hb).sheet hb.le fun t ht p _ =>
    .inr ⟨smul_zero t, by rw [site_cap hb, Prod.smul_snd, norm_smul]; trop [hb, ht, hv]⟩

namespace Probe
variable {L : MovingDomain.Ledger AsymptoticVector3} {g : ST → X} (h : Probe L g b G)
include h

/-- Time derivative bill of a pullback: pay an extra resolution factor
for chain rule. -/
lemma pull (hf : Post (site X L.clock b) (1, 0) 1 f A) :
    Post L (1, 0) 1 (fun p => f (p.1, g p)) (A * b * G) := by
  have q := h.carries
  apply Post.make h.ok.sheet ((q.pull hf.loan).mono (by trop [h.big, h.high, hf.nonneg]))
  have vel := h.post.one_dot.moving_of_linear (fun _ _ => label_linear _)
    (fun _ hv => q.pull (hf.site_dirDerivWithin h.ok.clock h.bpos hv).loan)
  refine (((q.pull hf.one_dot).add vel).mono ?_).congr fun _ hp => h.dirDerivWithin_pull hf hp
  trop [h.big, h.high, hf.nonneg]

lemma pull_courier (accel : MovingDomain.LineExtensionBound L
    (MovingDomain.dot (MovingDomain.dot g)) G)
    (hf : Courier (site X L.clock b) (1, 0) 1 f A) :
    Courier L (1, 0) 1 (fun p => f (p.1, g p)) (A * (b * G) ^ 2) := by
  have ha := hf.post.nonneg
  refine ⟨(h.pull hf.post).mono (by trop [h.big, h.high, ha]), ?_⟩
  have hd : Post L (1, 0) 1 (MovingDomain.dot g) G :=
    ⟨h.post.one_dot, by simpa using accel, fun hp => (h.post.germ hp).cd _⟩
  have vel := hd.linear (fun _ => label_linear _)
    (fun _ hv => h.pull (hf.post.site_dirDerivWithin h.ok.clock h.bpos hv))
  refine (((h.pull hf.dot).add vel).mono ?_).congr
    h.ok.open_dom fun _ hp => h.dirDerivWithin_pull hf.post hp
  trop [h.big, h.high, ha]

end Probe
end Probes

/-! ## Price transfer

Priced moment profiles give posts (and couriers as applicable).
Their widths allow some extra room for dilating ledger directions.
-/

section Prices
variable
  {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelVectorSpace X X₀]
  {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
  {b G A : ℝ}

open Moments

/-- Space around ledger directions, for transferring price to ledger. -/
structure Larger (S : MovingDomain.Sheet X) (P : X → Set X) : Prop where
  ok : S.OK
  nonempty : S.dom.Nonempty
  room : ∀ x ∈ S.dom, ∀ v ∈ S.dir x,
    ∃ a : 𝓡, 1 < ‖a‖ ∧ a • v ∈ P x ∧ ∀ s ∈ MovingDomain.slit, P (x + s • v) = P x

namespace Larger
variable {S : MovingDomain.Sheet X} {P : X → Set X} (h : Larger S P) {f : X → Y}
include h

lemma loan (hf : RegularOn f S.dom)
    (hb : ∀ x ∈ S.dom, JetBound (P x) f x A) :
    MovingDomain.LineExtensionBound S f A := by
  obtain ⟨z, hz⟩ := h.nonempty
  refine .mk' (hb z hz).nonneg hf.ni fun {x v} hr => ?_
  obtain ⟨a, h1, hv, he⟩ := h.room x hr.mem v (hr.mem_dir h.ok)
  exact MovingDomain.fare_of_cjet hf h.ok.open_dom hr.stays
    (fun s hs => he s hs ▸ hb _ (hr.stays s hs)) h1 hv

variable [FiniteDimensional 𝓡 X] {e : X} {d : Prop}

lemma post (hf : RegularOn f S.dom)
    (hb : ∀ x ∈ S.dom, Paid d (P x) e f x A) :
    Post S e 1 f A :=
  .make h.ok (h.loan hf fun x hx => (hb x hx).jet)
    ((one_mul A).symm ▸ h.loan (hf.cds_univ h.ok.open_dom [_]) (fun x hx => (hb x hx).dot))

lemma courier (hf : RegularOn f S.dom)
    (hb : ∀ x ∈ S.dom, Paid True (P x) e f x A) :
    Courier S e 1 f A :=
  ⟨h.post hf hb, h.post (d := False) (hf.cds_univ h.ok.open_dom [_])
    fun x hx => ⟨(hb x hx).dot, (hb x hx).ddot trivial, False.elim⟩⟩

end Larger

variable [FiniteDimensional 𝓡 X]

lemma static_site {c : MovingDomain.Clock} (hc : c.OK) (hb : 0 < b)
    {f : X → Y} (hf : Regular f) (hj : ∀ x, JetBound (steps b⁻¹) f x A) :
    Post (site X c b).sheet (1, 0) 1 (fun p => f p.2) A := by
  have hs := site_ok (X := X) hc hb
  have ha := (hj 0).nonneg
  refine .make hs.sheet (.of_slice hs ha (hf.ni.comp (by fun_prop) (mapsTo_univ _ _))
      (fun t ht => (LineExtensionBound.slice_of_cjet hs ht ha
        (hf.mono (subset_univ _)) ?_).filed)
      ?_) (((LineExtensionBound.zero _).mono (by simpa)).congr ?_)
  · intro x _
    have he : {v | ‖(site X c b).cap t v‖ ≤ 1} = steps b⁻¹ :=
      ext fun v => by
        change ‖_‖ ≤ (1 : ℝ) ↔ ‖v‖ ≤ _
        rw [site_cap hb, ← le_div_iff₀' hb, one_div]
    exact he.symm ▸ hj x
  · intro p _ _ _
    exact (LineExtensionBound.const _ _).mono ((hj p.2).bound [] (by simp))
  · intro p _
    rw [(((hf.regAt Filter.univ_mem).cdat _).comp (x := p) HasRegularDerivAlongAt.id.snd).eqn,
      dirDerivWithin]; exact map_zero _

variable [Params] [HarmonicTransfer.FarApart]

abbrev Tier.bill (s : Tier) := Moments.bill s.G

omit [Scale] [HarmonicTransfer.FarApart] in
lemma Tier.bill_pos (s : Tier) : 0 < s.bill := pow_pos (Real.exp_pos _) _

namespace ProbeBudget
variable {d : ProbeBudget} {k : Rate}

abbrev arena (d : ProbeBudget) (X : Type) [NormedAddCommGroup X] [NormedSpace 𝓡 X] :=
  site X d.sundial d.tier.bill

omit [Model X X₀] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma Climate.arena (c : d.Climate) : (d.arena X).OK :=
  site_ok c.day_clock d.tier.bill_pos

lemma World.probe [HarmonicTransfer.Return.Baseline] (h : d.World) (e : d.Edition k) :
    Probe (d.press k) d.Y d.tier.bill d.tier.G := by
  have c := h.toClimate
  have r := c.edition_ribbon e
  have ok := c.edition_ok e
  refine ⟨ok, by ratify d.tier [], by ratify d.tier [], fun t ht => ?_,
    Post.make ok.sheet r.position ((one_mul d.tier.G).symm ▸ r.velocity), fun p hp v hv => ?_⟩
  · change _ * (d.clock.span t * _) < 1
    ratify d.tier [c.span ht.1]
  · have hm := c.yard_sub hp
    rw [← MovingDomain.frame_mulVec (c.move.reg.regAt (c.move.isOpen.mem_nhds hm))]
    cases e
    · exact h.look.shift p hm (c.timing.pier_active hp.1.2).le v hv
    · rename_i he
      have vsmall := ((cap_le d.tier.H_pos d.tier.H_payZ).mp hv).1
      refine (norm_mulVec_le ..).trans ?_
      ratify he [vsmall, (c.magazine_ribbon he).jac.bound hp]

namespace Station

variable {core Γ Γ' q w h j}
  (s : d.Station core Γ Γ' q w h j) (c : d.Climate)
include s c

section
lemma larger : Larger d.sundial.sheet (fun t => steps (w t)) where
  ok := c.day_clock.sheet
  nonempty := ⟨_, c.timing.act_days⟩
  room t ht v hv := by
    have le := c.clock.norm_le ht.1 hv
    obtain ⟨a, ha, hv⟩ := MovingDomain.exists_dilator (le.trans_lt (s.span _ ht))
    refine ⟨a, ha, (norm_smul ..).trans_le hv.le, fun u hu =>
      congrArg _ (s.variable_width _ ht _ ?_).symm⟩
    rw [Clock.same, add_sub_cancel_left]
    trop [le, MovingDomain.norm_le_of_slit hu]

omit [Model X X₀] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma room : Larger (d.arena X).sheet
    (fun p => steps (w p.1) ×ˢ steps d.tier.bill⁻¹) where
  ok := c.arena.sheet
  nonempty := ⟨(_, 0), c.timing.act_days, mem_univ _⟩
  room p hp v hv := by
    have hb := inv_pos.mpr d.tier.bill_pos
    rcases hv with ⟨he, hv⟩ | ⟨he, hv⟩
    · obtain ⟨a, ha, hs, heq⟩ := (s.larger c).room _ hp.1 _ hv
      refine ⟨a, ha, ⟨hs, ?_⟩, fun u hu => congrArg (· ×ˢ _) (heq _ hu)⟩
      rw [Prod.smul_snd, he, smul_zero]; exact (norm_zero.trans_lt hb).le
    · change ‖(site X d.sundial d.tier.bill).cap p.1 v.2‖ < 1 at hv
      rw [site_cap d.tier.bill_pos, ← lt_div_iff₀' d.tier.bill_pos, one_div] at hv
      obtain ⟨a, ha, hs⟩ := MovingDomain.exists_dilator hv
      refine ⟨a, ha, ⟨?_, (norm_smul ..).trans_le hs.le⟩, fun _ _ => by simp [he]⟩
      rw [Prod.smul_fst, he, smul_zero]; exact norm_zero.trans_le (s.prices.width _ hp.1).1
end

lemma priced {f : 𝓡 × X → Y} {dd : Prop}
    (hf : Priced d.tier.G d.days w dd f A) :
    Post (d.arena X).sheet (1, 0) 1 f A :=
  (s.room c).post hf.reg (fun _ hp => hf.paid _ hp.1 _)

lemma priced_courier {f : 𝓡 × X → Y}
    (hf : Priced d.tier.G d.days w True f A) :
    Courier (d.arena X).sheet (1, 0) 1 f A :=
  (s.room c).courier hf.reg (fun _ hp => hf.paid _ hp.1 _)

end Station
end ProbeBudget

end Prices

/-! ## Totals

Cost of integrating over the yard's fixed compact label marker.
Also used for smooth kernels, integrating out a second label. -/

variable [Params] [HarmonicTransfer.Return.Baseline]

omit [Scale] [Params] [HarmonicTransfer.Return.Baseline] in
private lemma frozen {X Z Y : Type} [Zero Y] {S : Set X} {Ω K : Set Z} {f : X × Z → Y}
    (hi : MovingDomain.Inside (S ×ˢ Ω) (S ×ˢ K) f) (x) (hx : x ∈ S) :
      MovingDomain.Inside Ω K (MovingDomain.freeze f x) :=
  fun _ hm hn => (hi ⟨hx, hm⟩ hn).2

namespace ProbeBudget.World

variable {d : ProbeBudget} (h : d.World)
  {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
include h

lemma total_dot {f : ST → Y} (hf : RegularOn f d.yard)
    (hi : MovingDomain.Inside d.yard (d.days ×ˢ d.body) f) :
    EqOn (deriv (d.total f)) (d.total (MovingDomain.dot f)) d.days := by
  intro t ht
  let c := h.toClimate
  rw [← MovingDomain.dirDerivWithin_deriv]
  refine (c.body_inset.cds_integral c.open_days c.open_omega hf
    (frozen hi) ht [1]).trans
    (congrArg spaceIntegral (indicator_congr fun x hx => ?_))
  exact (hf.regAt (c.open_yard.isOpen.mem_nhds
    (show (t, x) ∈ d.yard from ⟨ht, hx⟩))).dirDerivWithin_left 1

variable [HarmonicTransfer.FarApart] [FiniteDimensional 𝓡 Y] {A r : ℝ}

section Integral

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {S : MovingDomain.Sheet X} (ho : OpenRep S.dom)
  {f : X × AsymptoticVector3 → Y} (hf : RegularOn f (S.dom ×ˢ d.omega))
  (hi : ∀ x ∈ S.dom, MovingDomain.Inside d.omega d.body (MovingDomain.freeze f x))
include ho hf hi

private lemma lineExtensionBound_integral (ha : 0 ≤ A)
    (hz : ∀ z ∈ d.omega, MovingDomain.LineExtensionBound S (fun x => f (x, z)) A) :
    MovingDomain.LineExtensionBound S (fun x => spaceIntegral
      (d.omega.indicator (MovingDomain.freeze f x))) (d.tier.G ^ 3 * A) := by
  let c := h.toClimate
  have bound z (hm : z ∈ d.body) : ‖z‖ ≤ d.tier.G :=
    (h.look.label (d.act, z) (c.body_omega hm)).trans (by ratify d.tier [])
  refine LineExtensionBound.spaceIntegral
    (c.body_inset.extend ho c.open_omega hf hi).1.ni
    (Real.exp_pos _).le (fun x hx => (hi x hx).zero_large bound) (fun z => ?_)
  by_cases hm : z ∈ d.omega
  · exact (hz z hm).congr fun _ _ => indicator_of_mem hm _
  · exact ((LineExtensionBound.zero S).mono ha).congr fun _ _ => indicator_of_notMem hm _

open Filter Topology in
lemma post_integral [FiniteDimensional 𝓡 X] (ha : 0 ≤ A) {v}
    (hz : ∀ z ∈ d.omega, Post S v r (fun x => f (x, z)) A) :
    Post S v r (fun x => spaceIntegral (d.omega.indicator (MovingDomain.freeze f x)))
      (d.tier.G ^ 3 * A) := by
  let c := h.toClimate
  have reg := c.body_inset.reg_integral ho c.open_omega hf hi
  refine ⟨h.lineExtensionBound_integral ho hf hi ha (fun z hm => (hz z hm).loan),
    ?_, fun hx => reg.regAt (ho.isOpen.mem_nhds hx)⟩
  have diff := hf.sliceCds_left_open (ho.prod c.open_omega).isOpen [v]
  rw [mul_left_comm]
  refine (h.lineExtensionBound_integral ho diff ?_ (mul_nonneg (le_max_right ..) ha)
    (fun z hm => (hz z hm).dot)).congr
    fun _ hx => c.body_inset.cds_integral ho c.open_omega hf hi hx [v]
  refine fun x hx => MovingDomain.inside_iff.mpr fun z hm hn => ?_
  have e : (fun t => f (t, z)) =ᶠ[𝓝 x] (fun _ => 0) :=
    (ho.isOpen.eventually_mem hx).mono fun _ ht => (hi _ ht).eq_zero hm hn
  exact (MovingDomain.dirDerivWithin_congr e v).trans (HasRegularDerivAlongAt.const _).eqn

end Integral

variable {f : ST → Y}

lemma lineExtensionBound_total (hf : MovingDomain.LineExtensionBound d.journal f A)
    (hi : MovingDomain.Inside d.yard (d.days ×ˢ d.body) f) :
    MovingDomain.LineExtensionBound d.sundial (d.total f) (d.tier.G ^ 3 * A) :=
  let c := h.toClimate
  h.lineExtensionBound_integral c.open_days (hf.reg c.journal_ok.sheet)
    (frozen hi) hf.nonneg
    fun _ hx => hf.comp (press_alarm hx)

lemma post_total (hf : Post d.journal (1, 0) r f A)
    (hi : MovingDomain.Inside d.yard (d.days ×ˢ d.body) f) :
    Post d.sundial 1 r (d.total f) (d.tier.G ^ 3 * A) :=
  h.post_integral h.toClimate.open_days (hf.loan.reg h.toClimate.journal_ok.sheet)
    (frozen hi) hf.nonneg
    fun _ hx => hf.alarm hx

end ProbeBudget.World

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
