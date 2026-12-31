module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbPress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Movement of width envelopes

On positive depths a short chord seeing a point probes children of
no smaller depth scale (a consequence of the chosen direction near
the lower edge). Even when their *required radial width is very
narrow*, the probe widths suffice: there is an extra gain in varying
the chord displacement. This comes from comparing the valuation of
the gap to that of the child depth.

All calculations here are on live arcs: we only need the gains when
a weight is nonzero at least somewhere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc T.Glide Geo.Echo

variable [Zoom]

/-- Some structural facts about a cloud in the pocket chart. -/
structure Shape (c : Cloud) : Prop where
  pose {x} : x ∈ c.Z → ∃ p d, c.sees p d ∧ c.b.pocketChart p = x
  pos {p} : p ∈ c.b.pocketBand → c.b.pocketChart p ∈ c.Z → 0 < p 2
  row {p d} : c.sees p d → ∀ {q}, q ∈ (c.stool p d).rows → c.sees q d
  hol {p d} : c.sees p d → Hol c.b.pocketChart (box (c.stool p d).fee p)

variable {c : Cloud} {p : K4} {d w : ℝ}

theorem seated : p ∈ (c.stool p d).rows := ⟨mem_disc_self, mem_disc_self⟩

@[expose] def booth (c : Cloud) (p : K4) (d : ℝ) : Set K4 := box (c.stool p d).fee p

theorem booth_eq {q} (h : q ∈ c.booth p d) : c.booth q d = c.booth p d := box_eq h

theorem booth_row : c.booth p d ⊆ (c.stool p d).rows := Stool.box_subset seated

section

variable (v : c.Valid w) (S : c.Shape) {E : Move Sky}

/-- Width-following for an active gap. -/
private def Follows (c : Cloud) (p : K4) (d : ℝ) (m : Ping) : Prop :=
  ∀ q ∈ c.booth p d, ∀ h, m.weight q h ≠ 0 → ∃ d',
    c.sees (m.child q h) d' ∧ ∀ q' ∈ c.booth p d,
      m.child q' h ∈ c.booth (m.child q h) d'

variable {m : Ping} {ζ H ℓ : ℝ} {D : K}
  {check : K4 → K → K4 → Prop} {test : K4 → K4 → Prop}

-- Time widths are cheapest of all four. Thus variation of
-- the whole displacement, plus the two spatial widths, suffices.

private theorem drift {q q' u u' : K4} {d'}
    (hm : c.t d' ≤ c.t d) (hq : q' ∈ c.booth q d)
    (hv : High (c.t d') ((u' - q') - (u - q)))
    (hx : High (c.rx d') (u' 2 - u 2))
    (hy : High (c.ry d') (u' 3 - u 3)) :
    u' ∈ c.booth u d' := by
  have h i (hz : High (c.t d) (q' i - q i)) : High (c.t d') (u' i - u i) := by
    have hh := (hv.apply i).add (hz.mono hm)
    simp only [Pi.sub_apply] at hh
    exact (by convert hh using 1; abel)
  intro i; fin_cases i
  exacts [h 0 (hq 0), h 1 (hq 1), hx, hy]

include v S

private theorem follows_long (hp : c.sees p d)
    (hs : m.Long c.b.pocketChart (c.stool p d) ζ H (c.leg c.Z) check E)
    (hζ : ζ ≤ 0.004 * d) : Follows c p d m := by
  obtain ⟨_,_,ht,hy,_,_⟩ := v.fee _ _ hp
  intro q hq h hw
  have rq := booth_row hq
  have n : m.Near (c.stool p d) ζ H h := Ping.near rq hw
  obtain ⟨hb,hz⟩ := hs.legal rq hw
  refine ⟨d, ⟨hb,hz,hs.x rq n ▸ (S.row hp rq).2.2⟩, ?_⟩
  intro q' hq'
  have rq' := booth_row hq'
  have xx : High (c.rx d) (q' 2 - q 2) := Stool.high_x rq' rq
  have yy : High (c.ry d) (q' 3 - q 3) := Stool.high_y rq' rq
  have hv := hs.variation rq rq' n (xx.mono hy) (yy.mono ht)
  apply drift le_rfl (booth_eq hq ▸ hq') (hv.mono (by linarith only [hζ]))
  · rw [hs.x rq' n, hs.x rq n]
    exact xx
  · rw [hs.y rq' n, hs.y rq n, add_sub_add_right_eq_sub]
    exact yy

private theorem follows_short [FlowTheory] (hp : c.sees p d)
    (hs : m.Short c.b.pocketChart (c.stool p d) ζ H ℓ D (c.leg c.Z) test E)
    (hr : Rates (c.stool p d) ζ ℓ) (hℓ : 2 * ℓ ≤ d)
    (hD : 0 < D) (pD : ExactPrice (2 * ℓ) D) : Follows c p d m := by
  intro q hq h hw
  have rq := booth_row hq
  have pos := S.pos (S.row hp rq).1 (S.row hp rq).2.1
  obtain ⟨hb,hz⟩ := hs.legal rq hw
  obtain ⟨d', hd'⟩ := exists_exact (S.pos hb hz).ne'
  have seen : c.sees (m.child q h) d' := ⟨hb,hz,hd'⟩
  -- Either the child is broad, or it is very shallow;
  -- in the latter case we have a sharp directed gap law.
  obtain ⟨le, gain⟩ : d' ≤ d ∧ d' ≤ H + ℓ := by
    rcases le_or_gt d' (2*ℓ) with hl | hl
    · exact ⟨hl.trans hℓ, by linarith only [hl, hs.le_gap]⟩
    have hε : ExactPrice (2 * ℓ) (1e-8 * D) := by
      rw [← show K.real 1e-8 = 1e-8 by norm_num; rw [map_ofNat, one_div]]
      simpa only [zero_add] using (ExactPrice.real (c := 1e-8) (by norm_num)).mul pD
    have hsmall := (hd'.price.high hl).abs_lt hε.low
    rw [abs_of_pos (show 0 < 1e-8 * D by positivity)] at hsmall
    obtain ⟨lt, gap⟩ := hs.gap rq hw (.inr ((le_abs_self _).trans hsmall.le))
    exact ⟨(hd'.price.of_le pos.le lt.le).le (S.row hp rq).2.2.low,
      (hd'.price.of_le (sub_nonneg.mpr lt.le) (sub_le_self _ pos.le)).le gap.low⟩
  refine ⟨d', seen, ?_⟩
  intro q' hq'
  have rq' := booth_row hq'
  have xx : High (c.rx d) (q' 2 - q 2) := Stool.high_x rq' rq
  have yy : High (c.ry d) (q' 3 - q 3) := Stool.high_y rq' rq
  have ph := (hs.exact_price rq hw).price
  have ph' := ph.mono hs.le_gap
  have wake := Ping.awake rq hw
  obtain ⟨hv,hx⟩ := (FlowTheory.rides hs hr wake).variation rq rq' xx yy hs.le_gap ph
  obtain ⟨hd,_,ht,hy,_,_⟩ := v.fee _ _ hp
  obtain ⟨_,_,_,_,_,hg⟩ := v.fee _ _ seen
  have mt := v.mono.1 le
  have my := v.mono.2.2 le
  apply drift mt (booth_eq hq ▸ hq')
  · have low := le_min hy ht
    exact hv.mono (by linarith only [mt, low, hd, v.reg.width, hr.lt, hs.le_gap])
  · exact hx.mono (le_min (v.mono.2.1 le)
      (by linarith only [hg, my, gain, hs.le_gap, hr.pos]))
  · rw [(hs.ride wake).y rq' ph', (hs.ride wake).y rq ph', add_sub_add_right_eq_sub]
    exact yy.mono my

private theorem follows [FlowTheory] (H : c.Wish E) (hp : c.sees p d) :
    ∃ (m : Ping) (ζ ℓ : ℝ),
      m.Spec c.b.pocketChart (c.stool p d) ζ ℓ (c.leg c.Z) E ∧ Follows c p d m := by
  rcases H _ _ hp with ⟨ζ,h,hζ,m,hl⟩ | ⟨ζ,h,ℓ,D,hr,hℓ,hD,pD,m,hs⟩
  · exact ⟨m,_,_,hl.toSpec, follows_long v S hp hl hζ⟩
  · exact ⟨m,_,_,hs.toSpec, follows_short v S hp hs hr hℓ hD pD⟩

end

/-- Wrapper with row families. -/
@[expose] def reply (E : Move Sky) (f : Sky × K4 → KC) : Sky × K4 → KC :=
  fun z => E z.1 (fun x => f (z.1,x)) z.2

variable {E : Move Sky} {f : Sky × K4 → KC}

private theorem lifts_slice (hf : Lifts f) (a : Sky) : Lifts (fun x => f (a,x)) :=
  hf.comp ((.const a : Lifts fun _ : K4 => a).pair .id) (fun _ _ => trivial)

theorem Cool.reply [FlowTheory] (v : c.Valid w) (S : c.Shape)
    (H : c.Wish E) (hf : c.Cool f) (hl : Lifts f) : c.Cool (reply E f) where
  axial x hx α β ht hv := by
    obtain ⟨p,d,hp,rfl⟩ := S.pose hx
    obtain ⟨m,ζ,h,hm,_⟩ := follows v S H hp
    apply hm.congr _ _ seated (lifts_slice hl α) (lifts_slice hl β)
    exact fun k hk => hf.axial _ (hm.legal seated hk).2 _ _ ht hv
  wx p d hp t z u := by
    obtain ⟨m,ζ,h,hm,hw⟩ := follows v S H hp
    intro g hg bg
    have bg' : Set.MapsTo (fun i => (g i).2) delta (c.stool p d).rows :=
      fun _ hi => booth_row (bg hi).2
    let a i := ![t,z,(g i).1]
    refine (FlowTheory.mobile hm).arc a hg.2 bg' (fun i _ => lifts_slice hl (a i)) ?_
    rintro k ⟨i,hi,hk⟩
    obtain ⟨e,se,be⟩ := hw _ (bg hi).2 _ hk
    have arc : Arc (fun j => m.child (g j).2 k) :=
      hm.child_hol (Ping.near (bg' hi) hk) (Arc.pair hg.2 (.const k))
        (fun _ hj => ⟨bg' hj, mem_disc_self⟩)
    exact hf.wx _ _ se t z u (Arc.pair hg.1 arc)
      (fun _ hj => ⟨(bg hj).1, be _ (bg hj).2⟩)

/-- Vanishing when the move only probes empty inputs. In particular
a dark operator can use a wish with empty legs. -/
theorem Wish.reply_vanish (S : c.Shape) {R}
    (H : c.Wish E R) (hl : Lifts f) (h : ∀ a x, x ∈ R → f (a,x) = 0) :
    ∀ a x, x ∈ c.Z → reply E f (a,x) = 0 := by
  intro a x hx
  obtain ⟨p,d,hp,rfl⟩ := S.pose hx
  rcases H p d hp with ⟨_,_,_,_,m⟩ | ⟨_,_,_,_,_,_,_,_,_,m⟩ <;>
    exact m.toSpec.eq_zero _ seated (lifts_slice hl a)
      (fun k hk => h _ _ (m.legal seated hk).2)

end

/-!
# Ledger soundness at cloud widths
-/

section

open ZoomCalc Geo.Echo

variable [Zoom] {c : Cloud} {f g : Sky × K4 → KC}

/-- Small spacetime shifts stay within width. -/
structure Drifts (c : Cloud) (k : ℝ) : Prop where
  zone {h} : Price k h → ∀ x ∈ c.Z, x + h ∈ c.Z
  lift {h} : Price k h → ∀ {p d}, c.sees p d → ∀ {a : K → K4}, Arc a →
    Set.MapsTo a delta (c.booth p d) →
    ∃ b, Arc b ∧ Set.MapsTo b delta (c.booth p d) ∧
      ∀ i ∈ delta, c.b.pocketChart (b i) = c.b.pocketChart (a i) + h

theorem Cool.shift {k h} (D : c.Drifts k) (hf : c.Cool f) (ph : Price k h) :
    c.Cool (fun z => f (z.1,z.2 + h)) where
  axial _ hx := hf.axial _ (D.zone ph _ hx)
  wx p d hp t z v := by
    intro a ha ma
    obtain ⟨b,hb,mb,e⟩ := D.lift ph hp ha.2 (fun _ hi => (ma hi).2)
    have r := hf.wx _ _ hp t z v (Arc.pair ha.1 hb)
      (fun _ hi => ⟨(ma hi).1, mb hi⟩)
    exact r.congr fun i hi => by simp only [e i hi]

theorem Cool.const (z : KC) : c.Cool (fun _ => z) where
  axial _ _ _ _ _ _ := rfl
  wx _ _ _ _ _ _ := .const _

theorem Cool.mul (hf : c.Cool f) (hg : c.Cool g) : c.Cool (f * g) where
  axial x hx a b ha hb := congrArg₂ (· * ·) (hf.axial x hx a b ha hb) (hg.axial x hx a b ha hb)
  wx p d hp t z v := (hf.wx p d hp t z v).mul (hg.wx p d hp t z v)

open Hull

variable [HullTheory]

theorem tape_stable (S : c.Shape) (n) : Stable (c.tape n) := by
  apply stable.congr (P := Hull (c.tape n))
  intro f
  refine ⟨fun h => ⟨h.good, ⟨?_,?_⟩⟩, fun hf => mem hf hf.1⟩
  · intro x hx a b ht hv
    exact (h.elim (stable_eqAt () (a,x) () (b,x)) fun _ hg g =>
      ⟨g,hg.2.axial x hx a b ht hv⟩).2
  intro p d hp t z v g hg mg
  have s : Arc (fun i => (![t,z,(g i).1], c.b.pocketChart (g i).2)) := by
    refine ⟨?_, S.hol hp hg.2 (fun _ hi => (mg hi).2)⟩
    intro j; fin_cases j
    exacts [.const _, .const _, hg.1]
  exact (h.elim (stable_arc () s) fun _ hu u => ⟨u, hu.2.wx p d hp t z v hg mg⟩).2

theorem shift_normal (h : K4) :
    IsNormal (Strip.shift (β := Unit) (ρ := Fin 3) h) :=
  normal_pull id (fun _ => LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const h)))

theorem banking [FlowTheory] {w k} (v : c.Valid w) (S : c.Shape) (D : c.Drifts k)
    {r : Track Sky} (hr : r.Clear (fun b : Unit × Sky => b.2))
    (hc : ∀ f ∈ r.cue, c.Cool (Function.uncurry f))
    (he : ∀ E ∈ r.move, c.Wish E)
    (n) : r.Bank Prod.snd n c.tape where
  sound := {
    down := MI.down_size n
    stable _ := tape_stable S _
    one := ⟨fun _ => LiftsOn.const 1, Cool.const 1⟩
    mul _ hf hg := ⟨fun _ => (hf.1 _).mul (hg.1 _), hf.2.mul hg.2⟩
    signal hm := ⟨hr.1 _ hm, hc _ hm⟩
    echo hm _ hf := ⟨(hr.2 _ hm).good hf.1, hf.2.reply v S (he _ hm) (hf.1 ())⟩
    translate := ⟨k, fun _ hf h ph => ⟨(shift_normal h).good hf.1, hf.2.shift D ph⟩⟩
  }
  mono _ _ _ hf := hf

end

/-!
# Waking a ledger

We add new moves to an existing calculation, which had required widths
only on a smaller zone `J`. Sufficient for reuse:

* The old moves are good for widths on a broader zone.
  And they can take their children in `R` if their observation is in
  `R`, a remainder completing `J` to the broader zone.
* The new moves are good for widths on `J`; dark on `R`.

Then we can soundly add fresh terms: good widths on `J`, zero on `R`.

The mechanism lets us exploit positivity of depths (width gain through
short chords) even as we inherit **through** a region edge. Cf. the
continuation of widths after quiet completion in ADS `dstations`.
-/

section

open ZoomCalc Geo.Echo Hull

variable [Zoom]

@[expose] def sub (c : Cloud) (J : Set K4) : Cloud := {c with Z := J}

section
variable (c : Cloud) (J R : Set K4)

@[expose] def Fresh (f : Strip Unit (Fin 3)) : Prop :=
  (c.sub J).Cool (f ()) ∧ ∀ a x, x ∈ R → f () (a, x) = 0

@[expose] def wake (l : Ledger) : Ledger :=
  fun d => Hull (fun f => l d f ∨ c.Fresh J R f)

/-- Structural facts used here, including small-shift tolerance. -/
structure Complete : Prop where
  valid : ∃ w, c.Valid w
  shape : c.Shape
  drift : ∃ k, c.Drifts k

/-- Criterion to wake a ledger. Cases of `old` use sky map `π`.
New track `r` has no cues here. -/
structure Cross (old : Track Sky) (π : Sky → Sky) (r : Track Sky)
    (n : ℕ) (l : Ledger) : Prop where
  broad : c.Complete
  left : (c.sub J).Complete
  right : (c.sub R).Complete
  cover : c.Z = J ∪ R
  uses : old.Bank (π ∘ Prod.snd) n l
  width {d : MI Unit} {f} : d.size ≤ n → l d f → (c.sub J).Cool (f ())
  clear : r.Clear (fun z : Unit × Sky => z.2)
  empty : r.cue = ∅
  mix (E) : E ∈ r.move →
    (c.Wish E ∧ (c.sub R).Wish E ∧ ∃ E' ∈ old.move, E = E' ∘ π) ∨
    ((c.sub J).Wish E ∧ (c.sub R).Wish E ∅)

end

variable {c : Cloud} {J R : Set K4} {old : Track Sky} {π : Sky → Sky} {r : Track Sky}
  {n : ℕ} {l : Ledger} {d : MI Unit} {f g : Strip Unit (Fin 3)}

theorem Fresh.wake (h : c.Fresh J R f) (good : Good f) :
    c.wake J R l d f := mem (.inr h) good

private theorem Fresh.mul (hf : c.Fresh J R f) (hg : (c.sub J).Cool (g ())) :
    c.Fresh J R (f * g) :=
  ⟨hf.1.mul hg, fun a x hx => by rw [Pi.mul_apply, Pi.mul_apply, hf.2 a x hx, zero_mul]⟩

theorem Cool.sub {F} (hf : c.Cool F) (h : J ⊆ c.Z) :
    (c.sub J).Cool F where
  axial x hx := hf.axial x (h hx)
  wx p d hp := hf.wx p d ⟨hp.1, h hp.2.1, hp.2.2⟩

namespace Cross
variable (h : c.Cross J R old π r n l)
include h

private theorem glue (hf : c.Fresh J R f) : c.Cool (f ()) where
  axial x hx a b ht hv := by
    rw [h.cover] at hx
    rcases hx with hx | hx
    · exact hf.1.axial x hx a b ht hv
    · rw [hf.2 a x hx, hf.2 b x hx]
  wx p d hp t z v := by
    have hz := hp.2.1
    rw [h.cover] at hz
    rcases hz with hz | hz
    · exact hf.1.wx p d ⟨hp.1, hz, hp.2.2⟩ t z v
    · have s : (c.sub R).sees p d := ⟨hp.1, hz, hp.2.2⟩
      apply (Hol.const 0).congr
      intro g hg
      exact (hf.2 _ _ (h.right.shape.row s (booth_row hg.2)).2.1).symm

theorem keep (hd : d.size ≤ n) (hf : l d f) :
    c.wake J R l d f :=
  mem (.inl hf) ((h.uses.sound.stable hd).good hf)

private theorem cool_atom (hd : d.size ≤ n) (hf : l d f ∨ c.Fresh J R f) :
    (c.sub J).Cool (f ()) :=
  hf.elim (h.width hd) (fun v => v.1)

variable [HullTheory]

theorem cool (hd : d.size ≤ n) (hf : c.wake J R l d f) :
    (c.sub J).Cool (f ()) :=
  (Hull.elim hf (tape_stable h.left.shape d) fun _ hx good =>
    ⟨good, h.cool_atom hd hx⟩).2

private theorem mul {e} (hde : (d + e).size ≤ n)
    (hf : c.wake J R l d f) (hg : c.wake J R l e g) :
    c.wake J R l (d+e) (f*g) := by
  have le := hde
  rw [MI.size_add] at le
  refine Hull.mul hf hg ?_
  intro x y hx hy fx gy
  have good := (normal_mul fx).good gy
  refine mem ?_ good
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact .inl (h.uses.sound.mul hde hx hy)
    · rw [mul_comm]
      exact .inr (hy.mul (h.width (by omega) hx))
  · exact .inr (hx.mul (h.cool_atom (by omega) hy))

private theorem echo [FlowTheory] {E} (he : E ∈ r.move)
    (hd : d.size ≤ n) (hf : c.wake J R l d f) :
    c.wake J R l d (Track.echo Prod.snd E f) := by
  have norm := h.clear.2 E he
  refine Hull.map hf norm ?_
  intro g hg good
  refine mem ?_ (norm.good good)
  rcases h.mix E he with ⟨big, tail, e, me, rfl⟩ | ⟨small, dark⟩
  · rcases hg with hg | hg
    · exact .inl (h.uses.sound.echo me hd hg)
    · obtain ⟨_, v⟩ := h.broad.valid
      have reply := (h.glue hg).reply v h.broad.shape big (good ())
      exact .inr ⟨reply.sub (by rw [h.cover]; exact Set.subset_union_left),
        tail.reply_vanish h.right.shape (good ()) hg.2⟩
  · obtain ⟨_, v⟩ := h.left.valid
    exact .inr ⟨(h.cool_atom hd hg).reply v h.left.shape small (good ()),
      dark.reply_vanish h.right.shape (good ()) (fun _ _ hh => hh.elim)⟩

theorem bank [FlowTheory] : r.Bank Prod.snd n (c.wake J R l) where
  sound := {
    down := MI.down_size _
    stable _ := stable
    one := h.keep (by rw [MI.size_zero]; exact Nat.zero_le _) h.uses.sound.one
    mul := h.mul
    signal hx := by rw [h.empty] at hx; exact hx.elim
    echo := h.echo
    translate := by
      obtain ⟨a, s⟩ := h.uses.sound.translate
      obtain ⟨b, L⟩ := h.left.drift
      obtain ⟨d, T⟩ := h.right.drift
      refine ⟨max a (max b d), ?_⟩
      intro i y hi hy x px
      refine Hull.map hy (shift_normal x) ?_
      intro z hz good
      refine mem ?_ ((shift_normal x).good good)
      rcases hz with hz | hz
      · exact .inl (s hi hz x (px.mono (le_max_left ..)))
      · have pr := px.mono (le_max_right ..)
        exact .inr ⟨hz.1.shift L (pr.mono (le_max_left ..)),
          fun _ _ hm => hz.2 _ _ (T.zone (pr.mono (le_max_right ..)) _ hm)⟩
  }
  mono le hle _ hf :=
    Hull.elim hf stable fun _ hg good =>
      mem (hg.imp_left (h.uses.mono le hle)) good

end Cross
end

/-!
# Viewing a width envelope

Testing by rays; equivalence with a condition without sky rotation;
taking real parts.
-/

open ZoomCalc Silo Rotate
open scoped Matrix

variable [Zoom] {c : Cloud} {w : ℝ}

private theorem spike [ArcTheory] (f : Sky → KC) (h : ∀ g : K → Sky, Arc (f ∘ g))
    (a b : Sky) : f a = f b := by
  classical
  let g (t : K) := if t = 0 then a else b
  obtain ⟨t, ht, e⟩ := arc_exists_test (fun _ : Unit => (h g).sub (Arc.const (f b))) zero_lt_one
  refine eq_of_price fun p => ?_
  simpa only [g, Function.comp_apply, ite_true] using
    e () p (by rw [Function.comp_apply, show g t = b from ite_eq_right ht.ne_zero, sub_self]; exact Price.zero)
      0 Price.zero

theorem cool_of_rays [ArcTheory] (S : c.Shape) {f} (h : Tabs.Cue c.rays f) : c.Cool f where
  axial x hx a b _ _ := by
    obtain ⟨p, d, hp, rfl⟩ := S.pose hx
    exact spike (fun z => f (z, _)) (fun g =>
      h.ray ⟨g, fun _ => p, d, .const _, hp, fun _ _ => mem_box_self, rfl⟩) a b
  wx p d hp t z v := by
    intro g hg mg
    have b0 := (mg zero_mem_delta).2
    refine h.ray ⟨fun i => ![t, z, (g i).1], fun i => (g i).2, d, hg.2,
      S.row hp (booth_row b0), ?_, rfl⟩
    exact fun _ hi => (booth_eq b0).symm.subset (mg hi).2

private theorem rot (z x) : (Iso.az 0 z).pos x = AxK.rot z x := by
  rw [Iso.pos_az, add_zero]
  funext i; fin_cases i <;> rfl

private theorem rotM (z) : (Iso.az 0 z).m = AxK.rotM z := by
  apply Matrix.ext
  intro i j; fin_cases i <;> fin_cases j <;> rfl

private theorem real_mat (i : Iso) (b : KM) :
    (i.mat b).map KC.re = i.m * b.map KC.re * i.mᵀ := by
  apply Matrix.ext; intro j k
  simp only [Iso.mat, Matrix.map_apply, Matrix.mul_apply, KC.re_sum, KC.mul_re,
    Matrix.transpose_apply, Iso.mc_apply, KC.ofK_re, KC.ofK_im, mul_zero, zero_mul, sub_zero]

private theorem complex_mat (i : Iso) (b : RM) :
    i.mat (b.map KC.ofK) = (i.m * b * i.mᵀ).map KC.ofK := by
  let L : RM →+* KM := (algebraMap K KC).mapMatrix
  change L i.m * L b * L i.mᵀ = L _
  rw [map_mul, map_mul]

theorem real_of_cool {g : K → MF}
    (hf : ∀ i j, c.Cool (fun z => z.1.turn.pull (g (z.1 2)) z.2 i j)) :
    c.Clad (fun v x => (g v x).map KC.re) where
  axial v x hx z := by
    have h : (Iso.az 0 z).pull (g v) x = (Sky.rest v).turn.pull (g v) x :=
      Matrix.ext fun i j => (hf i j).axial x hx ![0, z, v] (.rest v) rfl rfl
    rw [Sky.turn_rest, Iso.pull_ident, Iso.pull, rot] at h
    rw [← rotM, ← real_mat, ← h, Iso.mat_unmat]
  wx v p hp hx d hd := by
    intro q hq mq i j
    exact ((hf i j).wx p d ⟨hp, hx, hd⟩ 0 0 v hq mq).re.congr (fun s _ => by
      change (((Iso.az 0 0).pull (g (q s).1) _) i j).re = _
      rw [Iso.az_zero, Iso.pull_ident]; rfl)

/-- Sky rotations act by translations in pocket coordinates. -/
@[expose] def Rolls (c : Cloud) : Prop :=
  ∀ t z, ∃ h : K4, h 2 = 0 ∧ h 3 = 0 ∧
    ∀ p ∈ c.b.pocketBand,
      (Iso.az t z).pos (c.b.pocketChart p) = c.b.pocketChart (p+h)

theorem clad_iff (S : c.Shape) (v : c.Valid w) (roll : c.Rolls) {g} :
    c.Clad g ↔
      ∀ i j, c.Cool (fun z => z.1.turn.pull (fun x => (g (z.1 2) x).map KC.ofK) z.2 i j) := by
  let f (s : K) : MF := fun x => (g s x).map KC.ofK
  have e : (fun v x => (f v x).map KC.re) = g :=
    funext fun _ => funext fun _ => Matrix.ext fun _ _ => KC.ofK_re _
  refine ⟨?_, fun h => e ▸ real_of_cool (g := f) h⟩
  intro hg i j
  constructor
  · intro x hx a b ht hs
    let z := b 1 - a 1
    have e : b.turn = a.turn.trans (.az 0 z) := by
      rw [Sky.turn, Sky.turn, ← Iso.az_add, ht, add_zero, add_sub_cancel]
    suffices (Iso.az 0 z).pull (f (b 2)) (a.turn.pos x) =
        f (b 2) (a.turn.pos x) by
      change (a.turn.pull (f (a 2)) x) i j = (b.turn.pull (f (b 2)) x) i j
      rw [hs, e, Iso.pull_trans, Iso.pull, Iso.pull, this]
    rw [Iso.pull, rot]
    dsimp only [f]
    rw [hg.axial _ _ (v.turned x hx a), ← rotM, ← complex_mat, Iso.unmat_mat]
  · intro p d hp t z u q hq mq
    obtain ⟨h, h2, h3, pose⟩ := roll t z
    have hp' : c.sees (p+h) d := S.row hp ⟨by rw [Pi.add_apply, h2, add_zero]; exact mem_disc_self,
      by rw [Pi.add_apply, h3, add_zero]; exact mem_disc_self⟩
    have ag : Arc (fun s => g (q s).1 (c.b.pocketChart ((q s).2+h))) := by
      refine hg.wx u _ hp'.1 hp'.2.1 d hp'.2.2 (Arc.pair hq.1 (Arc.add hq.2 (.const h)))
        (fun s hs => ⟨(mq hs).1, fun k => ?_⟩)
      change High _ ((q s).2 k + h k - (p k + h k))
      rw [add_sub_add_right_eq_sub]
      exact (mq hs).2 k
    have af : Arc (fun s => f (q s).1 ((Iso.az t z).pos (c.b.pocketChart (q s).2))) :=
      fun k l => (ag k l).ofK.congr fun s hs => by
        beta_reduce
        rw [pose _ (S.row hp (booth_row (mq hs).2)).1]; rfl
    exact (((Arc.const (Iso.az t z).mcᵀ).mul af).mul (.const (Iso.az t z).mc)) i j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud
