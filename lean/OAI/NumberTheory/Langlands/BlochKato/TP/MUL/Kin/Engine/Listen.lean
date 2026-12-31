module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.ConcertHall
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Towers
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Engine
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.SkeinBridge
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Blur

/-!
# Listening

From quotes on towers and signals on rectangular pin slots,
recover exact operator identities on all required contact slots.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter Scale CX Melt

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)} {a : Dust F}

/-! ### Window quotes form a glaciation -/

namespace Engine

variable (G : Engine a)

structure Ad (q : Bells I) (x y : ℕ) (t : HT I) (α : TimeGroup K → ℝ)
    (v : Quote a.X) : Prop where
  tower : ∃ E, Tower q t E ∧ v.K = {seam x y E}
  waive : ∀ b c, a.X.Waive (pinPair K q x y b c) v.r
  tells : Tells G.m x y (tint t α) v.o

variable {q : Bells I} {x y : ℕ} {t : HT I} {α : TimeGroup K → ℝ}

lemma ice (s : Soundings G.l q) (ne : x ≠ y) (t : HT I) (u : Letter G.l α) :
    Glacier (ink K q) x y (G.Ad q x y t α) := by
  refine G.hall.glacier s t ne (fun _ d => d.tower) ?_ (fun _ d => d.waive) ?_
  · intro E tw
    obtain ⟨p, b, etch, read, w⟩ := tint_tower G.chorus s tw u
    obtain ⟨o, g, _⟩ := G.entry (p := ⟨b, x, y, E, false, p⟩) (f := tint t α)
      ⟨ne, etch⟩ (tint_cash u) read
    exact ⟨⟨_, _, g.fee, o⟩, ⟨⟨E, tw, rfl⟩, G.hall.waive_pin (.inl rfl) w,
      G.hall.tells ne tw.nn tw.short g⟩, rfl⟩
  · intro v v' d d' h
    refine ((d.tells.restrict h).pay _).eq (d'.tells.pay _) G.hall (tint_cash u) ?_
    obtain ⟨_, tw, e⟩ := d'.tower
    rw [e]
    exact .one ne tw.nn tw.short

lemma ad_cue (tick : Tick G.S q) {E r} (e : Envoy G.S x y E r) (cue : Cue E t)
    (u : Letter G.l α) :
    G.Ad q x y t α ⟨_, _, e.fee_nonneg, G.fleet.move α x y E r⟩ :=
  ⟨⟨_, tower_cue (sounds G.tax tick) e cue, rfl⟩, G.hall.waive_envoy tick e,
    G.change u e (fun _ _ _ etch read => tint_wall etch u read cue)⟩

lemma ratesWall (tick : Tick G.S q) {U : Type} {p : ℕ} [Fact p.Prime]
    (R : Rotor K p U) (letters : ∀ i j, Letter G.l (fun z => R.X z i j))
    {E r} (e : Envoy G.S x y E r) (cue : Cue E t) :
    RatesWall (G.fleet.roll R) (fun k => G.Ad q x y t (notes R k)) x y E e.fee_nonneg where
  pulse := by
    rw [← G.one e]
    exact G.ad_cue tick e cue (Letter.const G.l 1)
  play i j := G.ad_cue tick e cue (letters i j)
  echo i j := by
    have h := G.ad_cue tick e cue (letters i j).inv
    rw [← G.flip (letters i j) e (Roll.cover_flip (.refl _ _))] at h
    exact h

end Engine

/-! ### Voice intertwining -/

namespace Engine

variable (G : Engine a) {J : Type}

structure Soundcheck (C : Concert I K J) : Prop where
  valid : C.Valid G.rates
  raw (j) : F.Covers {(C.entry j).wall} C.pins
  port (j) : a.X.Covers {(C.entry j).wall} C.pins
  waive (j) : a.X.Waive C.pins (C.entry j).fee

variable {G} {C : Concert I K J}

namespace Soundcheck

variable (H : G.Soundcheck C) {good : a.Good C.pins} {d : HD I K}
  {σ} (v : G.w.Voices G.rates C good d σ)

lemma sung (j : J) {f} {z} (e : (C.entry j).Exhibits z f)
    (key : Work a C.pins 0)
    (matchup : ∀ o : Work a {(C.entry j).wall} (C.entry j).fee,
      Tells G.m C.x C.y f o → o.restrict (H.port j) = key.pay (H.waive j).nonneg)
    (b : Aqp (C.cells G.rates)) :
    (key.diag d).f (v.skein.spin (good.win d) b) =
      v.skein.spin (good.win d) (plug (tooth G.rates C.q C.o j) z * b) := by
  obtain ⟨_, o, p, g⟩ := G.declares (C.entry j) (H.valid.entry j) le_rfl (Round.floor_round z)
  have t := G.hall.tells H.valid.xy (H.valid.etch j).nn (H.valid.etch j).short (g f e)
  have promote := p.restrict good good (H.raw j) (H.port j)
  rw [matchup o t] at promote
  exact melody v.skein (round_plug _ (Round.floor_round z)) (H.waive j) promote
    (v.act j _ le_rfl _ _) b

include H in
lemma money [Nonempty J] (w : Aqp I) (b : Aqp (C.cells G.rates)) :
    (((G.coef w).cut (Set.empty_subset _)).diag d).f (v.skein.spin (good.win d) b) =
      v.skein.spin (good.win d) (plug (fun _ j => j.1) w * b) := by
  let j : J := Classical.ofNonempty
  let f : Hue I K := fun n i _ => w.val n i
  have c : Cash f := by
    intro _ s _ _
    exact rowQP_iff.mpr (plug s w).property
  have e : (C.entry j).Exhibits (plug (fun _ j => j.1) w) f := by
    refine ⟨.of_forall fun n i => ⟨continuous_const, fun _ _ _ => ?_⟩, .of_forall fun _ _ => rfl⟩
    dsimp only [f]
    rw [sub_self, abs_zero]
    exact (half_pos (blur_pos n)).le
  refine H.sung v j e _ ?_ b
  intro o told
  rw [told.eq (((Tells.coef G.pay H.valid.xy w).restrict
      (a.X.covers_subset (Set.empty_subset _))).pay told.fee)
    G.hall (@c) (.one H.valid.xy (H.valid.etch j).nn (H.valid.etch j).short)]
  rw [Op.restrict_pay, Op.restrict_restrict]

end Soundcheck
end Engine

/-! ### A show wide enough for two pins -/

namespace Engine

variable (G : Engine a) {J L : Type}

structure Show (q : Bells I) (x y : ℕ) (t : J → HT I) (α : L → TimeGroup K → ℝ)
    (b c : Ink I) where
  ne : x ≠ y
  letters (k) : Letter G.l (α k)
  edge : J → HS I K
  tower (j) : Tower q (t j) (edge j)
  hails (j) : Hails q b.1 c.1 (edge j)
  o : Chorus I K J
  stamp : HP I K
  stage : o.Stage G.rates G.l q t edge α stamp

lemma perform [Finite J] [Finite L]
    {q} (s : Soundings G.l q) {x y} (ne : x ≠ y)
    {t : J → HT I} (aligned : ∀ᶠ n in uf.f, ∀ i, Aligned (q n i) (fun j => reps (t j) n i))
    {α : L → TimeGroup K → ℝ} (letters : ∀ k, Letter G.l (α k)) (b c : Ink I) :
    Nonempty (G.Show q x y t α b c) := by
  choose edge tower hails using fun j => G.hall.sound_tower s (t j) b.1 c.1
  obtain ⟨o, z, stage⟩ := G.chorus.stage s letters aligned tower
  exact ⟨ne, letters, edge, tower, hails, o, z, stage⟩

namespace Show

variable {G} {q : Bells I} {x y : ℕ} {t : J → HT I} {α : L → TimeGroup K → ℝ}
  {b c : Ink I} (S : G.Show q x y t α b c)

def C : Concert I K J :=
  ⟨x, y, q, S.o, S.edge, S.stamp, ink K q b, ink K q c, b.1, c.1⟩

lemma good : a.Good S.C.pins := G.goods S.ne (ink_nonneg ..) (ink_nonneg ..)

lemma waive (j) (b' c' : Ink I) :
    a.X.Waive (pinPair K q x y b' c') (S.C.entry j).fee :=
  G.hall.waive_pin (.inl rfl) (fun r => S.stage.apart r.2 (coin ..)) b' c'

lemma check : G.Soundcheck S.C where
  valid := ⟨S.ne, S.stage.etch, S.stage.away, S.stage.chamber, b.2, c.2,
    coin .., coin .., S.hails⟩
  raw j :=
    .singleton (G.raw.guard (.marks S.ne (ink_nonneg ..) (ink_nonneg ..))
      (G.hall.tower.port (S.tower j).nn (S.tower j).short (S.hails j) S.ne
        b.2 c.2 (coin ..) (coin ..)))
  port j := G.hall.port S.ne (S.tower j).nn (S.tower j).short (S.hails j)
  waive j := S.waive j b c

lemma ad (j k) {o : Work a {(S.C.entry j).wall} (S.C.entry j).fee}
    (h : Tells G.m x y (tint (t j) (α k)) o) :
    G.Ad q x y (t j) (α k) ⟨_, _, h.fee, o⟩ :=
  ⟨⟨_, S.tower j, rfl⟩, S.waive j, h⟩

def sample (j) (k : L) : Aqp (S.o.brush j).teeth :=
  ⟨_, rowQP_iff.mp ((S.stage.etch j).sample (f := tint (t j) (α k))
    (tint_cash (S.letters k)))⟩

lemma exhibits (j k) : (S.C.entry j).Exhibits (S.sample j k) (tint (t j) (α k)) :=
  ⟨S.stage.reads j k, .of_forall fun _ _ => rfl⟩

def wt (j : J) (k : L) : Aqp (S.C.cells G.rates) :=
  plug (tooth G.rates q S.o j) (S.sample j k)

lemma blurry :
    ∀ᶠ n in uf.f, ∀ u : S.C.cells G.rates n, ∃ z,
      Chimes G.l (q n u.1) (fun j => reps (t j) n u.1) z ∧
      ∀ j k, |cuffed (reps (t j) n u.1) (α k) (z j) - (S.wt j k).val n u| ≤ blur n :=
  S.stage.choral.mono fun _ h u => h u.1 u.2.1 u.2.2

end Show
end Engine

/-! ### Full listening, recital -/

namespace Engine.Show

variable {G : Engine a} {J L : Type} [Finite J] [Nonempty J]
  {q : Bells I} {x y : ℕ} {t : J → HT I} {α : L → TimeGroup K → ℝ}
  {b c : Ink I} (S : G.Show q x y t α b c)

include S in
lemma listen {score : Score a.X q x y J L}
    (h : Arranged G.coef (fun j k => G.Ad q x y (t j) (α k)) score)
    (d z) : z ∈ score.listeners G.l q t α (probe b c d) := by
  obtain ⟨u, rfl⟩ := (S.good.win _).surj z
  obtain ⟨σ, v, start⟩ := G.voices S.C S.check.valid S.good _ (by rfl) u.val u.property
  rw [← onset _ v.skein u start]
  apply Tune.hear_blur (fun _ i => i.1) S.wt S.blurry
  · intro w e
    rw [h.cash]
    exact S.check.money v w e
  · intro j k e
    exact S.check.sung v j (S.exhibits j k) (thin b c (score.key j k))
      (fun _ told => ((h.thaw j k).thin (S.ad j k told) b c _).symm) e

end Engine.Show

lemma Engine.recital (G : Engine a) {U : Type} [Finite U] {p : ℕ} [Fact p.Prime]
    (R : Rotor K p U) (letters : ∀ i j, Letter G.l (fun z => R.X z i j)) :
    Recital G.S G.l G.coef R (G.fleet.roll R) := by
  intro q tick J _ _ t beat x y ne b c A pin
  have notes_ok : ∀ k, Letter G.l (notes R k) := by
    rintro (_ | ⟨_ | _, i, j⟩)
    · exact Letter.const ..
    · exact letters ..
    · exact (letters ..).inv
  have s := sounds G.tax tick
  exact recite G.hall s.qp ne (fun j k => G.Ad q x y (t j) (notes R k))
    (fun j k => G.ice s ne _ (notes_ok k))
    (fun j => G.ratesWall tick R letters)
    (fun _ h b c => (G.perform s ne beat notes_ok b c).some.listen h) pin

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
