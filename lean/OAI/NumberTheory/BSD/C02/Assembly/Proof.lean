module
public import OAI.NumberTheory.BSD.C02.Assembly.Approximation
public import OAI.NumberTheory.BSD.C02.Assembly.Construction
public import OAI.NumberTheory.BSD.C02.Boreal.API
public import OAI.NumberTheory.BSD.C02.Graphs.API
public import OAI.NumberTheory.BSD.C02.Model.LatFacts
public import OAI.NumberTheory.BSD.C02.Win.Boreal
import OAI.NumberTheory.BSD.C02.Boreal.ClimateTrim
import OAI.NumberTheory.BSD.C02.Boreal.ClimateUltra
import OAI.NumberTheory.BSD.C02.Fence.Robust
import OAI.NumberTheory.BSD.C02.Model.Flow
import OAI.NumberTheory.HeckeWeil.G.UScene
import OAI.NumberTheory.HeckeWeil.G.ResetProof
import OAI.NumberTheory.HeckeWeil.AR.Strike
import OAI.NumberTheory.HeckeWeil.AR.Displ

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Assembly
open HeckeWeil AR G Ent

section Strength

variable {s : Ent.Scale} {F : NF} {d : F.Pl → Diorama s}

/-- Weak answers to some request per goal, plus positive models. -/
def Heard (g : Set (Set (Request d))) (V : Set F.Pl) (M : Sys s F.wt) : Prop :=
  ∃ a : Pictures d M,
    (∀ v ∈ V, (d v).Accurate (a v)) ∧ ∀ b ∈ g, ∃ r ∈ b, r.Weak a V

/-- Strong answers to all requests in `t`, plus positive models. -/
def Answered (t : Set (Request d)) (V : Set F.Pl) (M : Sys s F.wt) : Prop :=
  ∃ a : Pictures d M,
    (∀ v ∈ V, (d v).Accurate (a v)) ∧ ∀ r ∈ t, ∃ x, r.Answer a V x

variable {S : Stage F.wt} {c : Climate s S (Set.Ici 0)}

/-- Local path parallel to the temperature ray in the same label. -/
def Trail (c : Climate s S (Set.Ici 0)) {A} (v) (x : S.Y v (c.r A)) : Prop :=
  ∃ X : ℝ → S.Y v (c.r A), X 0 = x ∧
    (∀ t u, dist (X t) (X u) = |t - u| * Real.sqrt (Reg.rate A)) ∧
    ∀ t : ℝ, 0 ≤ t → dist (X t) (c.localLine v A t) = size x

/-- Stage witness designed to decode to an answer. -/
structure Strong (r : Request d) (a : RawPictures d c)
    (V : Set F.Pl) (x : S.X (c.r r.lab)) : Prop where
  center : Center x
  price : S.h x ≤ ↑r.price
  lower : RawEmit c.r x (Value.id _) 0
  upper : RawEmit c.r (c.line r.lab 1) (Value.id _) x
  emits_self : RawEmit c.r x (Value.id _) x
  size_sq : size x ^ 2 = r.mass
  length : pair x (c.line r.lab 1) = r.mass
  emits (v : F.Pl) (hv : v ∈ V) (h : ℝ) (hh : 0 < h) (i y f) (hy : r.tests v h i y f) :
    RawEmit c.r (S.R v (dil h x)) f (a v i y)
  trail (v : F.Pl) (h : ℝ) : Trail c v (S.R v (dil h x))

/-- Strong stage structure. -/
def Resonant (t : Set (Request d)) (V : Set F.Pl) (S : Stage F.wt) : Prop :=
  ∃ (c : Climate s S (Set.Ici 0)) (a : RawPictures d c),
    (∀ v ∈ V, RawAccurate a v) ∧ ∀ r ∈ t, ∃ x, Strong r a V x

/-- Strong stage structure including Gaussianity on anchors and witnesses. -/
def Glacial (t : Set (Request d)) (V : Set F.Pl) (S : Stage F.wt) : Prop :=
  ∃ (c : Climate s S Set.univ) (a : RawPictures d c.nonneg),
    (∀ A t, Normal (c.line A t)) ∧
    (∀ v ∈ V, RawAccurate a v) ∧ ∀ r ∈ t, ∃ x, Strong r a V x ∧ Normal x

variable {g : Set (Set (Request d))} {t : Set (Request d)} {V : Set F.Pl} {r : Request d}

section Trim

variable {a : RawPictures d c}

lemma trim_accurate {v} (h : RawAccurate a v) :
    RawAccurate (c := c.trim) a v where
  center := h.center
  dist_sq := h.dist_sq
  anchor i _ ht := (h.anchor i ht).trans (c.trim_localLine _ _ ht).symm
  shear := h.shear

lemma raw_trim (h : Raw g V S) : Raw g V S.trim := by
  obtain ⟨c, a, ha, hb⟩ := h
  refine ⟨c.trim, a, fun v hv => trim_accurate (ha v hv), ?_⟩
  intro b h
  obtain ⟨r, hr, x, hx⟩ := hb b h
  have hx' := S.mem_trimSet (ne_top_of_le_ne_top WithTop.coe_ne_top hx.price)
  exact ⟨r, hr, ⟨x, hx'⟩, hx.center, hx.price, hx.size_sq, hx.lower, hx.emits⟩

lemma Trail.trim {A v} {x : S.Y v (c.r A)}
    (h : Trail c v x) : Trail c.trim v x := by
  obtain ⟨X, h0, hspeed, hpace⟩ := h
  refine ⟨X, h0, hspeed, fun u hu => ?_⟩
  rw [c.trim_localLine _ _ hu]
  exact hpace u hu

lemma Strong.trim {x : S.trim.X (c.trim.r r.lab)}
    (h : Strong r a V x.val) : Strong (c := c.trim) r a V x where
  center := h.center
  price := h.price
  lower := Region.ext h.lower
  upper := by
    refine Region.ext ?_
    change RawEmit c.r (c.trim.line r.lab 1).val (Value.id _) x.val
    rw [c.val_trim_line _ zero_le_one]
    exact h.upper
  emits_self := Region.ext h.emits_self
  size_sq := h.size_sq
  length := by
    change pair x.val (c.trim.line r.lab 1).val = _
    rw [c.val_trim_line _ zero_le_one]
    exact h.length
  emits := h.emits
  trail v h' := (h.trail v h').trim

lemma Resonant.trim (h : Resonant t V S) : Resonant t V S.trim := by
  obtain ⟨c, a, ha, hr⟩ := h
  refine ⟨c.trim, a, fun v hv => trim_accurate (ha v hv), ?_⟩
  intro r h
  obtain ⟨x, hx⟩ := hr r h
  have hx' := S.mem_trimSet (ne_top_of_le_ne_top WithTop.coe_ne_top hx.price)
  exact ⟨⟨x, hx'⟩, Strong.trim hx⟩

end Trim

section Lift

variable {M : Sys s F.wt} {a : Pictures d M}

lemma site_emit {G : Geo s} {E : Frame} {W : Web E} {q : Recode (frame s) E}
    (l : Site G W q) {A B} {x : G A} {y : G B} {f}
    (h : Emit x f y) : RawEmit q (l x) f (l y) := by
  unfold RawEmit
  rw [← l.tensor, ← l.act]
  exact congrArg l.apply h

variable (l : GaussianLift M S)

lemma lift_accurate {v} (h : (d v).Accurate (a v)) :
    RawAccurate (c := l.climate.nonneg) (d := d) (fun v i x => l.loc v (a v i x)) v where
  center _ _ := l.loc_center _ _
  dist_sq x y := by rw [(l.loc v).dist, h.dist_sq]
  anchor i _ ht := by rw [h.anchor _ ht, l.loc_anchor]
  shear hxy := site_emit _ (h.shear hxy)

lemma site_size {G : Geo s} {E : Frame} {W : Web E} {q : Recode (frame s) E}
    (l : Site G W q) {A} (x : G A) : size (l x) = size x := by
  rw [size, ← l.zero, l.dist]; rfl

lemma lift_trail (v) {A} (y : M.L v A) :
    Trail l.climate.nonneg v (l.loc v y) := by
  refine ⟨fun t => l.loc v (shift y t), by simp only [shift_zero], fun t u => ?_, fun t _ => ?_⟩
  · rw [(l.loc v).dist, dist_shift_self, (M.L v).rate_eq, mul_comm]
  · change dist _ (l.climate.localLine v A t) = _
    rw [← l.loc_anchor, (l.loc v).dist, site_size, anchor, dist_shift]
    rfl

lemma lift_strong {x : M.G r.lab} (h : r.Answer a V x) :
    Strong (c := l.climate.nonneg) r (fun v i y => l.loc v (a v i y)) V (l.gen x) where
  center := l.center x
  price := (l.height x).trans h.price
  lower := by simpa only [anchor_zero, Site.zero] using site_emit l.gen h.lower
  upper := site_emit l.gen h.upper
  emits_self := site_emit l.gen h.emits_self
  size_sq := by rw [site_size, h.size_sq]
  length := by
    change pair (l.gen x) (l.gen (anchor 1)) = _
    rw [pair, site_size, site_size, Site.dist, ← pair, pair_anchor, h.length, one_mul]
  emits v hv h' hh i y f hy := by
    rw [← l.dil_eq, ← l.solar]
    exact site_emit (l.loc v) (h.emits v hv h' hh i y f hy)
  trail v h' := by rw [← l.dil_eq, ← l.solar]; exact lift_trail ..

include l in
lemma Answered.glacial (h : Answered t V M) : Glacial t V S := by
  obtain ⟨a, ha, hr⟩ := h
  refine ⟨l.climate, fun v i x => l.loc v (a v i x), fun _ _ => l.normal _,
    fun v hv => lift_accurate l (ha v hv), ?_⟩
  intro r h
  obtain ⟨x, hx⟩ := hr r h
  exact ⟨l.gen x, lift_strong l hx, l.normal x⟩

end Lift

section Decode

lemma read_emit {E : Frame} {q : Recode (frame s) E} {W : Web E} {L : Temps q W}
    [CompleteCat W] {G : Geo s} (b : Readout L G) {A B} {x : W (q A)} {y : W (q B)}
    (hx : Center x) (hy : Center y) {f} (h : RawEmit q x f y) :
    Emit (b.get x) f (b.get y) := by
  unfold Emit
  rw [← b.ten hx hy, ← b.act _ ((hx.ten hy).act _)]
  exact congrArg b.get h

variable {M : Sys s F.wt} (b : Decoder c M)

abbrev pictures (a : RawPictures d c) : Pictures d M :=
  fun v i x => (b.loc v).get (a v i x)

variable {a : RawPictures d c} {v : F.Pl}

lemma read_path (ha : RawAccurate a v) {i} {x : (d v).Pt i} {X}
    (h : (d v).Path x X) :
    a v i (X 0) = a v i x ∧ Follows (c.localLine v) (fun t => a v i (X t)) := by
  refine ⟨?_, ?_, ⟨dist (a v i x) (a v i ((d v).anc i 0)), ?_⟩⟩
  · rw [← dist_eq_zero, ← sq_eq_zero_iff, ha.dist_sq, h.start]
  · intro t u ht hu
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), ha.dist_sq, h.speed ht hu, mul_pow, sq_abs,
      Real.sq_sqrt (Reg.rate_nonneg _)]
  · intro t ht
    apply le_of_eq
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← ha.anchor _ ht, ha.dist_sq, ha.dist_sq, h.pace ht]

lemma accurate (h : (d v).Flows) (ha : RawAccurate a v) :
    (d v).Accurate (pictures b a v) where
  dist_sq {i} x y := by
    obtain ⟨X, Y, hx, hy, hpace⟩ := h i x y
    obtain ⟨ex, fx⟩ := read_path ha hx
    obtain ⟨ey, fy⟩ := read_path ha hy
    have hd := b.loc_dist v (ha.center _ _) (ha.center _ _) fx fy (by
      intro t ht
      rw [ex, ey, ← sq_eq_sq₀ dist_nonneg dist_nonneg, ha.dist_sq, ha.dist_sq, hpace _ ht])
    rw [ex, ey] at hd
    rw [pictures, hd, ha.dist_sq]
  anchor i _ ht := by rw [pictures, ha.anchor _ ht, Readout.anchor _ _ ht]
  shear hs := read_emit _ (ha.center _ _) (ha.center _ _) (ha.shear hs)

lemma weakLocal {x} (ha : RawAccurate a v) (hv : v ∈ V) (hx : r.RawAnswer a V x) :
    ∃ z, r.WeakLocal (pictures b a) v (b.gen.get x) z := by
  let y h := S.R v (dil h x)
  have hy (h) : Center (y h) := (S.center_R ..).mpr (hx.center.dil h)
  let z h := (b.loc v).get (y h)
  have h₁ (h : ℝ) (hh : 0 < h) : size (z h) ≤ h * size x := calc
    _ ≤ size (y h) := (b.loc v).size_le (hy h)
    _ = _ := by unfold y; rw [S.size_R, size_dil hh.le]
  have h₂ (h : ℝ) : (h * size x)^2 ≤ h^2 * r.mass := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hx.size_sq (sq_nonneg h)
  refine ⟨z, fun h hh => (pow_le_pow_left₀ (size_nonneg _) (h₁ h hh) _).trans (h₂ h), ?_, ?_, ?_⟩
  · intro h hh
    rw [Lower, anchor_zero, ← (b.loc v).zero]
    exact read_emit _ (hy h) center_zero (hx.lower _ hv h hh)
  · intro h hh i y f hyf
    exact read_emit _ (hy h) (ha.center _ _) (hx.emits _ hv h hh i y f hyf)
  · intro he
    refine b.solar v hx.center (fun h hh => (h₁ h hh).antisymm ?_)
    apply le_of_sq_le_sq _ (size_nonneg _)
    exact (h₂ h).trans (he h hh).ge

lemma raw_read (flow : ∀ v, (d v).Flows) (h : Raw g V S) :
    ∃ c : Climate s S (Set.Ici 0), ∀ M, Decoder c M → Heard g V M := by
  obtain ⟨c, a, ha, hb⟩ := h
  refine ⟨c, fun _ b => ⟨pictures b a, fun v hv => accurate b (flow v) (ha v hv), ?_⟩⟩
  intro j hj
  obtain ⟨r, hr, x, hx⟩ := hb j hj
  exact ⟨r, hr, b.gen.get x, (b.height hx.center).trans hx.price,
    fun v hv => weakLocal b (ha v hv) hv hx⟩

lemma Trail.size {A} {x : S.Y v (c.r A)} (hx : Center x) (h : Trail c v x) :
    size ((b.loc v).get x) = size x := by
  obtain ⟨X, rfl, hs, hp⟩ := h
  let Y := c.localLine v A
  have e : Y 0 = 0 := (c.loc_isTemps v).zero A
  have hx' : Follows (c.localLine v) X :=
    ⟨fun _ _ => hs _ _, _, fun t ht => (hp t ht).le⟩
  have hy' : Follows (c.localLine v) Y :=
    ⟨fun ht hu => (c.loc_isTemps v).speed A ht hu, 0, fun _ _ => (dist_self _).le⟩
  have hd := b.loc_dist v hx (by rw [e]; exact center_zero) hx' hy' (by
    intro t ht
    rw [e]
    exact hp t ht)
  rw [e, Readout.zero] at hd
  exact hd

lemma Strong.solar {x} (hx : Strong r a V x) (v) {h : ℝ} (hh : 0 < h) :
    (b.loc v).get (S.R v (dil h x)) = M.R v (dil h (b.gen.get x)) := by
  refine b.solar v hx.center (fun t ht => ?_) h hh
  rw [(hx.trail v t).size b ((S.center_R ..).mpr (hx.center.dil t)), S.size_R, size_dil ht.le]

lemma Strong.answer (ha : ∀ v ∈ V, RawAccurate a v)
    {x} (hx : Strong r a V x) : r.Answer (pictures b a) V (b.gen.get x) where
  price := (b.height hx.center).trans hx.price
  lower := by
    rw [Lower, anchor_zero, ← b.gen.zero]
    exact read_emit _ hx.center center_zero hx.lower
  upper := by
    rw [Upper, ← b.gen.anchor _ zero_le_one]
    exact read_emit _ (c.isTemps.center _ (Set.mem_Ici.mpr zero_le_one)) hx.center hx.upper
  emits_self := read_emit _ hx.center hx.center hx.emits_self
  size_sq := by rw [b.size_eq hx.center, hx.size_sq]
  length := (b.len_eq hx.center).trans hx.length
  emits v hv h hh i y f hy := by
    rw [← hx.solar b v hh]
    exact read_emit _ ((S.center_R ..).mpr (hx.center.dil h))
      ((ha v hv).center i y) (hx.emits v hv h hh i y f hy)

lemma Resonant.read (flow : ∀ v, (d v).Flows) (h : Resonant t V S) :
    ∃ c : Climate s S (Set.Ici 0), ∀ M, Decoder c M → Answered t V M := by
  obtain ⟨c, a, ha, hr⟩ := h
  refine ⟨c, fun _ b => ⟨pictures b a, fun v hv => accurate b (flow v) (ha v hv), ?_⟩⟩
  intro r h
  obtain ⟨x, hx⟩ := hr r h
  exact ⟨_, hx.answer b ha⟩

end Decode

end Strength

open Transcendence.Schanuel.CAT UL
open Filter Topology

attribute [local instance] resetAPI strikeAPI displAPI

variable {s : Ent.Scale} {F : NF} {d : F.Pl → Diorama s}
variable {ι : Type 1} {U : Ultrafilter ι}

section Ultra

open Ultra

/-! ### Shear identities -/

lemma rawEmit_ultra {E : ι → Frame} {W : ∀ i, Web (E i)}
    {q : ∀ i, Recode (Ent.frame s) (E i)} {A B : Reg s}
    {x : ∀ i, W i (q i A)} {y : ∀ i, W i (q i B)} {f}
    {x' : web U W (into U q A)} {y' : web U W (into U q B)}
    (hx : Lim x x') (hy : Lim y y') (h : ∀ᶠ i in U, RawEmit (q i) (x i) f (y i)) :
    RawEmit (into U q) x' f y' := by
  have l := (hx.gten hy).gact (fun i => (q i).zip A B)
  exact (l.gact (fun i => (q i).map (Gate.shear f).up)).eq_of_ae l h

variable [Free U] {S : ι → Stage F.wt}

/-! ### Anchors -/

/-- Tight representatives supply an ultralimit climate. -/
structure Snow (U : Ultrafilter ι) [Free U] (c : ∀ i, Climate s (S i) Set.univ) where
  line : Temps (into U (fun i => (c i).r)) (stage U S).X
  lim (A t) : Lim (fun i => (c i).line A t) (line A t).val

variable {c : ∀ i, Climate s (S i) Set.univ}

lemma snow (hn : ∀ i A t, Normal ((c i).line A t)) : Nonempty (Snow U c) := by
  have h (A : Reg s) (t : ℝ) : Near U (fun i => (c i).line A t) 0 := by
    refine ⟨|t - 0| * Real.sqrt A.rate, .of_forall fun i => ?_⟩
    simpa only [(c i).isTemps.zero, Pi.zero_apply] using
      ((c i).isTemps.speed A (Set.mem_univ t) (Set.mem_univ 0)).le
  choose x hx _ using fun A t => exists_normal_of_normal
    (A := into U (fun i => (c i).r) A) (h A t) (.of_forall fun i => hn i A t)
  exact ⟨⟨x, hx⟩⟩

abbrev Snow.climate (n : Snow U c) : Climate s (stage U S) (Set.Ici 0) :=
  (Climate.ultra U c n.line n.lim).nonneg

lemma Snow.localLine (n : Snow U c) (v A t) :
    Lim (fun i => (c i).localLine v A t) (n.climate.localLine v A t) :=
  (n.lim A t).gR v

/-! ### Paths -/

lemma Trail.ultra (n : Snow U c) {v A} {x : ∀ i, (S i).Y v ((c i).r A)}
    {x' : (stage U S).Y v (n.climate.r A)} (hx : Lim x x')
    (h : ∀ i, Trail (c i).nonneg v (x i)) : Trail n.climate v x' := by
  choose X h0 hs hp using h
  have hX (t : ℝ) : Near U (fun i => X i t) 0 := by
    refine Near.trans ?_ hx.bounded
    exact ⟨_, .of_forall fun i => h0 i ▸ (hs i t 0).le⟩
  choose Y l using fun t => (hX t).lim
  exact ⟨Y, (l 0).eq hx h0,
    fun t u => tendsto_nhds_unique_of_eventuallyEq ((l t).dist (l u)) tendsto_const_nhds
      (.of_forall fun i => hs i t u),
    fun t ht => tendsto_nhds_unique_of_eventuallyEq ((l t).dist (n.localLine v A t)) hx.size
      (.of_forall fun i => hp i t ht)⟩

/-! ### Positive models -/

omit [Free U] in
lemma near_sq {X : ι → Type 1} [∀ i, MetricSpace (X i)] [∀ i, Zero (X i)]
    {x : ∀ i, X i} {r : ℝ} (h : ∀ᶠ i in U, dist (x i) 0 ^ 2 = r) :
    Near U x 0 :=
  ⟨Real.sqrt r, h.mono fun _ e => e ▸ (Real.sqrt_sq dist_nonneg).ge⟩

variable {a : ∀ i, RawPictures d (c i).nonneg}

lemma pictures_ultra (n : Snow U c) (ha : ∀ v, ∀ᶠ i in U, RawAccurate (a i) v) :
    ∃ b : RawPictures d n.climate, (∀ v, RawAccurate b v) ∧
      ∀ v j x, Lim (fun i => a i v j x) (b v j x) := by
  have hn (v j x) : Near U (fun i => a i v j x) 0 := by
    refine near_sq (r := (d v).sq x ((d v).anc j 0)) ((ha v).mono fun i hi => ?_)
    rw [← (hi.anchor j le_rfl).trans (((c i).nonneg.loc_isTemps v).zero _), hi.dist_sq]
  choose b l using fun v j x => (hn v j x).lim
  refine ⟨b, fun v => ?_, l⟩
  exact {
    center j x := (l v j x).center ((ha v).mono fun _ hi => hi.center j x)
    dist_sq x y := tendsto_nhds_unique_of_eventuallyEq
      (((l v _ x).dist (l v _ y)).pow 2) tendsto_const_nhds
      ((ha v).mono fun _ hi => hi.dist_sq x y)
    anchor j t ht := (l v j _).eq_of_ae (n.localLine v _ t)
      ((ha v).mono fun _ hi => hi.anchor _ ht)
    shear h := rawEmit_ultra (l ..) (l ..) ((ha v).mono fun _ hi => hi.shear h) }

/-! ### Answers -/

variable {V : ι → Set F.Pl}

lemma strong_ultra (n : Snow U c) {b : RawPictures d n.climate} (r : Request d)
    (lb : ∀ v j x, Lim (fun i => a i v j x) (b v j x))
    (hv : ∀ v, ∀ᶠ i in U, v ∈ V i)
    (h : ∀ i, ∃ x, Strong r (a i) (V i) x ∧ Normal x) :
    ∃ x, Strong r b Set.univ x := by
  choose x hx hn using h
  obtain ⟨y, l, _⟩ := exists_normal_of_normal (A := n.climate.r r.lab) (x := x)
    (near_sq (.of_forall fun i => (hx i).size_sq)) (.of_forall hn)
  have lr (v h) : Lim (fun i => (S i).R v (dil h (x i))) ((stage U S).R v (dil h y)) :=
    (l.dil tendsto_const_nhds).gR v
  exact ⟨y, {
    center := l.center (.of_forall fun i => (hx i).center)
    price := stage_le l (.of_forall fun i => (hx i).price)
    lower := Region.ext (rawEmit_ultra l lim_zero (.of_forall fun i => (hx i).lower))
    upper := Region.ext (rawEmit_ultra (n.lim _ 1) l (.of_forall fun i => (hx i).upper))
    emits_self := Region.ext (rawEmit_ultra l l (.of_forall fun i => (hx i).emits_self))
    size_sq := tendsto_nhds_unique_of_eventuallyEq (l.size.pow 2) tendsto_const_nhds
      (.of_forall fun i => (hx i).size_sq)
    length := tendsto_nhds_unique_of_eventuallyEq (l.pair (n.lim _ 1)) tendsto_const_nhds
      (.of_forall fun i => (hx i).length)
    emits v _ h hh j z f hz := rawEmit_ultra (lr v h) (lb v j z)
      ((hv v).mono fun i hi => (hx i).emits v hi h hh j z f hz)
    trail v h := Trail.ultra n (lr v h) (fun i => (hx i).trail v h) }⟩

lemma glacial_ultra {t : Set (Request d)}
    (hv : ∀ v, ∀ᶠ i in U, v ∈ V i)
    (h : ∀ i, Glacial t (V i) (S i)) :
    Resonant t Set.univ (stage U S) := by
  choose c a hn ha hr using h
  obtain ⟨n⟩ := snow (U := U) hn
  obtain ⟨b, hb, lb⟩ := pictures_ultra n (fun v => (hv v).mono fun i hi => ha i v hi)
  exact ⟨n.climate, b, fun v _ => hb v,
    fun r h => strong_ultra n r lb hv (fun i => hr i r h)⟩

end Ultra

/-! ## Enrichment through Boreal -/

def Plus (D : Sep.Schedule) (V : Set F.Pl) (S : Stage F.wt) : Prop :=
  Windowed S.toBare ∧ MSeparates D S ∧ HasGraphs F V S

variable {D : Sep.Schedule} {V : Set F.Pl}

section Approx

variable [WindowBoreal] [GraphsAPI]

lemma stable : BorealStable (Plus D V) :=
  WindowBoreal.stable.and ((MSeparates.robust D).and (GraphsAPI.stable F V))

lemma plus_ultra [Free U] {S : ι → Stage F.wt} {W : ι → Set F.Pl}
    (hv : ∀ v, ∀ᶠ i in U, v ∈ W i)
    (h : ∀ i, Plus D (W i) (S i)) :
    Plus D Set.univ (Ultra.stage U S) :=
  ⟨WindowBoreal.stable.ultra U (fun i => (h i).1),
    (MSeparates.robust D).ultra U (fun i => (h i).2.1),
    GraphsAPI.ultra U (fun i => (h i).2.2) (fun v _ => hv v)⟩

variable [BorealAPI] {S : Stage F.wt}

lemma concert (h : Plus D V S) (c : Climate s S.trim (Set.Ici 0)) :
    ∃ o : Orchestra D s F V, Nonempty (Decoder c o.M) := by
  obtain ⟨M, T, ⟨_, hs, hg⟩, ht, hw, hr, _, dec, ⟨l⟩⟩ :=
    BorealAPI.decode stable (stable.trim h) S.trim_trimmed c
  exact ⟨.mk T ht hw hr hs hg M l, dec⟩

variable {g : Set (Set (Request d))} {t : Set (Request d)}

/-- At a finite prime set. -/
lemma finite_step (flow : ∀ v, (d v).Flows) (reg : Regularizes g t)
    {p : Nat.Primes} (hp : 2 < p.val)
    (hs : Plus D (F.seg p) S) (hr : Raw g (F.seg p) S) :
    ∃ T, Plus D (F.seg p) T ∧ Glacial t (F.inner p) T := by
  obtain ⟨c, h⟩ := raw_read flow (raw_trim hr)
  obtain ⟨o, ⟨b⟩⟩ := concert hs c
  obtain ⟨a, ha, hg⟩ := h o.M b
  have hi : F.inner p ⊆ F.seg p := fun _ hv => Nat.le_of_lt hv
  have ans : Answered t (F.inner p) o.M :=
    ⟨a, fun v hv => ha v (hi hv), reg p hp o.M a ha hg⟩
  exact ⟨o.S, ⟨o.windowed, o.separates, o.graphs⟩, ans.glacial o.lift⟩

/-- After achieving resonance. -/
lemma final_step (flow : ∀ v, (d v).Flows)
    (hs : Plus D Set.univ S) (hr : Resonant t Set.univ S) :
    ∃ o : Orchestra D s F, Answered t Set.univ o.M := by
  obtain ⟨c, h⟩ := hr.trim.read flow
  obtain ⟨o, ⟨b⟩⟩ := concert hs c
  exact ⟨o, h o.M b⟩

/-- From raw approximation through arbitrarily late primes, get simultaneous
approximation for all targets. -/
lemma criterion (flow : ∀ v, (d v).Flows) (reg : Regularizes g t)
    (raw : ∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧ ∃ S, Plus D (F.seg p) S ∧ Raw g (F.seg p) S) :
    ∃ o : Orchestra D s F, Answered t Set.univ o.M := by
  -- Work along a free ultrafilter.
  let I := ULift.{1} ℕ
  let U : Ultrafilter I := Ultrafilter.of (map ULift.up atTop)
  have h : Tendsto (fun i : I => i.down) U atTop := by
    intro s hs
    change ULift.down ⁻¹' s ∈ (U : Filter I)
    apply Ultrafilter.of_le
    exact hs
  let : Free U := ⟨_, h⟩
  -- Choose systems.
  choose p hp S hs hr using fun i : I => raw (max 2 i.down)
  choose T hplus glacial using fun i => finite_step flow reg
    (lt_of_le_of_lt (le_max_left ..) (hp i)) (hs i) (hr i)
  -- Every place is eventually interior.
  have hv (v : F.Pl) : ∀ᶠ i in U, v ∈ F.inner (p i) :=
    (h.eventually (eventually_ge_atTop v.1.val)).mono fun i hi =>
      Nat.lt_of_le_of_lt (le_trans hi (le_max_right ..)) (hp i)
  have hv' (v : F.Pl) : ∀ᶠ i in U, v ∈ F.seg (p i) :=
    (hv v).mono fun _ => Nat.le_of_lt
  exact final_step flow (plus_ultra hv' hplus) (glacial_ultra hv glacial)

end Approx

/-! ## Concrete result -/

public theorem approximation [BorealAPI] [WindowBoreal] [GraphsAPI] [LatFacts]
    [RegularizesAPI] [Construction] : Approximation where
  exists_simultaneous := by
    obtain ⟨C, hC, D, h⟩ := Construction.exists_raw
    refine ⟨C, hC, D, fun s F => ?_⟩
    obtain ⟨t, ht⟩ := h s F
    obtain ⟨o, a, ha, ans⟩ := criterion (D := D) (fun v => (t v).flows s)
      (RegularizesAPI.regularizes C s t) (by
        intro n
        obtain ⟨p, hp, S, hw, hs, hg, hr⟩ := ht n
        exact ⟨p, hp, S, ⟨hw, hs, hg⟩, hr⟩)
    exact ⟨⟨o, t, a, fun v => ha v (Set.mem_univ _), ans⟩⟩

end OAI.NumberTheory.BSD.C02.Assembly
