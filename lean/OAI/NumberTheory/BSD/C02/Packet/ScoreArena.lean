module

public import OAI.NumberTheory.BSD.C02.Packet.ScoreCost

/-!
# Arena for scores

Pull spectral tests to the expanded alphabet. The words and bounds are
read there on port signals. For the arena extension law there is an
actual extension upstairs, compatible with port readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits (Scene Sensor FinEmb Cp)
open RankCircuits.Spectrum hiding Arena Arenas Valid
open Mill Mill.Config

variable {K : NF} {α β γ : Type}

variable {Ω Ω' : Type}

/-- Lift an extension through expansion. -/
lemma Expand.extension {x : Score K α} {f : Ω → α} {u : Plan K Ω}
    (h : Expand x f u) {r : β → α} (hr : Function.Surjective r)
    {y : Score K β} {g : Ω' → β} {v : Plan K Ω'}
    (k : Expand (pull r x + y) g v) :
    ∃ (e : Ω' → Ω) (z : Plan K Ω'),
      Function.Surjective e ∧ r ∘ g = f ∘ e ∧ v = pull e u + z := by
  obtain ⟨Y, a, h, i, rfl, rfl⟩ := h
  obtain ⟨Z, b, hb⟩ := exists_stem y
  obtain ⟨j, rfl, rfl⟩ := k.unique ((h.pre r).add hb).expands
  let p : Ω' → α × Y := Prod.map r Prod.fst ∘ j
  refine ⟨i.symm ∘ p, pull j (pull (Prod.map id Prod.snd) b), ?_, ?_, ?_⟩
  · have := hb.nonempty
    exact i.symm.surjective.comp ((hr.prodMap Prod.fst_surjective).comp j.surjective)
  · funext; simp [p]
  · rw [merge, map_add, pull_pull, pull_pull, pull_pull i,
      show i ∘ i.symm ∘ p = p by funext; simp]
    rfl

variable {p : Nat.Primes}

/-- Pull spectral tests. -/
def listen (f : β → α) :
    Multiset (ATest scene (Cp p) α) →+ Multiset (ATest scene (Cp p) β) where
  toFun := Multiset.map (ATest.pull f)
  map_zero' := by simp
  map_add' _ _ := by simp

variable {ts : Multiset (ATest scene (Cp p) α)}

set_option backward.isDefEq.respectTransparency false in
lemma listen_twice (f : β → α) (g : γ → β) :
    listen g (listen f ts) = listen (f ∘ g) ts := by
  change Multiset.map _ (Multiset.map _ _) = Multiset.map _ _
  rw [Multiset.map_map]
  simp [ATest.pull, Word.map_map]

lemma listen_mix (f : β → α) {us vs} {t : ℝ}
    (m : ATest.Mix t ts us vs) :
    ATest.Mix t (listen f ts) (listen f us) (listen f vs) := by
  induction m with
  | refl => exact .refl _
  | add _ _ a b => simpa using a.add b
  | test =>
    simp only [listen, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Multiset.map_singleton]
    exact .test

lemma listen_shift (f : β → α) (d : ℝ) :
    listen f (ts.map (ATest.shift d)) = (listen f ts).map (ATest.shift d) := by
  change Multiset.map _ (Multiset.map _ _) = Multiset.map _ (Multiset.map _ _)
  rw [Multiset.map_map, Multiset.map_map]
  rfl


lemma all_mono {P Q : (α → Cp p) → Prop} (pq : ∀ f, P f → Q f)
    {w : Word scene (Cp p) α} (hw : w.All P) : w.All Q := by
  induction w with
  | leaf => exact pq _ hw
  | add _ _ i j => exact ⟨i hw.1, j hw.2⟩
  | mul _ _ i j => exact ⟨i hw.1, j hw.2⟩
  | cut _ _ _ _ i => exact i hw

variable {O : Objects}

lemma tests_add {x y : Config O scene K α} (hx : ValidTests x ts) (hy : y.Good) :
    ValidTests (x + y) ts :=
  ⟨hx.config.add hy, fun t ht => all_mono (fun _ h => h.add) (hx.held t ht)⟩

lemma pull_held {x : Config O scene K α} {P : Config O scene K β}
    {t : ATest scene (Cp p) α} (ht : t.HeldBy x) (f : β → α) :
    (t.pull f).HeldBy (pull f x + P) := by
  apply (Word.all_map ..).mpr
  exact all_mono (fun _ h => (h.pull f).add) ht

lemma tests_prod {x : Config O scene K α} {y : Config O scene K β} {us}
    (hx : ValidTests x ts) (hy : ValidTests y us) :
    ValidTests (x.prod y) (listen Prod.fst ts + listen Prod.snd us) := by
  refine ⟨hx.config.prod hy.config, ?_⟩
  intro _ ht
  rw [Multiset.mem_add] at ht
  rcases ht with h | h
  · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp h
    exact pull_held (hx.held t ht) _
  · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp h
    rw [Config.prod, add_comm]
    exact pull_held (hy.held t ht) _

lemma tests_pull {x : Config O scene K α}
    (hx : ValidTests x ts) (e : β ≃ α) :
    ValidTests (pull e x) (listen e ts) := by
  refine ⟨hx.config.pull e.injective, ?_⟩
  intro _ ht
  obtain ⟨t, h, rfl⟩ := Multiset.mem_map.mp ht
  rw [← add_zero (pull e x)]
  exact pull_held (hx.held t h) _

variable {x : Score K α} {u : Plan K Ω} {f : Ω → α}

lemma Expand.all (h : Expand x f u) (hx : x.Valid)
    {s} {w : Word scene (Cp p) α} (hw : w.All (x.Holds s)) :
    (w.map f).All (u.Holds s) := by
  rw [Word.all_map]
  exact all_mono (fun _ => h.holds hx) hw

lemma Expand.held (h : Expand x f u) (hx : x.Valid)
    {t : ATest scene (Cp p) α} (ht : t.HeldBy x) :
    (t.pull f).HeldBy u :=
  h.all hx ht

lemma Expand.validTests (h : Expand x f u) (hx : ValidTests x ts) :
    ValidTests u (listen f ts) := by
  refine ⟨h.valid hx.config, ?_⟩
  intro _ ht
  obtain ⟨t, ht', rfl⟩ := Multiset.mem_map.mp ht
  exact h.held hx.config (hx.held t ht')


variable {C : LowCost K} {v : FinEmb K p} (A : Arena C v)
variable [Finite α] [Nonempty α] [Finite Ω] [Nonempty Ω] [Finite β] [Nonempty β]

def meter (x : Score K α) (ts : Multiset (ATest scene (Cp p) α)) :=
  A.cost (script x).plan (listen (script x).port ts)

def readout (x : Score K α) (ts : Multiset (ATest scene (Cp p) α)) (c : ℝ)
    (w : Word scene (Cp p) α) :=
  A.N (script x).plan (listen (script x).port ts) c (w.map (script x).port)

lemma Expand.meter_eq (h : Expand x f u) (hx : ValidTests x ts) :
    meter A x ts = A.cost u (listen f ts) := by
  obtain ⟨e, pe, ue⟩ := (expanded x).unique h
  rw [meter, pe, ue, ← listen_twice]
  exact A.pull (h.validTests hx) e

lemma meter_prod {y : Score K β} {us} (hx : ValidTests x ts) (hy : ValidTests y us) :
    meter A (x.prod y) (listen Prod.fst ts + listen Prod.snd us) =
      meter A x ts + meter A y us := by
  rw [((expanded x).prod (expanded y)).meter_eq A (tests_prod hx hy),
    map_add, listen_twice, listen_twice]
  change A.cost _ (listen ((script x).port ∘ Prod.fst) _ +
    listen ((script y).port ∘ Prod.snd) _) = _
  rw [← listen_twice, ← listen_twice]
  exact A.prod ((expanded x).validTests hx) ((expanded y).validTests hy)

lemma meter_pull (hx : ValidTests x ts) (e : β ≃ α) :
    meter A (pull e x) (listen e ts) = meter A x ts := by
  rw [((expanded x).rebase e).meter_eq A (tests_pull hx e), listen_twice,
    show e ∘ e.symm ∘ (script x).port = (script x).port by funext; simp]
  rfl

lemma meter_mono {y : Score K α} {us} (hx : ValidTests x ts)
    (hy : ValidTests (x+y) (ts+us)) :
    meter A x ts ≤ meter A (x+y) (ts+us) := by
  obtain ⟨Z, b, w, hb, _, h⟩ := (expanded x).add (good_add.mp hy.config.good).2
  rw [h.meter_eq A hy, map_add, ← listen_twice _ Prod.fst]
  have gb : ValidTests (L := Cp p) b 0 := ⟨hb, by simp⟩
  have gx := (expanded x).validTests hx
  have big := h.validTests hy
  rw [map_add, ← listen_twice _ Prod.fst] at big
  have little := tests_prod gx gb
  rw [map_zero, add_zero] at little
  refine le_trans ?_ (A.mono little big)
  have eq : A.cost _ (listen Prod.fst (listen (script x).port ts) + listen Prod.snd 0)
      = meter A x ts + A.cost b 0 := A.prod gx gb
  rw [map_zero, add_zero, A.base hb] at eq
  rw [eq]
  exact le_add_of_nonneg_right (C.nonneg _ hb)


lemma meter_convex {y z : Score K α} {us ws}
    (hx : ValidTests x ts) (hy : ValidTests y us) (hz : ValidTests z ws)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hm : Mix t x y z)
    (hw : ATest.Mix t ts us ws) :
    meter A z ws ≤ (1-t) * meter A x ts + t * meter A y us := by
  obtain ⟨_, _, _, _, _, ex, ey, ez, m⟩ := exists_mix ht hm hx.config hy.config
  rw [ex.meter_eq A hx, ey.meter_eq A hy, ez.meter_eq A hz]
  exact A.convex (ex.validTests hx) (ey.validTests hy) (ez.validTests hz) ht m (listen_mix _ hw)

lemma readout_extend
    (hx : ValidTests x ts) (m : ℝ)
    {g : β → α} (hg : Function.Surjective g)
    {c : ℝ} {w : Word scene (Cp p) α} (hw : w.All (x.Holds (scene.core c)))
    {y : Score K β} {us}
    (hy : ValidTests (pull g (Config.shift m x) + y)
      (listen g (ts.map (ATest.shift m)) + us)) :
    readout A (pull g (Config.shift m x) + y)
      (listen g (ts.map (ATest.shift m)) + us) (c + m) (w.map g)
      ≤ readout A x ts c w := by
  obtain ⟨e, z, he, hp, hq⟩ :=
    ((expanded x).move m).extension hg (expanded (pull g (Config.shift m x) + y))
  have big := (expanded _).validTests hy
  unfold readout
  rw [Word.map_map, hp, ← Word.map_map]
  rw [hq, map_add, listen_twice, hp, ← listen_twice, listen_shift (script x).port] at big ⊢
  exact A.extend ((expanded x).validTests hx) m he ((expanded x).all hx.config hw) big

lemma meter_sensor (hx : ValidTests x ts) (z : Sensor K α)
    {c : ℝ} (hc : c ∈ Set.Ioo z.minus z.plus) :
    meter A (x + sensor z) ts =
      A.cost ((script x).plan + sensor (relabelSensor (script x).port z))
        (listen (script x).port ts) := by
  apply ((expanded x).add_sensor z).meter_eq A (tests_add hx (good_sensor.mpr ?_))
  have h := hc.1.trans hc.2
  unfold Sensor.minus Sensor.plus at h
  linarith only [h]


def liftArena : Arena (liftCost C) v where
  cost := meter A
  N := readout A
  compact := A.compact
  stable := A.stable
  base hx := by
    rw [meter, map_zero]
    exact A.base ((expanded _).valid hx)
  prod hx _ _ hy := meter_prod A hx hy
  pull hx e := meter_pull A hx e
  mono hx _ _ hy := meter_mono A hx hy
  convex hx _ _ _ _ hy hz _ ht hm hw := meter_convex A hx hy hz ht hm hw
  extend hx m _ hf _ _ hw _ _ hy := readout_extend A hx m hf hw hy
  free hx s _ g h := by
    rw [((expanded _).add_record s g).meter_eq A (tests_add hx good_record)]
    exact A.free ((expanded _).validTests hx) ((expanded _).holds hx.config h)
  move := by
    intro _ _ _ x _ a b d h _ g ha hb
    have ea := (expanded x).add_record a g
    have eb := (expanded x).add_record b g
    rw [ea.meter_eq A ha, eb.meter_eq A hb, ← (expanded x).range]
    exact A.move h (ea.validTests ha) (eb.validTests hb)
  copy := by
    intro _ _ _ x _ hx F _ r hs hr _ g h
    have e := expanded x
    rw [(e.add_records r F.site g).meter_eq A
          (tests_add hx ((good_sum ..).mpr fun _ _ => good_record)),
      ← e.range]
    exact A.copy (e.validTests hx) F hs hr (fun _ i => e.holds hx.config (h _ i))
  mask_zero hx b g s := by
    rw [((expanded _).add_mask b g s 0).meter_eq A (tests_add hx (good_mask.mpr le_rfl)),
        ((expanded _).add_record _ g).meter_eq A (tests_add hx good_record)]
    exact A.mask_zero ((expanded _).validTests hx) b _ s
  model := by
    intro _ _ _ x ts hx s _ g h
    have e := expanded x
    have m := A.model (e.validTests hx) (e.holds hx.config h)
    simpa only [Function.comp_def, readout, Word.map_map] using! m
  transport hx _ _ _ hw hw' F _ h d hd := by
    simp only [readout, Word.map]
    exact A.transport ((expanded _).validTests hx) ((expanded _).all hx.config hw)
      ((expanded _).all hx.config hw') F h d hd
  wall hx s F z g hg hz hf _ h b hb := by
    simp only [readout, Word.map]
    exact A.wall ((expanded _).validTests hx) s F z _ ((expanded _).holds hx.config hg)
      ((expanded _).holds hx.config hz) (fun _ => hf _) h b hb
  test hx _ ht := by
    intro V hV hv b hb
    simp only [readout, Word.map]
    exact A.test ((expanded _).validTests hx) (Multiset.mem_map.mpr ⟨_, ht, rfl⟩)
      V hV hv b hb
  add_test hx t ht a b hab hm := by
    rw [meter, map_add]
    have y := (expanded _).held hx.config ht
    have ls {Y : Type} (g : Y → _) : listen (p := p) g {t} = {t.pull g} := by simp [listen]
    rw [ls]
    refine A.add_test ((expanded _).validTests hx) y a b hab ?_
    intro V hV hv d hd
    simpa only [readout, Word.map] using! hm V hV hv d hd
  sensor hx z hz s hs hr F i t ht := by
    simp only [readout, Word.map]
    exact A.sensor ((expanded _).validTests hx) ((expanded _).sensors hx.config hz) hs
      ((expanded _).holds hx.config hr) F i t ht
  add_sensor hx z s hs hr F hm := by
    rw [meter_sensor A hx z hs]
    refine A.add_sensor ((expanded _).validTests hx) _ hs
      ((expanded _).holds hx.config hr) F ?_
    intro i lo hi t ht
    simpa only [readout, Word.map] using! hm i lo hi t ht
  add_shift_sensor hx z hz s hs hr d hd := by
    intro y hy
    rw [meter_sensor A hx y hy]
    exact A.add_shift_sensor ((expanded _).validTests hx) ((expanded _).sensors hx.config hz)
      hs ((expanded _).holds hx.config hr) hd hy
  copy_bit F d ε hd hε := by
    obtain ⟨bs, k⟩ := A.copy_bit F d ε hd hε
    refine ⟨bs, ?_⟩
    intro _ _ _ x _ hx _ _ h hm
    have e := expanded x
    rw [(e.add_record ..).meter_eq A (tests_add hx good_record)]
    refine k (e.validTests hx) (e.holds hx.config h) ?_
    intro i hi
    simpa only [readout, Word.map] using! hm i hi

lemma liftArena_N (x : Score K α) (c) (w) :
    (liftArena A).N x 0 c w = A.N (script x).plan 0 c (w.map (script x).port) := by
  change readout .. = _
  rw [readout, map_zero]

end OAI.NumberTheory.BSD.C02.Packet
