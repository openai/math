module

public import OAI.NumberTheory.BSD.C02.Courier.Supply
public import OAI.NumberTheory.BSD.C02.Chime.API
public import OAI.NumberTheory.BSD.C02.Chime.Echo
public import OAI.NumberTheory.BSD.C02.Chime.Tolls
import OAI.NumberTheory.BSD.C02.Courier.Sun
import OAI.NumberTheory.RankCircuits.Virtual.Profiles

/-!
# Installing the arena

Assign to a configuration with affine-profile probes its joint
encoding: the encoder of the configuration times the probe chords.
This works in the **same** market as without probes. The additional
recordings in the chords are harmless when required (held leaves).
Safety for actual prices is inherited from the configuration: every
probe chord, even before assuming held leaves, has finite upper
comparison with the alphabet record.

For the arena profile use direct evaluation in the joint encoding;
we need no compactness/minimax choice here. At zero tests it follows
that the resulting profile agrees with the encoder world on every
retained finite alphabet. See `ArenaSupply` for the form at center
zero used in packet construction.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Courier.Concert

open RankCircuits (Cp FinEmb Sensor Scene gwidth)
open RankCircuits.Spectrum hiding Arena
open Bell Mill Set
open scoped RealInnerProductSpace

attribute [local instance 2000] sigRing sigAdd sigAlg sigMod

section
variable {p : Nat.Primes} {K : Type} [Field K] (v : FinEmb K p) (M : Market p)
  [Timbre] {α β : Type}

/-! ## Model and finite-symbol compatibility -/

omit [Timbre] in
lemma retained {b : Sound p α} {x} {f : α → β}
    (h : b.Absorbs (record p f (scene.core x))) :
    b.Retains (spot x) (pullAlg _ f) := by
  rewrite [Retains]
  change b.Absorbs (pull p f (record p id (scene.core x)))
  rewrite [pull_record, Function.id_comp]
  exact h

lemma retained_N [Finite β] {b : Sound p α} {x} {f : α → β}
    (h : b.Retains (spot x) (pullAlg _ f)) (w : Wd p β) :
    (b.world _ _ h).N w = level b x (w.map f) := by
  rewrite [World.N, world_eval, level, song_map, song, Timbre.Term.map_ofWord, Function.comp_id]
  rfl

variable [Finite α]

lemma realized {b : Sound p α} {x} {f : α → β}
    (h : b.Absorbs (record p f (scene.core x))) :
    Realizable.{1} (level b x ∘ Word.map f) := by
  have := (finite_range f).to_subtype
  let g := rangeFactorization f
  have hg : b.Retains (spot x) (pullAlg _ g) :=
    retained (h.mono (record_le p _ (fun _ _ e => Subtype.ext e)))
  refine ⟨_, (b.world _ _ hg).x.map Subtype.val, fun w => ?_⟩
  rewrite [Model.Symbol.eval_map, ← World.N, retained_N, Word.map_map]
  rfl

/-! ## Joint encoding -/

def joint (c : Config (.cash K) scene K α) (ts : ListP p α) := enc v c * chords ts

def price (c : Config (.cash K) scene K α) (ts : ListP p α) := M.cost (joint v c ts)

variable {c d : Config (.cash K) scene K α} {ts us : ListP p α}

lemma joint_zero (c : Config (.cash K) scene K α) : joint v c 0 = enc v c := by
  rw [joint, chords_zero, mul_one]

lemma joint_add (c d : Config (.cash K) scene K α) (ts us : ListP p α) :
    joint v (c+d) (ts+us) = joint v c ts * joint v d us := by
  unfold joint
  rw [enc_add, chords_add, mul_mul_mul_comm]

lemma append (c d : Config (.cash K) scene K α) (ts : ListP p α) :
    joint v (c+d) ts = joint v c ts * enc v d := by
  simpa only [add_zero, joint_zero] using joint_add v c d ts 0

lemma meets {t : Probe p α} (ht : t ∈ ts) :
    Meets (level (joint v c ts) t.center) t.word t.F t.U (fun r => t.h + t.d*r) := by
  intro V sub hv r hr
  rewrite [level_cut]
  exact tuned_of_chord ((chords_absorbs ht).mul_left (enc v c)) V sub hv r hr

variable [Chime.API]

lemma joint_pull [Finite β] (c : Config (.cash K) scene K α) (ts : ListP p α) (f : β → α) :
    joint v (Config.pull f c) (ts.map (ATest.pull f)) = pull p f (joint v c ts) := by
  unfold joint
  rw [enc_pull, chords_pull, map_mul]

lemma joint_shift (c : Config (.cash K) scene K α) (ts : ListP p α) (m : ℝ) :
    joint v (Config.shift m c) (ts.map (ATest.shift m)) = slide (spot m) (joint v c ts) := by
  unfold joint
  rw [enc_shift, chords_shift, map_mul]

lemma safe (hc : c.Valid) (ts : ListP p α) : (joint v c ts).Safe :=
  (enc_safe v hc).grow (upper_chords ts) (stock_chords ts).pos

lemma held (ts : ListP p α) {x} {f : α → β} (h : c.Holds x f) :
    (joint v c ts).Absorbs (record p f x) :=
  (enc_holds v h).mul_right _

lemma available (ts : ListP p α) {x} {w : Wd p α} (h : w.All (c.Holds (scene.core x))) :
    (joint v c ts).Absorbs (rack x w) :=
  absorbs_rack h fun _ => held v ts

lemma has_sensor [Charges] (ts : ListP p α) {z : Sensor K α} (hz : z ∈ c.sensors)
    {x} (hx : x ∈ Inside z) :
    (joint v c ts).Absorbs (enc v (Config.sensor z)) := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hz
  have e : c = Config.sensor z + ⟨c.records, s, c.matrices⟩ := by
    ext1 <;> simp [hs]
  rewrite [e, add_comm, append]
  exact (stock_sensor v hx).absorbs.mul_left _

/-! ## Readout bounds -/

lemma extension [Finite β] {f : β → α} {x} {w : Wd p α}
    (hw : w.All (c.Holds (scene.core x))) (m : ℝ) {d : Config (.cash K) scene K β} {us} :
    level (joint v (Config.pull f (Config.shift m c) + d)
      ((ts.map (ATest.shift m)).map (ATest.pull f) + us)) (x+m) (w.map f)
      ≤ level (joint v c ts) x w := by
  rewrite [joint_add, joint_pull, joint_shift, level, level, song_map, spot_add]
  have live := song_live (available v ts hw)
  apply le_trans _ (Timbre.play_slide live (spot m)).le
  exact Timbre.play_ext_le (live.mono fun _ h => h.slide (spot m)) _ _

lemma carry {x y} {w : Wd p α} (hx : w.All (c.Holds (scene.core x)))
    (hy : w.All (c.Holds (scene.core y))) (F : Frame scene) {U} (h : IsCell U)
    (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    level (joint v c ts) y (w.cut F U h) ≤ Real.exp d * level (joint v c ts) x (w.cut F U h) := by
  rewrite [level_cut, level_cut]
  refine Timbre.transport (song_live (available v ts hx)) (song_live (available v ts hy))
    F h (stroke F (y-x)) (by rw [stroke_site, spot_sub]) fun q hq => ?_
  rewrite [stroke_inner]
  exact hd q hq

lemma wall (x : ℝ) (F : Frame scene) (z : F.M) (f : α → Cp p)
    (hx : c.Holds (scene.core x) f) (hz : c.Holds (Scene.shift x (F.site z)) f)
    (hf : ∀ a, ‖f a‖ ≤ 1) {U} (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪z,k⟫) :
    level (joint v c ts) x ((Word.leaf f).cut F U h) ≤ Real.exp (-b) := by
  rewrite [level_leaf]
  refine Timbre.wall (live_of_record (held v ts hx)) F h (z := z) (a := 0)
    ?_ (by simpa only [add_zero])
  rewrite [spot, shift_xy_zero]
  exact (held v ts hz).mono (tap_le_record p _ _ _ _ (fun _ _ => id) (by simpa))

/-! ## Cost bounds -/

lemma free (hd : d.Good) (h : (joint v c ts).Absorbs (enc v d)) :
    price v M (c+d) ts = price v M c ts := by
  rewrite [price, append, h.eq (one_le_enc v hd)]
  rfl

omit [Chime.API] in
lemma mask_zero [Chime.Repeats] (b f x) :
    price v M (c + Config.mask b f x 0) ts = price v M (c + Config.record (scene.core x) f) ts := by
  rw [price, price, append, append, enc_mask_zero, enc_record]

section
variable [Nonempty α]

lemma compare (hc : c.Valid) (hd : d.Valid) {r : ℝ}
    (h : joint v d us ≤ joint v c ts * cash r) :
    price v M d us ≤ price v M c ts + r :=
  M.cost_bound (safe v hd _) (safe v hc _) h

lemma pay (hc : c.Valid) (hd : d.Good) {r : ℝ}
    (h : joint v c ts * enc v d ≤ joint v c ts * cash r) :
    price v M (c+d) ts ≤ price v M c ts + r :=
  compare v M hc (hc.add hd) (by rw [append]; exact h)

lemma add_test (hc : c.Valid) {t : Probe p α} (ht : t.HeldBy c)
    (a b : ℝ) (hab : ∀ k ∈ t.U, 0 ≤ a+b*k.fst)
    (hm : Meets (level (joint v c ts) t.center) t.word t.F t.U
      (fun r => (t.h-a)+(t.d-b)*r)) :
    price v M c (ts + {t}) ≤ price v M c ts + raise t a b := by
  apply compare v M hc hc
  rewrite [joint, chords_add, chords_singleton, ← mul_assoc]
  refine buy_chord (available v ts ht) hab fun V sub hv r hr => ?_
  rewrite [← level_cut _ _ _ _ hv]
  exact hm V sub hv r hr

lemma prod [Finite β] [Nonempty β]
    (hc : ValidTests c ts) {d : Config (.cash K) scene K β} {us} (hd : ValidTests d us) :
    price v M (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) =
      price v M c ts + price v M d us := by
  rewrite [price, Config.prod, joint_add, joint_pull, joint_pull]
  exact M.cost_times (safe v hc.config _) (safe v hd.config _)

lemma pull_price [Finite β] (hc : ValidTests c ts) (e : β ≃ α) :
    price v M (Config.pull e c) (ts.map (ATest.pull e)) = price v M c ts := by
  rewrite [price, joint_pull]
  exact M.cost_pull (safe v hc.config _) e

lemma mono (hc : ValidTests c ts) (hd : ValidTests (c+d) (ts+us)) :
    price v M c ts ≤ price v M (c+d) (ts+us) := by
  refine M.mono (safe v hc.config _) (safe v hd.config _) ?_
  rewrite [joint_add]
  exact le_mul_of_one_le_right' (one_le_mul
    (one_le_enc v (Config.good_add.mp hd.config.good).2) (stock_chords us).pos)

lemma motion {x y d} (h : Scene.Step x y d) {f : α → β}
    (hx : ValidTests (c + Config.record x f) ts)
    (hy : ValidTests (c + Config.record y f) ts) :
    price v M (c + Config.record y f) ts ≤ price v M (c + Config.record x f) ts +
      d * Config.rangeLog f := by
  apply compare v M hx.config hy.config
  rewrite [append, append, enc_record, enc_record, ← step_iff_rho.mp h, mul_assoc]
  exact mul_le_mul_right (record_move p f x y) _

lemma copies [Chime.Repeats] (hc : ValidTests c ts)
    (F : Frame scene) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {f : α → β} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    price v M (c + ∑ x ∈ r, Config.record (F.site x) f) ts ≤
      price v M c ts + (gwidth r - gwidth s) * Config.rangeLog f := by
  apply pay v M hc.config (by simp)
  simp only [enc_sum, enc_record]
  refine (mul_le_mul_right (records_le p (r := F.site) (rho_apt F.apt) hs hr f) _).trans ?_
  rewrite [← mul_assoc]
  exact mul_le_mul_left (Bell.Absorbs.prod (fun x hx => held v ts (h x hx))).le _

end

/-! ## Arena -/

variable [NumberField K] [Charges] [Chime.Repeats]

def arena (C : Config.Costs (.cash K) scene K)
    (hbase : ∀ {α : Type} [Finite α] [Nonempty α] (c : Config (.cash K) scene K α),
      c.Valid → C.cost (.fin ⟨p, v⟩) c = M.cost (enc v c)) :
    Arena C v where
  cost := fun c ts => price v M c ts
  N := fun c ts => level (joint v c ts)
  compact := RankCircuits.Virtual.compact _ _
  stable := RankCircuits.Virtual.stable _ _
  base := fun hc => by rw [price, joint_zero, hbase _ hc]
  prod := fun hc => fun hd => prod v M hc hd
  pull := fun hc e => pull_price v M hc e
  mono := fun hc => fun hd => mono v M hc hd
  free := fun _ => fun h => free v M Config.good_record (by
    rewrite [enc_record]
    exact held v _ h)
  convex := fun hc => fun hd he => fun ht hm hw =>
    M.convex (safe v hc.config _) (safe v hd.config _) (safe v he.config _) ht
      ((enc_mix v ht hm).mul (mix_chords ht hw))
  move := fun h => fun hx hy => motion v M h hx hy
  copy := fun hc F => fun hs hr => fun h => copies v M hc F hs hr h
  mask_zero := fun _ => mask_zero v M
  model := fun _ => fun h => realized (held v _ h)
  extend := fun _ m => fun _ => fun hw => fun _ => extension v hw m
  transport := fun _ => fun hx hy F => fun h d hd => carry v hx hy F h d hd
  wall := fun _ x F z f hx hz hf => fun h b hb => wall v x F z f hx hz hf h b hb
  test := fun _ => fun ht => meets v ht
  add_test := fun hc => fun ht a b hab hm => add_test v M hc.config ht a b hab hm
  sensor := fun _ => fun hz => fun hx hr F i t ht =>
    sun v hx (held v _ hr) (has_sensor v _ hz hx) F i t ht
  add_sensor := fun _ _ => fun hx hr F hm =>
    free v M (Config.good_sensor.mpr (size_pos hx).le)
      (free_sun v hx (held v _ hr) F hm)
  add_shift_sensor := fun hc => fun hz => fun hx hr => fun hd => fun hy =>
    pay v M hc.config (Config.good_sensor.mpr (size_pos hy).le)
      (buy_moved v hx (held v _ hr) (has_sensor v _ hz hx) baseFrame hd hy)
  copy_bit := fun F d ε hd he => by
    obtain ⟨bs, H⟩ := bit_tests p F d ε hd he
    exact ⟨bs, fun hc => fun h k => pay v M hc.config Config.good_record (by
      rewrite [enc_record]
      exact H (held v _ h) k)⟩

end

public theorem supply [Timbre] [Chime.API] [Chime.Repeats] [Charges] :
    ArenaSupply where
  get := by
    intro K _ _ C p v M h
    refine ⟨arena v M C h, ?_⟩
    intro α X _ _ _ c t _ ht
    refine ⟨retained (x := 0) (enc_holds v ht), fun w => ?_⟩
    change _ = level (joint v c 0) 0 (w.map t)
    rewrite [joint_zero]
    exact retained_N _ _

end OAI.NumberTheory.BSD.C02.Courier.Concert
