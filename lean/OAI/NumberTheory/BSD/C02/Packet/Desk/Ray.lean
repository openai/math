module

public import OAI.NumberTheory.BSD.C02.Packet.Desk.Blend
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Factory
public import OAI.NumberTheory.RankCircuits.DeskTheory.Aperture
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Sees

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill.BuildDesk

open RankCircuits hiding Config
open DeskTheory
open DeskTheory.Proof

variable {O : Objects}

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

namespace Reel
open scoped Classical
variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {T : Config O S K α}

lemma Stock.copy_bound (hx : x.Stock) (hT : T.Good)
    (F : Frame S) (f : α → β) (B : Finset F.M) (ne : B.Nonempty)
    (held : ∀ᶠ s in horizon, ∀ q ∈ B, (x.trial T s).cfg.Holds (F.site q) (f ∘ x.port))
    (z : F.M) :
    x.price .cold (record (F.site z) f) ≤
      x.price .cold T + (gwidth (insert z B) - gwidth B) * rangeLog f := by
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ good_record)
    ((hx.roll.tendsto _ hT).add_const _)
  filter_upwards [held,eventually_ge 0] with s hh hs
  have cp := C.copy (v := .cold) .cold (hx.trial_valid hT hs)
    F.apt ne (Finset.subset_insert z B) hh
  rw [rangeLog_comp _ hx.onto,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self z B)] at cp
  let A := ∑ q ∈ (insert z B).erase z, (record (F.site q) (f ∘ x.port) : Config O S K Ω)
  have ag : A.Good := (good_sum ..).mpr fun _ _ => good_record
  have mo := C.mono (.cold) (hx.trial_valid
    (good_record (p := F.site z) (f := f)) hs) (((good_pull x.port).mpr hT).add ag)
  have eq : (x.trial (record (F.site z) f) s).cfg + (pull x.port T + A) =
      (x.trial T s).cfg + (record (F.site z) (f ∘ x.port) + A) := by
    simp only [trial_cfg,pull_record]; abel
  rw [eq] at mo
  unfold Shot.bill
  rw [trial_q,trial_q, sub_add_eq_add_sub]
  exact sub_le_sub_right (mo.trans cp) _

lemma Iso.ray [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β} {e E}
    (i : x.Iso y e E) (hy : y.Roll) {p} (r : y.ray p) : x.ray p := by
  have hp : record (O := O) (K := K) p (@id α) = pull e (record p id) := by
    rw [pull_record]
    exact record_congr _ (fun _ _ => e.injective.eq_iff.symm)
  rw [Reel.ray,hp,i.price hy _ good_record]
  exact r

lemma Stock.scale_ray (hx : x.Stock) {p} (r : x.ray p) {t : ℝ} (ht : 0 ≤ t) :
    x.ray (t • p) := by
  rw [ray, ← scale_record, hx.scale good_record ht]
  rw [ray] at r
  rw [r,mul_zero]

lemma Stock.ray_zero (hx : x.Stock) : x.ray 0 := by
  have eq := hx.send_zero .cold good_zero id
  rw [add_zero,hx.roll.cold_zero] at eq
  exact eq

lemma Stock.price_free_sum (hx : x.Stock) {ι : Type} (I : Finset ι)
    (T : ι → Config O S K α)
    (g : ∀ i ∈ I, (T i).Good) (e : ∀ i ∈ I, x.price .cold (T i) = 0) :
    x.price .cold (∑ i ∈ I, T i) = 0 := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,hx.roll.cold_zero]
  | @insert a I ha ih =>
    simp only [Finset.forall_mem_insert] at g e
    have gs := (good_sum ..).mpr g.2
    have u := hx.inc_na .cold g.1 gs
    rw [ih g.2 e.2, e.1, zero_add] at u
    rw [Finset.sum_insert ha]
    exact le_antisymm u (hx.roll.nonneg (g.1.add gs))

lemma Stock.ray_bound (hx : x.Stock) (F : Frame S) (B : Finset F.M) (ne : B.Nonempty)
    (free : ∀ q ∈ B, x.ray (F.site q)) (f : α → β) :
    x.H f ≤ (gwidth (insert F.H B) - gwidth B) * rangeLog f := by
  let T : Config O S K α := ∑ q ∈ B, record (F.site q) id
  have fee : x.price .cold T = 0 := hx.price_free_sum B _ (fun _ _ => good_record) free
  have gt : T.Good := (good_sum ..).mpr (fun _ _ => good_record)
  rw [← zero_add ((gwidth _ - _) * _), ← fee]
  unfold Reel.H send
  rw [← F.site_H]
  apply hx.copy_bound gt F f B ne _ F.H
  exact Eventually.of_forall fun _ _ r => Holds.add_left
    (((holds_sum (w := fun q => record (K := K) (F.site q) (@id α)) r holds_record).comp f).pull _)

lemma Stock.aperture (hx : x.Stock) (F : Frame S) (N : Finset F.M) (n0 : 0 ∉ N)
    (free : ∀ n ∈ N, x.ray (F.site n)) (f : α → β) :
    x.H f ≤ chamberWeight F N * rangeLog f := by
  apply ge_of_tendsto ((Aperture.margin F N n0).mul_const _)
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine hx.ray_bound F (Aperture.rays F N t) (Finset.insert_nonempty ..) ?_ f
  rw [Aperture.rays,Finset.forall_mem_insert, Finset.forall_mem_image]
  constructor
  · rw [Frame.site, Scene.Apt.site_zero]
    exact hx.ray_zero
  · intro n r
    rw [Frame.site, Scene.Apt.site_smul _ ht]
    exact hx.scale_ray (free n r) ht

lemma Stock.promote_ray (hx : x.Stock) {p} (r : x.ray p) : x.promote.ray p :=
  le_antisymm ((hx.promote_price .cold good_record).trans (le_of_eq r))
    (hx.promote.roll.nonneg good_record)

end Reel

namespace Kit

variable {k : Kit C}

lemma scale_ray (d : Desk k.setup α) {p} {t : ℝ} (ht : 0 < t) (r : d.Ray p) :
    d.Ray (t • p) :=
  (st d).ready.scale_ray r ht.le

lemma common (c : Flow.Ctx k.setup.flow) (F : Frame S) (N : Finset F.M) (n0 : 0 ∉ N)
    (h : ∀ i, ∀ n ∈ N, (c.desk i).2.Ray (F.site n)) (f : c.Ω → β) :
    c.ent f ≤ chamberWeight F N * rangeLog f := by
  rw [ent_eq c f]
  apply (rig_ready c).aperture F N n0
  intro n r
  have rolls := fun i => (item c i).ready.roll
  apply (rig_zero_iso c).ray (Reel.Roll.pi rolls)
  exact (Reel.price_tuple rolls .cold (fun _ => id) (F.site n)).trans
    (Finset.sum_eq_zero (fun i _ => h i n r))

end Kit


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

open scoped RealInnerProductSpace Classical

omit [WAPI] in
lemma flank_width (F : Frame S) (n : F.M) (hn : n ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    gwidth {n+t • F.H,0,n} - gwidth {0,n} ≤ t * (flankFee F n + t / (4*‖n‖)) := by
  have unit : ‖F.H‖ = 1 := by
    have sq : ‖F.H‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq _).symm.trans (F.inner_H _)
    nlinarith only [sq,norm_nonneg F.H]
  have step : ‖t • F.H‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg ht,unit,mul_one]
  rw [Gaussian.width_triangle, Gaussian.perim3, Gaussian.width_pair, dist_zero_right,
    dist_zero_left, dist_comm n, dist_eq_norm, add_sub_cancel_left, step, flankFee]
  have e := norm_add_sq_real n (t • F.H)
  rw [step,real_inner_smul_right,real_inner_comm,F.inner_H] at e
  have p : 0 < ‖n‖ := norm_pos_iff.mpr hn
  field_simp
  nlinarith only [e,sq_nonneg (‖n+t • F.H‖-‖n‖)]

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

namespace Reel

omit [WAPI] in
lemma Ready.flank (hx : x.Ready) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    x.loss (record (F.site n) f) ≤ flankFee F n * rangeLog f := by
  let T : Config O S K α := record (F.site n) f
  let fee (t : ℝ) := (flankFee F n + t / (4*‖n‖)) * rangeLog f
  have cont : Continuous fee := by unfold fee; fun_prop
  rw [show flankFee F n * rangeLog f = fee 0 by simp [fee]]
  apply ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have held : ∀ᶠ s in horizon, ∀ q ∈ ({0,n} : Finset _),
      (x.trial T s).cfg.Holds (F.site q) (f ∘ x.port) := by
    filter_upwards [eventually_ge 0] with s hs
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    rw [show F.site 0 = 0 by exact F.apt.site_zero]
    exact ⟨((hx.ported hs).comp f).add,(holds_record.pull x.port).add_left⟩
  have l := hx.copy_bound (T := T) good_record F f _ (Finset.insert_nonempty ..)
    held (n+t • F.H)
  have lower := hx.slope (T := record (F.site n) f) good_record t
  rw [shift_record] at lower
  rw [show F.site (n+t • F.H) = Scene.shift t (F.site n) by exact F.apt.site_shift ..] at l
  apply (mul_le_mul_iff_right₀ ht).mp
  unfold fee
  rw [← mul_assoc t _ (rangeLog f)]
  apply (add_le_add_iff_left (x.price .cold T)).mp
  have := hx.finite
  have : Nonempty α := Nonempty.map x.port inferInstance
  have nn : 0 ≤ rangeLog f :=
    Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := Set.range f)))
  exact lower.trans (l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (flank_width F n hn ht.le) nn)))

end Reel

namespace Estate

variable (E : Estate k)
include E

lemma flank_reel (hx : x.Ready) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    ∃ y, Flank (k.desk hx) F n f y := by
  have hT : (record (O := O) (K := K) (F.site n) f).Good := good_record
  refine ⟨k.desk (hx.upgrade hT), ?_⟩
  constructor
  · exact k.dom_of_extension _ _ (hx.upgrade_ext hT)
  · exact E.upgrade hx hT
  · intro t
    exact hx.flank_liquid (F.site n) f (fun w => good_manifest S K (t w))
  · intro v U i bd e g
    apply (E.intermediate hx.toStock hT v).zero F U i bd (g ∘ f)
    refine Sees.proj_zero ((hx.attach hT).watches (E.arena v)) i (far_ray n e ?_) g
    intro t _
    filter_upwards [Clock.eventually_now t] with s hs
    refine ⟨s.now,hs,?_⟩
    rw [Scene.shift_zero]
    simp only [Reel.bare,Reel.attach_cfg,scale_record,pull_record]
    exact holds_record.add_left
  · rw [desk_e,desk_e]
    exact hx.flank F n hn f

lemma flank (d : Desk k.setup α) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    ∃ y, Flank d F n f y :=
  E.flank_reel (st d).ready F n hn f

end Estate


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas
open scoped RealInnerProductSpace Classical

namespace Aperture
open DeskTheory.Proof.Aperture

variable (K α) (F : Frame S)

def row (q : F.M) : Config O S K α := record (F.site q) id

def cloud (B : Finset F.M) : Config O S K α := ∑ q ∈ B, row K α F q

def crown (N : Finset F.M) (t u : ℝ) : Config O S K α :=
  row K α F 0 + ∑ n ∈ N, (row K α F (t • n) + row K α F (t • n + u • F.H))

section
omit [NumberField K]

lemma cloud_held (B : Finset F.M) {q} (hq : q ∈ B) :
    (cloud (O := O) K α F B).Holds (F.site q) id :=
  holds_sum hq holds_record

lemma cloud_valid {B : Finset F.M} (ne : B.Nonempty) :
    (cloud (O := O) K α F B).Valid := by
  obtain ⟨q,hq⟩ := ne
  rw [cloud, ← Finset.add_sum_erase _ _ hq]
  exact valid_id.add ((good_sum ..).mpr fun _ _ => good_record)

lemma cloud_insert (B : Finset F.M) (q : F.M) :
    Match (cloud (O := O) K α F B + row K α F q) (cloud K α F (insert q B)) := by
  by_cases e : q ∈ B
  · rw [Finset.insert_eq_of_mem e]
    exact (RD.holds (cloud_held K α F B e)).cert.symm
  · unfold cloud
    rw [Finset.sum_insert e,add_comm]
    exact .refl _

lemma overlap (N : Finset F.M) (t u b : ℝ) :
    Match (crown (O := O) K α F N t u + row K α F (b • F.H)) (cloud K α F (tips F N t u b)) := by
  induction N using Finset.induction_on with
  | empty =>
    simpa [cloud,crown,tips] using cloud_insert (O := O) K α F {0} (b • F.H)
  | @insert n N hn ih =>
    have e : tips F (insert n N) t u b =
        insert (t • n+u • F.H) (insert (t • n) (tips F N t u b)) := by
      simp only [tips, Finset.image_insert]
      ext
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    have g : crown (O := O) K α F (insert n N) t u + row K α F (b • F.H) =
        crown K α F N t u + row K α F (b • F.H) + row K α F (t • n) +
          row K α F (t • n + u • F.H) := by
      rw [crown,crown,Finset.sum_insert hn]
      abel
    rw [g,e]
    exact (((ih.add_right _).trans (cloud_insert ..)).add_right _).trans (cloud_insert ..)

lemma crown_valid (N : Finset F.M) (t u) : (crown (O := O) K α F N t u).Valid :=
  valid_id.add ((good_sum ..).mpr fun _ _ => good_record.add good_record)

lemma crown_root (N : Finset F.M) (t u) : (crown (O := O) K α F N t u).Holds (F.site 0) id :=
  holds_record.add

lemma crown_low (N : Finset F.M) (t u) {n} (hn : n ∈ N) :
    (crown (O := O) K α F N t u).Holds (F.site (t • n)) id :=
  Holds.add_left (holds_sum hn holds_record.add)

lemma crown_high (N : Finset F.M) (t u) {n} (hn : n ∈ N) :
    (crown (O := O) K α F N t u).Holds (F.site (t • n+u • F.H)) id :=
  Holds.add_left (holds_sum hn holds_record.add_left)

lemma row_scale {r : ℝ} (hr : 0 ≤ r) (q : F.M) :
    scale r (row (O := O) K α F q) = row K α F (r • q) := by
  simp only [row, scale_record, Frame.site, F.apt.site_smul hr]

lemma crown_scale (N : Finset F.M) (t u) {r : ℝ} (hr : 0 ≤ r) :
    scale r (crown (O := O) K α F N t u) = crown K α F N (r*t) (r*u) := by
  simp only [crown,map_add,map_sum,row_scale K α F hr,smul_zero,smul_add,smul_smul]

lemma row_push {a b c : F.M} (e : a+b=c) :
    Push (row (O := O) K α F a) (row K α F b) (row K α F c) := by
  intro t ht
  have p := sub_pos.mpr ht.2
  rw [row_scale _ _ _ (inv_nonneg.mpr p.le), row_scale _ _ _ (inv_nonneg.mpr ht.1.le)]
  have eq : (1-t) • (1-t)⁻¹ • a + t • t⁻¹ • b = c := by
    rw [smul_inv_smul₀ p.ne', smul_inv_smul₀ ht.1.ne', e]
  rw [← eq]
  exact Mix.record id (.apt F.apt _ _)

lemma crown_push (N : Finset F.M) (t u t' u') :
    Push (crown (O := O) K α F N t u) (crown K α F N t' u') (crown K α F N (t+t') (u+u')) := by
  refine Push.add (row_push K α F (add_zero _)) ?_
  induction N using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Push.zero
  | @insert n N hn ih =>
    simp only [Finset.sum_insert hn]
    refine Push.add (Push.add (row_push _ _ _ ?_) (row_push _ _ _ ?_)) ih
    · rw [add_smul]
    · rw [add_smul, add_smul]; abel

end

variable {K} (C : Costs O S K)
variable (N : Finset F.M)

/-- Crown reel. The large fee has a part linear in the fast scale
(distance to the walls), and one in the slower scale (fee of the
second row). -/
def reel : Reel C α α where
  shot s :=
    let u := s.now
    let t := s.rest.now
    ⟨crown K α F N t u,
      (t * gwidth (insert 0 N) + u * litWeight F N) * Real.log (Nat.card α)⟩
  port := id

variable [Finite α] [Nonempty α] (v : Flavor K)

lemma cost (t u b) :
    C.cost v (crown K α F N t u + row K α F (b • F.H)) =
      gwidth (tips F N t u b) * Real.log (Nat.card α) :=
  ((overlap K α F N t u b).cost C v
    ((crown_valid ..).add good_record)
    (cloud_valid _ _ _ (nonempty ..))).trans (C.diag v α F.apt (nonempty ..))

local notation "X" => reel α F C N

lemma trial_bill (s : Clock) (b : ℝ) :
    ((X).trial (row K α F (b • F.H)) s).bill v =
      (gwidth (tips F N s.rest.now s.now b) - s.rest.now*gwidth (insert 0 N) -
        s.now*litWeight F N) * Real.log (Nat.card α) := by
  simp only [Shot.bill, Reel.trial_cfg, Reel.trial_q, reel, Mill.Config.pull_id, cost]
  ring

lemma tendsto_trial (n0 : 0 ∉ N) {b : ℝ} (hb : 0 ≤ b) (a : Clock) :
    Tendsto (fun s => ((X).trial (row K α F (b • F.H)) (s-a)).bill v)
      horizon (𝓝 (b * chamberWeight F N * Real.log (Nat.card α))) := by
  refine Clock.tendsto_cons ?_ tendsto_const_nhds
  filter_upwards [slow_le (eventually_ge_atTop a.now)] with u hu
  have lim := (tips_limit F N n0 (sub_nonneg.mpr hu) hb).sub_const ((u-a.now) * litWeight F N)
  rw [add_sub_cancel_left] at lim
  have g : Tendsto (fun s : Clock => s.now-a.rest.now) horizon atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (Clock.eventually_now (z+a.rest.now)).mono fun _ h => le_sub_iff_add_le.mpr h
  simp only [trial_bill,Clock.now_sub,Clock.rest_sub,now_cons,rest_cons]
  exact (lim.comp g).mul_const _

lemma tendsto_bill (n0 : 0 ∉ N) (a : Clock) :
    Tendsto (fun s => ((X).shot (s-a)).bill v) horizon (𝓝 0) := by
  have h := tendsto_trial α F C N v n0 le_rfl a
  rw [zero_mul,zero_mul,zero_smul] at h
  refine h.congr (fun s => ?_)
  simp only [Shot.bill, Reel.trial_cfg, Reel.trial_q, reel, Mill.Config.pull_id]
  exact congrArg (· - _) (C.free v (crown_valid ..) (crown_root ..))

lemma stock (n0 : 0 ∉ N) : (X).Stock where
  light := by
    apply Light.step
    intro u
    apply Light.step
    intro t
    exact Light.const ((X).shot (Clock.cons u (Clock.cons t 0)))
  valid _ := crown_valid ..
  capture := tendsto_bill α F C N .cold n0
  onto := Function.surjective_id
  ported := by
    intro s _
    rw [show (0 : S.Site) = F.site 0 by exact F.apt.site_zero.symm]
    exact crown_root ..
  joined :=
    { left := rfl
      right := rfl
      adv := by
        intro s t _ _
        exact ⟨crown_push K α F N _ _ _ _, by simp only [reel,rest_add,now_add]; ring⟩ }
  hom := by
    intro r hr s _
    ext1
    · exact (crown_scale _ _ _ _ _ _ hr).symm
    · simp only [Shot.q_scale,reel,rest_smul,now_smul]
      ring

lemma base (n0 : 0 ∉ N) : (X).price v 0 = 0 :=
  tendsto_nhds_unique ((stock _ _ _ _ n0).roll.tendsto_base v)
    (by simpa using tendsto_bill α F C N v n0 0)

lemma entropy (n0 : 0 ∉ N) :
    (X).e = chamberWeight F N * Real.log (Nat.card α) := by
  have g := tendsto_trial α F C N .cold n0 zero_le_one 0
  simp only [sub_zero,one_mul,one_smul,row, Frame.site_H] at g
  exact tendsto_nhds_unique ((stock _ _ _ _ n0).roll.tendsto .cold good_record) g

lemma free (n0 : 0 ∉ N) {n} (hn : n ∈ N) : (X).ray (F.site n) := by
  rw [Reel.ray, ← zero_add (record _ _)]
  refine ((stock _ _ _ _ n0).roll.record_free .cold good_zero ?_).trans
    (base α F C N _ n0)
  filter_upwards [rest_tendsto.eventually (Clock.eventually_now 1)] with s st
  rw [Reel.trial_zero]
  let t := s.rest.now
  have p : 0 < t := one_pos.trans_le st
  have m := Scene.Mix.apt (t := t⁻¹) F.apt 0 (t • n)
  rw [smul_zero, inv_smul_smul₀ p.ne', zero_add] at m
  exact RD.chord ⟨(inv_pos.mpr p).le, inv_le_one_of_one_le₀ st⟩ m
    (RD.holds (crown_root ..)) (RD.holds (crown_low _ _ _ _ _ _ hn))

omit [Finite α] [Nonempty α] in
lemma wall (v : FinPlace K) {n} (hn : n ∈ N) {U}
    (pos : PosBand U) (clip : ∀ q ∈ U, 0 ≤ ⟪n,q⟫) :
    Far ((X).bare (v := v)) 0 id F U := by
  obtain ⟨a,_,ha,q⟩ := pos
  intro B
  filter_upwards [rest_tendsto.eventually (Clock.eventually_now 0),
    Clock.eventually_now (B/a),Clock.eventually_now 0] with s st sb sz
  refine ⟨s.rest.now • n + s.now • F.H,?_,?_⟩
  · rw [Scene.shift_zero]
    exact crown_high _ _ _ _ _ _ hn
  · intro r hr
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left, F.inner_H]
    exact ((div_le_iff₀ ha).mp sb).trans
      ((mul_le_mul_of_nonneg_left (q hr).1.le sz).trans
        (le_add_of_nonneg_left (mul_nonneg st (clip r hr))))

open Reel

lemma height (n0 : 0 ∉ N) :
    (stock α F C N n0).promote.ht = 0 := by
  have hx := stock α F C N n0
  refine le_antisymm (sub_nonpos.mpr ?_) hx.promote.ht_nonneg
  apply hx.promote_pot.trans
  apply le_trans _ hx.promote.cap_nonneg
  simp [pot,flux,profile,fun v => base α F C N v n0]

end Aperture

open Aperture

lemma Estate.chamber [WAPI] {k : Kit C} (E : Estate k)
    (α : Type) [Nonempty α] [Finite α] (F : Frame S) (N : Finset F.M) (n0 : 0 ∉ N) :
    ∃ d : Desk k.setup α, Chamber d F N := by
  have hx := stock α F C N n0
  refine ⟨k.desk hx.promote, ?_⟩
  constructor
  · rw [k.desk_ht,height α F C N n0]
  · rw [k.desk_e,hx.promote_e]
    exact entropy α F C N n0
  · exact fun _ hn => hx.promote_ray (free α F C N n0 hn)
  · intro n hn v U i pos clip g
    apply (E.promote hx v).zero F U i pos.hBd g
    exact (hx.watches _).proj_zero (f := id) i (wall α F C N v hn pos clip) g

theorem Estate.angular [WAPI] {k : Kit C} (E : Estate k) : Angular k.setup where
  flank := E.flank
  scale_ray := Kit.scale_ray
  chamber := E.chamber
  common c F N n0 h _ f := Kit.common c F N n0 h f


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
