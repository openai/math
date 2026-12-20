module

public import OAI.NumberTheory.BSD.C02.Packet.Expansion

/-!
# Costs for scores via expansion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits (Sensor Scene)
open Mill Mill.Config

variable {K : NF} {α β γ : Type}

open BuildDesk

abbrev LowCost (K : NF) := Costs (.cash K) scene K

/-! ## Rough fees -/

section Fees
variable [Finite α] [Nonempty α] [Finite β] [Nonempty β]
variable (F : Fees (.cash K) K)

def feesUp : Fees (capsules K) K where
  fee := F.fee
  nonneg := F.nonneg
  fee_pull := F.fee_pull
  matrixFee a := F.total a.T.total
  matrixFee_nonneg _ := fees_nonneg ..

lemma fees_pull (x : Plan K α) {f : β → α} (hf : Function.Surjective f) :
    F.total (pull f x) = F.total x := by
  simp [Fees.total, pull, F.fee_pull f hf]

lemma fees_pull_dry {x : Plan K α} (hx : x.sensors = 0) (f : β → α) :
    F.total (pull f x) = F.total x := by
  simp [Fees.total, pull, hx]

lemma fees_load (a : Capsule K) (f : α → a.X) (c s : ℝ) :
    F.total (a.load f c s) = F.total a.T.total := by
  have fees_shift (z : Plan K (a.X × a.T.Y)) :
      F.total (Config.shift c z) = F.total z := by simp [Fees.total, Config.shift]
  rw [Capsule.load, fees_pull_dry, fees_shift, fees_scale]
  simp [Config.shift, scale, a.T.final.1]

lemma Stem.fees {Y : Type}
    {x : Score K α} {u : Plan K (α × Y)} (h : Stem x u) :
    ∀ [Finite Y] [Nonempty Y], F.total u = (feesUp F).total x := by
  induction h with
  | nil => intro _ _; simp [Fees.total]
  | recd => intro _ _; simp [Fees.total]
  | masked =>
    intro _ _
    simp [Fees.total, mask, feesUp, F.fee_pull _ Prod.fst_surjective]
  | cap =>
    intro _ _
    rw [fees_load]
    simp [Fees.total, matrix, feesUp]
  | add hu hv iu iv =>
    intro _ _
    have := hu.finite
    have := hu.nonempty
    have := hv.finite
    have := hv.nonempty
    rw [merge, fees_add, fees_add, fees_pull, fees_pull, iu, iv]
    · exact Function.surjective_id.prodMap Prod.snd_surjective
    · exact Function.surjective_id.prodMap Prod.fst_surjective

lemma Expand.fees {x : Score K α} {f : β → α} {v : Plan K β}
    (h : Expand x f v) :
    F.total v = (feesUp F).total x := by
  obtain ⟨_, _, h, e, _, rfl⟩ := h
  have := h.finite
  have := h.nonempty
  rw [fees_pull _ _ e.surjective, h.fees]

end Fees

/-! ## Collapse -/

lemma holds_collapsed {x : Plan K α} (hx : x.Sep) :
    (scale 0 x).Holds 0 id := by
  intro a b hab
  apply hx
  intro r hr
  exact hab ⟨(0:ℝ) • r.site, r.eqv⟩ (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
    (Scene.zero_smul_site _)


variable (C : LowCost K)

lemma Test.collapse [Finite α] [Nonempty α]
    (T : Test K β) {v : Flavor K} (hv : v.NA) {x : Plan K α} (hx : x.Valid)
    {f : α → β} (hf : x.Holds 0 f) :
    C.cost v (T.install x f 0) = C.cost v x := by
  have hb := T.valid.scale (d := 0) le_rfl
  have seed : C.cost v (scale 0 T.base) = 0 := by
    refine le_antisymm ?_ (C.nonneg v hb)
    calc
      _ ≤ C.cost .cold (scale 0 T.base) := by
        cases hv
        · exact le_rfl
        · exact C.fin_le hb _
      _ = 0 := (C.scale T.valid le_rfl).trans (zero_mul _)
  have hh : (x.prod (scale 0 T.base)).Holds 0 (Prod.map f id) := by
    intro i j he
    exact Prod.ext ((hf.pull Prod.fst).add he)
      (show i.2 = j.2 from (((holds_collapsed T.valid.sep).pull Prod.snd).add_left he))
  rw [install_eq, cost_collapse C hv (hx.prod hb) hh,
    C.prod v hx hb, seed, add_zero]

/-! ## Lifted costs -/

def run (v : Flavor K) [Finite α] [Nonempty α] (x : Score K α) :=
  C.cost v (script x).plan

lemma Expand.run_eq [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {x : Score K α} {f : β → α} {u : Plan K β}
    (h : Expand x f u) (hx : x.Valid) (v : Flavor K) :
    run C v x = C.cost v u := by
  obtain ⟨e, _, eq⟩ := (script x).expands.unique h
  rw [run, eq, C.pull v (h.valid hx) e]


def relabelSensor (f : β → α) (z : Sensor K α) : Sensor K β :=
  ⟨z.band, z.read ∘ f, z.center, z.size⟩

lemma Expand.add_sensor {x : Score K α} {f : β → α} {u : Plan K β}
    (h : Expand x f u) (z : Sensor K α) :
    Expand (x + sensor z) f (u + sensor (relabelSensor f z)) :=
  h.add_mask ..

lemma Expand.range {x : Score K α} {f : β → α} {u : Plan K β}
    (h : Expand x f u) (g : α → γ) :
    rangeLog (g ∘ f) = rangeLog g := by
  unfold rangeLog
  rw [Set.range_comp, h.surj.range_eq, Set.image_univ]

lemma run_pair [Finite α] [Nonempty α] (v : Flavor K) (p q) :
    run C v (record p (@id α) + record q id) =
      C.cost v (record p (@id α) + record q id) := by
  have k := ((Expand.zero (K := K)).add_record p (@id α)).add_record q id
  simp only [Function.comp_id, zero_add] at k
  exact k.run_eq C valid_id.record v

lemma run_diag [Finite α] [Nonempty α] (v : Flavor K) {I : Type}
    (s : Finset I) (hs : s.Nonempty) (p : I → scene.Site) :
    run C v (∑ i ∈ s, record (p i) (@id α)) =
      C.cost v (∑ i ∈ s, record (p i) (@id α)) := by
  classical
  have k := (Expand.zero (K := K)).add_records s p (@id α)
  simp only [Function.comp_id, zero_add] at k
  apply k.run_eq
  obtain ⟨i, hi⟩ := hs
  rw [← Finset.add_sum_erase _ _ hi]
  exact valid_id.add ((good_sum ..).mpr fun _ _ => good_record)

open scoped NumberField
open RankCircuits (Band)
open Filter

lemma run_cluster [Finite α] [Nonempty α] (v : Flavor K) {I : Type} [Fintype I]
    (b : I → Band) (z : I → α → 𝓞 K) (p) (u : α → β) {s : ℝ} (hs : 0 ≤ s) :
    run C v (cluster scene b z s + record p u) =
      C.cost v (cluster scene b z s + record p u) := by
  classical
  have cp : Expand (cluster (O := capsules K) scene b z s) id (cluster scene b z s) := by
    unfold cluster
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty =>
      simpa using ((Expand.zero (K := K)).add_record 0 (@id α)).add_record (scene.core (-s)) id
    | insert i t hi ih =>
      simpa only [Finset.sum_insert hi, Function.comp_id, add_comm (mask _ _ _ _), add_assoc]
        using ih.add_mask (b i) (z i) 0 s
  refine (cp.add_record p u).run_eq C ?_ v
  exact (valid_id.record.add ((good_sum ..).mpr fun _ _ => good_mask.mpr hs)).record


lemma expanded [Finite α] [Nonempty α] (x : Score K α) :
    Expand x (script x).port (script x).plan :=
  (script x).expands

/-- Price scores by expanding to plans. -/
def liftCost : Costs (capsules K) scene K where
  cost v x := run C v x
  fees := feesUp C.fees
  nonneg v _ hx := C.nonneg v ((expanded _).valid hx)
  fin_le hx := C.fin_le ((expanded _).valid hx)
  pf hx := C.pf ((expanded _).valid hx)
  arch_le hx σ := by
    rw [← (expanded _).fees]
    exact C.arch_le ((expanded _).valid hx) σ
  prod v x y hx hy := by
    rw [((expanded x).prod (expanded y)).run_eq C (hx.prod hy)]
    exact C.prod v ((expanded x).valid hx) ((expanded y).valid hy)
  pull v x hx e :=
    ((expanded x).rebase e).run_eq C (hx.pull e.injective) v
  mono v x y hx hy := by
    obtain ⟨_, _, _, hb, hz, h⟩ := (expanded x).add hy
    have hx' := (expanded x).valid hx
    rw [h.run_eq C (hx.add hy)]
    refine le_trans ?_ (C.mono v (hx'.prod hb) hz)
    rw [C.prod v hx' hb]
    exact le_add_of_nonneg_right (C.nonneg v hb)
  free v x hx _ _ _ h := by
    rw [((expanded x).add_record _ _).run_eq C hx.record]
    exact C.free v ((expanded _).valid hx) ((expanded _).holds hx h)
  shift v x hx c := by
    rw [((expanded x).move c).run_eq C ((valid_shift _).mpr hx)]
    exact C.shift v ((expanded _).valid hx) c
  convex v _ _ _ hx hy _ ht m := by
    obtain ⟨_, _, _, _, _, hx', hy', hz', m'⟩ := exists_mix ht m hx hy
    rw [hx'.run_eq C hx, hy'.run_eq C hy, hz'.run_eq C (m.valid ht hx hy)]
    exact C.convex v (hx'.valid hx) (hy'.valid hy) ht m'
  move v x p q _ h _ f hx := by
    have a := (expanded x).add_record p f
    have b := (expanded x).add_record q f
    rw [a.run_eq C hx, b.run_eq C ((valid_move_record _).mp hx), ← (expanded x).range]
    exact C.move v h (a.valid hx)
  diag v α _ _ a _ hs := by rw [run_diag C v _ hs]; exact C.diag v α a hs
  pair v α _ _ _ _ _ h := by rw [run_pair]; exact C.pair v α h
  cert hd c _ hε := by
    filter_upwards [C.cert hd c hε, eventually_ge_atTop 0] with s g hs
    rwa [run_cluster _ _ _ _ _ _ hs]
  copy hv x hx a _ r hs hr _ f h := by
    have z := expanded x
    have m := z.add_records r a.site f
    rw [m.run_eq C (hx.add ((good_sum ..).mpr fun _ _ => good_record)), ← z.range]
    exact C.copy hv (z.valid hx) a hs hr (fun _ i => z.holds hx (h _ i))
  held_sensor hv x hx z hz h := by
    have y := expanded x
    rw [(y.add_sensor z).run_eq C (hx.add (good_sensor.mpr hz))]
    exact C.held_sensor hv (y.valid hx) hz (y.holds hx h)
  mask_zero hv x hx b f c := by
    have y := expanded x
    rw [(y.add_mask b f c 0).run_eq C (hx.add (good_mask.mpr le_rfl)),
        (y.add_record _ _).run_eq C hx.record]
    exact C.mask_zero hv (y.valid hx) b _ c
  collapsed hv x hx a f h := by
    have y := expanded x
    rw [(y.add_capsule a f 0).run_eq C (hx.add (good_matrix.mpr le_rfl))]
    exact a.T.collapse C hv (y.valid hx) (y.holds hx h)
  scale hx _ ht := by
    rw [((expanded _).dilate hx.good ht).run_eq C (hx.scale ht)]
    exact C.scale ((expanded _).valid hx) ht
  arch_held := by
    intro _ _ _ x hx z hz h σ β hβ hb
    have y := expanded x
    rw [(y.add_sensor z).run_eq C (hx.add (good_sensor.mpr hz))]
    exact C.arch_held (y.valid hx) hz (y.holds hx h) hβ (fun i => hb _)

lemma Expand.cost [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {x : Score K α} {f : β → α} {u : Plan K β}
    (h : Expand x f u) (hx : x.Valid) (v : Flavor K) :
    (liftCost C).cost v x = C.cost v u :=
  h.run_eq C hx v

end OAI.NumberTheory.BSD.C02.Packet
