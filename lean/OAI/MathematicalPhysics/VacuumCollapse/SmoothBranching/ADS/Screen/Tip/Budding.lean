module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Germ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.TipShrink

/-!
# Solving above the corner

Proofs for `Germ`. We treat buds (positive germs) as sequences of
notes: precisely, arbitrary sequences of the right degrees, in the
bounded product for the given width. The prices of the bud and of
the sequence agree. We check differentiation and flat stationary
operators termwise. Then the solver above the corner is a direct
application of the positive-degree indicial solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip

set_option autoImplicit false

noncomputable section

section

open ZoomCalc AxK
open scoped Matrix

section
namespace Indicial

@[expose] public section

open Ext Ext.G.Tide Harmonics
open Cal (D)

variable [Zoom]

def ricMap : (I4 → I4 → T4) →ₗ[K] T4 where
  toFun := hessianRic
  map_add' A B := by
    simpa only [linRicci_flat] using (EE.linRicci_linear (keta 4) 0 0).add 0 0 A 0 0 B
  map_smul' c A := by
    simpa only [linRicci_flat, RingHom.id_apply] using (EE.linRicci_linear (keta 4) 0 0).smul c 0 0 A

def chopMap : (I4 → I4 → T4) →ₗ[K] T4 :=
  star.comp ((2 : K) • ricMap)

lemma chopMap_price {q : ℝ} {H} (h : Price q H) : Price q (chopMap H) := by
  refine star_price (A := (2 : K) • hessianRic H) ?_
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, hessianRic_apply]
  refine Price.sum fun _ _ => ?_
  exact ((price_sgn _).mul ((((h _ _ _ _).add (h _ _ _ _)).sub (h _ _ _ _)).sub
    (((h _ _ _ _).add (h _ _ _ _)).sub (h _ _ _ _)))).mono (le_of_eq (zero_add q).symm)

lemma chop_map [ArcTheory] [Cal.ZoomTheory] {h : SS.Ten} {x} (hh : HolAt h x) :
    chop level h x = chopMap (fun i j => D i (D j h) x) := by
  rw [chop_flat, ← map_smul]
  change chopMap (EE.Spot.ddm h x) = _
  congr 1
  ext i j a b
  let L := Matrix.entryLinearMap K K a b
  rw [EE.Spot.ddm_apply]
  exact (Deq (hh.eventually.mono fun _ hy => Dlin hy L j) i).trans (Dlin (holD hh j) L i)

end
end Indicial
end

namespace Budding

open Filter Ext Reed
open Cal (D)

-- Shared prerequisites for the GermTheory implementation. We work
-- throughout with full structure on ranges.

set_option linter.unusedSectionVars false

section

variable [Zoom] [AxK.Theory] [AFTheory] [ArcTheory] [EarTheory] [KmanTheory] [ElemTheory]
variable [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]

variable {E R : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
variable {F S : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  [Reps F S] [AddCommGroup S] [Module ℝ S] [RepsCart F S]
variable {X Y : Type} [Reps X Y] {U : Set X}

variable {p p' q q' r : ℝ} {a b : K} {k l : ℤ} {x y : KV 4} {f g : KV 4 → E} {n : KS2}

/-! ## Annulus and rays -/

def seed : Set K := {a | 0 < a ∧ High 0 a}

lemma zone (hp : 0 ≤ p) : Zone seed p where
  width := hp
  pos hx := hx.1
  disc {x} hx _ hy := by
    obtain ⟨_,hr⟩ := Reed.rate hx.1.ne'
    have h := cost_discAF hr hp hy
    exact ⟨pos_of_rate h, h.high_iff.mpr (hr.high_iff.mp hx.2)⟩

lemma par (hx : x ∈ budSet) : parity x ∈ budSet := by
  simpa [budSet, srad_parity] using hx

lemma value (hx : x ∈ budSet) : ∃ r : ℝ, 0 < r ∧ ExactPrice r (srad x) :=
  let ⟨_,hr⟩ := Reed.rate hx.1.ne'; ⟨_,hr.high_iff.mp hx.2,hr⟩

lemma val_iff (hx : ExactPrice r (srad x)) {e : E} :
    Price q (srad x ^ (-k) • e) ↔ Price (q + k*r) e := by
  simpa using Reed.norm_price (k := k) (q := q) (e := e) (s := -r) (by simpa using hx)

lemma emit_mem (n : KS2) (ha : a ∈ Neck.belt 0) : emit n a ∈ budSet := by
  rw [Neck.mem_belt_zero] at ha
  exact show srad (emit n a) ∈ seed from (emit_rad n ha.1).symm ▸ ha

lemma ray_eqn (k : ℤ) (f : KV 4 → E) (n : KS2) (a : K) :
    Bud.ray k f n a = a ^ (-k) • f (emit n a) := rfl

lemma ray_congr (he : Set.EqOn f g budSet) (n : KS2) :
    Set.EqOn (Bud.ray k f n) (Bud.ray k g n) (Neck.belt 0) :=
  fun _ ha => congrArg _ (he (emit_mem n ha))

lemma ray_price (h : BudPrice k q f) (n : KS2) (a : K) (ha : a ∈ Neck.belt 0) :
    Price q (Bud.ray k f n a) := by
  simpa [emit_rad n ha.1, ray_eqn] using h _ (emit_mem n ha)

/-! ## Basic operations -/

lemma fee : BudPrice k q f ↔ Fee seed k q f :=
  ⟨fun h x hx _ => h x hx, fun h x hx => h x hx hx.1.ne'⟩

lemma free (h : Bud p k f) : Free seed p k f :=
  ⟨h.lifts, h.hol, h.sta, h.bounded.imp fun _ => fee.mp⟩

lemma bud (h : Free seed p k f) (hn : ∀ n, Neck.End (Bud.ray k f n)) : Bud p k f :=
  ⟨h.lifts, h.hol, h.sta, h.bounded.imp (fun _ => fee.mpr), hn⟩

lemma bud_congr (h : Bud p k f) (hp : 0 ≤ p) (he : Set.EqOn f g budSet) : Bud p k g :=
  bud ((free h).congr (zone hp) he) (fun n => (h.neck n).congr (ray_congr he n))

lemma bud_note (h : Note p k f) : Bud p k f := by
  refine bud ((note_free h).restrict budSet_subset le_rfl) fun n => ?_
  obtain ⟨c,hc,he⟩ := tone h n
  have hlog : Neck.End (fun a => c (K.log a)) := hc.both_log .zero
  apply hlog.congr
  intro a ha
  rw [ray_eqn, he a ha.1, smul_smul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ ha.1.ne'), one_smul]

lemma bud_add (h : Bud p k f) (g' : Bud p k g) : Bud p k (fun x => f x + g x) := by
  refine bud ((free h).add (free g')) fun n => ?_
  unfold Bud.ray
  simpa [Bud.ray, smul_add] using (h.neck n).add (g'.neck n)

lemma linear (h : Bud p k f) (L : E →ₗ[K] F) : Bud p k (fun x => L (f x)) := by
  refine bud ((free h).linear L) fun n => ?_
  unfold Bud.ray
  simpa [Bud.ray] using (h.neck n).linear L

lemma ray_prod {v : KV 4 → K} (ha : a ∈ Neck.belt 0) :
    Bud.ray k v n a • Bud.ray l f n a =
      Bud.ray (k+l) (fun x => v x • f x) n a := by
  rw [ray_eqn, ray_eqn, ray_eqn, smul_eq_mul, smul_smul, smul_smul,
    neg_add, zpow_add₀ ha.1.ne', mul_right_comm]

lemma prod {v : KV 4 → K} (hv : Bud p k v) (h : Bud p l f) :
    Bud p (k+l) (fun x => v x • f x) :=
  bud ((free hv).smul (free h)) (fun n => ((hv.neck n).smul (h.neck n)).congr fun _ => ray_prod)

lemma mono (h : Bud p k f) (hp : p ≤ p') (hl : l ≤ k) : Bud p' l f where
  sta := h.sta
  hol x hx := (h.hol _ hx).mono (discAF_mono hp x)
  lifts := h.lifts
  bounded := h.bounded.imp fun _ h => h.lower hl
  neck n := by
    obtain ⟨d,hd⟩ := Int.nonneg_def.mp (sub_nonneg.mpr hl)
    apply ((((Neck.Both.id .zero).pow d).smul (h.neck n))).congr
    intro a ha
    dsimp only
    rw [ray_eqn, ray_eqn, smul_smul, ← zpow_natCast, ← zpow_add₀ ha.1.ne',
      show (d:ℤ) + -k = -l by omega]

lemma bud_sum {ι : Type} {s : Finset ι} {u : ι → KV 4 → E} (h : ∀ i, Bud p k (u i)) :
    Bud p k (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using bud_note (Note.zero (p := p) (k := k) (E := E))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using bud_add (h i) ih

lemma shut (hp : 0 ≤ p) : Shut seed k (Bud p k (E := E)) where
  sub hf hg := by
    simp only [sub_eq_add_neg]
    exact bud_add hf (linear hg (-LinearMap.id))
  smul c _ h := linear h (c • LinearMap.id)
  approx ha := by
    refine bud (Free.of_approx (zone hp) fun q =>
      let ⟨g,hg,hb⟩ := ha q; ⟨g,free hg,hb⟩) fun n => ?_
    refine Neck.Both.of_uniform fun q => ?_
    obtain ⟨g,hg,hb⟩ := ha q
    exact ⟨_,hg.neck n, fun a ha => by
      simpa [Bud.ray, smul_sub] using ray_price (fee.mpr hb) n a ha⟩

lemma approx (hp : 0 ≤ p) (ha : ∀ q, ∃ g, Bud p k g ∧ BudPrice k q (f-g)) : Bud p k f :=
  (shut hp).approx fun q => let ⟨g,hg,hb⟩ := ha q; ⟨g,hg,fee.mp hb⟩

lemma lifts_ray {f : X → KV 4 → E} {d : X → KS2} (hd : LiftsOn d U)
    (hf : LiftsOn (Function.uncurry f) (U ×ˢ budSet)) :
    LiftsOn (fun v => Bud.ray k (f v.1) (d v.1) v.2) (U ×ˢ Neck.belt 0) :=
  (lifts_pow LiftsOn.id.snd (fun _ h => h.2.1.ne') _).smul
    (hf.comp (LiftsOn.id.fst.pair (lifts_emit (hd.comp LiftsOn.id.fst (fun _ h => h.1))
      LiftsOn.id.snd)) (fun _ h => ⟨h.1,emit_mem _ h.2⟩))

lemma integral [GenericTheory] [IntegrationTheory] {μ : MeasureZ X} [μ.Finite]
    {f : X → KV 4 → E} (hp : 0 ≤ p) (h : ∀ u ∈ μ.set, Bud p k (f u))
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ budSet))
    (hb : ∀ u ∈ μ.set, BudPrice k q (f u)) :
    Bud p k (fun x => ∫ᶻ u, f u x ∂μ) := by
  refine bud (Free.integral (zone hp) (fun u hu => free (h u hu)) hl
    (fun u hu => fee.mp (hb u hu))) fun n => ?_
  unfold Bud.ray
  simpa [Bud.ray, integralZ_smul] using Neck.both_integralZ .zero (fun u hu => (h u hu).neck n)
    (lifts_ray (.const n) hl) ⟨q, fun u hu => ray_price (hb u hu) _⟩

lemma scale_emit (n : KS2) (a b : K) : a • emit n b = emit n (a*b) := by
  rw [emit, emit, ← ktx_smul, mul_zero, smul_smul]

lemma scale_mem (hx : x ∈ budSet) (ha : 0 < a) (hb : Price 0 a) : a • x ∈ budSet := by
  change srad (a • x) ∈ seed
  rw [radial x ha]
  exact ⟨mul_pos ha hx.1, by simpa using hb.mul_high hx.2⟩

lemma hol_scale (h : Bud p k f) (x) (hx : x ∈ budSet) :
    Hol (fun a : K => f (a • x)) (disc 0 1) := by
  let n := angle x
  obtain ⟨r,_,hr⟩ := value hx
  have h1 {a : K} (ha : a ∈ disc 0 1) : ExactPrice 0 a := by
    simpa using ExactPrice.one.add (show High 0 (a-1) from ha)
  have hz {a : K} (ha : a ∈ disc 0 1) : ExactPrice r (a * srad x) := by
    simpa using (h1 ha).mul hr
  refine ((hol_pow (Hol.id.mul (.const (srad x))) (fun _ => hz) k).smul
    (((h.neck n).arc (Neck.mem_belt_zero.mpr hx)).hol.comp
      (Hol.id.sub (.const 1)) (fun _ ha => ha))).congr ?_
  intro a ha
  have hp : 0 < a := by
    have he := (show High 0 (a-1) from ha).abs_lt_mon
    rw [mon_zero, abs_lt] at he
    exact sub_lt_sub_iff_right 1 |>.mp (by simpa using he.1)

  dsimp only
  rw [show 1 + (a-1) = a by abel, mul_comm (srad x), ray_eqn,
    smul_smul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (hz ha).low.ne_zero), one_smul]
  convert h.sta _ (scale_mem hx hp (h1 ha).price) (-(a • x) 0) using 2
  rw [emit, mul_smul, Reed.dir_eq x, shiftT, ksp_smul, add_neg_cancel]

lemma scale_shift (t a : K) (x : KV 4) :
    a • shiftT t x = shiftT (a*t) (a • x) := by
  rw [shiftT_eq_add_smul, shiftT_eq_add_smul, smul_add, smul_smul]

lemma scale_disc (ha : 0 < a) :
    Set.MapsTo (fun y => a • y) (discAF p x) (discAF p (a • x)) := by
  intro y hy
  unfold discAF
  simp only [Set.mem_ofPred_eq]
  rw [radial x ha, mul_inv_rev, ← smul_sub, smul_smul, mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one]
  exact hy

lemma scale_ray (n : KS2) (f : KV 4 → E) (ha : 0 < a) :
    Bud.ray k (fun y => f (a • y)) n = fun r => a ^ k • Bud.ray k f n (a*r) := by
  funext r
  rw [ray_eqn, ray_eqn, scale_emit, smul_smul, mul_zpow, ← mul_assoc,
    zpow_neg a, mul_inv_cancel₀ (zpow_ne_zero _ ha.ne'), one_mul]

lemma scaled (h : Bud p k f) (ha : 0 < a) (hb : Price 0 a) :
    Bud p k (fun y => f (a • y)) where
  lifts := h.lifts.comp ((LiftsOn.const a).smul .id) fun _ hx => scale_mem hx ha hb
  hol x hx := (h.hol _ (scale_mem hx ha hb)).comp ((Hol.const a).smul .id) (scale_disc ha)
  sta x hx t := by dsimp only; rw [scale_shift]; exact h.sta _ (scale_mem hx ha hb) _
  neck n := by rw [scale_ray n f ha]; exact ((h.neck n).scale_end ha hb).const_smul _
  bounded := by
    obtain ⟨q,hq⟩ := h.bounded
    obtain ⟨p,hp⟩ := exists_price (a^k)
    refine ⟨p+q, fun x hx => ?_⟩
    have := hp.smul (hq _ (scale_mem hx ha hb))
    rwa [smul_smul, radial x ha, mul_zpow, ← mul_assoc, zpow_neg a,
      mul_inv_cancel₀ (zpow_ne_zero _ ha.ne'), one_mul] at this

abbrev Dens := {d : ℚ // (0 : ℝ) < d}

lemma deep (hx : x ∈ budSet) : ∃ d : Dens, High d.val (srad x) := by
  obtain ⟨r,hr,h⟩ := value hx
  obtain ⟨d,lo,hi⟩ := exists_rat_btwn hr
  exact ⟨⟨d,lo⟩, h.high_iff.mpr hi⟩

lemma glue {π : X → KV 4} (hl : LiftsOn π U) (hm : Set.MapsTo π U budSet)
    {f : X → E} (h : ∀ d : ℝ, 0 < d → LiftsOn f {x | x ∈ U ∧ High d (srad (π x))}) :
    LiftsOn f U := by
  let : Nonempty Dens := ⟨⟨1,by norm_num⟩⟩
  exact LiftsOn.glue (fun d : Dens => fun x => High d.val (srad (π x)))
    (fun _ => .highK (lifts_rad.comp hl hm) _) (fun _ hx => deep (hm hx)) (fun d => h _ d.property)

lemma out_mem (hx : x ∈ budSet) (hd : High r (srad x)) : (mon r)⁻¹ • x ∈ budSet := by
  have pos := inv_pos.mpr (mon_pos r)
  change srad _ ∈ seed
  rw [radial _ pos]
  exact ⟨mul_pos pos hx.1, by simpa using (ExactPrice.mon r).inv.price.mul_high hd⟩

lemma of_scale (hb : BudPrice k q f) (h : ∀ d : ℝ, 0 < d →
    Bud p k (fun x => f (mon d • x))) : Bud p k f where
  bounded := ⟨_,hb⟩
  lifts := by
    refine glue LiftsOn.id (fun _ hx => hx) fun d hd => ?_
    apply ((h d hd).lifts.comp ((LiftsOn.const (mon d)⁻¹).smul .id)
      (fun _ hx => out_mem hx.1 hx.2)).congr
    intro x hx
    simp [smul_smul,(mon_pos d).ne']
  hol x hx := by
    obtain ⟨⟨d,hd⟩,he⟩ := deep hx
    apply (((h _ hd).hol _ (out_mem hx he)).comp ((Hol.const (mon d)⁻¹).smul .id)
      (scale_disc (inv_pos.mpr (mon_pos _)))).congr
    intro y hy
    simp [smul_smul,(mon_pos d).ne']
  sta x hx t := by
    obtain ⟨⟨d,hd⟩,he⟩ := deep hx
    simpa [scale_shift, smul_smul,(mon_pos d).ne'] using
      (h _ hd).sta _ (out_mem hx he) ((mon d)⁻¹ * t)
  neck n := by
    refine Neck.end_of_shrink (ray_price hb n) fun d hd => ?_
    have e := (h d hd).neck n
    rw [scale_ray n f (mon_pos d)] at e
    simpa [smul_smul,zpow_ne_zero k (mon_pos d).ne'] using e.const_smul ((mon d)^k)⁻¹

/-! ## The series description -/

structure Score (p : ℝ) (k : ℤ) (q : ℝ) (u : ℕ → KV 4 → E) (f : KV 4 → E) : Prop where
  note (j : ℕ) : Note p (k+j) (u j)
  cost (j : ℕ) : InTune (k+j) q (u j)
  sum : ∀ x ∈ budSet, LimZ atTop (fun n => ∑ j ∈ Finset.range n, u j x) (f x)

def coeff (k : ℤ) (f : KV 4 → E) (j : ℕ) (n : KS2) : K → E :=
  Neck.coeff 0 (Bud.ray k f n) j

def part (k : ℤ) (f : KV 4 → E) (j : ℕ) : KV 4 → E :=
  Note.make (k+j) (coeff k f j)

/-! ### Analysis -/

lemma part_zero (k : ℤ) (f : KV 4 → E) : part k f 0 = Bud.root k f := by
  simp only [part, Nat.cast_zero, add_zero]
  rfl

lemma lifts_coeff {f : X → KV 4 → E} {d : X → KS2} (hd : LiftsOn d U)
    (hf : ∀ x ∈ U, Bud p k (f x)) (hl : LiftsOn (Function.uncurry f) (U ×ˢ budSet)) (j : ℕ) :
    LiftsOn (fun v => coeff k (f v.1) j (d v.1) v.2) (U ×ˢ Neck.logDisk) :=
  Reed.lifts_coeff (fun x hx => (hf x hx).neck (d x)) (lifts_ray hd hl) _

lemma lifts_part {f : X → KV 4 → E}
    (hf : ∀ x ∈ U, Bud p k (f x)) (hl : LiftsOn (Function.uncurry f) (U ×ˢ budSet)) (j : ℕ) :
    LiftsOn (fun v => part k (f v.1) j v.2) (U ×ˢ punctured) := by
  let V := U ×ˢ punctured
  have hd : LiftsOn (fun v => angle v.2) V := lifts_angle.comp LiftsOn.id.snd (fun _ h => h.2)
  have hc := lifts_coeff hd (f := fun v => f v.1) (fun v hv => hf _ hv.1)
    (hl.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ h => ⟨h.1.1,h.2⟩)) j
  exact ((lifts_zpow _).comp LiftsOn.id.snd (fun _ h => h.2)).smul (hc.comp
    (LiftsOn.id.pair (lifts_log.comp LiftsOn.id.snd (fun _ h => h.2)))
    (fun _ h => ⟨h,Price.log _⟩))

lemma arc_part {f : K → KV 4 → E} (hf : ∀ t ∈ delta, Bud p k (f t))
    (ha : ∀ x ∈ budSet, Arc (fun t => f t x)) (j : ℕ) (x : KV 4) :
    Arc (fun t => part k (f t) j x) :=
  (Arc.const _).smul (Neck.arc_coeff (fun t ht => (hf t ht).neck (angle x))
    (fun _ hr => (Arc.const _).smul (ha _ (emit_mem _ hr))) _ _)

lemma coeff_ok (h : Bud p k f) (j : ℕ) : Note.Coeff p (coeff k f j) where
  lifts := lifts_coeff LiftsOn.id (fun _ _ => h) (h.lifts.comp LiftsOn.id.snd (fun _ h => h.2)) j
  ang z _ n := hol_from_neck (free h) (u := id)
    (fun _ ha => ⟨ha.1,Neck.mem_belt_zero.mp ha⟩) h.neck j z n
  bounded := h.bounded.imp fun _ hb n z _ => (h.neck n).price_coeff (ray_price hb n) j z
  tate n := (h.neck n).tate_coeff j

lemma trunc (c : ℤ → K → E) (a : K) (m : ℕ) :
    Neck.trunc 0 c m a = ∑ j ∈ Finset.range m, a^j • c j (K.log a) := by
  let s := (Finset.range m).image (fun j : ℕ => (j:ℤ))
  have mem {j} : j ∈ s ↔ 0 ≤ j ∧ j < (m : ℤ) := by
    simp only [s, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_,_,rfl⟩; omega
    · intro; exact ⟨j.toNat, by omega, by omega⟩
  have sub : s ⊆ Finset.Ioo (-(m : ℤ)) m := by
    intro j hj
    rw [mem] at hj
    rw [Finset.mem_Ioo]
    omega
  rw [Neck.trunc, ← Finset.sum_subset sub]
  · dsimp only [s]
    rw [Finset.sum_image (by intro x hx y hy e; exact Int.ofNat_inj.mp e)]
    simp only [Neck.monom_nat]
  · intro j hj nh
    rw [mem] at nh
    rw [Finset.mem_Ioo] at hj
    rw [Neck.monom_neg (by omega), zero_div, zero_pow (by omega), zero_smul]

lemma analysis (h : Bud p k f) (hp : 0 ≤ p) (hb : BudPrice k q f) :
    Score p k q (part k f) f where
  note j := note_make (coeff_ok h j) hp _
  cost j := tune_make _ (fun n z _ => (h.neck n).price_coeff (ray_price hb n) j z)
  sum x hx := by
    have hsum := ((h.neck (angle x)).convs (Neck.mem_belt_zero.mpr hx)).limZ.const_smul (srad x ^ k)
    rw [ray_eqn, ray_eq (h.sta x hx), smul_smul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hx.1.ne'),
      one_smul] at hsum
    refine hsum.congr (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [trunc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, part, Note.make, zpow_add₀ hx.1.ne', zpow_natCast]
    rfl

lemma part_congr (h : Bud p k f) (he : Set.EqOn f g budSet) : part k f = part k g := by
  funext j x
  unfold part Note.make coeff
  rw [(h.neck _).coeff_congr (ray_congr he _)]

lemma part_add (h : Bud p k f) (g' : Bud p k g) (j : ℕ) :
    part k (fun x => f x + g x) j = part k f j + part k g j := by
  have e (n) : Bud.ray k (fun x => f x + g x) n =
      fun r => Bud.ray k f n r + Bud.ray k g n r := by funext; simp [Bud.ray, smul_add]
  funext x
  rw [Pi.add_apply]
  unfold part Note.make coeff
  rw [e, (h.neck _).coeff_add (g'.neck _), smul_add]

lemma part_linear (h : Bud p k f) (L : E →ₗ[K] F) (j : ℕ) :
    part k (fun x => L (f x)) j = fun x => L (part k f j x) := by
  have e (n) : Bud.ray k (fun x => L (f x)) n = fun r => L (Bud.ray k f n r) := by
    funext; simp [Bud.ray]
  funext x
  unfold part Note.make coeff
  rw [e, (h.neck _).coeff_linear, map_smul]

lemma root_eqn (k : ℤ) (f : KV 4 → E) (x) :
    Bud.root k f x = srad x ^ k • Neck.coeff 0 (Bud.ray k f (angle x)) 0 (srad x).log := rfl

lemma root_prod {v : KV 4 → K} (hv : Bud p k v) (h : Bud p l f) :
    Set.EqOn (Bud.root (k+l) (fun x => v x • f x))
      (fun x => Bud.root k v x • Bud.root l f x) punctured := by
  intro x hx
  change 0 < srad x at hx
  dsimp only
  rw [root_eqn, root_eqn, root_eqn,
    ← ((hv.neck _).smul (h.neck _)).coeff_congr (fun _ => ray_prod),
    (hv.neck _).coeff_zero_smul (h.neck _), zpow_add₀ hx.ne', smul_smul, smul_smul, smul_eq_mul,
    mul_right_comm]

lemma root_scale (h : Bud p k f) (ha : 0 < a) (hb : Price 0 a) :
    Set.EqOn (Bud.root k (fun x => f (a • x))) (fun x => Bud.root k f (a • x)) punctured := by
  intro x hx
  change 0 < srad x at hx
  have hr := mul_pos ha hx
  have d : angle (a • x) = angle x := by
    apply Subtype.ext
    apply smul_right_injective _ hr.ne'
    dsimp only
    rw [mul_smul a _ (angle x).val, Reed.dir_eq, ← radial x ha, Reed.dir_eq, ksp_smul]
  have e := (h.neck (angle x)).coeff_scale_end ha hb 0 (Price.log (srad x))
  rw [Nat.cast_zero, pow_zero, one_smul] at e
  dsimp only
  rw [root_eqn, root_eqn, d, radial x ha, scale_ray _ _ ha,
    ((h.neck _).scale_end ha hb).coeff_const_smul, e, smul_smul, mul_comm (srad x ^ k),
    K.log_mul ha.ne' hx.ne', mul_zpow]

/-! ### Synthesis -/

variable {u v : ℕ → KV 4 → E}

def pre (u : ℕ → KV 4 → E) (n : ℕ) (x : KV 4) := ∑ j ∈ Finset.range n, u j x

open Classical in
def synth (u : ℕ → KV 4 → E) (x : KV 4) :=
  if x ∈ budSet then epsilon (Convs (fun n => pre u n x)) else 0

lemma outside (u : ℕ → KV 4 → E) (hx : x ∉ budSet) : synth u x = 0 := by rw [synth, ite_eq_right hx]

lemma large (k : ℤ) (q : ℝ) (hr : 0 < r) (z : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ k+n ∧ z ≤ q + ((k+n : ℤ):ℝ)*r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (- (k:ℝ)) ((z-q)/r-k))
  filter_upwards [eventually_ge_atTop n] with m hm
  have ⟨h₁,h₂⟩ := max_le_iff.mp (hn.le.trans (Nat.cast_le.mpr hm))
  constructor
  · exact_mod_cast (neg_le_iff_add_nonneg'.mp h₁)
  · push_cast
    rwa [← sub_le_iff_le_add', ← div_le_iff₀ hr, ← sub_le_iff_le_add']

lemma synthesis (hn : ∀ j : ℕ, Note p (k+j) (u j))
    (hb : ∀ j : ℕ, InTune (k+j) q (u j)) : Score p k q u (synth u) where
  note := hn
  cost := hb
  sum x hx := by
    rw [synth, ite_eq_left hx]
    refine Convs.limZ (Classical.epsilon_spec (PriceCauchy.complete fun z => ?_))
    obtain ⟨r,hr,hxv⟩ := value hx
    obtain ⟨n,h⟩ := eventually_atTop.mp (large k q hr z)
    have bound {m} (le : n ≤ m) : Price z (pre u m x - pre u n x) := by
      rw [pre, pre, ← Finset.sum_Ico_eq_sub _ le]
      exact Price.sum (fun j hj => ((val_iff hxv).mp (hb j x hx.1)).mono
        (h j (Finset.mem_Ico.mp hj).1).2)
    exact ⟨n, fun _ hi _ hj => by simpa [pre] using (bound hi).sub (bound hj)⟩

lemma series_price (hu : ∀ j : ℕ, InTune (k+j) q (u j))
    (he : ∀ x ∈ budSet, LimZ atTop (fun n => ∑ j ∈ Finset.range n, u j x) (f x)) :
    BudPrice k q f := by
  intro x hx
  apply ((he x hx).const_smul _).price
  refine Eventually.of_forall fun n => ?_
  rw [Finset.smul_sum]
  have b (j : ℕ) : BudPrice (k+j) q (u j) := fun y hy => hu j y hy.1
  exact Price.sum (fun j _ => (b j).lower (by omega) x hx)

namespace Score

lemma price (h : Score p k q u f) : BudPrice k q f := series_price h.cost h.sum

lemma tail (h : Score p k q u f) (n : ℕ) :
    Score p (k+n) q (fun j => u (n+j)) (f - pre u n) where
  note j := by simpa [add_assoc] using h.note (n+j)
  cost j := by simpa [add_assoc] using h.cost (n+j)
  sum x hx := by
    have tm : Tendsto (fun i => n+i) atTop atTop := tendsto_atTop_mono (fun i => by dsimp; omega) tendsto_id
    have l := ((h.sum x hx).comp tm).sub
      (LimZ.const (pre u n x))
    simpa [Finset.sum_range_add (fun j => u j x) n, pre] using l

lemma tail_cost (h : Score p k q u f) (n : ℕ) (hx : x ∈ budSet)
    (hv : ExactPrice r (srad x)) :
    Price (q + ((k+n : ℤ):ℝ)*r) (f x - pre u n x) :=
  (val_iff hv).mp ((h.tail n).price _ hx)

lemma bud (h : Score p k q u f) (hp : 0 ≤ p) : Bud p k f := by
  refine of_scale h.price fun d hd => approx hp fun z => ?_
  obtain ⟨n,_,hz⟩ := (large k q hd z).exists
  have b : Bud p k (pre u n) :=
    bud_sum (fun j => mono (bud_note (h.note j)) le_rfl (by omega))
  have hm := (ExactPrice.mon d).price.mono hd.le
  refine ⟨_,scaled b (mon_pos _) hm, fun x hx => ?_⟩
  obtain ⟨r,hr,hv⟩ := value hx
  rw [val_iff hv]
  have hxv : ExactPrice (d+r) (srad (mon d • x)) := by
    rw [radial _ (mon_pos d)]
    exact (ExactPrice.mon d).mul hv
  apply (h.tail_cost n (scale_mem hx (mon_pos d) hm) hxv).mono
  rw [mul_add, ← add_assoc]
  gcongr
  omega

lemma lifts {f : X → KV 4 → E} {u : X → ℕ → KV 4 → E}
    (h : ∀ x ∈ U, Score p k q (u x) (f x))
    (hl : ∀ j, LiftsOn (fun y => u y.1 j y.2) (U ×ˢ punctured)) :
    LiftsOn (Function.uncurry f) (U ×ˢ budSet) := by
  refine glue LiftsOn.id.snd (fun _ hy => hy.2) fun d hd => LiftsOn.limit fun z => ?_
  obtain ⟨n,hn,hz⟩ := (large k q hd z).exists
  refine ⟨fun y => pre (u y.1) n y.2,
    LiftsOn.sum (fun j _ => (hl j).mono fun _ hy => ⟨hy.1.1,hy.1.2.1⟩), fun y hy => ?_⟩
  obtain ⟨r,_,hv⟩ := value hy.1.2
  simpa using! (((h _ hy.1.1).tail_cost n hy.1.2 hv).mono (hz.trans <|
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv.high_iff.mp hy.2).le (by exact_mod_cast hn)))).neg

lemma arc {f : K → KV 4 → E} {u : K → ℕ → KV 4 → E}
    (h : ∀ t ∈ delta, Score p k q (u t) (f t))
    (ha : ∀ j, ∀ x ∈ punctured, Arc (fun t => u t j x))
    (x) (hx : x ∈ budSet) : Arc (fun t => f t x) :=
  arc_of_convs (g := fun n t => pre (u t) n x) (fun _ => Arc.sum (fun j _ => ha j x hx.1))
    (fun t ht => ((h t ht).sum x hx).convs)

end Score

lemma note_eq (h : Note p k f) (g' : Note p k g) (hb : BudPrice (k+1) q (f-g)) :
    Set.EqOn f g punctured := by
  intro x hx
  obtain ⟨_,hv⟩ := Reed.rate (ne_of_gt hx)
  rename_i v
  refine eq_of_price fun z => ?_
  let e := z - k * (-v)
  suffices t : InTune k e (fun y => f y - g y) by
    simpa [e] using (val_iff hv).mp (t x hx)
  obtain ⟨r,hr⟩ := exists_gt (max 0 (e-q))
  obtain ⟨hr,he⟩ := max_lt_iff.mp hr
  refine (h.sub g').sentinel r fun y hy hw => (val_iff hw).mpr ?_
  apply ((val_iff hw).mp (hb y ⟨hy,hw.high_iff.mpr hr⟩)).mono
  push_cast
  linarith

lemma pre_one (u : ℕ → KV 4 → E) : pre u 1 = u 0 := by funext x; simp [pre]

namespace Score

lemma first (h : Score p k q u f) : Note p k (u 0) := by simpa using h.note 0

lemma drop (h : Score p k q u f) : Score p (k+1) q (fun j => u (1+j)) (f - u 0) := by
  simpa [pre_one] using h.tail 1

lemma lead (h : Score p k q u f) (hg : Note p k g) (hb : BudPrice (k+1) q' (f-g)) :
    Set.EqOn (u 0) g punctured := by
  refine note_eq h.first hg (q := min q q') ?_
  apply ((hb.mono (min_le_right ..)).sub (h.drop.price.mono (min_le_left ..))).congr
  intro x _
  simp

lemma unique (h : Score p k q u f) (g' : Score p k q' v g) (he : Set.EqOn f g budSet)
    (j : ℕ) : Set.EqOn (u j) (v j) punctured := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have eu : Set.EqOn (f - pre u j) (g - pre v j) budSet :=
      fun _ hx => congrArg₂ _ (he hx) (Finset.sum_congr rfl fun i hi =>
        ih i (Finset.mem_range.mp hi) hx.1)
    simpa using (h.tail j).lead (g'.tail j).first
      ((g'.tail j).drop.price.congr (fun _ hx => congrArg₂ _ (eu.symm hx) rfl))

lemma root (h : Score p k q u f) (hp : 0 ≤ p) : Set.EqOn (Bud.root k f) (u 0) punctured := by
  rw [← part_zero]
  exact (analysis (h.bud hp) hp h.price).unique h (fun _ _ => rfl) 0

lemma pieces (h : Score p k q u f) (hp : 0 ≤ p) (hb : BudPrice k q' f)
    (j : ℕ) : InTune (k+j) q' (u j) :=
  let a := analysis (h.bud hp) hp hb
  (a.cost j).congr (a.unique h (fun _ _ => rfl) j)

lemma ext (h : Score p k q u f) (g' : Score p k q' v g)
    (he : ∀ j, Set.EqOn (u j) (v j) punctured) : Set.EqOn f g budSet :=
  fun _ hx => ((h.sum _ hx).congr (Eventually.of_forall fun _ =>
    Finset.sum_congr rfl fun j _ => he j hx.1)).uniq (g'.sum _ hx)

/-! ### Differentiating -/

lemma diff (h : Score p k q u f) (hp : 0 ≤ p) (i) :
    Score p (k-1) (q-p) (fun j => D i (u j)) (D i f) where
  note j := by rw [sub_add_eq_add_sub]; exact (h.note j).D hp i
  cost j := by rw [sub_add_eq_add_sub]; exact (h.note j).price_D hp (h.cost j) i
  sum x hx := by
    obtain ⟨r,hr,hv⟩ := value hx
    have hu (j) := (h.note j).holAt x hx.1
    have hf := (free (h.bud hp)).holAt hx
    intro z
    filter_upwards [large (k-1) (q-p) hr z] with n hn
    have e := (h.tail n)
    have b := (free (e.bud hp)).price_D (zone hp) (fee.mp e.price) i x hx hx.1.ne'
    rw [← sub_add_eq_add_sub] at b
    have a := ((val_iff hv).mp b).mono hn.2
    have ds : D i (pre u n) x = ∑ j ∈ Finset.range n, D i (u j) x :=
      HolAt.difZ_sum (fun j _ => hu j) _
    change Price z (D i (fun y => f y - pre u n y) x) at a
    rw [Harmonics.Dsub hf (show HolAt (pre u n) x from HolAt.sum (fun j _ => hu j)), ds] at a
    simpa using a.neg

lemma transport (h : Score p k q u f) (hp : 0 ≤ p) (hv : ∀ j, Set.EqOn (u j) (v j) punctured)
    (he : Set.EqOn f g budSet) : Score p k q v g where
  note j := (h.note j).congr hp (hv j)
  cost j := (h.cost j).congr (hv j)
  sum x hx := by
    rw [← he hx]
    exact (h.sum x hx).congr (Eventually.of_forall fun _ => Finset.sum_congr rfl
      fun j _ => hv j hx.1)

lemma linear (h : Score p k q u f) (L : E →ₗ[K] F)
    (hl : ∀ {e}, Price q e → Price q (L e)) :
    Score p k q (fun j x => L (u j x)) (fun x => L (f x)) where
  note j := (h.note j).linear L
  cost j x hx := by dsimp; rw [← map_smul]; exact hl (h.cost j x hx)
  sum x hx := by simpa [map_sum] using (h.sum x hx).linear L

lemma pi {ι : Type} [Fintype ι] {w : ℕ → KV 4 → ι → E} {t : KV 4 → ι → E}
    (h : ∀ i, Score p k q (fun j x => w j x i) (fun x => t x i)) : Score p k q w t where
  note j := Note.pi (fun i => (h i).note j)
  cost j x hx i := (h i).cost j x hx
  sum x hx := limZ_pi_iff.mpr (fun i => by simpa [Finset.sum_apply] using (h i).sum x hx)

lemma rotate (h : Score p k q u f) (hp : 0 ≤ p) {Q} (hq : Qᵀ * Q = 1) :
    Score p k q (fun j x => u j (action Q x)) (fun x => f (action Q x)) where
  note j := (h.note j).comp_action hp hq
  cost j x hx := by
    have e := action_rad hq x
    dsimp only
    rw [← e]
    apply h.cost j
    simpa [punctured,e] using hx
  sum x hx := h.sum _ (by simpa [budSet,action_rad hq x])

lemma parity (h : Score p k q u f) (hp : 0 ≤ p) :
    Score p k q (fun j x => u j (AxK.parity x)) (fun x => f (AxK.parity x)) := by
  have e (x) : AxK.parity x = action (-1) x := by simp [AxK.parity, action, Matrix.neg_mulVec]
  simp only [e]
  exact h.rotate hp (by simp)

end Score

lemma analyze (h : Bud p k f) (hp : 0 ≤ p) :
    ∃ q, Score p k q (part k f) f :=
  h.bounded.imp fun _ => analysis h hp

/-! ### Tensor series -/

open Indicial

section
variable {v : ℕ → SS.Ten} {t : SS.Ten}

def reflectMap : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun m := parityM * m * parityM
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by simp

lemma Score.tensor (h : Score p k q v t) (hp : 0 ≤ p) :
    BudTen p k t ↔ ∀ j : ℕ, Chord p (k+j) (v j) := by
  have a := h.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap (fun hm i j => hm j i)
  have b := h.linear reflectMap (fun hm => by
    simpa using! (price_parityM.matMul hm).matMul price_parityM)
  have c := h.parity hp
  constructor
  · intro ht j
    exact ⟨h.note j,
      fun _ hx => a.unique h (fun _ => ht.symm _) j hx,
      fun _ hx => c.unique b (fun _ => ht.even _) j hx⟩
  · intro hv
    exact ⟨h.bud hp, fun _ hx => a.ext h (fun j _ => (hv j).symm _) hx,
      fun _ hx => c.ext b (fun j _ => (hv j).even _) hx⟩

variable [Cal.ZoomTheory]

lemma Score.chop (h : Score p k q v t) (hp : 0 ≤ p) :
    Score p (k-2) (q-p-p) (fun j => chop level (v j)) (chop level t) := by
  rw [show k-2 = k-1-1 by omega]
  have d2 : Score p (k-1-1) (q-p-p) (fun j x i l => D i (D l (v j)) x)
      (fun x i l => D i (D l t) x) :=
    pi fun i => pi fun l => (h.diff hp l).diff hp i
  exact (d2.linear chopMap chopMap_price).transport hp
    (fun j _ hx => (chop_map ((h.note j).holAt _ hx)).symm)
    (fun _ hx => (chop_map ((free (h.bud hp)).holAt hx)).symm)

def rowSum : (Fin 4 → KMat 4 4) →ₗ[K] KV 4 where
  toFun m := ∑ i, row i (m i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

lemma Score.div (h : Score p k q v t) (hp : 0 ≤ p) :
    Score p (k-1) (q-p) (fun j => EE.Spot.divDen level (v j)) (EE.Spot.divDen level t) := by
  have d : Score p (k-1) (q-p) (fun j x i => D i (v j) x) (fun x i => D i t x) :=
    pi (h.diff hp)
  exact (d.linear rowSum (fun {e} hm => Price.sum (s := Finset.univ)
    (f := fun i => row i (e i)) (fun i _ j => hm i i j))).transport hp
    (fun j _ hx => (div_eq ((h.note j).holAt _ hx)).symm)
    (fun _ hx => (div_eq ((free (h.bud hp)).holAt hx)).symm)

end

/-! ## The solver -/

variable [Cal.ZoomTheory] [FixTheory]

def lift (t : SS.Ten) (j : ℕ) : SS.Ten :=
  if j = 0 then 0 else fix j (part (-2) t j)

def fill (t : SS.Ten) := synth (lift t)

section
variable (hp : 0 ≤ p)
include hp
variable {s t : SS.Ten}

lemma op (j : ℕ) : Fixed p j (fix j) := fixed hp (by positivity)

lemma piece (h : BudTen p (-2) t) (j : ℕ) : Chord p (j-2) (part (-2) t j) := by
  obtain ⟨_,e⟩ := analyze h.toBud hp
  rw [sub_eq_add_neg, add_comm]
  exact (e.tensor hp).mp h j

lemma cost (h : BudTen p (-2) t) (hb : BudPrice (-2) q t) (j : ℕ) :
    InTune (j-2) q (part (-2) t j) := by
  rw [sub_eq_add_neg, add_comm]
  exact (analysis h.toBud hp hb).cost j

lemma term (h : BudTen p (-2) t) (j : ℕ) : Chord p (0+j) (lift t j) := by
  rw [lift,zero_add]
  split
  · exact .zero
  · exact (op hp j).good (piece hp h j)

lemma filled (h : BudTen p (-2) t) (hb : BudPrice (-2) q t) :
    Score p 0 q (lift t) (fill t) := by
  refine synthesis (fun j => (term hp h j).toNote) fun j => ?_
  rw [lift,zero_add]
  split
  · exact .zero
  · exact (op hp j).price (piece hp h j) (cost hp h hb j)

lemma fills (h : BudTen p (-2) t) : ∃ q, Score p 0 q (lift t) (fill t) :=
  h.bounded.imp fun _ => filled hp h

lemma error (h : BudTen p (-2) t)
    (hd : BudPrice (-3) q (EE.Spot.divDen level t))
    (hb : InTune (-2) q (Bud.root (-2) t)) :
    BudPrice (-2) q (chop level (fill t) - t) := by
  obtain ⟨_,a⟩ := analyze h.toBud hp
  obtain ⟨_,b⟩ := fills hp h
  refine series_price (u := fun j => chop level (lift t j) - part (-2) t j) (fun j => ?_)
    (fun x hx => by simpa [Finset.sum_sub_distrib] using ((b.chop hp).sum x hx).sub (a.sum x hx))
  rw [lift]
  split
  · subst j
    have e : chop level 0 = 0 := by
      funext x
      rw [chop_flat, show (0 : SS.Ten) = (fun _ => 0) from rfl, EE.Spot.ddm_const]
      change (2:K) • Indicial.star (ricMap 0) = 0
      simp
    simpa [e,part_zero] using! hb.neg
  · rw [add_comm, ← sub_eq_add_neg]
    refine (op hp j).error_pos (piece hp h j) (by omega) ?_
    rw [show (j:ℤ)-3 = -2-1+j by omega]
    exact (a.div hp).pieces hp hd j

lemma fill_add (h : BudTen p (-2) s) (g : BudTen p (-2) t) :
    fill (s+t) = fill s + fill t := by
  have st : BudTen p (-2) (s+t) := by
    refine ⟨bud_add h.toBud g.toBud, fun x hx => (h.symm x hx).add (g.symm x hx), fun x hx => ?_⟩
    rw [EvenAt, Pi.add_apply, Pi.add_apply, h.even x hx, g.even x hx, mul_add, add_mul]
  have e (j) : lift (s+t) j = lift s j + lift t j := by
    unfold lift
    split
    · simp
    · rw [show s+t = (fun x => s x + t x) from rfl, part_add h.toBud g.toBud]
      exact (op hp _).add (piece hp h _) (piece hp g _)
  funext x
  by_cases hx : x ∈ budSet
  · obtain ⟨_,a⟩ := fills hp h
    obtain ⟨_,b⟩ := fills hp g
    obtain ⟨_,c⟩ := fills hp st
    apply (c.sum x hx).uniq
    simpa [e,Finset.sum_add_distrib] using (a.sum x hx).add (b.sum x hx)
  · simp [fill, outside _ hx]

lemma fill_smul (h : BudTen p (-2) t) (c : K) : fill (c • t) = c • fill t := by
  have ct : BudTen p (-2) (c • t) := by
    refine ⟨linear h.toBud (c • LinearMap.id), fun x hx => (h.symm x hx).smul c, fun x hx => ?_⟩
    rw [EvenAt, Pi.smul_apply, Pi.smul_apply, h.even x hx, Matrix.mul_smul, Matrix.smul_mul]
  have e (j) : lift (c • t) j = c • lift t j := by
    unfold lift
    split
    · simp
    · rw [show part (-2) (c • t) j = c • part (-2) t j from
            part_linear h.toBud (c • LinearMap.id) j]
      exact (op hp _).smul (piece hp h _) c
  funext x
  by_cases hx : x ∈ budSet
  · obtain ⟨_,a⟩ := fills hp h
    obtain ⟨_,b⟩ := fills hp ct
    apply (b.sum x hx).uniq
    simpa [e,Finset.smul_sum] using (a.sum x hx).const_smul c
  · simp [fill,outside _ hx]

lemma solves : Remedies p fill where
  good h :=
    let ⟨_,e⟩ := fills hp h; (e.tensor hp).mpr (term hp h)
  corner h := by
    obtain ⟨_,e⟩ := fills hp h
    simpa [lift] using e.root hp
  price h hb := (filled hp h hb).price
  error := error hp
  congr {t s} h he := by
    have e : lift t = lift s := by funext; unfold lift; rw [part_congr h.toBud he]
    rw [fill,fill,e]
  add := fill_add hp
  smul := fill_smul hp
  lifts := by
    intro X Y _ U t q h hb hl
    apply Score.lifts (fun x hx => filled hp (h x hx) (hb x hx))
    intro j
    unfold lift
    by_cases hj : j = 0
    · simp only [ite_eq_left hj]
      exact .const _
    simp only [ite_eq_right hj]
    exact (op hp j).lifts (fun x hx => piece hp (h x hx) j)
      (fun x hx => cost hp (h x hx) (hb x hx) j)
      (lifts_part (fun x hx => (h x hx).toBud) hl j)
  arc h hb ha := by
    apply Score.arc (fun t ht => filled hp (h t ht) (hb t ht))
    intro j
    unfold lift
    by_cases hj : j = 0
    · simp only [ite_eq_left hj]
      exact fun _ _ => .const _
    simp only [ite_eq_right hj]
    exact (op hp j).arc (fun t ht => piece hp (h t ht) j)
      (fun t ht => cost hp (h t ht) (hb t ht) j)
      (fun _ _ => arc_part (fun t ht => (h t ht).toBud) ha j _)

end

lemma remedies' : ∀ p, 0 ≤ p → Remedies p remedy :=
  Classical.epsilon_spec (p := fun S => ∀ p, 0 ≤ p → Remedies p S) ⟨fill, fun _ => solves⟩

end

public theorem theory [AxK.Theory] [AFTheory] [ArcTheory] [EarTheory] [KmanTheory] [ElemTheory]
    [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]
    [Cal.ZoomTheory] [FixTheory] [GenericTheory] [IntegrationTheory] : GermTheory where
  remedies := remedies' _
  congr := bud_congr
  zero := bud_note .zero
  add := bud_add
  linear := linear
  smul := prod
  mono := mono
  D := fun h hp i => let ⟨_,a⟩ := analyze h hp; (a.diff hp i).bud hp
  price_D := fun h hp hb i => ((analysis h hp hb).diff hp i).price
  holAt := fun h _ => (free h).holAt
  hol_scale := hol_scale
  scale := fun h _ => scaled h
  comp_action := fun h hp hr => let ⟨_,a⟩ := analyze h hp; (a.rotate hp hr).bud hp
  of_approx := approx
  of_scale := fun _ => of_scale
  dif := fun hp h hb ha => (shut hp).dif h (fun t ht => fee.mp (hb t ht)) ha
  integral := integral
  of_note := bud_note
  note_root := fun h hp => by
    obtain ⟨_,a⟩ := analyze h hp
    simpa only [part_zero] using a.first
  price_root := fun h hp hb => by simpa [part_zero] using (analysis h hp hb).cost 0
  remainder := fun h hp => by
    obtain ⟨_,a⟩ := analyze h hp
    simpa only [part_zero] using a.drop.bud hp
  price_remainder := fun h hp hb => by simpa only [part_zero] using (analysis h hp hb).drop.price
  root_eq := fun h hp hg e => by
    obtain ⟨_,a⟩ := analyze h hp
    obtain ⟨_,hb⟩ := e.bounded
    simpa only [part_zero] using a.lead hg hb
  root_unique := fun h hp hg hb => by
    obtain ⟨_,a⟩ := analyze h hp
    simpa only [part_zero] using a.lead hg hb
  root_congr := fun h he => by rw [← part_zero, ← part_zero, part_congr h he]
  root_add := fun h g => by simpa only [part_zero] using part_add h g 0
  root_linear := fun h L => by simpa only [part_zero] using part_linear h L 0
  root_smul := root_prod
  root_D := fun h hp i => by
    obtain ⟨_,a⟩ := analyze h hp
    simpa only [part_zero] using (a.diff hp i).root hp
  root_scale := root_scale
  lifts_root := fun h hl => by simpa only [part_zero] using lifts_part h hl 0
  arc_root := fun h ha x _ => by simpa only [part_zero] using arc_part h ha 0 x
  chord_root := fun h hp => by
    obtain ⟨_,a⟩ := analyze h.toBud hp
    simpa [part_zero] using (a.tensor hp).mp h 0
  chopped := fun h hp => by
    obtain ⟨_,a⟩ := analyze h.toBud hp
    refine ((a.chop hp).tensor hp).mpr fun j => ?_
    rw [sub_add_eq_add_sub]
    exact ((a.tensor hp).mp h j).chopped hp
  root_chop := fun h hp => by
    obtain ⟨_,a⟩ := analyze h.toBud hp
    simpa only [part_zero] using (a.chop hp).root hp
  div_bud := fun h hp => let ⟨_,a⟩ := analyze h hp; (a.div hp).bud hp
  root_div := fun h hp => by
    obtain ⟨_,a⟩ := analyze h hp
    simpa only [part_zero] using (a.div hp).root hp
  disc_subset := fun hp _ hx => (zone hp).disc hx
  parity_mem := par

end Budding

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Tip.Budding.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip
