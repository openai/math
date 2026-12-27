module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Amount
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Acceptance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpCapacity
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.Probe.Stone.Privacy
open RAb

universe u

variable {P : Probe.{u}} {B : P.Stone} {q p : B.Privacy} {M : Type u} [AddCommGroup M]

theorem group_cost_cls (hle : q ≤ p) {U} (x : B.L U M) :
    (p.group q M).part.cost (q.cls x) = p.price x := by
  simp [Part.cost, cls_group_iff hle, price]

theorem cls_transfer {X : (q.W M).Part} {U : P.up.C}
    {x : B.up.L U M} {y : ∀ i, B.L (U i) M}
    (h : Rep x y) (hx : ∀ i, X (q.cls (y i))) :
    q.transfer X (q.up.cls x) := by
  rw [transfer,Part.preimage_apply,intoUp,intoStar_cls _ h,Part.star_pack]
  exact Loc.pure fun _ => .of_forall fun i => X.res _ (hx i)

end BSD.Probe.Stone.Privacy

open BSD

namespace BSDSpec.Skylark.Patterns
open Pattern Probe Stone Privacy

variable {S : Type} [SemilatticeInf S] [OrderBot S] {v : S → ℝ}
  {G : Type*} [Group G] {A : Action v G} {d : Pattern S → ℝ}

namespace Fields

variable {P : Probe.{0}} {B : P.Stone}

def Compatible (F : Fields S B) (A : Action v G) : Prop :=
  ∀ g, ∃ t : B.Sym, (t.relabel.scale : ℝ) = A.scale g ∧
    ∀ s, t.Maps (F.alg s) (F.alg (A.iso g s))

variable {F : Fields S B}

theorem Compatible.gain (hf : F.Compatible A) (g : G) (U : Pattern S) :
    (F.gain (A.obj g U)).toReal = A.scale g * (F.gain U).toReal := by
  obtain ⟨t,hs,h⟩ := hf g
  have hq : t.Maps F.quiet F.quiet := by simpa using h ⊥
  have e : F.gain (A.obj g U) = t.relabel.scale * F.gain U := by
    refine hq.amount ?_
    intro X x
    simp only [Action.obj,solution,rename,List.forall_mem_map,Test.rename,← Stone.Sym.act_map]
    exact forall_congr' fun _ => forall_congr' fun _ => (h _).read _
  rw [e,ENNReal.toReal_mul,ENNReal.coe_toReal,hs]

@[instance_reducible]
def up (F : Fields S B) : Fields S B.up where
  alg s := (F.alg s).up
  mono := fun _ _ h => up_mono (F.mono h)

/-- A complementary split of systems. -/
structure Splits (A : Action v G) (F L H : Fields S B) (r : ℝ) : Prop where
  nn : 0 ≤ r
  le_one : r ≤ 1
  lo_sym : L.Compatible A
  hi_sym : H.Compatible A
  lo_cal : L.Calibrated (fun s => r * v s)
  hi_cal : H.Calibrated (fun s => (1-r) * v s)
  lo (s) : L.alg s = F.alg s ⊓ H.quiet
  hi (s) : F.alg s ≤ H.alg s

namespace Splits

variable {L H : Fields S B} {r : ℝ} (k : Splits A F L H r)
  {U V : Pattern S} {X : P.C} {x : B.L X U.Letter}

include k

theorem quiet : L.quiet = F.quiet :=
  (k.lo _).trans (inf_eq_left.mpr (k.hi _))

theorem quiet_le : F.quiet ≤ H.quiet := k.hi _

theorem solution_hi (hx : F.solution U x) : H.solution U x :=
  fun t ht => (hx t ht).mono (k.hi _)

theorem solution_lo (hx : F.solution U x) (hd : H.quiet.read x) : L.solution U x := by
  intro t ht
  rw [k.lo,read_inf]
  exact ⟨hx t ht,hd.map _⟩

theorem bound (hx : F.solution U x) :
    F.quiet.price x ≤ H.quiet.price x + L.gain U := by
  refine price_bind _ _ _ fun a ha => ?_
  rw [← k.quiet]
  exact L.price_le_gain (k.solution_lo (hx.pull a) ha)

theorem bound_gain (hx : F.solution U x) :
    F.quiet.price x ≤ H.gain U + L.gain U :=
  (k.bound hx).trans (add_le_add (H.price_le_gain (k.solution_hi hx)) le_rfl)

theorem bound_fiber (hx : F.solution U x) (a : U ⟶ V) :
    F.quiet.price x ≤ H.quiet.price (x.map a) + H.gain (fiber a) + L.gain U := by
  refine (k.bound hx).trans (add_le_add ?_ le_rfl)
  refine price_bind _ _ _ fun b hb => ?_
  exact H.price_le_gain ((H.solution_fiber a (B.pull b x)).mpr ⟨hb,(k.solution_hi hx).pull b⟩)

end Splits

variable [IsDirectedOrder S]

/-- Pad gains by a fraction of a reference law, obtaining a law.
This avoids separating out the endpoints where a volume ratio is 0. -/
theorem padded (hd : A.SymLaw d) (hf : F.Compatible A)
    {r s : ℝ} (hc : F.Calibrated (fun x => r * v x)) (hs : 0 ≤ s) (he : r + s = 1) :
    A.SymLaw (fun U => (F.gain U).toReal + s * d U) where
  dim g U := by rw [hf.gain,hd.dim,mul_add,mul_left_comm s]
  nonneg U := add_nonneg ENNReal.toReal_nonneg (mul_nonneg hs (hd.nonneg _))
  quiet h := by rw [hc.law.quiet h,hd.quiet h,mul_zero,add_zero]
  prod U V := by rw [hc.law.prod,hd.prod,mul_add]; ac_rfl
  fiber a := by
    rw [add_add_add_comm,← mul_add]
    exact add_le_add (hc.law.fiber a) (mul_le_mul_of_nonneg_left (hd.fiber a) hs)
  single x y := by rw [hc.law.single,hd.single,mul_assoc,← add_mul,he,one_mul]

namespace Splits

variable {L H : Fields S B} {r : ℝ}

theorem proportion (k : Splits A F L H r) (hd : A.Best d)
    (bound : ∀ U, ENNReal.ofReal (d U) ≤ F.gain U) (U : Pattern S) :
    L.gain U = ENNReal.ofReal (r * d U) ∧ H.gain U = ENNReal.ofReal ((1-r) * d U) := by
  have hL := padded hd.toSymLaw k.lo_sym k.lo_cal
    (sub_nonneg.mpr k.le_one) (add_sub_cancel _ _)
  have hH := padded hd.toSymLaw k.hi_sym k.hi_cal k.nn (sub_add_cancel _ _)
  have half : (0:ℝ) < 1/2 := half_pos one_pos
  have step U : d U ≤ (H.gain U).toReal + (L.gain U).toReal := by
    have e : ENNReal.ofReal (d U) ≤ H.gain U + L.gain U :=
      (bound _).trans (F.gain_le (fun _ _ hx => k.bound_gain hx))
    rw [← ENNReal.toReal_add (k.hi_cal.finite _) (k.lo_cal.finite _)]
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr
      ⟨k.hi_cal.finite _,k.lo_cal.finite _⟩)).mp e
  obtain ⟨hl,hh⟩ := hd.best hL hH half half (add_halves _)
    (fun U => by linarith only [step U])
  have eL : (L.gain U).toReal + (1-r) * d U = d U := congrFun hl U
  have eH : (H.gain U).toReal + r * d U = d U := congrFun hh U
  have l : (L.gain U).toReal = r * d U := by linarith only [eL]
  have h : (H.gain U).toReal = (1-r) * d U := by linarith only [eH]
  rw [← l, ← h]
  exact ⟨(ENNReal.ofReal_toReal (k.lo_cal.finite _)).symm,
    (ENNReal.ofReal_toReal (k.hi_cal.finite _)).symm⟩

end Splits
end Fields

namespace Site

variable (D : (kit S).RealDim)

theorem universal_up (U : Pattern S) :
    ∃ x : (stone D).up.L (Up.mkObj (fun _ => U)) U.Letter,
      Rep x (fun _ => letter D U) ∧
      (fields D).up.solution U x ∧
      (fields D).up.quiet.price x = ENNReal.ofReal (D.δ U) := by
  obtain ⟨x,hx⟩ := exists_of_finite (B := stone D) (U := show D.probe.up.C from
    Up.mkObj (fun _ => U)) (fun _ => letter D U)
  refine ⟨x,hx,?_,?_⟩
  · exact fun t ht => (hx.map t.f).read_of _ (.of_forall fun _ => solution_letter D U t ht)
  · refine (hx.price (fun _ => (fields D).quiet)).trans ?_
    rw [Up.scale_one]
    exact tendsto_const_nhds.limUnder_eq.trans (price_letter ..)

theorem gain_up_ge (U : Pattern S) :
    ENNReal.ofReal (D.δ U) ≤ (fields D).up.gain U := by
  obtain ⟨x,_,hx,e⟩ := universal_up D U
  exact e.ge.trans ((fields D).up.price_le_gain hx)

private theorem arithmetic {r d f : ℝ} {e : ℝ≥0∞}
    (hr : 0 ≤ r) (hs : r ≤ 1) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h : ENNReal.ofReal d ≤
       e + ENNReal.ofReal ((1-r) * f) + ENNReal.ofReal (r * d)) :
    ENNReal.ofReal (1-r) * ENNReal.ofReal (d - f) ≤ e := by
  by_cases he : e = ∞
  · rw [he]; exact le_top
  have hh : 0 ≤ 1-r := sub_nonneg.mpr hs
  rw [← ENNReal.ofReal_mul hh, ENNReal.ofReal_le_iff_le_toReal he]
  rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg hh hf) (mul_nonneg hr hd),
    ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨he, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add he ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hh hf) (mul_nonneg hr hd))] at h
  linarith only [h]

variable [IsDirectedOrder S] (hd : A.Best D.δ)
  {L H : Fields S (stone D).up} {r : ℝ}
  (k : Fields.Splits A (fields D).up L H r)

include hd k

theorem retained_arrow {U V : Pattern S} (a : U ⟶ V)
    {X : D.probe.up.C} {x : (stone D).up.L X U.Letter}
    (hx : (fields D).up.solution U x)
    (hp : (fields D).up.quiet.price x = ENNReal.ofReal (D.δ U)) :
    ENNReal.ofReal (1-r) * (fields D).quiet.price (label D a) ≤
      H.quiet.price (x.map a) := by
  rw [price_label]
  have h := k.bound_fiber hx a
  rw [hp, (k.proportion hd (gain_up_ge D) _).1, (k.proportion hd (gain_up_ge D) _).2] at h
  exact arithmetic k.nn k.le_one (D.nonneg _) (D.nonneg _) h

/-- Passing modulo the privacy D (the quiet algebra of the high system)
retains at least fraction 1−r of entropy of base parts. -/
theorem visibility {M : Type} [AddCommGroup M]
    (T : ((fields D).quiet.W M).Part) :
    ENNReal.ofReal (1-r) * h T ⊥ ≤
      h ((fields D).quiet.transfer T) (H.quiet.group (fields D).quiet.up M).part := by
  rw [h_amount, amount, ENNReal.mul_iSup]
  apply iSup_le
  rintro ⟨(U : Pattern S),z,hz⟩
  let f : U.Letter → M := z
  obtain ⟨x,hrep,hx,hp⟩ := universal_up D U
  have ht := cls_transfer (X := T) (hrep.map f) (fun _ => hz)
  refine le_trans ?_ (cost_le_h _ ht)
  rw [group_cost_cls (q := (fields D).quiet.up) k.quiet_le]
  obtain ⟨s,hs⟩ := U.exists_full
  let e := Function.invFun f
  let a : U ⟶ single U.code s := arrow (e ∘ f) (by
    intro t ht
    simp only [single, List.mem_singleton] at ht
    subst t
    exact entails_iff.mpr fun _ _ k => congrArg _ (hs k))
  have he : (label D a).map f = z :=
    LocallyConstant.ext fun w => Function.invFun_eq ⟨w,rfl⟩
  exact le_trans (mul_le_mul' le_rfl
      ((congrArg (fields D).quiet.price he).ge.trans (price_map_le ..)))
    ((retained_arrow D hd k a hx hp).trans (price_map_le _ e (x.map f)))

end Site
end BSDSpec.Skylark.Patterns

namespace BSDSpec.Skylark.Patterns.Fields
open SharedCat Probe Stone Privacy

variable {S : Type} [SemilatticeInf S] [OrderBot S] {v : S → ℝ}
  {G : Type*} [Group G] {A : Action v G}
  {P : Probe.{0}} {B : P.Stone} {F : Fields S B}

/-- The associated class groups modulo quiet, in an additive coefficient. -/
abbrev sections (F : Fields S B) (M : Type) [AddCommGroup M] (s : S) :=
  (F.alg s).group F.quiet M

theorem sections_mono (F : Fields S B) (M : Type) [AddCommGroup M] :
    Monotone (F.sections M) :=
  fun _ _ h => group_mono (F.mono h)

@[simp]
theorem sections_bot (F : Fields S B) (M : Type) [AddCommGroup M] :
    F.sections M ⊥ = ⊥ :=
  group_self

theorem sections_inf (hf : F.Calibrated v) (M : Type) [AddCommGroup M] (s t) :
    F.sections M (s ⊓ t) = F.sections M s ⊓ F.sections M t := by
  rw [sections,hf.inf,group_inf (F.mono bot_le)]

local notation "K" => ZMod 2

private theorem maps_of_sub {q p p' : B.Privacy} (hp : q ≤ p) (hp' : q ≤ p')
    {t : B.Sym} (ht : t.Maps q q)
    (he : (ht.iso K).sub (p.group q K) = p'.group q K) : t.Maps p p' := by
  let b : Bool ≃ K := Fintype.equivOfCardEq (by simp [ZMod.card])
  intro U x
  rw [← read_map_iff b.injective, ← read_map_iff (x := x) b.injective,
    ← cls_group_iff hp', ← cls_group_iff hp, ← he, ← Stone.Sym.act_map]
  exact ht.sub_cls _ _

private theorem width_iff {q p : B.Privacy} {x : ℝ} :
    p.Width q x ↔ 0 ≤ x ∧ esize (p.group q K) = ENNReal.ofReal (x * Real.log 2) := by
  rw [esize_group,info_card p q (C' := Bool)
    (by simp [Nat.card_eq_fintype_card,ZMod.card])]
  exact ⟨fun h => ⟨h.nonneg,h.bool⟩, fun h => ⟨h.1,h.2⟩⟩

/-- Criterion for a complementary split from a transported subgroup.
`E` here is the invariant ambient extension. -/
theorem splits_of_products (hf : F.Calibrated v) (E : Subobject (F.quiet.W K))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hsize : ∀ s, esize (E ⊓ F.sections K s) =
      ENNReal.ofReal (r * v s * Real.log 2))
    (hproject : ∀ s t, (E ⊔ F.sections K s) ⊓ (E ⊔ F.sections K t) =
      E ⊔ (F.sections K s ⊓ F.sections K t))
    (hsym : ∀ g, ∃ (t : B.Sym) (ht : t.Maps F.quiet F.quiet),
      (t.relabel.scale : ℝ) = A.scale g ∧
      (∀ s, t.Maps (F.alg s) (F.alg (A.iso g s))) ∧ (ht.iso K).sub E = E)
    (hclosed : Products E E E)
    (hmixed : ∀ s, Products (F.sections K s) E (E ⊔ F.sections K s)) :
    ∃ L H : Fields S B, Splits A F L H r ∧
      H.quiet.group F.quiet K = E ∧
      ∀ s, (H.alg s).group F.quiet K = E ⊔ F.sections K s := by
  have hprod s : Products (E ⊔ F.sections K s) (E ⊔ F.sections K s) (E ⊔ F.sections K s) :=
    .sup_left (.sup_right (hclosed.mono le_rfl le_rfl le_sup_left) (hmixed s).symm)
      (.sup_right (hmixed s)
        ((Products.group (F.mono bot_le)).mono le_rfl le_rfl le_sup_right))
  choose p hp he using fun s => (hprod s).exists_privacy
  have hi s : F.alg s ≤ p s :=
    (group_le_group (M := K) (hp s)).mp (by rw [he]; exact le_sup_right)
  have pmono : Monotone p := fun s t h =>
    (group_le_group (M := K) (hp t)).mp
      (by rw [he,he]; exact sup_le_sup_left (F.sections_mono _ h) E)
  let H : Fields S B := ⟨p,pmono⟩
  have eq : H.quiet.group F.quiet K = E :=
    (he _).trans (by rw [sections_bot,sup_bot_eq])
  let L : Fields S B :=
    ⟨fun s => F.alg s ⊓ H.quiet, fun _ _ h => inf_le_inf_right _ (F.mono h)⟩
  have ll : L.quiet = F.quiet := inf_eq_left.mpr (hp ⊥)
  have kw s : (F.alg s ⊓ H.quiet).Width F.quiet (r * v s) := by
    rw [width_iff,group_inf (show F.quiet ≤ H.quiet from hp ⊥),eq,inf_comm]
    exact ⟨mul_nonneg hr (hf.width s).nonneg,hsize s⟩
  refine ⟨L,H,⟨hr,hr',?_,?_,?_,?_,fun _ => rfl,hi⟩,eq,he⟩
  · intro g
    obtain ⟨t,ht,sc,m,e⟩ := hsym g
    have q : F.quiet ≤ H.quiet := hp _
    exact ⟨t,sc,fun s => (m s).inf (maps_of_sub q q ht (by rw [eq,e]))⟩
  · intro g
    obtain ⟨t,ht,sc,m,e⟩ := hsym g
    refine ⟨t,sc,fun s => maps_of_sub (hp s) (hp _) ht ?_⟩
    rw [he,he,map_sup,e]
    exact congrArg (E ⊔ ·) (ht.sub_group (m s) K)
  · intro s t
    rw [ll]
    change ((F.alg s ⊓ H.quiet) ⊓ (F.alg t ⊓ H.quiet)).Width _ _
    rw [inf_inf_inf_comm,inf_idem,← hf.inf]
    exact kw _
  · intro s t
    have w : (F.alg (s ⊓ t)).Width H.quiet ((1-r) * v (s ⊓ t)) := by
      rw [sub_mul,one_mul]
      exact (hf.width _).sub_inf (kw _) (hp _)
    rw [width_iff]
    have eqn : (p s ⊓ p t).group H.quiet K = (F.alg (s ⊓ t)).group H.quiet K := by
      have q : F.quiet ≤ H.quiet := hp _
      rw [← group_push_modulo q,group_inf (hp t),he,he,hproject,← sections_inf hf,
        ← eq,Subobject.push_sup,group_push_modulo,group_self,bot_sup_eq]
      exact group_push_modulo _
    change _ ∧ esize ((p s ⊓ p t).group H.quiet K) = _
    rw [eqn]
    exact width_iff.mp w

end BSDSpec.Skylark.Patterns.Fields

end OAI.NumberTheory.BirchSwinnertonDyer
