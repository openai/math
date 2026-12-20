module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Kit
public import OAI.NumberTheory.RankCircuits.DeskTheory.Core

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Symmetry -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)

namespace XKit

variable {k : XKit C} (c d : Ctx k.flow)

/-- Labels split over the two components. -/
def prodLabel : labels (c.prod d) ≃ labels c × labels d :=
  Equiv.sumPiEquivProdPi (fun i => (item (c.prod d) i).Ω)

lemma rig_prod_port (s t) (a : labels (c.prod d)) :
    (rig (c.prod d) (Sum.elim s t)).port a =
      ((rig c s).port ((prodLabel c d) a).1, (rig d t).port ((prodLabel c d) a).2) := by
  apply (c.prod d).symbols.injective
  rw [rig_port]
  funext i
  rcases i with i | i
  · exact (rig_sym c s ((prodLabel c d) a).1 i).symm
  · exact (rig_sym d t ((prodLabel c d) a).2 i).symm

lemma prod_iso (s t) :
    (rig (c.prod d) (Sum.elim s t)).Iso ((rig c s).prod (rig d t)) (.refl _)
      (prodLabel c d) where
  shot a := by
    rw [rig_shot, XReel.prod_shot, rig_shot, rig_shot]
    rw [Fintype.sum_sum_type]
    simp only [XShot.prod, map_add, map_sum, XShot.pull_pull]
    rfl
  port := funext (rig_prod_port c d s t)

lemma prod_zero_iso :
    (rig (c.prod d) 0).Iso ((rig c 0).prod (rig d 0)) (.refl _) (prodLabel c d) := by
  have eq : (0 : (c.prod d).I → ℝ) = Sum.elim (0 : c.I → ℝ) (0 : d.I → ℝ) := by
    funext i; cases i <;> rfl
  rw [eq]
  exact prod_iso c d 0 0

lemma ent_prod (f : c.Ω × d.Ω → α) :
    (c.prod d).ent f = ((rig c 0).prod (rig d 0)).H f := by
  rw [ent_eq]
  exact (prod_zero_iso c d).H ((rig_ready c).roll.prod (rig_ready d).roll) f

lemma Q_prod (v) (s) (t) (u) :
    (c.prod d).Q v (Sum.elim s t) u =
      (k.lab v).pay ((rig c s).prod (rig d t)) u := by
  rw [Q_eq]
  exact (k.lab v).pay_iso_same (prod_iso c d s t)
    ((rig_run c s).prod (rig_run d t)) u

lemma prod_add (v) (s) (t)
    (u : Test (ports S v) c.Ω) (w : Test (ports S v) d.Ω) :
    (c.prod d).Q v (Sum.elim s t) (u.pull Prod.fst + w.pull Prod.snd) =
      c.Q v s u + d.Q v t w := by
  rw [Q_prod,Q_eq,Q_eq]
  exact XLab.pay_prod _ (rig_run c s) (rig_run d t) u w

abbrev fiber (x : k.flow.Desk) := (st x.2).Ω

lemma item_iso {x y : k.flow.Desk} (h : x = y) :
    (st x.2).reel.Iso (st y.2).reel
      (.cast (congrArg k.flow.Sym h)) (.cast (congrArg fiber h)) := by
  cases h; exact XReel.Iso.refl _

section Reindex
variable (a : c.I ≃ d.I) (b : c.Ω ≃ d.Ω)
  (ha : ∀ i, c.desk i = d.desk (a i))
  (hb : ∀ i x, cast (congrArg k.flow.Sym (ha i)) (c.sym i x) = d.sym (a i) (b x))

def indexLabel (ha : ∀ i, c.desk i = d.desk (a i)) : labels c ≃ labels d :=
  (Equiv.piCongrRight (fun i => Equiv.cast (congrArg fiber (ha i)))).trans
    (Equiv.piCongrLeft (fun j => (item d j).Ω) a)

lemma indexLabel_apply (r : labels c) (i : c.I) :
    indexLabel c d a ha r (a i) =
      Equiv.cast (congrArg fiber (ha i)) (r i) := by
  rw [indexLabel, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]; rfl

include hb

lemma reindex_iso (s : d.I → ℝ) :
    (rig c (s ∘ a)).Iso (rig d s) b (indexLabel c d a ha) where
  shot t := by
    rw [rig_shot,rig_shot,map_sum]
    apply Fintype.sum_equiv a
    intro i
    have q : (item c i).reel.Iso (item d (a i)).reel _ _ := item_iso (ha i)
    have e : proj (a i) ∘ indexLabel c d a ha =
        Equiv.cast (congrArg fiber (ha i)) ∘ proj i :=
      funext (fun r => indexLabel_apply c d a ha r i)
    rw [q.shot, ← XShot.pull_shift, XShot.pull_pull, XShot.pull_pull, e]
    rfl
  port := by
    funext r
    apply d.symbols.injective
    funext j
    obtain ⟨i,rfl⟩ := a.surjective j
    change d.sym (a i) (b ((rig c (s ∘ a)).port r)) =
      d.sym (a i) ((rig d s).port (indexLabel c d a ha r))
    rw [← hb i, rig_sym, rig_sym,indexLabel_apply]
    exact (item_iso (ha i)).comm _

lemma reindex (v) (s : d.I → ℝ) (t : Test (ports S v) d.Ω) :
    c.Q v (s ∘ a) (t.pull b) = d.Q v s t := by
  rw [Q_eq,Q_eq]
  exact XLab.pay_iso _ (reindex_iso c d a b ha hb s) (rig_run d s) _

end Reindex
end XKit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Current -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)

namespace XKit

variable {k : XKit C} (c d : Ctx k.flow)

open Flow (Ports)

lemma reveals_tape (s) (P : Ports) : tape (P := P) (c.reveals s) = 0 := by
  simp [Flow.Ctx.reveals]

lemma reveals_manifest (s) (P : Ports) :
    manifestX S K (P := P) (c.reveals s) =
      pull c.symbols (∑ i, pull (proj i) (sendX (s i) id)) := by
  simp only [Flow.Ctx.reveals, map_sum, manifest_exactX, pull_fullX]
  rfl

private lemma step_chase (s t : ℝ) (h : s ≤ t)
    [Finite Ω] [Nonempty Ω]
    {x : XReel C Ω α} {M r} (m : XReel.Mobile x M r) :
    XReel.Chase (x.placeAt s) ((M (1*(t-s))).placeAt t) (sendX t id) ((t-s)*r) := by
  have g := (m.chase_right (sub_nonneg.mpr h)).placeAt s
  rw [XReel.placeAt_placeAt,shift_sendX,sub_add_cancel] at g
  rwa [one_mul]

lemma ready (v) {s s' : c.I → ℝ} (h : s ≤ s') (t) :
    c.Q v s (t + c.reveals s') =
      c.Q v s' t + ∑ i, (s' i - s i) * k.flow.e (c.desk i) := by
  simp only [Q_eq,flow_e]
  choose M m using fun i => (item c i).ready.mobile
  let D (r : ℝ) (i) := (M i (r*(s' i - s i))).placeAt (s' i)
  let line (r : ℝ) := (XReel.pi (D r)).rename c.symbols (.refl _)
  have iso (r) : (line r).Iso (XReel.pi (D r)) c.symbols (.refl _) := XReel.rename_iso ..
  have eq : D 0 = part c s' := by
    funext i
    unfold D part
    rw [zero_mul, (m i).zero]
  refine (k.lab v).pay_move (rig_run c s) (rig_run c s')
    (by rw [rig_base,rig_base]) (reveals_tape c _ _) line ?_ ?_ ?_ ?_ ?_ t
  · unfold line; rw [eq]; rfl
  · exact fun r => (iso r).roll (XReel.Roll.pi (fun i => ((m i).roll _).placeAt _))
  · exact fun r => (iso 0).reaches (iso r)
      (XReel.Reaches.pi (fun i => ((m i).reaches _ _).placeAt _))
  · intro a b r hr
    apply XReel.Blend.rename
    apply XReel.Blend.pi
    intro i
    apply XReel.Blend.place
    rw [add_mul,mul_assoc,mul_assoc r]
    exact (m i).blend hr _ _
  · rw [reveals_manifest]
    exact (rig_iso c s).chase (iso 1)
      (XReel.Chase.pi (fun i => step_chase _ _ (h i) (m i)))

lemma mono (v s) {t u : Test (ports S v) c.Ω} (g : t ≤ u + c.reveals s) :
    c.Q v s t ≤ c.Q v s u := by
  have eq : c.Q v s (u + c.reveals s) = c.Q v s u := by
    simpa using ready c v (s := s) le_rfl u
  rw [← eq,Q_eq,Q_eq]
  exact (k.lab v).pay_mono (rig_run c s) g

lemma rig_blend {s : ℝ → c.I → ℝ}
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (a b r : ℝ) :
    XReel.Blend r (rig c (s a)) (rig c (s b)) (rig c (s ((1-r)*a+r*b))) := by
  refine XReel.Blend.rename (XReel.Blend.pi (fun i => ?_)) _ _
  have eq : s ((1-r)*a+r*b) i = (1-r)*s a i + r*s b i := by
    rcases hs i with h|h <;> rw [h,h a,h b] <;> ring
  unfold part
  rw [eq]
  exact (XReel.Blend.refl _ r).placeAt _ _

lemma convex (v) (s : ℝ → c.I → ℝ)
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (t u : Test (ports S v) c.Ω) :
    ConvexOn ℝ Set.univ (fun x => c.Q v (s x) (t + u.shift x)) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ p q hp hq e
  simp only [Q_eq, smul_eq_mul]
  rw [eq_sub_of_add_eq e]
  exact (k.lab v).pay_convex (rig_run c _) (rig_run c _) (rig_run c _)
    ⟨hq, by linarith only [e,hp]⟩ (rig_blend c hs a b q)
    (by rw [rig_base,rig_base]) (by rw [rig_base,rig_base]) t u a b

lemma aligned (v) (d : ℝ) (hd : 0 ≤ d) (f : c.Ω → α) :
    c.Q v 0 (.exact d f) ≤ d * c.ent f := by
  rw [Q_exact, ent_eq, ← (rig_ready c).send_price _ hd]
  exact (rig_ready c).up_na (flavor_na v) good_sendX

lemma flow_laws (k : XKit C) : Flow.Laws k.flow where
  weight_nonneg _ := weight_nonneg
  ht_nonneg d := le_trans (st d.2).ready.ht_nonneg (ht_eq d.2).ge
  empty c v s := by rw [Q_eq, XLab.pay_zero _ (rig_run c s)]
  mono c v s := mono c v s
  prod := prod_add
  reindex := reindex
  ready := ready
  convex := convex
  aligned c v d hd _ f := aligned c v d hd f
  size c _ f := le_trans (ent_eq c f).le ((rig_ready c).size f)

end XKit

namespace XReel
variable [Finite Ω] [Nonempty Ω] {x : XReel C Ω α} {y : ℝ → XReel C Ω α} {T : XCfg S K α}

lemma Roll.cold_limit (hx : x.Roll) (hy : ∀ r, (y r).Roll)
    (e : ∀ r, 0 ≤ r → Scaled x (y r) r) (v : Flavor K) (hT : T.Good) :
    Tendsto (fun r => (y r).price v (scale r T) / r) atTop (𝓝 (x.price .cold T)) := by
  have lim (b : ℝ) : Tendsto (fun r => (r * x.price .cold T + b)/r)
      atTop (𝓝 (x.price .cold T)) := by
    have t := (tendsto_const_nhds (x := x.price .cold T)).add (tendsto_const_nhds.div_atTop
      (a := b) (tendsto_id (α := ℝ) (x := atTop)))
    rw [add_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [add_div, mul_div_cancel_left₀ _ hr.ne']; rfl
  let b := C.fees.total (x.trial T 0).cfg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lim (-(Fintype.card (Arch K) * b))) (lim b)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := (hy r).lower v (hT.scale hr.le)
    rw [(e r hr.le).fees, (e r hr.le).cold hr.le hx (hy r) hT] at h
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr h) hr.le
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := (hy r).upper v (hT.scale hr.le)
    rw [(e r hr.le).fees, (e r hr.le).cold hr.le hx (hy r) hT] at h
    exact div_le_div_of_nonneg_right h hr.le

lemma Stock.cold_limit (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    Tendsto (fun r => x.price v (XCfg.scale r T) / r) atTop (𝓝 (x.price .cold T)) :=
  hx.roll.cold_limit (y := fun _ => x) (fun _ => hx.roll) (fun _ => hx.hom.scaled) v hT

end XReel

namespace XKit
variable {k : XKit C} (c : Ctx k.flow)

lemma rig_scaled (s) {r : ℝ} (hr : 0 ≤ r) : XReel.Scaled (rig c s) (rig c (r • s)) r :=
  (rig_iso c s).scaled (rig_iso c _)
    (XReel.Scaled.pi (fun i => ((item c i).ready.hom.scaled hr).placeAt _))

lemma cold_scale (s) (t : Exact c.Ω) {r : ℝ} (hr : 0 ≤ r) :
    c.Q none (r • s) (t.retime (r * ·)) = r * c.Q none s t := by
  rw [Q_cold,Q_cold, manifest_scaleX _ _ _ hr]
  exact (rig_scaled c s hr).cold hr (rig_run c s).toRoll (rig_run c _).toRoll
    (good_manifestX _ _ _)

lemma cold_limit (v : FinPlace K) (s) (t : Exact c.Ω) :
    Tendsto (fun r : ℝ =>
      c.Q (some v) (r • s) (widen (t.retime (r * ·))) / r)
      atTop (𝓝 (c.Q none s t)) := by
  rw [Q_cold]
  have a := (rig_run c s).toRoll
  have b {T} := a.cold_limit (T := T) (fun r => (rig_run c (r • s)).toRoll)
    (fun _ => rig_scaled c s) (flavor (some v))
  have l := (b (good_manifestX S K t)).sub (b good_zero)
  rw [a.cold_zero, sub_zero] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [map_zero, ← sub_div,Q_widen, manifest_scaleX _ _ _ hr, XReel.up]

end XKit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Traffic -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)

namespace XReel

/-- Port occurrence in another reel: on the same clock, configuration
extended along a label surjection. -/
def Inlet (x : XReel C Ω α) (y : XReel C Ω' β) (f : β → α) : Prop :=
  ∃ g : Ω' → Ω, Function.Surjective g ∧ f ∘ y.port = x.port ∘ g ∧
    ∀ s, ∃ T, (y.shot s).cfg = pull g (x.shot s).cfg + T

variable {x : XReel C Ω α} {y : XReel C Ω' β} {f : β → α}

lemma Inlet.trans {Ω'' γ : Type} {z : XReel C Ω'' γ} {g : γ → β}
    (h : Inlet x y f) (k : Inlet y z g) : Inlet x z (f ∘ g) := by
  obtain ⟨e,s,p,q⟩ := h
  obtain ⟨e',s',p',q'⟩ := k
  refine ⟨e ∘ e',s.comp s',by rw [Function.comp_assoc,p',← Function.comp_assoc,p]; rfl,
    fun t => ?_⟩
  obtain ⟨T,a⟩ := q t
  obtain ⟨U,b⟩ := q' t
  exact ⟨pull e' T + U,by rw [b,a,map_add,pull_pull,add_assoc]⟩

lemma Iso.inlet {e E} (i : x.Iso y e E) : Inlet y x e :=
  ⟨E,E.surjective,i.port, fun s => ⟨0,by rw [add_zero,i.shot]; rfl⟩⟩

lemma inlet_left [Nonempty Ω'] : Inlet x (x.prod y) Prod.fst :=
  ⟨Prod.fst, Prod.fst_surjective, rfl, fun _ => ⟨_,rfl⟩⟩

lemma inlet_pi {I : Type} [Fintype I] {Ω α : I → Type} [∀ i, Nonempty (Ω i)]
    {x : ∀ i, XReel C (Ω i) (α i)} (i : I) :
    Inlet (x i) (pi x) (proj i) := by
  classical
  refine ⟨proj i, ?_, rfl, fun s => ?_⟩
  · intro a
    obtain ⟨r⟩ := (inferInstance : Nonempty (∀ i, Ω i))
    exact ⟨Function.update r i a,Function.update_self ..⟩
  · rw [pi_cfg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact ⟨_,rfl⟩

end XReel

namespace XKit

variable {k : XKit C}

/-- A rig component appears at its start. -/
lemma rig_inlet (c : Ctx k.flow) (s) (i) :
    XReel.Inlet ((item c i).reel.placeAt (s i)) (rig c s) (c.sym i) :=
  (XReel.inlet_pi i).trans (rig_iso c s).inlet

lemma rig_zero_inlet (c : Ctx k.flow) (i) :
    XReel.Inlet (item c i).reel (rig c 0) (c.sym i) := by
  simpa using rig_inlet c 0 i

variable [Finite Ω] [Nonempty Ω]
variable {x : XReel C Ω α}

/-- Promote a ready reel to a desk. -/
abbrev desk (k : XKit C) (hx : x.Ready) : Desk k.setup α :=
  k.box hx.box

/-- Carry and wall conditions used in grading. -/
structure Traffic (k : XKit C) : Prop where
  inlet {Ω Ω' α β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    {x : XReel C Ω α} {y : XReel C Ω' β}
    (hx : x.Ready) (hy : y.Ready) {f : β → α} (h : x.Inlet y f) :
    (k.desk hx).Carries id (k.desk hy) f
  residual {Ω α β : Type} [Finite Ω] [Nonempty Ω] {x : XReel C Ω α}
    (hx : x.Ready) (f : α → β) :
    (k.desk hx).Carries id (k.desk (hx.residual f)) id ∧
      (k.desk (hx.residual f)).Vanish f
  flight {Ω α β : Type} [Finite Ω] [Nonempty Ω] {x : XReel C Ω α}
    (hx : x.Ready) {f : α → β} (hf : Function.Surjective f)
    {T : XCfg S K α} (hT : T.Good) :
    (k.desk hx).Carries f (k.desk (hx.flight hf hT)) id

end XKit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Grading -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)

namespace XKit

variable {k : XKit C} (c d : Ctx k.flow)

variable [Finite Ω] [Nonempty Ω] {x : XReel C Ω α}

section Bridge
variable (k : XKit C)

lemma desk_ht (hx : x.Ready) :
    (k.desk hx).ht = hx.ht :=
  ht_eq _

lemma desk_liquid (hx : x.Ready) (t : Ticket K α) :
    (k.desk hx).liquid t = hx.liquid (fun w => manifestX S K (t w)) := rfl

lemma desk_H (hx : x.Ready) (f : α → β) :
    (k.desk hx).H f = x.H f :=
  H_eq _ _

lemma desk_e (hx : x.Ready) :
    (k.desk hx).e = x.e :=
  k.desk_H hx id

lemma desk_cold (hx : x.Ready) (t : Exact α) :
    (k.desk hx).ctx.Q none 0 t = x.price .cold (manifestX S K t) :=
  Q_single_cold (k.desk hx) t

lemma desk_joint (hx : x.Ready) (z : Ctx k.flow) (f : α × z.Ω → β) :
    ((k.desk hx).ctx.prod z).ent f = (x.prod (rig z 0)).H f := by
  rw [ent_prod]
  exact ((single_iso (k.desk hx)).prod (.refl _)).H (hx.roll.prod (rig_ready z).roll) f

lemma desk_rebate (hx : x.Ready) (f : α → β) (a : Request k.flow) :
    a.rebate (k.desk hx).ctx f =
      ∑ v ∈ a.places, wt K *
        (a.depth v * x.H f - x.up (.fin v) (sendX (a.depth v) f)) := by
  unfold Request.rebate
  have e : (k.desk hx).ctx.ent f = x.H f := k.desk_H hx f
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [e,Q_single_exact (k.desk hx) _ _ f]

lemma dom_of_extension [Finite Ω'] [Nonempty Ω'] {y : XReel C Ω' β}
    (hx : x.Ready) (hy : y.Ready) {f : α → β} (e : x.Extension y f) :
    (k.desk hy).Dom id (k.desk hx) f := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact e.onto a
  · intro z A g
    rw [desk_joint, desk_joint]
    exact e.dom (rig_ready z) (fun a => g a.1 a.2)

lemma fresh_desk [Finite α] [Nonempty α] :
    ∃ d : Desk k.setup α, d.e = Real.log (Nat.card α) ∧ d.ht = 0 :=
  ⟨k.desk XReel.fresh_ready,
    (k.desk_e _).trans XReel.fresh_e, (k.desk_ht _).trans XReel.fresh_ht⟩

end Bridge

lemma ticket_mono (d : Desk k.setup α) {t u : Ticket K α}
    (h : ∀ w, t w ≤ u w + Test.exact 0 id) : d.liquid t ≤ d.liquid u := by
  rw [liquid_eq,liquid_eq]
  apply XReel.Ready.liquid_mono
  intro w
  have r := (st d).ready.run
  have g := (simpleLabX C (.arch w)).pay_mono r (h w)
  rw [XLab.pay_plain _ r (plain_tape _), XLab.pay_plain _ r (plain_tape _),
    XReel.up, XReel.up, map_add,manifest_exactX,add_comm _ (sendX 0 id),
    (st d).ready.send_zero _ (good_manifestX _ _ _)] at g
  exact (sub_le_sub_iff_right _).mp g

lemma rig_all (r : ℝ) : (rig c 0).placeAt r = rig c (fun _ => r) := by
  ext1
  · funext t
    simp only [XReel.placeAt_shot, rig_shot, Pi.zero_apply, XShot.shift_zero,
      map_sum, XShot.pull_shift]
  · funext a
    apply c.symbols.injective
    rw [XReel.placeAt_port, rig_port, rig_port]

/-- Desk formed by merge. -/
abbrev jointDesk := k.desk (rig_ready c)

lemma joint_Q (v) (r : ℝ) (s : d.I → ℝ) (t) :
    ((jointDesk c).ctx.prod d).Q v (Sum.elim (fun _ => r) s) t =
      (c.prod d).Q v (Sum.elim (fun _ => r) s) t := by
  have i := single_iso_start (jointDesk c) (fun _ => r)
  have eq : (st (jointDesk c)).reel = rig c 0 := rfl
  rw [eq,rig_all] at i
  rw [Q_prod,Q_prod]
  exact XLab.pay_iso_same _ (i.prod (.refl _)) ((rig_run c _).prod (rig_run d _)) t

lemma joint_liquid (t : ∀ i, Ticket K (c.desk i).1) :
    (jointDesk c).liquid (fun w => ∑ i, (t i w).pull (c.sym i)) ≤
      ∑ i, (c.desk i).2.liquid (t i) := by
  rw [jointDesk,desk_liquid]
  have h := XReel.Ready.liquid_pi (fun i => (item c i).ready)
    (fun i w => good_manifestX S K (t i w))
  have g := (rig_ready c).liquid_iso
    (XReel.Ready.pi (fun i => (item c i).ready)) (rig_zero_iso c)
    (t := fun w => ∑ i, pull (proj i) (manifestX S K (t i w)))
    (by simp [good_manifestX])
  simp only [map_sum,pull_pull] at g
  simp only [map_sum,manifest_pullX]
  exact g.le.trans h

lemma Traffic.merge (tr : k.Traffic) : Merge c (jointDesk c) where
  carry i := tr.inlet (item c i).ready (rig_ready c) (rig_zero_inlet c i)
  H f := (k.desk_H _ f).trans (ent_eq c f).symm
  joint z := joint_Q c z
  liquid := joint_liquid c

lemma Traffic.image (tr : k.Traffic) (hx : x.Ready) (f : α → β) :
    ∃ y, Image (k.desk hx) f y := by
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  let r := hx.flight s good_zero
  refine ⟨k.desk r,
    (tr.flight hx s good_zero).comp Subtype.val,
    (k.dom_of_extension hx r (hx.flight_ext s good_zero)).comp Subtype.val,
    ?_,?_⟩
  · rw [desk_e,desk_H]
    exact (hx.flight_result s good_zero).2.trans (XReel.H_range f)
  · rw [desk_ht,desk_ht]; exact hx.short_ht s

lemma Traffic.kernel (tr : k.Traffic) (hx : x.Ready) (f : α → β) :
    Kernel (k.desk hx) f (k.desk (hx.residual f)) (hx.rate f) where
  dom := k.dom_of_extension _ _ (hx.residual_ext f)
  carry := (tr.residual hx f).1
  e := by rw [desk_e, desk_e, desk_H]; exact (hx.residual_result f).2
  trivial := by rw [desk_H]; exact hx.residual_trivial f
  vanish := (tr.residual hx f).2
  nonneg := hx.rate_nonneg f
  subgradient d hd t := by
    rw [desk_H, desk_cold, desk_cold,map_add,manifest_exactX,add_comm _ (sendX d f)]
    exact le_sub_iff_add_le'.mp (hx.residual_bound _ f (good_manifestX _ _ _) hd)
  budget t d hd a := by
    rw [desk_liquid, desk_liquid, desk_rebate,desk_H]
    simp only [map_add,manifest_exactX]
    exact hx.kernel_rebate f (fun _ => good_manifestX _ _ _) d hd _ _ a.ok

section Copies
variable (k : XKit C)
variable {n : ℕ}

abbrev replicas (hx : x.Ready) (n : ℕ) : Ctx k.flow :=
  .ofFamily (fun _ : Fin n => (k.desk hx).bundle)

lemma copies_iso (hx : x.Ready) (n : ℕ) :
    (rig (k.replicas hx n) 0).Iso (x.copies n) (.refl _) (.refl _) :=
  rig_zero_iso _

lemma copies_joint (hx : x.Ready) (z : Ctx k.flow) (g : (Fin n → α) × z.Ω → β) :
    ((k.replicas hx n).prod z).ent g = ((x.copies n).prod (rig z 0)).H g := by
  rw [ent_prod]
  exact ((k.copies_iso hx n).prod (.refl _)).H ((hx.copies n).roll.prod (rig_ready z).roll) g

variable {A : Type} [Finite Ω'] [Nonempty Ω'] {y : XReel C Ω' β}
variable (hx : x.Ready) {f : α → A} (hf : Function.Surjective f)
  (hy : y.Ready)
  {T : XCfg S K ((Fin n → α) × β)} (hT : T.Good)

lemma output_dom :
    (k.desk (hx.output_ready hf hy hT)).ctx.Dom id (k.replicas hx n)
      (XReel.batch n f) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a,rfl⟩; exact XReel.batch_onto hf a
  · intro z B g
    rw [desk_joint,copies_joint]
    exact hx.output_dom hf hy hT (rig_ready z) (fun p => g p.1 p.2)

lemma output_carry (tr : k.Traffic) (i : Fin n) :
    (k.desk hx).Carries f (k.desk (hx.output_ready hf hy hT)) (proj i) := by
  have p : x.Inlet ((x.copies n).prod y) (proj i ∘ Prod.fst) :=
    (XReel.inlet_pi i).trans XReel.inlet_left
  have s := (hx.copies n).prod hy
  exact ((tr.inlet hx s p).comp f).trans
    ((tr.flight s (hy.senders_onto hf) hT).comp (proj i))

end Copies

lemma Traffic.block (tr : k.Traffic) (hx : x.Ready) (f : α → β) (ε : ℝ) (hε : 0 < ε) :
    Nonempty (Block (k.desk hx) f (hx.rate f) ε) := by
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  obtain ⟨n,z,T,hT,hn,h⟩ := hx.factory s ε hε
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨{
    I := Fin n
    y := k.desk (hx.output_ready s z.st.ready hT)
    carry := fun i => (k.output_carry hx s z.st.ready hT tr i).comp Subtype.val
    dom := k.output_dom hx s z.st.ready hT
    e := ?_
    ht := ?_ }⟩
  · rw [desk_e,desk_H,Fintype.card_fin,hx.output_e s z.st.ready hT,XReel.H_range]
  · rw [desk_ht,Fintype.card_fin,← hx.rate_range]
    exact h

theorem Traffic.grading (tr : k.Traffic) : Grading k.setup where
  laws := k.flow_laws
  fresh _ _ _ := k.fresh_desk
  liquid a := ticket_mono a
  merge c := ⟨jointDesk c, tr.merge c⟩
  image d f := tr.image (st d).ready f
  reveal d f := ⟨_,_,tr.kernel (st d).ready f,tr.block (st d).ready f⟩

end XKit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
