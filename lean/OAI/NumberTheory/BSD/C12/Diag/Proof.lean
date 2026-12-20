module

public import OAI.NumberTheory.BSD.C12.Diag.Spec
import OAI.NumberTheory.BSD.C03.Transport.RecoverTensor
import OAI.NumberTheory.BSD.C03.Transport.UI
import OAI.NumberTheory.BSD.C08.Recover.Tensor
import OAI.NumberTheory.BSD.Cat.Ultra.Corr
import OAI.NumberTheory.BSD.C12.Diag.Subquot
import OAI.NumberTheory.BSD.C08.Ext.SyncPose
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.Prob.Degree.Ops
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Dirac
import OAI.NumberTheory.BSD.Prob.Law.Weak
import OAI.NumberTheory.BSD.C03.Transport.Recover
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore

/-!
# Diagram API proof

Operations and scaling of witnessed cuts. Recovery at every rotation
from recovery at one, given generic coincidence. Closure via diagonal.

Graph recovery for good arrows. Joint degree equality case for push-pull.
Tensor laws. Neutral spectator.
-/

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open Filter Topology

namespace OAI.NumberTheory.BSD.Deck.Screen.Rep.Recovery

open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y : s.B.G.Obj} {r : s.Rep f X} {t : s.Rep f Y} {b : I → ℝ}
variable {U : X.Cut} {V : Y.Cut} {c d : r.Cuts}

private theorem top (r : s.Rep f X) : r.Witnesses ⊤ (fun _ _ => ⊤) :=
  ⟨r.sync.pre_top, fun z => (r.link z).recover_top⟩

private theorem bot (r : s.Rep f X) : r.Witnesses ⊥ (fun _ _ => ⊥) :=
  ⟨r.sync.pre_bot, fun z => (r.link z).recover_bot⟩

private theorem prod {e : t.Cuts} (hc : r.Witnesses U c) (he : t.Witnesses V e) :
    (r.prod t).Witnesses (U.prod V) (fun i z => (c i z).prod (e i z)) :=
  ⟨hc.sync.prod he.sync, fun z => (hc.recovers z).prod (he.recovers z)⟩

private theorem pi {α : Type} [Finite α] {X : α → s.B.G.Obj} {r : ∀ j, s.Rep f (X j)}
    {U : ∀ j, (X j).Cut} {c : ∀ j, (r j).Cuts}
    (h : ∀ j, (r j).Witnesses (U j) (c j)) :
    (Rep.pi r).Witnesses (Cut.pi U) (fun i z => Cut.pi fun j => c j i z) :=
  ⟨.pi (fun j => (h j).sync), fun z => .pi (fun j => (h j).recovers z)⟩

/-! ## Scaling -/

private theorem good (hr : r.Valid b)
    (hc : D.SyncPre s.rate f r.pose c)
    (h : ∀ i, (r.val i 1).Good (c i 1)) (i : I) (z : f.Param G) :
    (r.val i z).Good (c i z) := by
  cases f with
  | hor => exact h i
  | ver =>
    rw [← Bundle.form_good, hr.shift rfl, D.v.good_shift, Bundle.form_good]
    exact hc.good i z

private theorem degree (hr : r.Valid b) (h : f = .ver) (i : I) (z : f.Param G) :
    (r.val i z).D = (r.base i z).bundle.D.shift (D.v.n * (b i * (f.label z).freq)) := by
  symm
  apply Degree.ext
  · intro X
    change (r.base i z).bundle.Good X ↔ (r.val i z).Good X
    rw [← Bundle.form_good, ← Bundle.form_good, hr.shift h, D.v.good_shift]
  · intro X hX
    change (r.base i z).bundle.D.reg X at hX
    rw [Degree.d_shift _ hX, Bundle.d_D, Bundle.d_D, ← Bundle.form_price,
      ← Bundle.form_price, hr.shift h, D.v.price_shift _ _ ((Bundle.form_good ..).mpr hX)]

private theorem between (hr : r.Valid b)
    (hc : D.SyncPre s.rate f r.pose c) (hd : D.SyncPre s.rate f r.pose d)
    (i : I) (hle : ∀ z, c i z ≤ d i z) (z : f.Param G) :
    (r.val i z).D.lawBetween (c i z) (d i z) =
      ((r.val i 1).D.lawBetween (c i 1) (d i 1)).scale (f.label z).freq := by
  by_cases h : f = .ver
  · have e (w : f.Param G) := (r.base i w).bundle.closed_D.lawBetween_shift
      (hc.good i w) (hle w) (hd.good i w)
    rw [degree hr h i z, degree hr h i 1, e, e, Law.scale_shift,
      hc.lawBetween_eq hd i z (hle 1), f.label_one, Z.freq_one, mul_one,
      ← mul_assoc, mul_comm (D.v.n * _)]
  · cases f with
    | hor =>
      have : z = 1 := rfl
      rw [this, Facet.label_one, Z.freq_one]
      apply Law.ext_call
      exact fun _ => by rw [Law.call_scale _ zero_lt_one, div_one, one_mul]
    | ver => exact (h rfl).elim

private theorem freq (s : D.Screen I) (z : f.Zs I G) :
    Tendsto (fun i => (f.label (z i)).freq) (s.u : Filter I) (𝓝 (z.lim s.u).freq) :=
  (Z.continuous_freq.tendsto _).comp (z.tendsto _)

private theorem law (hr : r.Valid b) (z : f.Zs I G) :
    (r.bundle z).law = (r.bundle 1).law.scale (z.lim s.u).freq :=
  tendsto_nhds_unique (r.link z).tendsto_law
    (((r.link 1).tendsto_law.law_scale (freq s z)).congr fun i =>
      (between hr r.sync.pre_bot r.sync.pre_top i (fun _ => bot_le) (z i)).symm)

private theorem sub_law (hr : r.Valid b) (hc : D.SyncPre s.rate f r.pose c)
    (i : I) (z : f.Param G) (h₁ hz) :
    ((r.val i z).sub (c i z) hz).law =
      ((r.val i 1).sub (c i 1) h₁).law.scale (f.label z).freq := by
  rw [Bundle.law_sub, Bundle.law_sub]
  exact between hr r.sync.pre_bot hc i (fun _ => bot_le) z

private theorem quot_law (hr : r.Valid b) (hc : D.SyncPre s.rate f r.pose c)
    (i : I) (z : f.Param G) (h₁ hz) :
    ((r.val i z).quot (c i z) hz).law =
      ((r.val i 1).quot (c i 1) h₁).law.scale (f.label z).freq := by
  rw [Bundle.law_quot, Bundle.law_quot]
  exact between hr hc r.sync.pre_top i (fun _ => le_top) z

private theorem price (h : r.Witness U) (hr : r.Valid b) (z : f.Zs I G) :
    (r.bundle z).price U = (z.lim s.u).freq * (r.bundle 1).price U := by
  obtain ⟨c,h⟩ := h
  apply tendsto_nhds_unique (h.recovers z).tendsto
  apply ((freq s z).mul (h.recovers 1).tendsto).congr
  intro i
  have e := congrArg Law.mean
    (sub_law hr h.sync i (z i) (h.good i 1) (h.good i (z i)))
  rw [Law.mean_scale, Bundle.mean_law, Bundle.mean_law,
    Bundle.mass_sub, Bundle.mass_sub] at e
  exact e.symm

private theorem ui {B C : I → D.A.Bundle} (z : f.Zs I G)
    (h : UI s.u B) (e : ∀ i, (C i).law = (B i).law.scale (f.label (z i)).freq) :
    UI s.u C := by
  unfold UI
  rw [funext e]
  exact Law.UI.scale h (freq s z)

/-- Recovery everywhere from one parameter. -/
private theorem witnesses_of_one (hr : r.Valid b)
    (sync : D.SyncPre s.rate f r.pose c)
    (rel : ∀ z, (r.link z).fiber.relCut (fun i => c i (z i)) U)
    (recovers : (r.link 1).Recover (fun i => c i 1) U) :
    r.Witnesses U c := by
  refine ⟨sync, fun z => (r.link z).recover_rel_iff.mpr ⟨?_, rel z⟩⟩
  apply ((r.link z).recover_iff _ (fun i => good hr sync recovers.all i (z i))).mpr
  exact ⟨ui z recovers.ui_sub (fun i => sub_law hr sync i (z i) _ _),
    ui z recovers.ui_quot (fun i => quot_law hr sync i (z i) _ _)⟩

/-! ## Closure -/

/-- A diagonal of synchronized sequences selected slowly enough
to keep convergence in some auxiliary metric space. -/
private theorem diagonal {M : Type} [MetricSpace M] {w : ℕ → I → M} {x : ℕ → M} {y : M}
    {e : ℕ → r.Cuts} (h : ∀ n, D.SyncPre s.rate f r.pose (e n))
    (hw : ∀ n, Tendsto (w n) s.u (𝓝 (x n))) (hx : Tendsto x atTop (𝓝 y)) :
    ∃ d : I → ℕ, D.SyncPre s.rate f r.pose (fun i => e (d i) i) ∧
      Tendsto (fun i => w (d i) i) s.u (𝓝 y) := by
  choose t err hclear htiny hdist using fun n => (h n).bare
  have hnear (n : ℕ) : ∀ᶠ i in (s.u : Filter I), dist (x n) (w n i) ≤ 1 / (n + 1 : ℝ) := by
    have g := (tendsto_const_nhds (x := x n)).dist (hw n)
    rw [dist_self] at g
    exact g.eventually (ge_mem_nhds (by positivity))
  obtain ⟨d, hd, hd', hd''⟩ := s.rate.diagonal hnear htiny
  refine ⟨d, {
    code i := (h (d i)).code i
    tr i := (h (d i)).tr i
    clear hf i := (h (d i)).clear hf i
    bound := (h 0).bound
    bare := ⟨fun i => t (d i) i, _, fun i => hclear (d i) i, hd'', fun i => hdist (d i) i⟩
  }, ?_⟩
  apply (hx.comp hd).congr_dist
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hd'
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd)

private theorem rel_dist {z : f.Zs I G} {V : X.Cut}
    {c d : ∀ i, (r.val i (z i)).Cut}
    (h : (r.link z).fiber.relCut c U) (k : (r.link z).fiber.relCut d V) :
    Tendsto (fun i => dist (c i) (d i)) s.u (𝓝 (dist U V)) :=
  s.tr.limit.tendsto_d1_one h k

/-- If a synchronized family targets the right cut at one and
this cut is a limit of witnessed cuts, it targets it everywhere. -/
private theorem rel_all {u : ℕ → X.Cut} (h : ∀ n, r.Witness (u n))
    (hu : Tendsto u atTop (𝓝 U))
    (sync : D.SyncPre s.rate f r.pose c)
    (rel : (r.link 1).fiber.relCut (fun i => c i 1) U) (z : f.Zs I G) :
    (r.link z).fiber.relCut (fun i => c i (z i)) U := by
  let V := (r.link z).fiber.cut (fun i => c i (z i))
  have k : (r.link z).fiber.relCut (fun i => c i (z i)) V := rfl
  have eq (n : ℕ) : dist V (u n) = dist U (u n) := by
    obtain ⟨d,hd⟩ := h n
    have a := rel_dist k (hd.rel z)
    have b := rel_dist rel (hd.rel 1)
    refine tendsto_nhds_unique (a.congr ?_) b
    exact fun i => sync.dist_eq hd.sync i (z i)
  change V = U
  rw [← dist_eq_zero, ← dist_self U]
  exact tendsto_nhds_unique ((tendsto_const_nhds.dist hu).congr eq) (tendsto_const_nhds.dist hu)

private theorem of_tendsto (hr : r.Valid b) {u : ℕ → X.Cut}
    (h : ∀ n, r.Witness (u n))
    (hu : Tendsto u atTop (𝓝 U))
    (good : (r.bundle 1).Good U)
    (hp : Tendsto (fun n => (r.bundle 1).price (u n)) atTop (𝓝 ((r.bundle 1).price U))) :
    r.Witness U := by
  choose c hc using show ∀ n, _ from h
  obtain ⟨t,ht⟩ := (r.link 1).lift_recover good
  have hw (n : ℕ) :
      Tendsto (fun i => (dist (c n i 1) (t i), (r.val i 1).price (c n i 1))) s.u
        (𝓝 (dist (u n) U, (r.bundle 1).price (u n))) :=
    (rel_dist ((hc n).rel 1) ht.rel).prodMk_nhds ((hc n).recovers 1).tendsto
  obtain ⟨d, sync, hd⟩ := diagonal (fun n => (hc n).sync) hw
    ((hu.dist tendsto_const_nhds).prodMk_nhds hp)
  have rel : (r.link 1).fiber.relCut (fun i => c (d i) i 1) U := by
    let V := (r.link 1).fiber.cut (fun i => c (d i) i 1)
    change V = U
    rw [← dist_eq_zero, ← dist_self U]
    exact tendsto_nhds_unique (rel_dist ((r.link 1).fiber.rel_cut _) ht.rel) hd.fst_nhds
  exact (witnesses_of_one hr sync (rel_all h hu sync rel)
    ⟨fun i => (hc (d i)).good i 1, rel, good, hd.snd_nhds⟩).witness

/-! ## Arrow calculus -/

variable {Z : s.B.G.Obj} {u : s.Rep f Z} {g : X ⟶ₒ Y}

private theorem good_iff : r.Good t g ↔
    ∃ (h : ∀ z, (r.bundle z).Integral (t.bundle z) g), ∃ F,
      D.SyncCorr s.rate f r.pose t.pose F ∧
      ∀ z, (r.link z).RecGraph (t.link z) (fun i => F i (z i)) (h z).lift := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := h.witness
    exact ⟨h.integral_bundle, fun i z => .ofCut (c i z), hc.sync, hc.recovers⟩
  · rintro ⟨h,F,hF,hr⟩
    exact ⟨fun z => (Bundle.form_integral ..).mpr (h z), fun i z => (F i z).cut, hF, hr⟩

private theorem add {g'} (h : r.Good t g) (h' : r.Good t g') :
    r.Good t (g + g') := by
  obtain ⟨h,F,hF,hrec⟩ := good_iff.mp h
  obtain ⟨h',F',hF',hrec'⟩ := good_iff.mp h'
  exact good_iff.mpr ⟨fun z => (h z).add (h' z), _, hF.add hF' r.sync t.sync,
    fun z => (hrec z).add (hrec' z)⟩

private theorem comp {g'} (h' : t.Good u g') (h : r.Good t g) :
    r.Good u (g'.comp g) := by
  obtain ⟨h,F,hF,hrec⟩ := good_iff.mp h
  obtain ⟨h',F',hF',hrec'⟩ := good_iff.mp h'
  exact good_iff.mpr ⟨fun z => (h' z).comp (h z), _, hF.trans hF' r.sync t.sync u.sync,
    fun z => (hrec z).trans (hrec' z)⟩

private theorem price_balance {z : f.Zs I G}
    (h : (r.bundle z).Integral (t.bundle z) g)
    (hU : (r.bundle z).Good U) (hV : (t.bundle z).Good V)
    (hb : r.Balance t g U V z) :
    (r.bundle z).price U + (t.bundle z).price V =
      (r.bundle z).price (U ⊓ g.comap V) + (t.bundle z).price (g.map U ⊔ V) := by
  have h₁ : (r.bundle z).Good (U ⊓ g.comap V) := hU.inf (hV.comap h.lift)
  have h₂ : (t.bundle z).Good (g.map U ⊔ V) := (hU.map h.lift).sup hV
  apply WithBot.coe_injective
  rw [WithBot.coe_add, WithBot.coe_add, ← hU.deg_eq, ← hV.deg_eq, ← h₁.deg_eq, ← h₂.deg_eq]
  simpa only [Balance, form, Bundle.form_deg] using hb

private theorem pushPull (hg : r.Good t g) (hU : r.Witness U) (hV : t.Witness V)
    (hb : (∀ z, r.Balance t g U V z) ∨
      (∃ a b, r.Valid a ∧ t.Valid b ∧ r.Balance t g U V 1)) :
    r.Witness (U ⊓ g.comap V) ∧ t.Witness (g.map U ⊔ V) := by
  obtain ⟨h,F,hF,hrec⟩ := good_iff.mp hg
  obtain ⟨c,hc⟩ := hU
  obtain ⟨d,hd⟩ := hV
  let pull : r.Cuts := fun i z => c i z ⊓ (F i z).comap (d i z)
  let push : t.Cuts := fun i z => (F i z).map (c i z) ⊔ d i z
  have sp := hc.sync.inf (hF.comap hd.sync r.sync t.sync)
  have sq := (hF.map hc.sync r.sync t.sync).sup hd.sync
  have recovers (z) (b : r.Balance t g U V z) :
      (r.link z).Recover (fun i => pull i (z i)) (U ⊓ g.comap V) ∧
      (t.link z).Recover (fun i => push i (z i)) (g.map U ⊔ V) :=
    (hrec z).pushPull (hc.recovers z) (hd.recovers z)
      (price_balance (h z) (hc.bundle_good z) (hd.bundle_good z) b)
  rcases hb with hb | ⟨_,_,hr,ht,hb⟩
  · exact ⟨⟨pull, sp, fun z => (recovers z (hb z)).1⟩, push, sq, fun z => (recovers z (hb z)).2⟩
  · have rel (z) : (r.link z).fiber.relCorr (t.link z).fiber (fun i => F i (z i)) g.corr :=
      (hrec z).rec.rel
    refine ⟨⟨pull, witnesses_of_one hr sp (fun z => ?_) (recovers 1 hb).1⟩,
      push, witnesses_of_one ht sq (fun z => ?_) (recovers 1 hb).2⟩
    · rw [← Hom.corr_comap]
      exact (hc.rel z).inf ((rel z).comap (hd.rel z))
    · rw [← Hom.corr_map]
      exact ((rel z).map (hc.rel z)).sup (hd.rel z)

/-! ## Tensor laws -/

private theorem tens {e : t.Cuts} (hc : r.Witnesses U c) (he : t.Witnesses V e) :
    (r.tens t).Witnesses (U ⊗ₛ V) (fun i z => c i z ⊗ₛ e i z) :=
  ⟨hc.sync.tens he.sync r.sync t.sync, fun z => (hc.recovers z).tens (he.recovers z)⟩

private theorem tens_right (h : r.Good t g) (u : s.Rep f Z) :
    (r.tens u).Good (t.tens u) (g ⊗ₕ Z.id) := by
  obtain ⟨h,F,hF,hrec⟩ := good_iff.mp h
  exact good_iff.mpr ⟨fun z => (h z).tens (.id _), _, hF.tensRight r.sync t.sync u.sync,
    fun z => (hrec z).tensRight (u.link z)⟩

private theorem tens_left (h : r.Good t g) (u : s.Rep f Z) :
    (u.tens r).Good (u.tens t) (Z.id ⊗ₕ g) := by
  obtain ⟨h,F,hF,hrec⟩ := good_iff.mp h
  exact good_iff.mpr ⟨fun z => .tens (.id _) (h z), _, hF.tensLeft r.sync t.sync u.sync,
    fun z => (hrec z).tensLeft (u.link z)⟩

private theorem tens_good {W} {v : s.Rep f W} {g'} (h : r.Good t g) (h' : u.Good v g') :
    (r.tens u).Good (t.tens v) (g ⊗ₕ g') := by
  have := comp (tens_left h' t) (tens_right h u)
  rwa [Hom.tens_comp_tens, Hom.id_comp, Hom.comp_id] at this

/-! ## Spectator -/

variable (s f) [s.Rules f] in
private theorem spec (p : ℝ) (hp : 0 < p) :
    ∃ (X : s.B.G.Obj) (m : (s.decor f 0).Mark X), X.vol = p ∧
      ∀ z, ((s.push f 0 z).map m).form.bundle.Neutral := by
  let a := D.A.scaler p hp
  have ui : UI s.u (fun _ => a.U) := UI.of_tendsto tendsto_const_nhds
  obtain ⟨x,⟨l⟩⟩ := s.tr.has ui
  have rk : x.rank = a.U.rank := tendsto_nhds_unique l.tendsto_rank tendsto_const_nhds
  have hn : x.Neutral := by
    rw [Bundle.neutral_iff_law, rk, ← Bundle.neutral_iff_law.mp a.neutral_U]
    exact tendsto_nhds_unique l.tendsto_law tendsto_const_nhds
  refine ⟨_, (s.valid_plain f l (fun _ => a.neutral_U)).mark, rk.trans a.rank_U, fun z => ?_⟩
  rw [push_form, Valid.form_rep_mark, plain_form]
  exact hn.iso x.bundleIso

/-! ## Assembly -/

private theorem rules (s : D.Screen I) (f : Facet) : s.Rules f where
  top := top
  bot := bot
  prod := prod
  pi := pi
  witnesses_of_one := witnesses_of_one
  law := law
  price := price
  of_tendsto hr _ _ h := of_tendsto hr h
  obvious := good_obvious
  comp := comp
  add := add
  pushPull hg hU hV hb := pushPull hg hU hV (.inl hb)
  pushPull_one hg hU hV hr ht hb := pushPull hg hU hV (.inr ⟨_,_,hr,ht,hb⟩)
  exists_sub := exists_sub_of_witness
  exists_quot := exists_quot_of_witness

public theorem diagramAPI : DiagramAPI where
  rules := rules
  tens_witnesses := tens
  tens_good := tens_good
  exists_spec s f :=
    have := rules s f
    spec s f

end OAI.NumberTheory.BSD.Deck.Screen.Rep.Recovery
