module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Band
public import OAI.NumberTheory.RankCircuits.Virtual.Logic
public import OAI.NumberTheory.RankCircuits.Virtual.Recover

@[expose] public section
noncomputable section

/-! ## Source: RC Virtual.Multiply -/

/-!
# Finishing the action laws
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open scoped Pointwise

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : XWorld S v α}
  {z w : Sig S L α}

namespace XWorld

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

lemma band_mul (hU : IsCell U) (hV : IsCell V) {D} (h : U + V ⊆ D) {a b : W.A x}
    (ha : a ∈ W.band x F U) (hb : b ∈ W.band x F V) :
    a*b ∈ W.band x F D := by
  rcases U.eq_empty_or_nonempty with rfl|nu
  · rw [band_empty ha,zero_mul]; exact Submodule.zero_mem _
  rcases V.eq_empty_or_nonempty with rfl|nv
  · rw [band_empty hb,mul_zero]; exact Submodule.zero_mem _
  intro s hs
  have thresholds (f : ↥s) := split_threshold hU.isOpen hV.isOpen nu nv f.val.ne f.val.b
    (fun _ hk => hs (h hk) _ f.property)
  choose c hc hd using thresholds
  let s₁ := s.attach.image fun f => fence f.val (c f)
  let s₂ := s.attach.image fun f => fence f.val (f.val.b - c f)

  obtain ⟨z,hz,rfl,gz⟩ := ha s₁ (by
    intro k hk f hf
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf; exact hc g hk)
  obtain ⟨w,hw,rfl,gw⟩ := hb s₂ (by
    intro k hk f hf
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf; exact hd g hk)
  refine ⟨z*w,hz.mul hw,hz.val_mul hw,?_⟩
  intro f hf
  refine steep_mul (a := c ⟨f,hf⟩) (b := f.b - c ⟨f,hf⟩)
    (gz _ ?_) (gw _ ?_) (by cash)
  all_goals exact Finset.mem_image.mpr ⟨⟨f,hf⟩,by simp,rfl⟩

variable {G : Frame S}

lemma Steep.cross {g : Fence G} (h : W.Steep z x f)
    (he : F.site f.u = G.site g.u) (hb : f.b = g.b) : W.Steep z x g := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,h.weaken (Eventually.of_forall fun n => ⟨?_,?_⟩)⟩
  · change G.site (g.loc x n) = F.site (f.loc x n)
    rw [Fence.loc_site,Fence.loc_site,he]
  · change a-n*g.b ≤ a-n*f.b
    rw [hb]

lemma band_cross {D} (h : Tandem false F G U D) :
    W.band x F U ≤ W.band x G D := by
  suffices ∃ s t, Path U s ∧ Path D t ∧ ∀ z, W.Keeps z x s → W.Keeps z x t by
    obtain ⟨s,t,p,q,k⟩ := this
    intro a ha
    obtain ⟨z,hz,rfl,g⟩ := band_rep ha p
    exact (k z g).band q hz
  induction h with
  | univ => exact ⟨_,_,.start,.start,fun z _ => W.keeps_empty z x⟩
  | @cut _ _ _ u w b h g e _ ih =>
    obtain ⟨s,t,p,q,k⟩ := ih
    refine ⟨_,_,p.cut ⟨u,b,h.dir⟩ h,q.cut ⟨w,b,g.dir⟩ g,fun z hz => ?_⟩
    obtain ⟨sz,kz⟩ := keeps_insert.mp hz
    exact (k z kz).insert (sz.cross e rfl)

lemma band_one (h : 0 ∈ U) : (1 : W.A x) ∈ W.band x F U := by
  intro s hs
  refine ⟨1,W.eval_one x,W.val_one x,fun f hf => ?_⟩
  simpa using W.steep_scalar x 1 ((f.zero_mem.mp (hs h _ hf)).le)

lemma e_fixed (h : IsCell U) {a} : W.e x F U a = a ↔ a ∈ W.band x F U :=
  ⟨fun ha => ha ▸ (W.grains x F).supported h a, (W.grains x F).fixes h⟩

def action (W : XWorld S v α) (x) : Action S L (W.A x) where
  e := W.e x
  univ F := (W.grains x F).e_all
  empty F := (W.grains x F).e_empty
  cut F _ _ _ h := (W.grains x F).e_cut h
  inter F _ _ h g := (W.grains x F).e_inter h g
  one _ _ h g := (e_fixed h).mpr (band_one g)
  one_zero F _ h g := (W.grains x F).kills_away (fun _ => band_one) h g
  mul _ _ _ _ h g i j _ _ ha hb :=
    (e_fixed i).mpr (band_mul h g j ((e_fixed h).mp ha) ((e_fixed g).mp hb))
  cross h _ ha := (e_fixed h.symm.cell).mpr (band_cross h ((e_fixed h.cell).mp ha))

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Execute -/

namespace OAI.NumberTheory.RankCircuits.Virtual.XWorld
export OAI.NumberTheory.RankCircuits.Virtual.World (trail trail_mem trail_insert)
end OAI.NumberTheory.RankCircuits.Virtual.XWorld

/-!
# Executing projections; transporting among horizontal centers
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : XWorld S v α}
  {z w : Sig S L α}

namespace XWorld

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

variable {T : Lines F} {h a : ℝ}

lemma trail_keeps (g : W.Tapped F z (trail T x h s)) :
    W.Keeps z x s :=
  fun _ hf => ⟨_,g _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))⟩

/-- Result w of projecting z by path s. -/
structure Run (W : XWorld S v α) (T : Lines F) (x h : ℝ) (z : Sig S L α)
    (U : Set F.M) (s : Gates F) (w : Sig S L α) : Prop where
  trail_ok : W.Tapped F w (trail T x h s)
  val {y a : ℝ} : axis F y a ∈ T → W.val y w = W.e y F U (W.val y z)

lemma Run.keeps (r : W.Run T x h z U s w) : W.Keeps w x s := trail_keeps r.trail_ok

lemma Run.tapped (r : W.Run T x h z U s w) : W.Tapped F w T :=
  fun _ hp => r.trail_ok _ (trail_mem hp)

lemma start_run (x h) (g : W.Tapped F z T) :
    W.Run T x h z univ ∅ z :=
  ⟨by simpa [trail],fun _ => ((W.grains _ _).e_all _).symm⟩

lemma Run.cut (r : W.Run T x h z U s w) (p : Path U s)
    (ok : IsCut U f.u f.b) {l r'}
    (b : W.Branch (trail T x h s) x h f w l r') :
    W.Run T x h z (U ∩ f.side) (insert f s) l := by
  refine ⟨?_,fun {y a} hy => ?_⟩
  · rw [trail_insert]; exact b.left.insert b.left_line
  · exact ((W.grains y F).left ok
      (((trail_keeps b.left).insert b.left_steep).band (p.cut f ok)
        (b.left.on_axis (trail_mem hy)).eval)
      (((trail_keeps b.right).insert b.right_steep).band (p.cut f.flip ok.flip)
        (b.right.on_axis (trail_mem hy)).eval)
      ((b.add (trail_mem hy)).trans (r.val hy))).symm

/-- Execution jointly at all indicated centers, preserving input lines. -/
lemma execute (p : Path U s) (ax : axis F x h ∈ T) (g : W.Tapped F z T) :
    ∃ w, W.Run T x h z U s w := by
  induction p with
  | start => exact ⟨_,start_run x h g⟩
  | cut p f ok ih =>
    obtain ⟨w,r⟩ := ih
    obtain ⟨l,r',b⟩ := split r.trail_ok (trail_mem ax) f
    exact ⟨_,r.cut p ok b⟩

lemma contraction (W : XWorld S v α) (x) (F : Frame S) {U}
    (hU : IsCell U) (a) : ‖W.e x F U a‖ ≤ ‖a‖ := by
  obtain ⟨z,hz,rfl⟩ := W.exists_eval x a
  refine exp_test (norm_nonneg _) fun b hb => ?_
  obtain ⟨s,p⟩ := path hU
  have ax := Finset.mem_singleton_self (axis F x b)
  obtain ⟨w,r⟩ := execute (W := W) (z := z) p ax
    (tapped_singleton.mpr (by rw [plot_axis]; exact hz.tap hb))
  rw [← r.val ax]
  exact (r.tapped.on_axis ax).norm_le

def room (W : XWorld S v α) (x) : Room S L (W.A x) where
  act := W.action x
  contraction := W.contraction x
  unit := W.norm_unit x
  power := W.power x
  ultra := W.ultra x

lemma Tap.lower_bound (hU : IsCell U) (hz : W.Eval x z)
    {u : F.M} (tap : W.Tap z (rod (F.site u) a))
    (d : ℝ) (hd : ∀ k ∈ U, d+x*k.fst ≤ a+⟪u,k⟫) :
    ‖W.e x F U (W.val x z)‖ ≤ exp (-d) := by
  obtain ⟨b,hb⟩ := hz
  obtain ⟨s,p⟩ := path hU
  have g : W.Tapped F z {rod u a} := tapped_singleton.mpr tap
  have ax := Finset.mem_insert_self (axis F x b) ({rod u a} : Lines F)
  obtain ⟨w,r⟩ := execute p ax (g.with_axis hb)

  rw [← r.val ax]
  have tw : W.Tap w (rod (F.site u) a) := r.tapped (rod u a) (by simp)
  rw [← p.eq] at hd
  exact r.keeps.guard.transport (r.tapped.on_axis ax).eval (by rw [p.eq]; exact p.dichotomy)
    tw.weak d hd

/-- Project jointly at two centers; still represented by a common signal. -/
lemma joint (p : Path U s) (hx : W.Eval x z) (hy : W.Eval y z) :
    ∃ w, W.Keeps w x s ∧
      W.Eval x w ∧ W.val x w = W.e x F U (W.val x z) ∧
      W.Eval y w ∧ W.val y w = W.e y F U (W.val y z) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hy⟩ := hy
  have g : W.Tapped F z {axis F y b} := tapped_singleton.mpr (by rwa [plot_axis])
  let T := ({axis F x a, axis F y b} : Lines F)
  have ax : axis F x a ∈ T := by simp [T]
  have ay : axis F y b ∈ T := by simp [T]
  obtain ⟨w,r⟩ := execute p ax (g.with_axis hx)
  exact ⟨w,r.keeps,(r.tapped.on_axis ax).eval,r.val ax,(r.tapped.on_axis ay).eval,r.val ay⟩

/-- Valuation transport across horizontal centers. -/
lemma transport_bound (hx : W.Eval x z) (hy : W.Eval y z) (hU : IsCell U)
    {a} (ha : ‖W.e x F U (W.val x z)‖ ≤ exp (-a))
    {b} (hb : ∀ k ∈ U, b+(y-x)*k.fst ≤ a) :
    ‖W.e y F U (W.val y z)‖ ≤ exp (-b) := by
  obtain ⟨s,p⟩ := path hU
  obtain ⟨w,g,ex,hx,ey,hy⟩ := joint p hx hy
  rw [← hx] at ha; rw [← hy]
  have h := ex.weak ha
  rw [← site_core F] at h
  refine g.guard.transport ey (by rw [p.eq]; exact p.dichotomy) h b ?_
  rw [p.eq]
  intro k hk
  rw [real_inner_smul_left,Frame.inner_H]
  cash [hb k hk]

lemma transport (hx : W.Eval x z) (hy : W.Eval y z) (hU : IsCell U)
    {d} (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    ‖W.e y F U (W.val y z)‖ ≤ exp d * ‖W.e x F U (W.val x z)‖ := by
  refine exp_close (P := fun r => _ ≤ exp d * r) (norm_nonneg _)
    (isClosed_le continuous_const (continuous_const.mul continuous_id')) fun a ha => ?_
  rw [← Real.exp_add,show d + -a = -(a-d) by ring]
  exact transport_bound hx hy hU ha.le (fun k hk => by cash [hd k hk])

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Recover -/

namespace OAI.NumberTheory.RankCircuits.Virtual.XWorld
export OAI.NumberTheory.RankCircuits.Virtual.World (across)
end OAI.NumberTheory.RankCircuits.Virtual.XWorld

/-!
# Horizontal recovery
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : XWorld S v α}
  {z w : Sig S L α}

namespace XWorld

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

lemma recover (hx : W.Eval x z) (hy : W.Eval y z)
    (h : F.Window U) {b : ℝ}
    (known : ∀ V, IsCell V → V ⊆ U → ∀ t : ℝ, (∀ k ∈ V, t ≤ b+(y-x)*k.fst) →
      ‖W.e x F V (W.val x z)‖ ≤ exp (-t)) :
    ‖W.e y F U (W.val y z)‖ ≤ exp (-b) := by
  refine le_exp_slack fun ε he => ?_
  obtain ⟨i,hi⟩ := h.bounded
  obtain ⟨T,m⟩ := mesh F i (by cash : 0 < (ε/2)/(|y-x|+1))
  let := W.ultra y
  refine m.use (glue (W.action y) F (W.val y z) _) h.cell hi ?_
  intro j hj V hV vu vj
  have osc (k) (hk : k ∈ V) : |(y-x)*(k.fst - j.a)| ≤ ε/2 := by
    cash [(m.tiny j hj).2.2,(vj hk).1,(vj hk).2]
  exact transport_bound hx hy hV
    (known V hV vu (b+(y-x)*j.a-ε/2) (fun k hk => by cash [osc k hk]))
    (fun k hk => by cash [osc k hk])

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Value -/

/-!
# Word profile of a physical seed
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : XWorld S v α}
  {z w : Sig S L α}

namespace XWorld

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

variable (W)

lemma tap_leaf {f : α → L} {q} (h : W.c.Holds q f) {a}
    (g : ∀ i, ‖f i‖ ≤ exp (-a)) : W.Tap (ofFun f) (rod q a) :=
  tap_held (Eventually.of_forall fun _ => ⟨h,g⟩)

lemma eval_leaf {f : α → L} (h : W.c.Holds (S.core x) f) : W.Eval x (ofFun f) :=
  let ⟨c,_,b⟩ := leaf_bound f
  let ⟨a,g⟩ := exp_bound c
  ⟨a,W.tap_leaf h (fun i => (b i).trans g)⟩

omit [Finite α] in
lemma selector (x) : ∃ r : α → α, W.c.Holds (S.core x) r ∧
    ∀ f : α → L, W.c.Holds (S.core x) f → f ∘ r = f := by
  let view (i) (f : {f : α → L // W.c.Holds (S.core x) f}) := f.1 i
  let r := (Function.invFun view) ∘ view
  have held : W.c.Holds (S.core x) view := fun _ _ h => funext fun f => f.2 h
  exact ⟨r,held.comp _,fun f hf => funext fun i => congrFun
    (Function.invFun_eq (f := view) (b := view i) ⟨_,rfl⟩) ⟨f,hf⟩⟩

def pick (x) := (W.selector x).choose

omit [Finite α] in
lemma holds_pick (x) : W.c.Holds (S.core x) (W.pick x) := (W.selector x).choose_spec.1

def picked (x) : (α → L) →ₐ[L] (W.yard x).Part :=
  ((IsScalarTower.toAlgHom L (α → L) (Sig S L α)).comp
    (AlgHom.pi fun i => Pi.evalAlgHom L (fun _ => L) (W.pick x i))).codRestrict
      (W.yard x).bounded (fun f => W.eval_leaf (f := f ∘ W.pick x) ((W.holds_pick x).comp f))

def leaf (x) : (α → L) →ₐ[L] W.A x := (W.point x).comp (W.picked x)

lemma leaf_eq (x) (f) : W.leaf x f = W.val x (ofFun (f ∘ W.pick x)) :=
  (W.eval_leaf (f := f ∘ W.pick x) ((W.holds_pick x).comp f)).val.symm

lemma norm_leaf (x) (f) (c) (hc : 0 ≤ c) (g : ∀ i, ‖f i‖ ≤ c) : ‖W.leaf x f‖ ≤ c := by
  rw [leaf_eq]
  exact exp_test hc fun _ ha =>
    (W.tap_leaf ((W.holds_pick x).comp f) (fun _ => (g _).trans ha.le)).norm_le

/-- Value of a word. -/
def value (x) := (W.room x).eval (W.leaf x)

/-- The profile. -/
def profile (x) (u) := ‖W.value x u‖

lemma realistic (x) : Realizable.{1} (W.profile x) :=
  realize_lift ((W.room x).realizes _ (W.norm_leaf x))

lemma value_leaf {f : α → L} (h : W.c.Holds (S.core x) f) :
    W.value x (.leaf f) = W.val x (ofFun f) := by
  have hr : f ∘ W.pick x = f := (W.selector x).choose_spec.2 _ h
  rw [value,Room.eval,leaf_eq,hr]

lemma value_add (x) (u v) :
    W.value x (.add u v) = W.value x u + W.value x v := by simp [value,Room.eval]

lemma value_mul (x) (u v) :
    W.value x (.mul u v) = W.value x u * W.value x v := by simp [value,Room.eval]

lemma value_cut (x) (h : IsCell U) (u) :
    W.value x (.cut F U h u) = W.e x F U (W.value x u) := by rw [value,Room.eval]; rfl

lemma joint_value {u : Word S L α} (hx : u.All (W.c.Holds (S.core x)))
    (hy : u.All (W.c.Holds (S.core y))) :
    ∃ z, W.Eval x z ∧ W.val x z = W.value x u ∧ W.Eval y z ∧ W.val y z = W.value y u := by
  induction u with
  | leaf => exact ⟨_, W.eval_leaf hx, (W.value_leaf hx).symm,
      W.eval_leaf hy, (W.value_leaf hy).symm⟩
  | add _ _ ih jh =>
    obtain ⟨z,hz,eqz,hz',eqz'⟩ := ih hx.1 hy.1
    obtain ⟨w,hw,eqw,hw',eqw'⟩ := jh hx.2 hy.2
    rw [value_add,value_add,← eqz,← eqw,← eqz',← eqw']
    exact ⟨_,hz.add hw,hz.val_add hw,hz'.add hw',hz'.val_add hw'⟩
  | mul _ _ ih jh =>
    obtain ⟨z,hz,eqz,hz',eqz'⟩ := ih hx.1 hy.1
    obtain ⟨w,hw,eqw,hw',eqw'⟩ := jh hx.2 hy.2
    rw [value_mul,value_mul,← eqz,← eqw,← eqz',← eqw']
    exact ⟨_,hz.mul hw,hz.val_mul hw,hz'.mul hw',hz'.val_mul hw'⟩
  | cut F U h _ ih =>
    obtain ⟨z,hz,eq,hz',eq'⟩ := ih hx hy
    obtain ⟨s,p⟩ := path h
    obtain ⟨w,_,g⟩ := joint p hz hz'
    rw [value_cut,value_cut,← eq,← eq']
    exact ⟨w,g⟩

lemma profile_transport {u : Word S L α} (hx : u.All (W.c.Holds (S.core x)))
    (hy : u.All (W.c.Holds (S.core y))) (h : IsCell U)
    (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    W.profile y (u.cut F U h) ≤ exp d * W.profile x (u.cut F U h) := by
  obtain ⟨z,hz,eq,hz',eq'⟩ := W.joint_value hx hy
  rw [profile,profile,value_cut,value_cut,← eq,← eq']
  exact transport hz hz' h hd

lemma profile_wall (x) (u : F.M) (g : α → L)
    (hx : W.c.Holds (S.core x) g) (hu : W.c.Holds (Scene.shift x (F.site u)) g)
    (hg : ∀ i, ‖g i‖ ≤ 1) (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪u,k⟫) :
    W.profile x ((Word.leaf g).cut F U h) ≤ exp (-b) := by
  rw [profile,value_cut,value_leaf W hx]
  have hu' : W.c.Holds (F.site (u+x•F.H)) g := by rw [Frame.site,Frame.H,F.apt.site_shift]; exact hu
  refine (W.tap_leaf (a := 0) hu' (by simpa)).lower_bound h (W.eval_leaf hx) b ?_
  intro k hk
  rw [inner_add_left, real_inner_smul_left,Frame.inner_H]
  cash [hb k hk]

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual
