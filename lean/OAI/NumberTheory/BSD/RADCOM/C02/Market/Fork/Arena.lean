module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Block
public import OAI.NumberTheory.RankCircuits.Virtual.Mix
public import OAI.NumberTheory.RankCircuits.Virtual.Pool

@[expose] public section
noncomputable section

/-! ## Source: RC Virtual.Probe -/

/-!
# Probe preparations and witnesses

Changed for EllipticRank to accommodate seeded Job generalization.
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α β : Type} [Field K] {v : K →+* L} {t : Test S L α}
  {z : Sig S L α} {f : β → α}

namespace XWorld
variable [Finite α] [Nonempty α] {W : XWorld S v α}

/-- Semantics of a prepared signal. Stable when changing the
depths of the test. -/
def Output (W : XWorld S v α) (t : Test S L α) (z : Sig S L α) :=
  (∀ x, W.Eval x z) ∧
  W.val t.center z = W.e t.center t.F t.U (W.value t.center t.word) ∧
  ∃ s, Path t.U s ∧ W.Keeps z t.center s ∧ Away s

lemma Output.sub (o : W.Output t z) {V : Set t.F.M} (h : IsCell V) (sub : V ⊆ t.U) :
    W.e t.center t.F V (W.val t.center z) = W.value t.center (t.word.cut t.F V h) := by
  rw [o.2.1,e_smaller h t.window.cell sub,value_cut]

end XWorld

/-- Preparation certificate. Parametricity in the label type and in
the world is key. -/
structure XPrep (v : K →+* L) (t : Test S L α) (p : Tape S L α)
    (z : Sig S L α) : Prop where
  physical : Physical p
  owns : Own p z
  spec {β : Type} [Finite β] [Nonempty β] {f : β → α} (hf : Function.Surjective f)
    (W : XWorld S v β) (h : (t.pull f).XHeld W.c) :
    (Apart W.tape p → W.eng.cost W.c (W.tape + copy f p) = W.eng.cost W.c W.tape) ∧
    (copy f p ≤ W.tape → W.Output (t.pull f) (signalPull f z))

variable {p : Tape S L α}

lemma XPrep.retarget (P : XPrep v t p z) (h d) : XPrep v (retarget t h d) p z :=
  ⟨P.physical,P.owns,fun hf W g => P.spec hf W g⟩

lemma XPrep.copy (P : XPrep v t p z) (hf : Function.Surjective f) :
    XPrep v (t.pull f) (copy f p) (signalPull f z) := by
  refine ⟨P.physical.copy hf,P.owns.copy hf,?_⟩
  intro γ _ _ g hg W h
  rw [pull_pull] at h
  rw [pull_pull,sig_comp,copy_comp,Apart,used_copy hf]
  exact P.spec (hf.comp hg) W h

open Fence XWorld

lemma prepareX [Finite α] [Nonempty α] (v : K →+* L) (t : Test S L α)
    {D} (d : Set.Finite D) :
    ∃ p z, XPrep v t p z ∧ Disjoint D (used p) := by
  obtain ⟨i,hi⟩ := t.window.bounded
  obtain ⟨s,a⟩ := path t.window.cell
  have b := a.append (east t.F i.b) (fun k hk => (east_side _ _).mpr (hi hk).2)
  have c := b.append (west t.F i.a) (fun k hk => (west_side _ _).mpr (hi hk).1)
  let J : Job S v α := ⟨t.word,t.center,D,d,0⟩
  obtain ⟨A,-,y,o,h,r⟩ := (XBlock.first J physical_zero (by simp [J,used_zero])).compile t.word XTrial.held
  have ax := Finset.mem_singleton_self (axis t.F t.center h)
  obtain ⟨B,e,z,oz,R⟩ := XBlock.project o (fun x g =>
    tapped_singleton.mpr (by rw [plot_axis]; exact (r x g).1)) ax c
  refine ⟨_,_,⟨B.physical,oz,?_⟩,B.fresh⟩
  intro β _ _ f hf W held
  let x : XTrial J := ⟨β,f,hf,W,held⟩
  refine ⟨fun d => ?_,fun g => ?_⟩
  · simpa only [show J.seed = 0 by rfl, copy_zero,add_zero] using
      B.free x (Disjoint.mono_left sdiff_subset d)
  have g : x.Has B := g
  have run := R x g
  refine ⟨?_,?_,_,c, run.keeps,_, Finset.mem_insert_self .., neg_lt_zero.mpr i.pos⟩
  · have ev := (run.tapped.on_axis ax).eval
    obtain ⟨w,k⟩ := keeps_insert.mp run.keeps
    intro u
    rcases lt_trichotomy u t.center with h|h|h
    · exact w.left ev h
    · exact h ▸ ev
    · exact (keeps_insert.mp k).1.right ev h
  · exact (run.val ax).trans (congrArg _ (r x (g.down e)).2)

variable [Finite α] [Nonempty α] {W : XWorld S v α}

lemma XPrep.here (P : XPrep v t p z) (h : t.XHeld W.c) :
    (Apart W.tape p → W.eng.cost W.c (W.tape + p) = W.eng.cost W.c W.tape) ∧
    (p ≤ W.tape → W.Output t z) := by
  simpa only [sig_id,copy_id,pull_id] using P.spec Function.surjective_id W (by rwa [pull_id])

namespace XWorld

lemma Output.pass (o : W.Output t z) (mem : finalTape t z ≤ W.tape) :
    Pass W.profile t := by
  intro V sub h b hb
  have tap := tap_mem (Multiset.mem_of_le mem (Multiset.mem_singleton_self _))
  rw [target,← site_core t.F] at tap
  rw [profile, ← o.sub h sub]
  refine tap.lower_bound h (o.1 _) b (fun k hk => ?_)
  rw [real_inner_smul_left,t.F.inner_H]
  cash [hb k hk]

/-- Logic-to-price for one final tap. -/
lemma Output.buy (o : W.Output t z) (physical : vars z ⊆ rows S L)
    {a b} (g : Accept t a b) (near : Near W.profile t a b) :
    W.eng.cost W.c (W.tape + finalTape t z) ≤ W.eng.cost W.c W.tape + ↑(fee t.F t.U a b) := by
  obtain ⟨_,p,u,h⟩ := o.2.2
  have base : W.Weak z (S.core (t.center+t.d-b)) (t.h-a) := by
    apply (o.1 _).weak
    rw [← (e_fixed p.cell).mpr (u.band p (o.1 _))]
    refine recover (o.1 t.center) (o.1 _) t.window ?_
    intro V v sub l hl
    rw [o.sub v sub]
    exact near V sub v l fun k hk => by unfold depth; cash [hl k hk]
  obtain ⟨i,e⟩ := charge_info t.window a b
  rw [← site_core t.F] at base
  rw [← e]
  refine Can.install_tap (u.guard.improve (o.1 _) base base _ (.inl h) _ i (charge_nn g) ?_)
    physical
  rw [p.eq]
  intro k hk
  rw [charge,indicator_of_mem hk,real_inner_smul_left,t.F.inner_H,max_self]
  cash

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Implement -/

/-!
# Implementations; probe duplication
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] {v : K →+* L}
  {t : Test S L α} {z : Sig S L α} {p q : Tape S L α} {f : β → α}
  {ts us : Multiset (Test S L α)} {c : XCfg S K α}

/-- Implementation of a test multiset on disjoint slots. -/
inductive XImpl (v : K →+* L) : Multiset (Test S L α) → Tape S L α → Prop
| zero : XImpl v 0 0
| single {t : _} {p : _} {z : _} : XPrep v t p z → XImpl v {t} (p + finalTape t z)
| add {ts : _} {p : _} {us : _} {q : _} : XImpl v ts p → XImpl v us q → Apart p q → XImpl v (ts+us) (p+q)

lemma XPrep.footprint (P : XPrep v t p z) :
    used (p + finalTape t z) = used p := by
  rw [used_add,used_single,Extra.vars,union_eq_left.mpr P.owns]

lemma XImpl.physical (i : XImpl v ts p) : Physical p := by
  induction i with
  | zero => exact physical_zero
  | single P => rw [Physical,P.footprint]; exact P.physical
  | add _ _ _ h g => exact h.add g

lemma XImpl.copy (i : XImpl v ts p) (hf : Function.Surjective f) :
    XImpl v (ts.map (ATest.pull f)) (copy f p) := by
  induction i with
  | zero => rw [Multiset.map_zero,copy_zero]; exact .zero
  | single P =>
    rw [Multiset.map_singleton,copy_add,copy_single]
    exact .single (P.copy hf)
  | add _ _ d h g =>
    rw [Multiset.map_add,copy_add]
    exact .add h g (by rwa [Apart,used_copy hf,used_copy hf])

variable [Finite α] [Nonempty α] {W : XWorld S v α}

lemma implement_freshX (v : K →+* L) (ts : Multiset (Test S L α))
    {D} (d : Set.Finite D) : ∃ p, XImpl v ts p ∧ Disjoint D (used p) := by
  induction ts using Multiset.induction_on with
  | empty => exact ⟨0,.zero, by simp [used_zero]⟩
  | cons t _ ih =>
    obtain ⟨p,i,dp⟩ := ih
    obtain ⟨q,z,P,g⟩ := prepareX v t (d.union (used_fin p))
    rw [← P.footprint,disjoint_union_left] at g
    rw [← Multiset.singleton_add]
    exact ⟨_,.add (.single P) i g.2.symm, by rw [used_add,disjoint_union_right]; exact ⟨g.1,dp⟩⟩

lemma implementX (v : K →+* L) (ts : Multiset (Test S L α)) : ∃ p, XImpl v ts p := by
  obtain ⟨p,i,-⟩ := implement_freshX v ts finite_empty
  exact ⟨p,i⟩

lemma XImpl.pass (i : XImpl v ts p) (mem : t ∈ ts)
    (has : p ≤ W.tape) (held : t.XHeld W.c) : Pass W.profile t := by
  induction i with
  | zero => simp at mem
  | single P =>
    obtain rfl := Multiset.mem_singleton.mp mem
    exact ((P.here held).2 (le_self_add.trans has)).pass (le_add_self.trans has)
  | add _ _ _ l r =>
    rcases Multiset.mem_add.mp mem with a | b
    · exact l a (le_self_add.trans has)
    · exact r b (le_add_self.trans has)

lemma XImpl.theory (i : XImpl v ts p) (I : Integral v)
    (has : p ≤ W.tape) (g : XValid W.c ts) : Theory v W.c.base ts W.profile :=
  ⟨W.realistic,fun hx hy _ _ h => W.profile_transport hx hy h,
    fun x _ z f a b c _ => W.profile_wall x z f a b c,
    fun ht => i.pass ht has (g.held _ ht),
    fun hz _ hx hr => XWorld.sensor I hz hx hr⟩

lemma XPrep.buy (P : XPrep v t p z) (d : Apart W.tape p) (h : t.XHeld W.c)
    {a b} (ok : Accept t a b) (near : Near (W.after P.physical).profile t a b) :
    W.eng.cost W.c (W.tape + (p + finalTape t z)) ≤ W.eng.cost W.c W.tape + ↑(fee t.F t.U a b) := by
  rw [← add_assoc,← (P.here h).1 d]
  exact ((P.here (W:=W.after P.physical) h).2 le_add_self).buy
    (Subset.trans P.owns P.physical) ok near

lemma XImpl.mono (i : XImpl v ts p) (d : Apart W.tape p)
    (h : ∀ t ∈ ts, t.XHeld W.c) :
    W.eng.cost W.c W.tape ≤ W.eng.cost W.c (W.tape + p) := by
  induction i generalizing W with
  | zero => rw [add_zero]
  | single P =>
    rw [← add_assoc]
    exact ((P.here (h _ (by simp))).1 (apart_add.mp d).1).ge.trans (W.eng.mono_tap W.good ..)
  | add i _ g l r =>
    obtain ⟨a,b⟩ := apart_add.mp d
    rw [← add_assoc]
    exact (l a (fun _ m => h _ (Multiset.mem_add.mpr (.inl m)))).trans
      (r (W := W.after i.physical) (apart_add.mpr ⟨b.symm,g.symm⟩).symm
        (fun _ m => h _ (Multiset.mem_add.mpr (.inr m))))

lemma XImpl.dup_le (i : XImpl v ts p) (d : Apart W.tape p)
    (j : XImpl v us q) (has : q ≤ W.tape)
    (h : ∀ t ∈ ts, t.XHeld W.c ∧ t ∈ us) :
    W.eng.cost W.c (W.tape + p) ≤ W.eng.cost W.c W.tape := by
  induction i generalizing W with
  | zero => rw [add_zero]
  | @single t _ _ P =>
    obtain ⟨held,mem⟩ := h t (by simp)
    have pass := j.pass (W := W.after P.physical) mem (has.trans le_self_add) held
    simpa only [fee,mul_zero,add_zero,EReal.coe_zero] using
      P.buy (apart_add.mp d).1 held (show Accept t 0 0 by simp [Accept])
        (by unfold Near depth; simpa [Pass] using pass)
  | add i _ g l r =>
    obtain ⟨a,b⟩ := apart_add.mp d
    rw [← add_assoc]
    refine le_trans ?_ (l a has (fun _ m => h _ (Multiset.mem_add.mpr (.inl m))))
    exact r (W := W.after i.physical) (apart_add.mpr ⟨b.symm,g.symm⟩).symm
      (has.trans le_self_add) (fun _ m => h _ (Multiset.mem_add.mpr (.inr m)))

abbrev XEng (S : Scene) (v : K →+* L) := XEngine S (Row S L) v

variable (E : XEng S v)

def XImpl.site (i : XImpl v ts p) (g : XValid c ts) : XWorld S v α :=
  ⟨⟨c,g.config.good,p,i.physical⟩,E⟩

lemma XImpl.dup (i : XImpl v ts p) (j : XImpl v ts q) (g : XValid c ts) (d : Apart p q) :
    E.cost c (p+q) = E.cost c p :=
  le_antisymm (j.dup_le (W:=i.site E g) d i le_rfl fun _ m => ⟨g.held _ m,m⟩)
    (j.mono (W:=i.site E g) d g.held)

lemma XImpl.uniq_disj (i : XImpl v ts p) (j : XImpl v ts q) (g : XValid c ts) (d : Apart p q) :
    E.cost c p = E.cost c q := by
  rw [← i.dup E j g d, add_comm, j.dup E i g d.symm]

lemma XImpl.uniq (i : XImpl v ts p) (j : XImpl v ts q) (g : XValid c ts) :
    E.cost c p = E.cost c q := by
  obtain ⟨r,k,d⟩ := implement_freshX v ts ((used_fin p).union (used_fin q))
  rw [disjoint_union_left] at d
  rw [i.uniq_disj E k g d.1,j.uniq_disj E k g d.2]

end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Quote -/

/-!
# Quote of probes; boundedness
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] {v : K →+* L}
  {t : Test S L α} {z : Sig S L α} {p q : Tape S L α} {f : β → α}
  {ts us : Multiset (Test S L α)} {c : XCfg S K α}

variable [Finite α] [Nonempty α]

omit [Nonempty α] in
lemma can_payX (v : K →+* L) (c : XCfg S K α) (ts) (t : Test S L α) :
    ∃ a, Accept t a t.d ∧ Near (worst v c.base ts) t a t.d := by
  obtain ⟨i,h⟩ := t.window.bounded
  obtain ⟨M,x,n⟩ := (worst_theory v c.base ts).model t.center
  obtain ⟨u,bound⟩ := exp_bound ‖x.eval t.word‖
  refine ⟨max (t.h-u) (|t.d| *i.b), ?_, ?_⟩
  · intro k g
    cash [(h g).1,(h g).2,i.pos]
  intro V _ v r hr
  rw [← n, Model.Symbol.eval]
  rcases V.eq_empty_or_nonempty with rfl|⟨k,hk⟩
  · rw [M.act.empty,norm_zero]; exact Real.exp_nonneg _
  · exact (M.contraction _ v _).trans
      (bound.trans (Real.exp_le_exp.mpr (by cash [hr k hk] unfold [depth])))

variable (E : XEng S v)

/-- Price with spectral probes. -/
def quoteX (c : XCfg S K α) (ts : Multiset (Test S L α)) : EReal :=
  E.cost c (implementX v ts).choose

lemma XImpl.quoteX (i : XImpl v ts p) (hc : XValid c ts) :
    quoteX E c ts = E.cost c p := (implementX v ts).choose_spec.uniq E i hc

omit [Finite α] [Nonempty α] [NormedField L] in
lemma valid_testX (hc : XValid c ts) (ht : t.XHeld c) : XValid c (ts + {t}) :=
  ⟨hc.config,by simpa [or_imp,forall_and] using And.intro (fun t => hc.held t) ht⟩

lemma quote_testX (I : Integral v) (hc : XValid c ts) (ht : t.XHeld c)
    {a b} (ok : Accept t a b) (near : Near (worst v c.base ts) t a b) :
    quoteX E c (ts + {t}) ≤ quoteX E c ts + ↑(fee t.F t.U a b) := by
  obtain ⟨p,i⟩ := implementX v ts
  obtain ⟨q,z,P,d⟩ := prepareX v t (used_fin p)
  have apart : Apart p (q + finalTape t z) := by rwa [Apart,P.footprint]
  rw [(i.add (.single P) apart).quoteX E (valid_testX hc ht),i.quoteX E hc]
  apply P.buy (W:=i.site E hc) d ht ok
  have model := i.theory (W:=(i.site E hc).after P.physical) I le_self_add hc
  exact fun V sub u b h => (model.le _ _).trans (near V sub u b h)

lemma quote_lowerX (hc : XValid c ts) : E.cost c 0 ≤ quoteX E c ts := by
  obtain ⟨p,i⟩ := implementX v ts
  rw [i.quoteX E hc]
  let W : XWorld S v α := ⟨⟨c,hc.config.good,0,physical_zero⟩,E⟩
  have : E.cost c 0 ≤ E.cost c (0+p) := i.mono (W:=W) (apart_zero _).symm hc.held
  simpa using this

lemma quote_upperX (I : Integral v) (hc : XValid c ts) :
    ∃ b : ℝ, ∀ E : XEng S v, quoteX E c ts ≤ E.cost c 0 + b := by
  induction ts using Multiset.induction_on with
  | empty =>
    refine ⟨0,fun E => ?_⟩
    rw [XImpl.zero.quoteX E hc,EReal.coe_zero,add_zero]
  | cons t ts ih =>
    have ht := hc.held t (by simp)
    have g : XValid c ts := ⟨hc.config,fun r m => hc.held r (Multiset.mem_cons_of_mem m)⟩
    obtain ⟨a,ok,near⟩ := can_payX v c ts t
    obtain ⟨b,u⟩ := ih g
    refine ⟨b + fee t.F t.U a t.d, fun E => ?_⟩
    rw [← Multiset.singleton_add,add_comm _ ts,EReal.coe_add,← add_assoc]
    exact (quote_testX E I g ht ok near).trans (add_le_add (u E) le_rfl)

end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Mix -/

/-!
# Coupled implementations for interpolation
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] {v : K →+* L}
  {t : Test S L α} {z : Sig S L α} {p q : Tape S L α} {f : β → α}
  {ts us : Multiset (Test S L α)} {c : XCfg S K α}

variable [Finite α] [Nonempty α] {x : ℝ} {ws : Multiset (Test S L α)}

/-- Coordinated implementations (all with the same footprint). -/
lemma mix_implX (v : K →+* L) (h : ATest.Mix x ts us ws) {D} (d : Set.Finite D) :
    ∃ p q r, XImpl v ts p ∧ XImpl v us q ∧ XImpl v ws r ∧ Mix x p q r ∧
      Disjoint D (used p) ∧ used p = used q ∧ used p = used r := by
  induction h generalizing D with
  | refl ts =>
    obtain ⟨p,i,g⟩ := implement_freshX v ts d
    exact ⟨p,p,p,i,i,i,.refl _,g,rfl,rfl⟩
  | add _ _ l r =>
    obtain ⟨p,q,s,i,j,k,m,g,a,b⟩ := l d
    obtain ⟨p',q',s',i',j',k',m',g',a',b'⟩ := r (d.union (used_fin p))
    obtain ⟨g',dd⟩ := disjoint_union_left.mp g'
    exact ⟨_,_,_,i.add i' dd,j.add j' (by rwa [Apart,← a,← a']),k.add k' (by rwa [Apart,← b,← b']),
      m.add m',by rw [used_add, disjoint_union_right]; exact ⟨g,g'⟩,
      by rw [used_add,used_add,a,a'],by rw [used_add,used_add,b,b']⟩
  | @test F U u c w h h' e e' =>
    let t : Test S L α := ⟨F,U,u,c,w,h,e⟩
    obtain ⟨p,z,P,g⟩ := prepareX v t d
    have Q := P.retarget h' e'
    have R := P.retarget (blend x h h') (blend x e e')
    exact ⟨_,_,_,.single P,.single Q,.single R,
      .add (.refl _) (mix_final (t:=t) (a:=h) (b:=e)),by rwa [P.footprint],
      P.footprint.trans Q.footprint.symm,P.footprint.trans R.footprint.symm⟩

end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Pool -/

/-!
# Mean probe pricing
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
  {C : XCfg.Costs S K}
  {ts : Multiset (Test S (Cp p) α)} {us : Multiset (Test S (Cp p) β)}
  {c : XCfg S K α} {d : XCfg S K β}
  {t : Tape S (Cp p) α} {u : Tape S (Cp p) β}

structure XPool (C : XCfg.Costs S K) (v : FinEmb K p) where
  I : Type 1
  eng : I → XEng S v
  E : Mean I
  agree {α : Type} [Finite α] [Nonempty α] (c : XCfg S K α) (h : c.Valid) :
    ∃ f : I → ℝ, (∀ i, (eng i).cost c 0 = f i) ∧
      Mean.Bounded f ∧ C.cost (.fin ⟨p,v⟩) c = E.avg f

lemma poolX (a : XAgree C v) : Nonempty (XPool C v) := by
  let : Infinite (Row S (Cp p)) := ⟨fun _ => rows_infinite S (Cp p) (toFinite _)⟩
  obtain ⟨I,eng,E,h⟩ := a (Row S (Cp p))
  exact ⟨⟨I,eng,E,h⟩⟩

namespace XPool
variable (P : XPool C v) [Finite α] [Nonempty α]

def bill (c : XCfg S K α) (ts) (i) := (quoteX (P.eng i) c ts).toReal

def price (c : XCfg S K α) (ts) := P.E.avg (P.bill c ts)

lemma info (hc : XValid c ts) :
    Mean.Bounded (P.bill c ts) ∧ ∀ i, quoteX (P.eng i) c ts = P.bill c ts i := by
  obtain ⟨f,zero,b,-⟩ := P.agree c hc.config
  obtain ⟨r,h⟩ := quote_upperX (intV v) hc
  have lo (i) : f i ≤ quoteX (P.eng i) c ts := by rw [← zero]; exact quote_lowerX _ hc
  have hi (i) : quoteX (P.eng i) c ts ≤ ↑(f i + r) := by rw [EReal.coe_add, ← zero]; exact h _
  have eq (i) : quoteX (P.eng i) c ts = P.bill c ts i :=
    (EReal.coe_toReal ((hi i).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (lo i)).ne').symm
  refine ⟨b.sandwich (b.add (.const r)) ?_ ?_,eq⟩
  · intro i; rw [← EReal.coe_le_coe_iff, ← eq]; exact lo i
  · intro i; rw [← EReal.coe_le_coe_iff, ← eq]; exact hi i

lemma cost (j : XImpl v ts t) (hc : XValid c ts) (i) :
    (P.eng i).cost c t = P.bill c ts i :=
  (j.quoteX _ hc).symm.trans ((P.info hc).2 i)

lemma base (hc : c.Valid) : P.price c 0 = C.cost (.fin ⟨p,v⟩) c := by
  obtain ⟨f,h,-,a⟩ := P.agree c hc
  have e : P.bill c 0 = f := funext fun i =>
    EReal.coe_injective ((P.cost .zero ⟨hc,by simp⟩ i).symm.trans (h i))
  rw [price,e,a]

variable [Finite β] [Nonempty β]

lemma le_fee (hc : XValid c ts) (hd : XValid d us) {b : ℝ}
    (h : ∀ E : XEng S v, quoteX E c ts ≤ quoteX E d us + b) :
    P.price c ts ≤ P.price d us + b := by
  rw [price,price, ← P.E.const b, ← P.E.add]
  refine P.E.mono (P.info hc).1 ((P.info hd).1.add (.const b)) (fun i => ?_)
  rw [← EReal.coe_le_coe_iff,EReal.coe_add, ← (P.info hc).2, ← (P.info hd).2]
  exact h _

lemma le_tape (hc : XValid c ts) (hd : XValid d us) (j : XImpl v ts t) (k : XImpl v us u) {b : ℝ}
    (h : ∀ E : XEng S v, E.cost c t ≤ E.cost d u + b) :
    P.price c ts ≤ P.price d us + b :=
  P.le_fee hc hd fun E => by rw [j.quoteX E hc,k.quoteX E hd]; exact h E

lemma eq_tape (hc : XValid c ts) (hd : XValid d us) (j : XImpl v ts t) (k : XImpl v us u)
    (h : ∀ E : XEng S v, E.cost c t = E.cost d u) : P.price c ts = P.price d us := by
  unfold price
  apply congrArg _
  funext i
  apply EReal.coe_injective
  rw [← P.cost j hc, ← P.cost k hd]
  exact h _

end XPool
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Prices -/

/-!
# Products, interpolation and more price rules
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
  {C : XCfg.Costs S K}
  {ts : Multiset (Test S (Cp p) α)} {us : Multiset (Test S (Cp p) β)}
  {c : XCfg S K α} {d : XCfg S K β}
  {t : Tape S (Cp p) α} {u : Tape S (Cp p) β}

section
omit [NumberField K]

lemma valid_addX (hc : XValid c ts) {a : XCfg S K α} (ha : a.Good) : XValid (c+a) ts :=
  ⟨hc.config.add ha,fun b m => all_imp (hc.held b m) (fun _ h => h.add)⟩

lemma pull_memberX (hc : XValid c ts) (f : β → α) {b} (hb : b ∈ ts.map (ATest.pull f)) :
    b.XHeld (XCfg.pull f c) := by
  obtain ⟨b,m,rfl⟩ := Multiset.mem_map.mp hb
  change (b.word.map f).All _
  rw [Word.all_map]
  exact all_imp (hc.held b m) fun _ h => h.pull f

lemma valid_prodX (hc : XValid c ts) (hd : XValid d us) :
    XValid (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) := by
  refine ⟨hc.config.prod hd.config,fun _ m => ?_⟩
  rcases Multiset.mem_add.mp m with h | h
  · exact all_imp (pull_memberX hc _ h) (fun _ g => g.add)
  · exact all_imp (pull_memberX hd _ h) (fun _ g => g.add_left)
end

namespace XPool
variable (P : XPool C v) [Finite α] [Nonempty α] [Finite β] [Nonempty β]

lemma pull (hc : XValid c ts) (e : β ≃ α) :
    P.price (XCfg.pull e c) (ts.map (ATest.pull e)) = P.price c ts := by
  obtain ⟨t,j⟩ := implementX v ts
  exact P.eq_tape ⟨hc.config.pull e.injective,fun _ => pull_memberX hc e⟩ hc
    (j.copy e.surjective) j (fun E => E.pull hc.config.good e)

lemma prod (hc : XValid c ts) (hd : XValid d us) :
    P.price (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) =
      P.price c ts + P.price d us := by
  obtain ⟨t,j⟩ := implementX v ts
  obtain ⟨u,k,g⟩ := implement_freshX v us (used_fin t)
  have f : Function.Surjective (@Prod.fst α β) := fun a => ⟨(a,Classical.ofNonempty),rfl⟩
  have s : Function.Surjective (@Prod.snd α β) := fun b => ⟨(Classical.ofNonempty,b),rfl⟩
  have m := (j.copy f).add (k.copy s) (by rwa [Apart,used_copy f,used_copy s])
  rw [price,price,price, ← P.E.add]
  apply congrArg _
  funext i
  apply EReal.coe_injective
  rw [← P.cost m (valid_prodX hc hd)]
  exact (P.eng i).prod hc.config.good hd.config.good g _ _ (P.cost j hc i) (P.cost k hd i)

lemma mono (hc : XValid c ts) {d : XCfg S K α} {us} (hd : XValid (c+d) (ts+us)) :
    P.price c ts ≤ P.price (c+d) (ts+us) := by
  obtain ⟨t,j⟩ := implementX v ts
  obtain ⟨u,k,g⟩ := implement_freshX v us (used_fin t)
  rw [← add_zero (P.price _ (ts+us))]
  apply P.le_tape hc hd j (j.add k g)
  intro E
  rw [EReal.coe_zero,add_zero]
  have gd := (XCfg.good_add.mp hd.config.good).2
  exact (E.mono hc.config.good gd).trans (k.mono (W:=j.site E (valid_addX hc gd)) g
    (fun _ m => hd.held _ (Multiset.mem_add.mpr (.inr m))))

lemma convex (hc : XValid c ts)
    {d e : XCfg S K α} {us ws} (hd : XValid d us) (he : XValid e ws)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) (hm : XCfg.Mix x c d e) (hw : ATest.Mix x ts us ws) :
    P.price e ws ≤ (1-x)*P.price c ts + x*P.price d us := by
  obtain ⟨t,u,w,j,k,l,g,-⟩ := mix_implX v hw finite_empty
  rw [price,price,price,← P.E.const_mul,← P.E.const_mul,← P.E.add]
  refine P.E.mono (P.info he).1
    (((P.info hc).1.const_mul _).add ((P.info hd).1.const_mul _)) fun i => ?_
  rw [← EReal.coe_le_coe_iff,← P.cost l he]
  exact (P.eng i).convex hc.config.good hd.config.good he.config.good hx hm g _ _
    (P.cost j hc i) (P.cost k hd i)

lemma free (hc : XValid c ts) {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    P.price (c + XCfg.record x f) ts = P.price c ts := by
  obtain ⟨t,j⟩ := implementX v ts
  exact P.eq_tape (valid_addX hc XCfg.good_record) hc j j
    (fun E => E.free hc.config.good h)

lemma move {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} {f : α → B}
    (hx : XValid (c + XCfg.record x f) ts) (hy : XValid (c + XCfg.record y f) ts) :
    P.price (c + XCfg.record y f) ts ≤ P.price (c + XCfg.record x f) ts + d * XCfg.rangeLog f := by
  obtain ⟨t,j⟩ := implementX v ts
  exact P.le_tape hy hx j j (fun E => E.move (XCfg.good_add.mp hx.config.good).1 h f)

lemma copy (hc : XValid c ts) (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    P.price (c + ∑ x ∈ r, XCfg.record (F.site x) f) ts ≤
      P.price c ts + (gwidth r - gwidth s) * XCfg.rangeLog f := by
  obtain ⟨t,j⟩ := implementX v ts
  exact P.le_tape (valid_addX hc (by simp)) hc j j
    (fun E => E.copy hc.config.good F hs hr h)

lemma mask_zero (hc : XValid c ts) (b f x) :
    P.price (c + XCfg.mask b f x 0) ts = P.price (c + XCfg.record (S.core x) f) ts := by
  obtain ⟨t,j⟩ := implementX v ts
  exact P.eq_tape (valid_addX hc (by simp)) (valid_addX hc XCfg.good_record) j j
    (fun E => E.mask_zero hc.config.good b f x)

end XPool
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Arena -/

/-!
# XArena: the spectral interface from engines
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
  {C : XCfg.Costs S K}
  {ts : Multiset (Test S (Cp p) α)} {us : Multiset (Test S (Cp p) β)}
  {c : XCfg S K α} {d : XCfg S K β}
  {t : Tape S (Cp p) α} {u : Tape S (Cp p) β}

namespace XPool
variable (P : XPool C v) [Finite α] [Nonempty α]

lemma add_test (hc : XValid c ts)
    {t : Test S (Cp p) α} (ht : t.XHeld c)
    (a b : ℝ) (ok : Accept t a b) (near : Near (worst v c.base ts) t a b) :
    P.price c (ts + {t}) ≤ P.price c ts + fee t.F t.U a b :=
  P.le_fee (valid_testX hc ht) hc (fun E => quote_testX E (intV v) hc ht ok near)

lemma add_sensor (hc : XValid c ts)
    (z : Sensor K α) {x} (hx : Interior z x) (hr : c.Holds (S.core x) z.read)
    (F : Frame S)
    (hm : Slabs (worst v c.base ts x) (readWord S v z) F (z.lo x) (z.hi x) (z.tent x)) :
    P.price (c + XCfg.sensor z) ts = P.price c ts := by
  obtain ⟨t,j⟩ := implementX v ts
  apply P.eq_tape (valid_addX hc (XCfg.good_sensor.mpr hx.size.le)) hc j j
  intro E
  have model := j.theory (W:=j.site E hc) (intV v) le_rfl hc
  apply XWorld.install_sensor (W:=j.site E hc) (F:=F) (intV v) hx hr
  exact fun i l r a h => (model.le x _).trans (hm i l r a h)

lemma add_shift (hc : XValid c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : Interior z x) (hr : c.Holds (S.core x) z.read)
    {d : ℝ} (hd : 0 ≤ d) (hy : Interior (slide z d) x) :
    P.price (c + XCfg.sensor (slide z d)) ts ≤
      P.price c ts + d * max 0 (Real.log ((slide z d).hi x / (slide z d).lo x)) := by
  obtain ⟨t,j⟩ := implementX v ts
  exact P.le_tape (valid_addX hc (XCfg.good_sensor.mpr hy.size.le)) hc j j
    (fun E => XWorld.shift_sensor (W:=j.site E hc) (intV v) hz hx hr hd hy)

lemma bit (F : Frame S) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ T, ∀ {α : Type} [Finite α] [Nonempty α]
      {c : XCfg S K α} {ts}, XValid c ts →
      ∀ {x} {z : α → Bool}, c.Holds (S.core x) z →
      Quiet F d ε T (worst v c.base ts x) z →
      P.price (c + XCfg.record (S.core (x+d)) z) ts ≤ P.price c ts + ε := by
  obtain ⟨T,h⟩ := copy_bitX (intV v) F d ε hd he
  refine ⟨T, ?_⟩
  intro α _ _ c ts hc x z hz q
  obtain ⟨t,j⟩ := implementX v ts
  apply P.le_tape (valid_addX hc XCfg.good_record) hc j j
  intro E
  have model := j.theory (W:=j.site E hc) (intV v) le_rfl hc
  exact h (j.site E hc) hz (fun i m => (model.le x _).trans (q i m))

def arenaX : XArena C v where
  cost := P.price
  N c ts := worst v c.base ts
  compact := compact _ _
  stable := stable _ _
  base := P.base
  prod hc _ _ := P.prod hc
  pull := P.pull
  mono := P.mono
  free := P.free
  convex := P.convex
  move := P.move
  copy := P.copy
  mask_zero := P.mask_zero
  model _ _ _ _ _ := ((worst_theory v _ _).model _).map _
  extend := by
    intro α β _ _ _ _ c ts _ m f _ x w _ d us _
    exact ((worst_theory v _ _).restrict (c:=c.base) (d:=d.base) (us:=us) m f).le x w
  transport {α} _ _ {c ts} _ := (worst_theory v c.base ts).transport
  wall {α} _ _ {c ts} _ := (worst_theory v c.base ts).wall
  test _ := (worst_theory v _ _).test
  add_test := P.add_test
  sensor {α} _ _ {c ts} _ := (worst_theory v c.base ts).sensor
  add_sensor := P.add_sensor
  add_shift_sensor := P.add_shift
  copy_bit := P.bit

end XPool

end OAI.NumberTheory.RankCircuits.Virtual
