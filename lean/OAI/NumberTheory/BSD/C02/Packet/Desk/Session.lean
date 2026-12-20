module

public import OAI.NumberTheory.BSD.C02.Packet.Desk.Lab
public import OAI.NumberTheory.BSD.C02.Packet.Arena
public import OAI.NumberTheory.RankCircuits.WAPI
public import OAI.NumberTheory.RankCircuits.W.Slope
public import OAI.NumberTheory.RankCircuits.Momentum.Homogeneous
public import OAI.NumberTheory.RankCircuits.DeskTheory.CompilerEq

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

abbrev Exams (S : Scene) (v : FinPlace K) (Ω : Type) :=
  Multiset (ATest S (Cp v.1) Ω)

/-- Spectral session consisting of a configuration with installed probe tests. -/
@[ext] structure Session (O : Objects) (S : Scene) (v : FinPlace K) (Ω : Type) where
  c : Config O S K Ω
  ts : Exams S v Ω

namespace Session

variable {x y z : Session O S v Ω} {y' : Session O S v Ω'} {h : ℝ} {a : Ω → α}

omit [NumberField K] in
/-- Session validity at an exposed port. -/
structure Open (x : Session O S v Ω) (h : ℝ) (a : Ω → α) : Prop where
  valid : ValidTests x.c x.ts
  held : x.c.Holds (S.core h) a

def Sub (x y : Session O S v Ω) : Prop :=
  (∃ d, y.c = x.c + d) ∧ (∃ us, y.ts = x.ts + us)

/-- Shift-pullback extension. -/
structure Grows (x : Session O S v Ω) (f : Ω' → Ω) (m : ℝ) (y : Session O S v Ω') : Prop where
  surj : Function.Surjective f
  cfg : ∃ d, y.c = Mill.Config.pull f (Mill.Config.shift m x.c) + d
  exams : ∃ us, y.ts = (x.ts.map (ATest.shift m)).map (ATest.pull f) + us

def ask (x : Session O S v Ω) (us : Exams S v Ω) : Session O S v Ω := ⟨x.c,x.ts + us⟩

def put (x : Session O S v Ω) (c : Config O S K Ω) : Session O S v Ω := ⟨x.c + c,x.ts⟩

abbrev valid (x : Session O S v Ω) := ValidTests x.c x.ts

section
omit [NumberField K]

lemma Open.comp (hx : x.Open h a) (f : α → β) : x.Open h (f ∘ a) :=
  ⟨hx.valid,hx.held.comp f⟩

lemma Open.word (hx : x.Open h a) (u : Word S (Cp v.1) α) :
    (u.map a).All (x.c.Holds (S.core h)) :=
  (Word.all_map ..).mpr (Word.all_of_forall (fun _ => hx.held.comp _) _)

lemma Open.grows {f m} (hx : x.Open h a) (g : x.Grows f m y') (vy : y'.valid) :
    y'.Open (h+m) (a ∘ f) := by
  obtain ⟨d,hc⟩ := g.cfg
  refine ⟨vy,?_⟩
  rw [hc, ← Scene.shift_core]
  exact ((hx.held.shift m).pull f).add

lemma Sub.refl (x : Session O S v Ω) : x.Sub x := ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩

lemma Sub.trans (a : x.Sub y) (b : y.Sub z) : x.Sub z := by
  obtain ⟨⟨d,d'⟩,u,u'⟩ := a
  obtain ⟨⟨e,e'⟩,w,w'⟩ := b
  exact ⟨⟨d+e,by rw [e',d',add_assoc]⟩,u+w,by rw [w',u',add_assoc]⟩

lemma Sub.grows (q : x.Sub y) : x.Grows id 0 y where
  surj := Function.surjective_id
  cfg := by rw [Mill.Config.shift_zero,Mill.Config.pull_id]; exact q.1
  exams := by
    have : ATest.pull (S := S) (L := Cp v.1) (id : Ω → Ω) = id := by ext t; simp [ATest.pull]
    have eq : ATest.shift (S := S) (L := Cp v.1) (α := Ω) 0 = id := by ext t; simp [ATest.shift]
    rw [this,eq,Multiset.map_id,Multiset.map_id]
    exact q.2

lemma Open.sub (hx : x.Open h a) (q : x.Sub y) (vy : y.valid) : y.Open h a := by
  simpa using hx.grows q.grows vy

lemma ask_sub (x : Session O S v Ω) (us) : x.Sub (x.ask us) :=
  ⟨⟨0, by simp [ask]⟩,⟨us,rfl⟩⟩

lemma put_sub (x : Session O S v Ω) (d) : x.Sub (x.put d) :=
  ⟨⟨d,rfl⟩,⟨0,by simp [put]⟩⟩

lemma ask_add (x : Session O S v Ω) (us rs) :
    x.ask (us+rs) = (x.ask us).ask rs := by simp [ask, add_assoc]

lemma put_add (x : Session O S v Ω) (d e) :
    x.put (d+e) = (x.put d).put e := by simp [put, add_assoc]

@[simp] lemma ask_zero (x : Session O S v Ω) : x.ask 0 = x := by simp [ask]
@[simp] lemma put_zero (x : Session O S v Ω) : x.put 0 = x := by simp [put]

lemma valid_ask (hx : x.valid) {us : Exams S v Ω} (hu : ∀ t ∈ us, t.HeldBy x.c) :
    (x.ask us).valid :=
  ⟨hx.config, fun t ht => (Multiset.mem_add.mp ht).elim (hx.held t) (hu t)⟩

private lemma all_add {p : S.Site} {c d : Config O S K Ω} {L : Type} {w : Word S L Ω}
    (h : w.All (c.Holds p)) : w.All ((c+d).Holds p) := by
  induction w with
  | leaf => exact Holds.add h
  | add _ _ i j | mul _ _ i j => exact ⟨i h.1,j h.2⟩
  | cut _ _ _ _ i => exact i h

lemma valid_put (hx : x.valid) {d : Config O S K Ω} (hd : d.Good) : (x.put d).valid :=
  ⟨hx.config.add hd, fun t ht => all_add (hx.held t ht)⟩

end

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable (R : Arena C v.2)

abbrev cost (x : Session O S v Ω) := R.cost x.c x.ts

def signal (x : Session O S v Ω) (h : ℝ) (a : Ω → α) : Word S (Cp v.1) α → ℝ :=
  R.N x.c x.ts h ∘ Word.map a

lemma signal_comp (x : Session O S v Ω) (h) (a : Ω → α) (f : α → β) (u) :
    x.signal R h a (u.map f) = x.signal R h (f ∘ a) u := by
  rw [signal,signal,Function.comp_apply,Word.map_map]; rfl

lemma Sub.cost (q : x.Sub y) (vx : x.valid) (vy : y.valid) : x.cost R ≤ y.cost R := by
  obtain ⟨⟨d,hc⟩,u,ht⟩ := q
  change ValidTests .. at vy
  unfold Session.cost
  rw [hc,ht] at vy ⊢
  exact R.mono vx vy

lemma Open.realizable (hx : x.Open h a) : Realizable.{1} (x.signal R h a) :=
  R.model hx.valid hx.held

lemma Open.world (hx : x.Open h a) : ∃ w : World S v.1 α, w.N = x.signal R h a := by
  obtain ⟨M,z,g⟩ := hx.realizable R
  exact ⟨⟨M,z⟩, funext g⟩

lemma Open.grows_signal (hx : x.Open h a) {f m} (g : x.Grows f m y') (vy : y'.valid) (u) :
    y'.signal R (h+m) (a ∘ f) u ≤ x.signal R h a u := by
  obtain ⟨d,hc⟩ := g.cfg
  obtain ⟨us,ht⟩ := g.exams
  unfold signal
  simp only [Function.comp_apply, ← Word.map_map]
  change ValidTests .. at vy
  rw [hc,ht] at vy ⊢
  exact R.extend hx.valid m g.surj (hx.word u) vy

lemma Open.sub_signal (hx : x.Open h a) (q : x.Sub y) (vy : y.valid) (u) :
    y.signal R h a u ≤ x.signal R h a u := by
  simpa using hx.grows_signal R q.grows vy u

lemma Open.transport (hx : x.Open h a) {k} (hy : x.Open k a)
    (F : Frame S) (U : Set F.M) (hu : IsCell U) (d : ℝ)
    (hd : ∀ q ∈ U, (k-h)*q.fst ≤ d) (u) :
    x.signal R k a (Word.cut F U hu u) ≤ Real.exp d * x.signal R h a (Word.cut F U hu u) :=
  R.transport hx.valid (hx.word u) (hy.word u) F hu d hd


end Session


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

section
variable {p : Nat.Primes}

def Pass (N : Word S (Cp p) α → ℝ) (l : WLabel S) (h d : ℝ) (f : α → Ainf p) :=
  ∀ j, l.Ready p j h d → ∀ n < l.k, l.Accepts N f j h d n

lemma accepts_map (N : Word S (Cp p) α → ℝ) (a : α → β) (l : WLabel S)
    (f : β → Ainf p) (j : ℤ) (h d : ℝ) (n : ℕ) :
    l.Accepts (N ∘ Word.map a) f j h d n ↔ l.Accepts N (f ∘ a) j h d n := by
  simp only [WLabel.Accepts, WLabel.test, Meets, Function.comp_apply, Word.map, Word.map_map]
  rfl

lemma pass_map (N : Word S (Cp p) α → ℝ) (a : α → β) (l : WLabel S)
    (h d : ℝ) (f : β → Ainf p) :
    Pass (N ∘ Word.map a) l h d f ↔ Pass N l h d (f ∘ a) := by simp only [Pass, accepts_map]

variable {N N' : Word S (Cp p) α → ℝ} {l : WLabel S}
variable {h d : ℝ} {f : α → Ainf p} {j : ℤ} {n : ℕ}

lemma accepts_mono (g : N' ≤ N) (u : l.Accepts N f j h d n) :
    l.Accepts N' f j h d n :=
  fun V s i b e => (g _).trans (u V s i b e)

lemma Pass.mono (u : Pass N l h d f) (g : N' ≤ N) : Pass N' l h d f :=
  fun j r n hn => accepts_mono g (u j r n hn)

lemma pass_lim {ι : Type} {w : ι → Word S (Cp p) α → ℝ}
    {F : Filter ι} [F.NeBot] (lim : Tendsto w F (𝓝 N))
    (ev : ∀ᶠ i in F, Pass (w i) l h d f) :
    Pass N l h d f := by
  intro j r n hn V s i b e
  exact le_of_tendsto (tendsto_pi_nhds.mp lim _) (ev.mono fun _ t => t j r n hn V s i b e)

lemma pass_world [World.Rules S p] (w : World S p α) :
    Pass w.N l h d f ↔ w.Hit l h d f := by
  constructor
  · obtain ⟨j,r⟩ := (l.eventually_ready p h d).exists
    exact fun t => (World.Rules.accepts w l j h d r f).mpr (t j r)
  · exact fun t j r => (World.Rules.accepts w l j h d r f).mp t

end

namespace Session

variable [Finite Ω] [Nonempty Ω] {x y : Session O S v Ω} {R : Arena C v.2}
variable {l : WLabel S} {c c' h d : ℝ} {f g : Ω → Ainf v.1} {j : ℤ}

def Has (x : Session O S v Ω) (R : Arena C v.2) (c : ℝ) (l : WLabel S)
    (h d : ℝ) (f : Ω → Ainf v.1) : Prop :=
  Pass (R.N x.c x.ts c) l h d f

lemma has_comp {a : Ω → α} {b : α → Ainf v.1} :
    x.Has R c l h d (b ∘ a) ↔ Pass (x.signal R c a) l h d b :=
  (pass_map ..).symm

lemma has_id :
    x.Has R c l h d f ↔ Pass (x.signal R c f) l h d id :=
  has_comp (b := id)

lemma Has.subsession (u : x.Has R c l h d f) (hx : x.Open c f) (q : x.Sub y)
    (vy : y.valid) : y.Has R c l h d f :=
  has_id.mpr ((has_id.mp u).mono (hx.sub_signal R q vy))

variable [World.Rules S v.1]

lemma has_world {a : Ω → α} {w : World S v.1 α} (hw : w.N = x.signal R c a)
    (l : WLabel S) (h d) (b : α → Ainf v.1) :
    x.Has R c l h d (b ∘ a) ↔ w.Hit l h d b := by rw [has_comp, ← hw, pass_world]

lemma has_id_world {w} (hw : World.N w = x.signal R c f) :
    x.Has R c l h d f ↔ w.Hit l h d id :=
  has_world hw l h d id

lemma Open.has_iff (hx : x.Open c f) (r : l.Ready v.1 j h d) :
    x.Has R c l h d f ↔ ∀ n < l.k, l.Accepts (R.N x.c x.ts c) f j h d n := by
  obtain ⟨w,hw⟩ := hx.world R
  rw [has_id_world hw,World.Rules.accepts w l j h d r id,hw,signal]
  simp only [accepts_map, Function.id_comp]

lemma Open.installed (hx : x.Open c f) (r : l.Ready v.1 j h d)
    (inst : l.compile f j c h d ⊆ x.ts) :
    x.Has R c l h d f := by
  rw [hx.has_iff r]
  intro n hn
  have ht : l.test f j c h d n ∈ x.ts :=
    inst ((l.mem_compile ..).mpr ⟨n,hn,rfl⟩)
  exact R.test hx.valid ht

lemma Has.shift (u : x.Has R c l h d f) (hx : x.Open c f) (hy : x.Open c' f) :
    x.Has R c' l h (d-(c'-c)) f := by
  obtain ⟨w,hw⟩ := hx.world R
  obtain ⟨w',hw'⟩ := hy.world R
  rw [has_id_world hw']
  refine World.Rules.shift_hit ?_ ((has_id_world hw).mp u)
  intro F U i _ b e z
  rw [hw,hw']
  exact hx.transport R hy F U i b e z

lemma Has.recenter (u : x.Has R c l h (d-c) f) (hx : x.Open c f) (hy : x.Open c' f) :
    x.Has R c' l h (d-c') f := by
  rw [show d-c'=d-c-(c'-c) by ring]
  exact u.shift hx hy

lemma Open.has_exact (hx : x.Open c f) (hy : x.Open d f) :
    x.Has R c l 0 (d-c) f := by
  refine Has.recenter (c := d) ?_ hy hx
  obtain ⟨w,hw⟩ := hy.world R
  rw [has_id_world hw]
  exact World.Rules.hit_free w l _ _ _ (by simp)

lemma Has.mono (u : x.Has R c l h d f) (hx : x.Open c f) {k : ℕ} {h' d' : ℝ}
    (hk : k ≤ l.k) (le : ∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) :
    x.Has R c {l with k} h' d' f := by
  obtain ⟨w,hw⟩ := hx.world R
  rw [has_id_world hw] at u ⊢
  exact World.Rules.hit_mono u hk le

lemma Has.shallow (u : x.Has R c l h d f) (hx : x.Open c f) {d' : ℝ}
    (le : d' ≤ d) : x.Has R c l h d' f := by
  obtain ⟨_,_,ha,sub⟩ := l.pos
  exact u.mono hx le_rfl (fun _ hq => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left le (ha.trans (sub hq).1).le))

lemma Has.diff (u : x.Has R c l h d f) (t : x.Has R c l h d g)
    (hf : x.Open c f) (hg : x.Open c g) :
    x.Has R c l h d (f-g) := by
  have hx : x.Open c (fun a => (f a, g a)) :=
    ⟨hf.valid, fun _ _ e => Prod.ext (hf.held e) (hg.held e)⟩
  obtain ⟨w,hw⟩ := hx.world R
  exact (has_world hw l h d (Prod.fst-Prod.snd)).mpr
    (((has_world hw l h d Prod.fst).mp u).sub ((has_world hw l h d Prod.snd).mp t))

end Session


end

section

open Spectrum hiding Arena Arenas

lemma compile_held {S : Scene} {α : Type} {p : Nat.Primes}
    (l : WLabel S) (f : α → Ainf p) (j : ℤ) (c h d : ℝ)
    {K : Type} [Field K] (C : Config O S K α)
    (hf : C.Holds (S.core c) f) :
    ∀ t ∈ l.compile f j c h d, t.HeldBy C := by
  intro t ht
  obtain ⟨n,_,rfl⟩ := (l.mem_compile ..).mp ht
  simp only [WLabel.test,ATest.HeldBy,Word.all_map]
  exact Word.all_of_forall (fun g _ _ h => congrArg g (hf h)) _


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

section
open MeasureTheory Momentum
open scoped Pointwise

lemma mass_moment_scale (F : Frame S) (U : Set F.M) {t : ℝ} (ht : 0 < t) :
    t * F.mass (t • U) = F.mass U ∧ F.moment (t • U) = F.moment U := by
  have e : MeasurableEmbedding (fun x : F.M => t • x) :=
    (Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding
  have q : (fun x => t • x) ⁻¹' (t • U) = U :=
    Set.preimage_image_eq U e.injective
  constructor
  · have m := congrArg ENNReal.toReal (e.map_apply (Λ F.M) (t • U))
    rw [q, map_Λ _ ht, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht.le] at m
    exact m
  · have m := e.setIntegral_map (μ := Λ F.M) (fun x => x.fst) (t • U)
    rw [q, map_Λ _ ht, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal ht.le] at m
    change t * F.moment (t • U) = ∫ x in U, t * x.fst ∂Λ F.M at m
    rw [integral_const_mul] at m
    exact mul_left_cancel₀ ht.ne' m

end

open scoped Pointwise

def Slack (l : WLabel S) (a b : ℝ) := ∀ q ∈ l.U, 0 ≤ a + q.fst * b
def scanFee (l : WLabel S) (a b : ℝ) := l.F.mass l.U * a + l.F.moment l.U * b

lemma Slack.ready {p : Nat.Primes} {l : WLabel S} {j h d} {a b : ℝ}
    (s : Slack l a b) (r : l.Ready p j h d) : l.Ready p j (h-a) (d-b) := by
  intro q hq
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Model.scale_pos p j).le) (r q hq)
  linarith [s q hq]

namespace Session

variable [Finite Ω] [Nonempty Ω] {x : Session O S v Ω} {R : Arena C v.2}
variable {f : Ω → Ainf v.1} {l : WLabel S} {j : ℤ} {c h d : ℝ}

lemma Open.one_test (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f)
    {n : ℕ} (hn : n < l.k) :
    (x.ask {l.test f j c h d n}).cost R ≤ x.cost R + scanFee l a b := by
  let t := l.test f j c h d n
  have ht : t.HeldBy x.c := hx.word _
  let z := (v.1.val : ℝ)^j
  have hz : 0 < z := Model.scale_pos _ _
  have fee : t.F.mass t.U * (z*a) + t.F.moment t.U * b = scanFee l a b := by
    obtain ⟨m,w⟩ := mass_moment_scale l.F l.U hz
    unfold scanFee
    rw [← m, ← w, ← mul_assoc, mul_comm _ z]
    rfl
  rw [← fee]
  refine R.add_test hx.valid ht (z*a) b ?_ ?_
  · rintro _ ⟨q,hq,rfl⟩
    change 0 ≤ z*a+b*(z*q.fst)
    linarith only [mul_nonneg hz.le (s q hq)]
  · have e : t.h - z*a = z*(h-a) := (mul_sub ..).symm
    rw [e]
    exact p j (s.ready r) n hn

def first (l : WLabel S) (f : Ω → Ainf v.1) (j : ℤ) (c h d : ℝ) (m : ℕ) :
    Exams S v Ω :=
  WLabel.compile {l with k := m} f j c h d

lemma Open.further (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f)
    {m n : ℕ} (hm : m ≤ n) (hn : n ≤ l.k) :
    (x.ask (first l f j c h d n)).cost R ≤
    (x.ask (first l f j c h d m)).cost R + ((n-m:ℕ):ℝ) * scanFee l a b := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    let u := first l f j c h d n
    have e : first l f j c h d (n+1) = u + {l.test f j c h d n} := by
      simp only [u, first, compile_eq, Multiset.range_succ, Multiset.map_add, Multiset.map_singleton,
        ← Multiset.singleton_add]
      exact add_comm ..
    have vld : (x.ask u).valid := valid_ask hx.valid
      (compile_held _ _ _ _ _ _ _ hx.held)
    have one := (hx.sub (x.ask_sub _) vld).one_test r s
      (p.subsession hx (x.ask_sub _) vld) (show n < l.k from hn)
    rw [e,ask_add, Nat.succ_sub le, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact one.trans (add_le_add (ih (by omega)) le_rfl)

lemma Open.scan (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f) :
    (x.ask (l.compile f j c h d)).cost R ≤ x.cost R + l.k * scanFee l a b := by
  have t := hx.further r s p (Nat.zero_le l.k) le_rfl
  rw [show first l f j c h d 0 = 0 by simp [first,compile_eq],
    ask_zero, Nat.sub_zero] at t
  exact t

lemma Open.partial_scan (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b a' b' : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f)
    {m : ℕ} (hm : m ≤ l.k)
    (s' : Slack l a' b') (p' : x.Has R c {l with k := m} (h-a') (d-b') f) :
    (x.ask (l.compile f j c h d)).cost R ≤
      x.cost R + m * scanFee l a' b' + ((l.k-m:ℕ):ℝ) * scanFee l a b :=
  (hx.further r s p hm le_rfl).trans <| add_le_add
    (hx.scan (l := {l with k := m}) r s' p') le_rfl

lemma Open.scan_free (hx : x.Open c f) (r : l.Ready v.1 j h d)
    (p : x.Has R c l h d f) :
    (x.ask (l.compile f j c h d)).cost R ≤ x.cost R := by
  simpa [scanFee] using hx.scan (R := R) r (a := 0) (b := 0) (by simp [Slack]) (by simpa)

end Session


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

abbrev Hot (S : Scene) (v : FinPlace K) := ports S (some v)

structure Translator (S : Scene) (v : FinPlace K) where
  c : ℝ
  dial : WLabel S → ℝ → ℤ

namespace Translator

variable (T U : Translator S v)

def wick (c : ℝ) : Translator S v where
  c := c
  dial l d := (l.eventually_ready v.1 0 (d-c)).exists.choose

def fixed (c : ℝ) (j : ℤ) : Translator S v := ⟨c, fun _ _ => j⟩

def scan (q : Query (Hot S v) Ω) : Exams S v Ω :=
  WLabel.compile q.l q.f (T.dial q.l q.d) T.c 0 (q.d-T.c)

def translate : Tape (Hot S v) Ω →+ Exams S v Ω where
  toFun w := w.bind T.scan
  map_zero' := by simp
  map_add' _ _ := by simp

def run (d : Config O S K Ω) (w : Tape (Hot S v) Ω) : Session O S v Ω :=
  ⟨d,T.translate w⟩

def Ready (w : Tape (Hot S v) Ω) :=
  ∀ q ∈ w, WLabel.Ready v.1 q.l (T.dial q.l q.d) 0 (q.d-T.c)

variable {w u : Tape (Hot S v) Ω} {x : Config O S K Ω}

section
omit [NumberField K]

lemma wick_ready (c) (w : Tape (Hot S v) Ω) : (wick c).Ready w := by
  intro q _
  exact (WLabel.eventually_ready v.1 q.l 0 (q.d-c)).exists.choose_spec

lemma fixed_ready (c) (w : Tape (Hot S v) Ω) : ∀ᶠ j in atBot, (fixed c j).Ready w := by
  classical
  have e : ∀ᶠ j in atBot, ∀ q ∈ (↑w.toFinset : Set (Query (Hot S v) Ω)), WLabel.Ready v.1 q.l j 0 (q.d-c) :=
    (eventually_all_finite w.toFinset.finite_toSet).mpr
      (fun _ _ => WLabel.eventually_ready ..)
  exact e.mono fun _ t q h => t q (by simpa)

lemma single (q : Query (Hot S v) Ω) : T.translate {q} = T.scan q :=
  Multiset.singleton_bind ..

lemma read (d) (l : WLabel S) (f : Ω → Ainf v.1) :
    T.translate (Tape.read d l f) = l.compile f (T.dial l d) T.c 0 (d-T.c) :=
  T.single ⟨d,l,f⟩

lemma pull (a : Ω' → Ω) (w : Tape (Hot S v) Ω) :
    T.translate (Tape.pull a w) = (T.translate w).map (ATest.pull a) := by
  change (Multiset.map _ _).bind _ = ((Multiset.bind ..).map _)
  rw [Multiset.bind_map,Multiset.map_bind]
  simp only [scan,WLabel.compile_pull]

lemma mem (t) : t ∈ T.translate w ↔ ∃ q ∈ w, t ∈ T.scan q := Multiset.mem_bind

lemma valid (h : Legit T.c x w) : (T.run x w).valid := by
  refine ⟨h.valid,?_⟩
  intro t ht
  obtain ⟨q,hq,i⟩ := (T.mem _).mp ht
  exact compile_held _ _ _ _ _ _ _ (h.held q hq) t i

lemma exposed (h : Legit T.c x w) {q} (hq : q ∈ w) : (T.run x w).Open T.c q.f :=
  ⟨T.valid h,h.held q hq⟩

lemma fixed_mix (c : ℝ) (j : ℤ) {t : ℝ} {r : Tape (Hot S v) Ω}
    (m : Tape.Mix t w u r) :
    ATest.Mix t ((fixed c j).translate w) ((fixed c j).translate u)
      ((fixed c j).translate r) := by
  induction m with
  | refl => exact .refl _
  | add _ _ i k =>
    rw [map_add,map_add,map_add]
    exact .add i k
  | read d e l f =>
    rw [read,read,read]
    have g := WLabel.compile_mix l f j c t 0 0 (d-c) (e-c)
    rw [show (1-t)*0+t*0 = 0 by ring,
      show (1-t)*(d-c)+t*(e-c) = ((1-t)*d+t*e)-c by ring] at g
    exact g

end

variable [Finite Ω] [Nonempty Ω] {R : Arena C v.2}

lemma free_tape {y : Session O S v Ω} (r : T.Ready w)
    (h : ∀ q ∈ w, y.Open T.c q.f ∧ y.Has R T.c q.l 0 (q.d-T.c) q.f) :
    (y.ask (T.translate w)).cost R ≤ y.cost R := by
  induction w using Multiset.induction_on generalizing y with
  | empty => simp
  | @cons q w ih =>
    rw [← Multiset.singleton_add, map_add, single, Session.ask_add]
    have hq : q ∈ q ::ₘ w := by simp
    have sub : w ⊆ q ::ₘ w := fun _ i => Multiset.mem_cons.mpr (Or.inr i)
    obtain ⟨o,p⟩ := h q hq
    have vy := Session.valid_ask (us := T.scan q) o.valid
      (compile_held _ _ _ _ _ _ _ o.held)
    refine (ih (fun a i => r a (sub i)) ?_).trans (o.scan_free (r q hq) p)
    intro a i
    obtain ⟨s,u⟩ := h a (sub i)
    exact ⟨s.sub (y.ask_sub _) vy,u.subsession s (y.ask_sub _) vy⟩

variable (R) [World.Rules S v.1]

lemma installed (r : T.Ready w) (h : Legit T.c x w) {q} (hq : q ∈ w) :
    (T.run x w).Has R T.c q.l 0 (q.d-T.c) q.f :=
  (T.exposed h hq).installed (r q hq) (fun _ i => (T.mem _).mpr ⟨q,hq,i⟩)

lemma cost_le (r : T.Ready w) (s : U.Ready w) (h : Legit T.c x w)
    (k : Legit U.c x w) :
    (T.run x w).cost R ≤ (U.run x w).cost R := by
  have sub : (T.run x w).Sub ((U.run x w).ask (T.translate w)) :=
    ⟨⟨0,(add_zero x).symm⟩,U.translate w,add_comm ..⟩
  have vy := Session.valid_ask (us := T.translate w) (U.valid k) (T.valid h).held
  refine (sub.cost R (T.valid h) vy).trans (T.free_tape r ?_)
  intro q i
  have o : (U.run x w).Open T.c q.f := ⟨U.valid k,h.held q i⟩
  exact ⟨o,(U.installed R s k i).recenter (U.exposed k i) o⟩

lemma cost_eq (r : T.Ready w) (s : U.Ready w) (h : Legit T.c x w)
    (k : Legit U.c x w) :
    R.cost x (T.translate w) = R.cost x (U.translate w) :=
  le_antisymm (T.cost_le U R r s h k) (U.cost_le T R s r k h)

omit [World.Rules S v.1] in
lemma wick_add (c : ℝ) (x : Config O S K Ω) (w : Tape (Hot S v) Ω) {d l f}
    (o : ((wick c).run x w).Open c f)
    (p : ((wick c).run x w).Has R c l 0 (d-c) f) :
    R.cost x ((wick c).translate (w + Tape.read d l f)) ≤
    R.cost x ((wick c).translate w) := by
  rw [map_add,read]
  exact o.scan_free ((l.eventually_ready v.1 0 (d-c)).exists.choose_spec) p

end Translator

open Translator

variable [World.Rules S v.1]

def hotLab (R : Arena C v.2) : Lab C (.fin v) (Hot S v) where
  cost h x w := R.cost x ((wick h).translate w)
  base _ _ hx := by rw [map_zero]; exact R.base hx
  prod {α β} _ _ _ _ {h} _ _ hx _ _ hy := by
    rw [Tape.prod, map_add, Translator.pull, Translator.pull]
    exact R.prod ((wick h).valid hx) ((wick h).valid hy)
  pull {α β} _ _ _ _ {h} _ _ hx e := by
    rw [Translator.pull]
    exact R.pull ((wick h).valid hx) e
  mono {α} _ _ {h} _ _ _ _ hx hy := by
    have g : ValidTests _ ((wick h).translate _) := (wick h).valid hy
    rw [map_add] at g ⊢
    exact R.mono ((wick h).valid hx) g
  free {α} _ _ {h} _ _ hx _ _ _ hp := R.free ((wick h).valid hx) hp
  anchor hx hy := cost_eq _ _ R (wick_ready _ _) (wick_ready _ _) hx hy
  convex {α} _ _ {h} _ _ _ {w u r} hx hy hz _ hs mix tm := by
    obtain ⟨j,rx,ry,rz⟩ := ((fixed_ready h w).and ((fixed_ready h u).and (fixed_ready h r))).exists
    rw [cost_eq _ _ R (wick_ready h w) rx hx hx,
      cost_eq _ _ R (wick_ready h u) ry hy hy, cost_eq _ _ R (wick_ready h r) rz hz hz]
    exact R.convex ((fixed h j).valid hx) ((fixed h j).valid hy) ((fixed h j).valid hz)
      hs mix (fixed_mix h j tm)
  exact {α} _ _ {h x w} hx {d l f} ha hd := by
    have o : ((wick h).run x w).Open h f := ⟨(wick h).valid hx,ha⟩
    exact wick_add R h x w o (o.has_exact ⟨o.valid,hd⟩)
  shallow {α} _ _ {h x w} hx {d e l f} hf le := by
    have o : ((wick h).run x w).Open h f := (wick h).exposed hx hf
    exact wick_add R h x w o
      (((wick h).installed R (wick_ready h w) hx hf).shallow o (sub_le_sub_right le h))
  diff {α} _ _ {h x w} hx {d l f g} hf hg := by
    have o : ((wick h).run x w).Open h f := (wick h).exposed hx hf
    have u : ((wick h).run x w).Open h g := (wick h).exposed hx hg
    exact wick_add R h x w ⟨o.valid, fun _ _ e => congrArg₂ (·-·) (o.held e) (u.held e)⟩
      (((wick h).installed R (wick_ready h w) hx hf).diff
        ((wick h).installed R (wick_ready h w) hx hg) o u)


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
