module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Arsenal
public import OAI.NumberTheory.RankCircuits.Virtual.Pull
public import OAI.NumberTheory.RankCircuits.Virtual.Tap
public import OAI.NumberTheory.RankCircuits.Virtual.Yard

@[expose] public section
noncomputable section

/-! ## Source: RC Virtual.Acquire -/

/-!
# Virtual acquisition via price continuations

A CPS version of the plan: express the ability to acquire taps/extras
directly via its consequences for price bounds.
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] {v : K →+* L}

/-- Good config + physical tape. -/
structure XBase (S : Scene) (K L α : Type) [Field K] [NormedField L] where
  c : XCfg S K α
  good : c.Good
  tape : Tape S L α
  physical : Physical tape

/-- A local world. -/
structure XWorld (S : Scene) (v : K →+* L) (α : Type) extends XBase S K L α where
  eng : XEngine S (Row S L) v

namespace XWorld

variable [Finite α] (W : XWorld S v α)

/-- Admissible extensions; no new physical rows, and designated rows
can only appear together with their split. -/
structure Ok (u : Tape S L α) : Prop where
  seed : W.tape ≤ u
  keeps : used u ∩ rows S L ⊆ used W.tape
  designated {z s} : name z s ∈ used u → Extra.split (name z s) z s ∈ u

lemma ok : W.Ok W.tape :=
  ⟨le_rfl, inter_subset_left,fun h => (not_rows _ _ (W.physical h)).elim⟩

variable [Nonempty α]

def Bound (D : XBase S K L α) (t : Tape S L α) (b : ℝ) :=
  W.eng.cost D.c (t + D.tape) ≤ W.eng.cost W.c t + b

/-- Can enforce P for price b: a price bound proved for extensions
having P passes to one without, adding b. -/
def Can (b : ℝ) (P : Tape S L α → Prop) :=
  ∀ ⦃D t r⦄, W.Ok t →
    (∀ u, t ≤ u → W.Ok u → P u → W.Bound D u r) → W.Bound D t (r+b)

variable {W} {t u : Tape S L α} {P Q : Tape S L α → Prop}
    {a b : ℝ} {D : XBase S K L α}

lemma Can.apply (h : W.Can 0 P) (ht : W.Ok t)
    (g : ∀ u, t ≤ u → W.Ok u → P u → W.Bound D u a) : W.Bound D t a := by
  simpa using h ht g

lemma can_close (h : ∀ r > a, W.Can r P) : W.Can a P := by
  intro D t r ht g
  let C := W.eng.cost W.c t
  have htend : Tendsto (fun x : ℝ => C + ↑(r+x)) (𝓝[>] a) (𝓝 (C + ↑(r+a))) :=
    (EReal.continuousAt_add (p := (C,↑(r+a))) (by simp) (.inr (EReal.coe_ne_top _))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr
        (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))))
  exact ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun x hx => h x hx ht g)

lemma Can.weaken (h : W.Can a P) (hab : a ≤ b) : W.Can b P :=
  fun _ _ _ ht g => le_trans (h ht g) (by gcongr)

lemma Can.map (h : W.Can a P) (g : ∀ u, P u → Q u) : W.Can a Q :=
  fun _ _ _ ht f => h ht fun u le ok hu => f u le ok (g u hu)

lemma Can.pair (h : W.Can a P) (g : W.Can b Q) (m : Monotone P) :
    W.Can (a+b) (fun u => P u ∧ Q u) := by
  intro D t r ht f
  rw [add_comm a,← add_assoc]
  exact h ht fun _ le ok hu => g ok fun u le' ok' hu' => f u (le.trans le') ok' ⟨m le' hu,hu'⟩

lemma can_of (h : ∀ u, W.Ok u → P u) : W.Can 0 P := by
  intro D t r ht f
  rw [add_zero]
  exact f t le_rfl ht (h t ht)

/-- Transfer a bound backwards through an extension step. -/
lemma Bound.step (g : W.Bound D u a)
    (mono : W.eng.cost D.c (t + D.tape) ≤ W.eng.cost D.c (u + D.tape))
    (inc : W.eng.cost W.c u ≤ W.eng.cost W.c t + b) :
    W.Bound D t (a+b) := by
  rw [Bound,add_comm a b,EReal.coe_add,← add_assoc]
  exact mono.trans (le_trans g (by gcongr))

variable {z w : Sig S L α} {p q : Line S.Site} {s : Shape S.Site}

omit [Nonempty α] in
lemma Ok.tap (ht : W.Ok t) (hz : vars z ⊆ used t) : W.Ok (t + {.tap z p}) := by
  have hu : used (t + {.tap z p}) = used t := by
    rw [used_add,used_single,Extra.vars,union_eq_left.mpr hz]
  exact ⟨ht.seed.trans le_self_add, by rw [hu]; exact ht.keeps,
    fun h => Multiset.mem_add.mpr (.inl (ht.designated (hu ▸ h)))⟩

omit [Nonempty α] in
lemma Ok.split (ht : W.Ok t) (hz : vars z ⊆ used t) :
    W.Ok (t + {.split (name z s) z s}) := by
  have hu : used (t + {.split (name z s) z s}) = insert (name z s) (used t) := by
    rw [used_add,used_single,Extra.vars,union_insert,union_eq_left.mpr hz]
  refine ⟨ht.seed.trans le_self_add,?_,?_⟩
  · rw [hu]
    rintro r ⟨(rfl | hr),h⟩
    · exact (not_rows _ _ h).elim
    · exact ht.keeps ⟨hr,h⟩
  · intro w s' h
    rw [hu] at h
    rcases h with h | h
    · obtain ⟨rfl,rfl⟩ := name_inj h
      simp
    · exact Multiset.mem_add.mpr (.inl (ht.designated h))

lemma Can.tap (h : W.Can 0 P)
    (step : ∀ u, P u → vars z ⊆ used u ∧
      W.eng.cost W.c (u + {.tap z p}) ≤ W.eng.cost W.c u + b) :
    W.Can b (Lit z p) := by
  intro D t r ht f
  refine h.apply ht ?_
  intro u le ok hu
  obtain ⟨hz,g⟩ := step u hu
  refine Bound.step (f _ (le.trans le_self_add) (ok.tap hz) (lit_mem (by simp))) ?_ g
  rw [add_right_comm u _ D.tape]
  exact W.eng.mono_tap D.good z p

/-- Recipe present or virtually acquirable. -/
def Exposes (W : XWorld S v α) (r) (z : Sig S L α) (s) :=
  W.Can 0 (fun t => Extra.split r z s ∈ t)

lemma Can.split (h : W.Can 0 P)
    (step : ∀ u, P u → vars z ⊆ used u ∧
      ∀ r, r ∉ used u → W.eng.cost W.c (u + {.split r z s}) = W.eng.cost W.c u) :
    W.Exposes (name z s) z s := by
  intro D t b ht f
  refine h.apply ht ?_
  intro u le ok hu
  obtain ⟨hz,g⟩ := step u hu
  by_cases hr : name z s ∈ used u
  · rw [add_zero]; exact f u le ok (ok.designated hr)
  refine Bound.step (f _ (le.trans le_self_add) (ok.split (s := s) hz) (by simp)) ?_ (by simp [g _ hr])
  rw [add_right_comm u _ D.tape]
  apply W.eng.mono_split D.good _ _ _ _ (fun x => hr (hz x))
  rw [used_add]
  exact not_or.mpr ⟨hr, fun x => not_rows _ _ (D.physical x)⟩

lemma exposes_mem {r} (h : Extra.split r z s ∈ W.tape) : W.Exposes r z s :=
  can_of fun _ ok => Multiset.mem_of_le ok.seed h

/-- If P would make a physical operation free, can include it in the price of P. -/
lemma Can.finish (h : W.Can b P) {d : XCfg S K α} {t} (gd : d.Good) (pt : Physical t)
    (free : ∀ u, W.Ok u → P u → W.eng.cost d (u + t) = W.eng.cost W.c u) :
    W.eng.cost d (W.tape+t) ≤ W.eng.cost W.c W.tape + b := by
  change W.Bound ⟨d,gd,t,pt⟩ W.tape b
  rw [← zero_add b]
  refine h W.ok ?_
  intro u _ ok hu
  simpa [Bound] using (free u ok hu).le

lemma Can.install_tap (h : W.Can b (Lit z p)) (phys : vars z ⊆ rows S L) :
    W.eng.cost W.c (W.tape + {.tap z p}) ≤ W.eng.cost W.c W.tape + b :=
  h.finish W.good (by rwa [Physical,used_single,Extra.vars]) fun _ _ lit =>
    W.eng.free_tap W.good (Eventually.mono lit fun _ => Free.weaken)

/-- A split is virtually available; for input confined to the seed
it can actually be installed at any fresh physical row. -/
structure Ready (W : XWorld S v α) (z : Sig S L α) (s : Shape S.Site) : Prop where
  get : ∃ r, W.Exposes r z s
  install : vars z ⊆ used W.tape → ∀ r ∈ rows S L, r ∉ used W.tape →
    W.eng.cost W.c (W.tape + {.split r z s}) = W.eng.cost W.c W.tape

lemma Can.ready (h : W.Can 0 P)
    (step : ∀ u, P u → vars z ⊆ used u ∧
      ∀ r, r ∉ used u → W.eng.cost W.c (u + {.split r z s}) = W.eng.cost W.c u) :
    W.Ready z s := by
  refine ⟨⟨_,h.split step⟩, fun phys r row fresh => le_antisymm ?_
    (W.eng.mono_split W.good _ _ _ fresh (fun x => fresh (phys x)))⟩
  rw [← add_zero (W.eng.cost _ W.tape), ← EReal.coe_zero]
  apply h.finish W.good
  · rw [Physical,used_single,Extra.vars]
    exact insert_subset row (phys.trans W.physical)
  · exact fun u ok hu => (step u hu).2 r (fun x => fresh (ok.keeps ⟨x,row⟩))

/-- Virtual tap. -/
def Tap (W : XWorld S v α) (z : Sig S L α) (p : Line S.Site) :=
  W.Can 0 (Lit z p)

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Pull -/

/-!
# Pullback of signals and tapes along surjections
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β γ : Type} [Field K] {v : K →+* L} {z w : Sig S L α}
  {t u : Tape S L α} {f : β → α} {g : γ → β}

def XWorld.after (W : XWorld S v α) (p : Physical t) : XWorld S v α :=
  ⟨⟨W.c,W.good,W.tape+t,W.physical.add p⟩,W.eng⟩

end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Tap -/

/-!
# Tap algebra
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

variable {p q : Line S.Site} {P : Tape S L α → Prop}

lemma Can.free (h : W.Can 0 P)
    (step : ∀ u, P u → ∀ᶠ n in atTop, Free W.c.base u n z (p n)) :
    W.Tap z p :=
  h.tap fun _ hu =>
    have g := step _ hu
    ⟨free_used g.exists.choose_spec, by simp [W.eng.free_tap W.good g]⟩

lemma tap_of (h : Lit z p W.tape) : W.Tap z p :=
  can_of fun _ ok => h.mono ok.seed

lemma tap_mem (h : Extra.tap z p ∈ W.tape) : W.Tap z p :=
  tap_of (lit_mem h)

lemma Tap.can (h : W.Tap z p) : W.Can 0 (Lit z p) := h

lemma Tap.weaken (h : W.Tap z p) (g : ∀ᶠ n in atTop, (q n).Fits (p n)) : W.Tap z q :=
  h.can.map fun _ hu => hu.weaken g

lemma Tap.both (h : W.Tap z p) (g : W.Tap w q) :
    W.Can 0 (fun u => Lit z p u ∧ Lit w q u) := by
  simpa using h.can.pair g.can (fun _ _ le hu => hu.mono le)

lemma tap_held {f : α → L}
    (h : ∀ᶠ n in atTop, W.c.Holds (p n).site f ∧ ∀ i, ‖f i‖ ≤ exp (-(p n).score)) :
    W.Tap (ofFun f) p :=
  (can_of fun _ _ => trivial).free fun _ _ => h.mono fun _ hn => Free.held hn.1 hn.2

lemma tap_scalar (W : XWorld S v α) (r : L)
    (h : ∀ᶠ n in atTop, ‖r‖ ≤ exp (-(p n).score)) :
    W.Tap (algebraMap L _ r) p := by
  have : algebraMap L (Sig S L α) r = ofFun (fun _ => r) := by
    rw [IsScalarTower.algebraMap_apply L (α → L)]
    rfl
  rw [this]
  exact tap_held (h.mono fun _ hn => ⟨fun _ _ _ => rfl,fun _ => hn⟩)

lemma tap_zero (W : XWorld S v α) (p) : W.Tap 0 p := by
  simpa using W.tap_scalar (p := p) 0 (Eventually.of_forall (by intro; rw [norm_zero]; positivity))

lemma Tap.sub (h : W.Tap z p) (g : W.Tap w p) : W.Tap (z - w) p :=
  (h.both g).free fun _ hu => (hu.1.and hu.2).mono fun _ hx => Free.sub hx.1 hx.2

lemma Tap.neg (h : W.Tap z p) : W.Tap (-z) p := by simpa using (W.tap_zero p).sub h

lemma Tap.add (h : W.Tap z p) (g : W.Tap w p) : W.Tap (z+w) p := by simpa using h.sub g.neg

lemma Tap.mul {x : ℕ → S.Site} {a b : ℕ → ℝ}
    (h : W.Tap z (fun n => ⟨x n,a n⟩)) (g : W.Tap w (fun n => ⟨x n,b n⟩)) :
    W.Tap (z*w) (fun n => ⟨x n,a n+b n⟩) :=
  (h.both g).free fun _ hu => (hu.1.and hu.2).mono fun _ hx => Free.mul hx.1 hx.2

end XWorld

namespace XWorld

variable {x : S.Site} {a b : ℝ}

lemma Tap.lower (h : W.Tap z (rod x a)) (g : b ≤ a) : W.Tap z (rod x b) :=
  h.weaken (Eventually.of_forall fun _ => ⟨rfl,g⟩)

lemma Tap.mul_rod (h : W.Tap z (rod x a)) (g : W.Tap w (rod x b)) : W.Tap (z*w) (rod x (a+b)) :=
  Tap.mul (x := fun _ => x) (a := fun _ => a) (b := fun _ => b) h g

lemma Tap.root (h : W.Tap z (rod x b)) (k : ℕ) (hk : 0 < k)
    (g : W.Tap (z^k) (rod x (k*a))) : W.Tap z (rod x a) :=
  (h.both g).free fun _ hu => (hu.1.and hu.2).mono fun _ hx => Free.root k hk hx.1 hx.2

lemma Tap.bridge {x y : ℝ} {p b : ℕ → ℝ}
    (h : W.Tap z (rod (S.core x) a))
    (g : W.Tap z (fun n => ⟨S.core (p n),b n⟩))
    {d} (hd : ∀ᶠ n in atTop, ∃ t ∈ Ioo (0:ℝ) 1,
      y = (1-t)*x+t*p n ∧ d < (1-t)*a+t*b n) :
    W.Tap z (rod (S.core y) d) := by
  refine (h.both g).free fun _ hu => ?_
  filter_upwards [hu.1,hu.2,hd] with n hx hy ht
  obtain ⟨t,ht,rfl,hb⟩ := ht
  exact Free.bridge hx hy ht hb

variable {r : Row S L} {s : Shape S.Site}

lemma Exposes.lo (h : W.Exposes r z s) :
    W.Tap (z - variableAt r) (fun n => (s n).lo) :=
  Can.map h (fun _ hm => Eventually.of_forall fun _ => ⟨_,hm,.inr ⟨rfl,fits_refl _⟩⟩)

lemma Exposes.row (h : W.Exposes r z s) {p}
    (g : ∀ᶠ n in atTop, ∃ q ∈ (s n).B.pairs, (p n).Fits q) :
    W.Tap (variableAt r) p :=
  Can.map h (fun _ hm => g.mono fun _ hx => ⟨_,hm,.inl ⟨rfl,hx⟩⟩)

end XWorld

variable {F : Frame S}

namespace XWorld

def Tapped (W : XWorld S v α) (F : Frame S) (z : Sig S L α) (T : Lines F) :=
  ∀ p ∈ T, W.Tap z (plot F p)

variable {T : Lines F}

lemma Tapped.insert (h : W.Tapped F z T) {p} (g : W.Tap z (plot F p)) :
    W.Tapped F z (insert p T) := by simpa [Tapped,g] using h

lemma Tapped.acquire (h : W.Tapped F z T) :
    W.Can 0 (fun t => ∀ᶠ n in atTop, ∀ p ∈ T, Has t n z (plot F p n)) := by
  induction T using Finset.induction_on with
  | empty => exact can_of fun _ _ => by simp
  | @insert p T _ ih =>
    have g := (h p (by simp)).can.pair (ih (fun q hq => h q (by simp [hq])))
      (fun _ _ le hx => hx.mono le)
    rw [add_zero] at g
    exact g.map fun _ hu => (hu.1.and hu.2).mono fun n hn => by simpa using hn

omit [Finite α] [Nonempty α] in
private lemma licensed_has {t : Tape S L α} {n} {A : Book F.M}
    (h : Licensed T A n) (g : ∀ p ∈ T, Has t n z (plot F p n)) :
    HasBook t n z (A.map F.site) := by
  intro q hq; rw [pairs_map] at hq
  obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨p,hp,fit⟩ := h q hq'
  obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hp
  exact has_weaken (g p hp') (fits_map fit F.site)

omit [Finite α] in
private lemma from_book {t : Tape S L α} {n A}
    (h : HasBook t n z A) : vars z ⊆ used t := by
  obtain ⟨p,hp⟩ := A.pairs_nonempty
  exact has_used (h p hp)

/-- A recipe can be executed, virtually or (if physical)
at a fresh physical row. -/
lemma Tapped.ready (h : W.Tapped F z T) (R : Recipe F T) :
    W.Ready z (design F R.s) := by
  refine h.acquire.ready fun u hu => ?_
  have step := (R.good.and hu).mono fun n hn =>
    And.intro hn.1.1 (licensed_has hn.1.2 hn.2)
  have sub := from_book step.exists.choose_spec.2
  exact ⟨sub, fun r hr => W.eng.split W.good r z hr (fun x => hr (sub x)) F R.A R.s step R.bill⟩

lemma Tapped.buy (h : W.Tapped F z T) (A : ℕ → Book F.M) (p : Line F.M)
    (g : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ Licensed T (A n) n)
    {b} (hb : AtMost (fun n => tapBill F (A n) (p n)) b) :
    W.Can b (Lit z (plot F p)) := by
  refine h.acquire.tap fun u hu => ?_
  have step := (g.and hu).mono fun n hn => And.intro hn.1.1 (licensed_has hn.1.2 hn.2)
  exact ⟨from_book step.exists.choose_spec.2,W.eng.tap W.good F A p step b hb⟩

variable {r : Row S L} {s : Shape F.M} {p : Line F.M}

lemma Exposes.lo_line (h : W.Exposes r z (design F s))
    (g : ∀ᶠ n in atTop, (p n).Fits (s n).lo) :
    W.Tap (z - variableAt r) (plot F p) :=
  h.lo.weaken (g.mono fun _ hn => fits_map hn _)

lemma Exposes.row_line (h : W.Exposes r z (design F s))
    (g : ∀ᶠ n in atTop, Under (p n) (s n).B.pairs) :
    W.Tap (variableAt r) (plot F p) := by
  refine h.row ?_
  filter_upwards [g] with n hn
  obtain ⟨q,hq,fit⟩ := hn
  refine ⟨q.map F.site,?_,fits_map fit F.site⟩
  rw [design,Split.map]
  simpa [pairs_map] using Finset.mem_image_of_mem (Pair.map F.site) hq

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Evaluation -/

/-!
# Evaluation algebras in a world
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

variable (W)

def yard (x : ℝ) : Yard L (Sig S L α) where
  High z a := W.Tap z (rod (S.core x) a)
  scalar r _ h := W.tap_scalar r (Eventually.of_forall fun _ => h)
  weaken h g := h.lower g
  sub h g := h.sub g
  mul h g := h.mul_rod g
  root n hn h g := h.root n hn g

/-- Evaluable at x (finite height tap). -/
def Eval (x : ℝ) (z : Sig S L α) : Prop :=
  ∃ a, W.Tap z (rod (S.core x) a)

def A (x : ℝ) : Type := SeparationQuotient (W.yard x).Part

instance (x) : NormedCommRing (W.A x) := by unfold A; infer_instance

instance (x) : NormedAlgebra L (W.A x) :=
  SeparationQuotient.instNormedAlgebra (E := (W.yard x).Part) L

open SeparationQuotient

def point (x) : (W.yard x).Part →ₐ[L] W.A x where
  toFun := SeparationQuotient.mk
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

lemma point_on (x) : Function.Surjective (W.point x) := surjective_mk

lemma norm_point (x q) : ‖W.point x q‖ = ‖q‖ := norm_mk q

lemma norm_unit (x) : ‖(1 : W.A x)‖ ≤ 1 := by
  rw [← map_one (W.point x), W.norm_point]
  exact (W.yard x).unit

lemma ultra (x) (a b : W.A x) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
  obtain ⟨a,rfl⟩ := W.point_on _ a
  obtain ⟨b,rfl⟩ := W.point_on _ b
  rw [← map_add,norm_point,norm_point,norm_point]
  exact (W.yard x).ultra a b

lemma power (x) (a : W.A x) (n : ℕ) (hn : 0 < n) : ‖a^n‖ = ‖a‖^n := by
  obtain ⟨a,rfl⟩ := W.point_on _ a
  rw [← map_pow,norm_point,norm_point]
  exact (W.yard x).power a n hn

instance (x) : IsUltrametricDist (W.A x) := ⟨by
  intro a b c
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  simpa using W.ultra x (a-b) (b-c)⟩

/-- Value, meaningful for evaluable signals. -/
def val (x) (z : Sig S L α) : W.A x :=
  if h : W.Eval x z then W.point x ⟨z,h⟩ else 0

variable {W} {x a : ℝ}

lemma Eval.val (h : W.Eval x z) : W.val x z = W.point x ⟨z,h⟩ := dite_eq_left h

lemma Tap.eval (h : W.Tap z (rod (S.core x) a)) : W.Eval x z := ⟨a,h⟩

lemma Tap.norm_le (h : W.Tap z (rod (S.core x) a)) : ‖W.val x z‖ ≤ exp (-a) := by
  rw [h.eval.val,norm_point]; exact (W.yard x).norm_le h

lemma Eval.tap (h : W.Eval x z) (g : ‖W.val x z‖ < exp (-a)) :
    W.Tap z (rod (S.core x) a) := by
  rw [h.val,norm_point] at g
  exact (W.yard x).of_lt g

variable (W)

lemma exists_eval (x) (a : W.A x) : ∃ z, W.Eval x z ∧ W.val x z = a := by
  obtain ⟨⟨z,hz⟩,rfl⟩ := W.point_on _ a
  exact ⟨z,hz,dite_eq_left hz⟩

lemma eval_zero (x) : W.Eval x 0 := ⟨0,W.tap_zero _⟩

lemma val_zero (x) : W.val x 0 = 0 := by
  rw [(W.eval_zero x).val]; exact map_zero (W.point x)

lemma eval_scalar (x) (r : L) : W.Eval x (algebraMap L _ r) :=
  (W.yard x).bounded.algebraMap_mem _

lemma val_scalar (x) (r : L) : W.val x (algebraMap L _ r) = algebraMap L _ r := by
  rw [(W.eval_scalar x r).val]; exact (W.point x).commutes r

lemma eval_one (x) : W.Eval x 1 := by simpa using W.eval_scalar x 1

lemma val_one (x) : W.val x 1 = 1 := by simpa using W.val_scalar x 1

variable {W}

lemma Eval.add (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z + w) :=
  (W.yard x).bounded.add_mem hz hw

lemma Eval.val_add (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z + w) = W.val x z + W.val x w := by
  rw [(hz.add hw).val, hz.val, hw.val, ← map_add]; rfl

lemma Eval.sub (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z - w) :=
  (W.yard x).bounded.sub_mem hz hw

lemma Eval.val_sub (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z - w) = W.val x z - W.val x w := by
  rw [(hz.sub hw).val, hz.val, hw.val, ← map_sub]; rfl

lemma Eval.mul (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z * w) :=
  (W.yard x).bounded.mul_mem hz hw

lemma Eval.val_mul (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z * w) = W.val x z * W.val x w := by
  rw [(hz.mul hw).val, hz.val, hw.val, ← map_mul]; rfl

lemma Eval.neg (hz : W.Eval x z) : W.Eval x (-z) :=
  (W.yard x).bounded.neg_mem hz

lemma Eval.val_neg (hz : W.Eval x z) : W.val x (-z) = -W.val x z := by
  rw [hz.neg.val, hz.val, ← map_neg]; rfl

lemma Eval.smul (hz : W.Eval x z) (r : L) : W.Eval x (r • z) :=
  (W.yard x).bounded.smul_mem hz r

lemma Eval.val_smul (hz : W.Eval x z) (r : L) : W.val x (r • z) = r • W.val x z := by
  rw [(hz.smul r).val,hz.val,← map_smul]; rfl

lemma Eval.zero_iff (hz : W.Eval x z) :
    W.val x z = 0 ↔ ∀ h, W.Tap z (rod (S.core x) h) :=
  ⟨fun he _ => hz.tap (by rw [he,norm_zero]; positivity), fun g =>
    norm_le_zero_iff.mp (exp_test le_rfl fun a _ => (g a).norm_le)⟩

/-- Evaluability along a segment between evaluable endpoints. -/
lemma Eval.bridge {y t : ℝ} (hx : W.Eval x z) (hy : W.Eval y z) (ht : t ∈ Ioo x y) :
    W.Eval t z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let r := (t-x)/(y-x)
  rcases ht with ⟨h1,h2⟩
  exact ⟨(1-r)*a+r*b-1, ha.bridge (p := fun _ => y) (b := fun _ => b) hb
    (Eventually.of_forall fun _ => ⟨r,⟨by cash,by cash⟩,by cash,by cash⟩)⟩

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual
