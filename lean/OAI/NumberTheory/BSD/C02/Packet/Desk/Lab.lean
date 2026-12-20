module

public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Attach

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

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

/-!
An anchored tape is a multiset of probes (queries) addressed to signals
all available in a configuration at an anchor. A lab prices such pairs of
valid configuration and tape. This file isolates just the structure needed
to obtain an exact flow price. We handle the probe-world semantics separately.
-/

structure Query (P : Ports) (α : Type) where
  d : ℝ
  l : P.Label
  f : α → P.Val l

abbrev Tape (P : Ports) (α : Type) := Multiset (Query P α)

namespace Tape

def pull (g : β → α) : Tape P α →+ Tape P β where
  toFun := Multiset.map (fun q => ⟨q.d,q.l,q.f ∘ g⟩)
  map_zero' := rfl
  map_add' _ _ := Multiset.map_add _ _ _

def prod (w : Tape P α) (u : Tape P β) : Tape P (α × β) :=
  pull Prod.fst w + pull Prod.snd u

abbrev read (d : ℝ) (l : P.Label) (f : α → P.Val l) : Tape P α := {⟨d,l,f⟩}

inductive Mix (s : ℝ) : Tape P α → Tape P α → Tape P α → Prop where
  | refl (w) : Mix s w w w
  | add {w₁ w₂ w₃ u₁ u₂ u₃} :
      Mix s w₁ w₂ w₃ → Mix s u₁ u₂ u₃ → Mix s (w₁+u₁) (w₂+u₂) (w₃+u₃)
  | read (d e : ℝ) (l : P.Label) (f : α → P.Val l) :
      Mix s (read d l f) (read e l f) (read ((1-s)*d+s*e) l f)

lemma pull_mem (w : Tape P α) (g : β → α) (q : Query P β) :
    q ∈ pull g w ↔ ∃ t ∈ w, (⟨t.d,t.l,t.f ∘ g⟩ : Query P β) = q :=
  Multiset.mem_map

lemma pull_read (g : β → α) (d l f) :
    pull g (read (P := P) d l f) = read d l (f ∘ g) := rfl

lemma pull_pull {w : Tape P α} (f : β → α) (g : Ω → β) :
    pull g (pull f w) = pull (f ∘ g) w :=
  Multiset.map_map _ _ _

lemma Mix.pull {s} {w₁ w₂ w₃ : Tape P α} (h : Mix s w₁ w₂ w₃) (g : β → α) :
    Mix s (pull g w₁) (pull g w₂) (pull g w₃) := by
  induction h with
  | refl => exact .refl _
  | add _ _ a b => simpa using a.add b
  | read d e l f => exact .read d e l (f ∘ g)

end Tape

structure Legit (h : ℝ) (x : Config O S K α) (w : Tape P α) : Prop where
  valid : x.Valid
  held : ∀ q ∈ w, x.Holds (S.core h) q.f

/-- Assign prices to anchored tapes. -/
structure Lab (C : Costs O S K) (v : Flavor K) (P : Ports) where
  cost {α : Type} [Finite α] [Nonempty α] :
    ℝ → Config O S K α → Tape P α → ℝ
  base {α : Type} [Finite α] [Nonempty α] (h) {x : Config O S K α} (hx : x.Valid) :
    cost h x 0 = C.cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {h} {x : Config O S K α} {w} (hx : Legit h x w)
    {y : Config O S K β} {u} (hy : Legit h y u) :
    cost h (x.prod y) (w.prod u) = cost h x w + cost h y u
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {h} {x : Config O S K α} {w} (hx : Legit h x w) (e : β ≃ α) :
    cost h (Mill.Config.pull e x) (Tape.pull e w) = cost h x w
  mono {α : Type} [Finite α] [Nonempty α]
    {h} {x y : Config O S K α} {w u} (hx : Legit h x w) (hy : Legit h (x+y) (w+u)) :
    cost h x w ≤ cost h (x+y) (w+u)
  free {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config O S K α} {w} (hx : Legit h x w)
    {p : S.Site} {A : Type} {f : α → A} (hp : x.Holds p f) :
    cost h (x + record p f) w = cost h x w
  convex {α : Type} [Finite α] [Nonempty α]
    {h} {x y z : Config O S K α} {w u r}
    (hx : Legit h x w) (hy : Legit h y u) (hz : Legit h z r)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (mix : Mix s x y z) (tm : Tape.Mix s w u r) :
    cost h z r ≤ (1-s)*cost h x w + s*cost h y u
  anchor {α : Type} [Finite α] [Nonempty α]
    {h k} {x : Config O S K α} {w} (hx : Legit h x w) (hy : Legit k x w) :
    cost h x w = cost k x w
  exact {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config O S K α} {w} (hx : Legit h x w)
    {d : ℝ} {l : P.Label} {f : α → P.Val l}
    (ha : x.Holds (S.core h) f) (hd : x.Holds (S.core d) f) :
    cost h x (w + Tape.read d l f) ≤ cost h x w
  shallow {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config O S K α} {w} (hx : Legit h x w)
    {d e : ℝ} {l : P.Label} {f : α → P.Val l}
    (hf : (⟨e,l,f⟩ : Query P α) ∈ w) (hde : d ≤ e) :
    cost h x (w + Tape.read d l f) ≤ cost h x w
  diff {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config O S K α} {w} (hx : Legit h x w)
    {d : ℝ} {l : P.Label} {f g : α → P.Val l}
    (hf : (⟨d,l,f⟩ : Query P α) ∈ w) (hg : (⟨d,l,g⟩ : Query P α) ∈ w) :
    cost h x (w + Tape.read d l (f-g)) ≤ cost h x w

namespace Legit
omit [NumberField K]
variable {h : ℝ} {x y : Config O S K α} {w u : Tape P α}

lemma add_cfg (a : Legit h x w) (hy : y.Good) : Legit h (x+y) w :=
  ⟨a.valid.add hy, fun q hq => (a.held q hq).add⟩

lemma left (a : Legit h x (w+u)) : Legit h x w :=
  ⟨a.valid, fun q hq => a.held q (Multiset.mem_add.mpr (.inl hq))⟩

lemma right (a : Legit h x (w+u)) : Legit h x u :=
  ⟨a.valid, fun q hq => a.held q (Multiset.mem_add.mpr (.inr hq))⟩

end Legit

namespace Lab
variable [Finite α] [Nonempty α] {h : ℝ} {x y : Config O S K α} {w u : Tape P α}
  (L : Lab C v P)

lemma mono_cfg (hx : Legit h x w) (hy : y.Good) :
    L.cost h x w ≤ L.cost h (x+y) w := by
  simpa using L.mono hx (y := y) (u := 0) (by simpa using hx.add_cfg hy)

lemma mono_tape (hx : Legit h x (w+u)) : L.cost h x w ≤ L.cost h x (w+u) := by
  simpa using L.mono hx.left (y := 0) (u := u) (by simpa using hx)

lemma chord (h : ℝ) (w : Tape P α) :
    ChordCompatible (fun x => Legit h x w) (fun x => L.cost h x w) where
  valid := Legit.add_cfg
  mono := L.mono_cfg
  free hx hp := L.free hx hp
  convex x y z s m := L.convex x y z s m (.refl _)

lemma same (hx : Legit h x w) (hy : Legit h y w) (m : Match x y) :
    L.cost h x w = L.cost h y w :=
  m.eq_of (L.chord h w) hx hy

end Lab

/-- The empty-probe lab. -/
def simpleLab (C : Costs O S K) (v : Flavor K) : Lab C v plain where
  cost _ x _ := C.cost v x
  base _ _ _ := rfl
  prod hx _ _ hy := C.prod v hx.valid hy.valid
  pull hx e := C.pull v hx.valid e
  mono hx hy := C.mono v hx.valid (good_add.mp hy.valid.good).2
  free hx _ _ _ hp := C.free v hx.valid hp
  convex hx hy _ _ hs m _ := C.convex v hx.valid hy.valid hs m
  anchor _ _ := rfl
  exact _ _ _ _ _ _ := le_rfl
  shallow _ _ _ _ _ _ _ := le_rfl
  diff _ _ _ _ _ _ _ := le_rfl


end

section


open BSD.C02.Mill.Config
open Flow (Ports Test Read)

variable {P : Ports} {α β : Type}

@[elab_as_elim] lemma test_cases (R : Test P α → Prop)
    (zero : R 0)
    (add : ∀ t u, R t → R u → R (t+u))
    (exact : ∀ (d : ℝ) {A : Type} (f : α → A), R (.exact d f))
    (probe : ∀ d l f, R (.probe d l f)) (t) : R t := by
  induction t using Test.induction with
  | zero => exact zero
  | step r t ih =>
    apply add _ _ _ ih
    rcases r with ⟨d,_|l,f⟩
    · exact exact d f
    · exact probe d l f

lemma test_contains {t : Test P α} {r} (hr : r ∈ t) : ∃ u, t = {r} + u := by
  obtain ⟨u,h⟩ := Multiset.exists_cons_of_mem (show _ ∈ t.reads from hr)
  exact ⟨u,h.trans (Multiset.singleton_add ..).symm⟩

def foldTest {M : Type*} [AddCommMonoid M] (F : Read P α → M) :
    Test P α →+ M where
  toFun t := (t.reads.map F).sum
  map_zero' := rfl
  map_add' t u := by
    rw [show (t+u).reads = t.reads + u.reads from rfl,
      Multiset.map_add, Multiset.sum_add]

lemma fold_single {M : Type*} [AddCommMonoid M] (F : Read P α → M) (r) :
    foldTest F {r} = F r := Multiset.sum_singleton _

/-- Probe queries. -/
def tape : Test P α →+ Tape P α :=
  foldTest fun
    | ⟨_,.exact _,_⟩ => 0
    | ⟨d,.probe l,f⟩ => Tape.read d l f

variable (S : Scene) (K : Type) [Field K]

/-- Exact records. -/
def manifest : Test P α →+ Config O S K α :=
  foldTest fun
    | ⟨d,.exact _,f⟩ => send d f
    | ⟨_,.probe _,_⟩ => 0

@[simp] lemma tape_exact (d : ℝ) (f : α → β) : tape (P := P) (.exact d f) = 0 := by
  rw [tape, Test.exact, fold_single]; rfl

@[simp] lemma tape_probe (d l) (f : α → P.Val l) :
    tape (.probe d l f) = Tape.read d l f := by
  rw [tape, Test.probe, fold_single]; rfl

@[simp] lemma manifest_exact (d : ℝ) (f : α → β) :
    manifest (O := O) S K (P := P) (.exact d f) = send d f := by
  rw [manifest, Test.exact, fold_single]; rfl

@[simp] lemma manifest_probe (d l) (f : α → P.Val l) :
    manifest (O := O) S K (.probe d l f) = 0 := by
  rw [manifest, Test.probe, fold_single]; rfl

lemma good_manifest (t : Test P α) : (manifest (O := O) S K t).Good := by
  induction t using test_cases <;> simp [*]

lemma tape_pull (t : Test P α) (f : β → α) :
    tape (t.pull f) = Tape.pull f (tape t) := by
  induction t using test_cases <;> simp [*, Tape.pull_read]

lemma manifest_pull (t : Test P α) (f : β → α) :
    manifest (O := O) S K (t.pull f) = pull f (manifest (O := O) S K t) := by
  induction t using test_cases <;> simp [*]

lemma tape_contains {t : Test P α} {d l f} (h : Read.probe d l f ∈ t) :
    (⟨d,l,f⟩ : Query P α) ∈ tape t := by
  obtain ⟨u,e⟩ := test_contains h
  rw [show t = Test.probe d l f + u from e, map_add, tape_probe]
  simp [Tape.read]

lemma manifest_holds {t : Test P α} {d} {f : α → β} (h : Read.exact d f ∈ t) :
    (manifest (O := O) S K t).Holds (S.core d) f := by
  obtain ⟨u,e⟩ := test_contains h
  rw [show t = Test.exact d f + u from e, map_add, manifest_exact]
  exact holds_record.add

lemma plain_tape (t : Exact α) : tape t = 0 := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma widen_tape (t : Exact α) : tape (P := P) (widen t) = 0 := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma widen_manifest (t : Exact α) :
    manifest (O := O) S K (P := P) (widen t) = manifest (O := O) S K t := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma manifest_scale (t : Test P α) {r : ℝ} (hr : 0 ≤ r) :
    manifest (O := O) S K (t.retime (r * ·)) = scale r (manifest (O := O) S K t) := by
  induction t using test_cases with
  | exact =>
    rw [Test.exact_retime, manifest_exact, manifest_exact, scale_send hr]
  | _ => simp [*]

lemma manifest_shift (t : Test P α) (r : ℝ) :
    manifest (O := O) S K (t.shift r) = shift r (manifest (O := O) S K t) := by
  induction t using test_cases <;> simp [*]

lemma tape_mix (t : Test P α) (s a b : ℝ) :
    Tape.Mix s (tape (t.shift a)) (tape (t.shift b)) (tape (t.shift ((1-s)*a+s*b))) := by
  induction t using test_cases with
  | probe d l f =>
    simp only [Test.probe_shift,tape_probe]
    rw [show d + ((1-s)*a+s*b) = (1-s)*(d+a)+s*(d+b) by ring]
    exact .read ..
  | add _ _ x y => simpa using x.add y
  | _ => simp [Tape.Mix.refl]


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

section

variable {x y : Config O S K Ω} {h : ℝ} {p : Ω → α}

/-- The port signal is available. -/
structure Plug (h : ℝ) (x : Config O S K Ω) (p : Ω → α) : Prop where
  valid : x.Valid
  port : x.Holds (S.core h) p

/-- Installing the exact part. -/
def stage (x : Config O S K Ω) (p : Ω → α) (t : Test P α) :=
  x + pull p (manifest (O := O) S K t)

omit [NumberField K]

lemma Plug.add (hx : Plug h x p) (hy : y.Good) : Plug h (x+y) p :=
  ⟨hx.valid.add hy, hx.port.add⟩

lemma Plug.stage (hx : Plug h x p) (t : Test P α) : Plug h (stage x p t) p :=
  hx.add ((good_pull _).mpr (good_manifest _ _ _))

lemma Plug.legit (hx : Plug h x p) (w : Tape P α) : Legit h x (Tape.pull p w) := by
  refine ⟨hx.valid, ?_⟩
  intro q hq
  obtain ⟨r,_,rfl⟩ := (Tape.pull_mem ..).mp hq
  exact hx.port.comp r.f

@[simp] lemma stage_zero : stage x p (0 : Test P α) = x := by simp [stage]

lemma stage_add (t u : Test P α) : stage x p (t+u) = stage (stage x p t) p u := by
  simp [stage,add_assoc]

lemma stage_exact (d) (f : α → β) :
    stage x p (Test.exact d f : Test P α) = x + send d (f ∘ p) := by
  rw [stage, manifest_exact, pull_send]

lemma stage_probe (d) (l : P.Label) (f : α → P.Val l) :
    stage x p (.probe d l f) = x := by simp [stage]

lemma stage_holds {t : Test P α} {d} {f : α → β} (g : Read.exact d f ∈ t) :
    (stage x p t).Holds (S.core d) (f ∘ p) :=
  ((manifest_holds S K g).pull p).add_left

lemma Plug.recover [Finite Ω] (hx : Plug h x p) {t : Test P α}
    {d} {f : α → β} (hd : h ≤ d) (g : t.Determines d f) :
    RD (BuildDesk.stage x p t) (S.core d) (f ∘ p) := by
  apply RD.separated
  intro i j ne
  have : ¬ t.Agree d (p i) (p j) := fun a => ne (g a)
  unfold Test.Agree at this
  push Not at this
  obtain ⟨e,he,A,u,m,n⟩ := this
  exact ⟨A,u ∘ p, RD.between (RD.holds ((hx.stage t).port.comp u))
    (RD.holds (stage_holds m)) hd he,n⟩

end

namespace Lab

variable [Finite Ω] [Nonempty Ω] (L : Lab C v P)

/-- Price of tests installed with a plug. -/
def meter (h : ℝ) (x : Config O S K Ω) (p : Ω → α) (t : Test P α) :=
  L.cost h (stage x p t) (Tape.pull p (tape t))

variable {x y : Config O S K Ω} {h : ℝ} {p : Ω → α} {t u : Test P α}

lemma meter_plain (hx : Plug h x p) (ht : tape t = 0) :
    L.meter h x p t = C.cost v (stage x p t) := by
  rw [meter, ht, map_zero, L.base h (hx.stage t).valid]

lemma meter_add (hx : Plug h x p) (t u : Test P α) :
    L.meter h x p t ≤ L.meter h x p (t+u) := by
  have g := (hx.stage (t+u)).legit (tape (t+u))
  unfold meter
  rw [stage_add,map_add,map_add] at g ⊢
  exact L.mono ((hx.stage t).legit _) g

lemma meter_add_plain (ht : tape t = 0) (u : Test P α) :
    L.meter h x p (t+u) = L.meter h (stage x p t) p u := by
  simp [meter,stage_add,ht]

lemma meter_same (hx : Plug h x p) (hy : Plug h y p) (m : Match x y) (t : Test P α) :
    L.meter h x p t = L.meter h y p t :=
  L.same ((hx.stage t).legit _) ((hy.stage t).legit _) (m.add_right _)

lemma meter_anchor {k : ℝ} (hx : Plug h x p) (hy : Plug k x p) (t : Test P α) :
    L.meter h x p t = L.meter k x p t :=
  L.anchor ((hx.stage t).legit _) ((hy.stage t).legit _)

lemma meter_recover (hx : Plug h x p) {d} {f : α → β}
    (hr : RD (stage x p t) (S.core d) (f ∘ p)) :
    L.meter h x p (t + Test.exact d f) = L.meter h x p t := by
  unfold meter
  rw [map_add, tape_exact, add_zero]
  apply L.same ((hx.stage _).legit _) ((hx.stage _).legit _)
  rw [stage_add,stage_exact]
  exact hr.cert.symm

lemma meter_query (d l f) :
    L.meter h x p (t + Test.probe d l f) =
      L.cost h (stage x p t) (Tape.pull p (tape t) + Tape.read d l (f ∘ p)) := by
  rw [meter,stage_add,stage_probe,map_add,tape_probe,map_add,Tape.pull_read]

lemma meter_probe_free (hx : Plug h x p) {d l} {f : α → P.Val l}
    (hp : (stage x p t).Holds (S.core d) (f ∘ p)) :
    L.meter h x p (t + Test.probe d l f) ≤ L.meter h x p t := by
  rw [meter_query]
  exact L.exact ((hx.stage t).legit _) ((hx.stage t).port.comp f) hp

lemma meter_probe_exact (hx : Plug h x p) (t : Test P α) (d l f) :
    L.meter h x p (t + Test.probe d l f) ≤ L.meter h x p (t + Test.exact d f) := by
  apply (L.meter_add hx _ (Test.exact d f)).trans
  rw [add_right_comm]
  exact L.meter_probe_free hx (stage_holds (by simp))

lemma meter_majorant (t : Test P α) :
    ∃ u : Test P α, tape u = 0 ∧
      ∀ {h} {x : Config O S K Ω} {p}, Plug h x p → ∀ a,
        L.meter h x p (a+t) ≤ L.meter h x p (a+u) := by
  induction t using test_cases with
  | zero => exact ⟨_,map_zero _,fun _ _ => le_rfl⟩
  | add t t' ih ik =>
    obtain ⟨u,hu,g⟩ := ih
    obtain ⟨u',hu',g'⟩ := ik
    refine ⟨u+u', by simp [hu,hu'], fun hx a => ?_⟩
    rw [← add_assoc]
    apply (g' hx _).trans
    rw [add_right_comm, add_comm u u', ← add_assoc]
    exact g hx _
  | exact => exact ⟨_,tape_exact _ _,fun _ _ => le_rfl⟩
  | probe d l f => exact ⟨_,tape_exact _ _, fun hx a => L.meter_probe_exact hx a d l f⟩

omit [Finite Ω] [Nonempty Ω] in
lemma tape_has (p : Ω → α) {d l f} (hf : Read.probe d l f ∈ t) :
    (⟨d,l,f ∘ p⟩ : Query P Ω) ∈ Tape.pull p (tape t) :=
  (Tape.pull_mem ..).mpr ⟨_,tape_contains hf,rfl⟩

lemma meter_can (hx : Plug h x p) {r} (g : t.Can r) (hd : h ≤ r.depth) (a : Test P α) :
    L.meter h x p (t+a+{r}) ≤ L.meter h x p (t+a) := by
  induction g generalizing a with
  | @determined r hg =>
    have rd : RD (stage x p (t+a)) (S.core r.depth) (r.fn ∘ p) := by
      rw [stage_add]; exact (hx.recover hd hg).add
    rcases r with ⟨d,_|l,f⟩
    · exact (L.meter_recover hx rd).le
    · exact (L.meter_probe_exact hx _ d l f).trans (L.meter_recover hx rd).le
  | @givenProbe d e l f hde hg =>
    change L.meter _ _ _ (_ + Test.probe d l f) ≤ _
    rw [meter_query]
    exact L.shallow ((hx.stage _).legit _) (tape_has _ (Test.mem_add.mpr (.inl hg))) hde
  | @subProbe d l f g _ _ i j =>
    change L.meter _ _ _ (_ + Test.probe d l (f-g)) ≤ _
    apply (L.meter_add hx _ (Test.probe d l f + Test.probe d l g)).trans
    rw [add_right_comm, meter_query]
    have r : (f-g) ∘ p = f ∘ p - g ∘ p := rfl
    rw [r]
    apply (L.diff ((hx.stage _).legit _) (tape_has _ (by simp)) (tape_has _ (by simp))).trans
    apply le_trans _ (i hd a)
    simpa [meter, Test.probe, add_assoc] using j hd (a + Test.probe d l f)

lemma meter_mono (hx : Plug h x p) (g : u ≤ t) (hd : ∀ r ∈ u, h ≤ r.depth) :
    L.meter h x p u ≤ L.meter h x p t := by
  apply (L.meter_add hx _ t).trans
  rw [add_comm]
  induction u using Test.induction with
  | zero => simp
  | step r u ih =>
    have m : r ∈ ({r} + u) := by simp
    rw [add_comm _ u, ← add_assoc]
    exact (L.meter_can hx (g m) (hd r m) u).trans
      (ih (Test.add_le.mp g).2 (fun _ k => hd _ (by simp [k])))

variable [Finite Ω'] [Nonempty Ω']

lemma meter_iso (hx : Plug h x p) (E : Ω' ≃ Ω)
    (e : β → α) {p' : Ω' → β} (hp : e ∘ p' = p ∘ E) (t : Test P α) :
    L.meter h (Mill.Config.pull E x) p' (t.pull e) = L.meter h x p t := by
  unfold meter
  rw [← L.pull ((hx.stage t).legit _) E]
  rw [stage, stage, manifest_pull, map_add, Mill.Config.pull_pull, Mill.Config.pull_pull,
    tape_pull, Tape.pull_pull, Tape.pull_pull, hp]

lemma meter_prod (hx : Plug h x p) {y : Config O S K Ω'} {q : Ω' → β} (hy : Plug h y q)
    (t : Test P α) (u : Test P β) :
    L.meter h (x.prod y) (Prod.map p q) (t.pull Prod.fst + u.pull Prod.snd) =
      L.meter h x p t + L.meter h y q u := by
  unfold meter
  rw [← L.prod ((hx.stage t).legit _) ((hy.stage u).legit _)]
  simp only [stage, Mill.Config.prod, Tape.prod, map_add, manifest_pull, tape_pull,
    Mill.Config.pull_pull, Tape.pull_pull]
  rw [add_add_add_comm]
  rfl

lemma meter_convex {z : Config O S K Ω}
    (hx : Plug h x p) (hy : Plug h y p) (hz : Plug h z p)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (m : Mix s x y z)
    (t u : Test P α) (a b : ℝ) :
    L.meter h z p (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.meter h x p (t + u.shift a) + s*L.meter h y p (t + u.shift b) := by
  apply L.convex ((hx.stage _).legit _) ((hy.stage _).legit _) ((hz.stage _).legit _) hs
  · apply m.add
    apply Mix.pull
    simp only [map_add, manifest_shift]
    exact Mix.add (.refl _) (mix_shift_same ..)
  · apply Tape.Mix.pull
    simp only [map_add]
    exact Tape.Mix.add (.refl _) (tape_mix ..)

end Lab


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

namespace Reel

/-- We can establish an anchor at h redundantly. -/
def Anchor (x : Reel C Ω α) (h : ℝ) : Prop :=
  ∀ᶠ s in horizon, RD (x.shot s).cfg (S.core h) x.port

end Reel

namespace Lab

variable [Finite Ω] [Nonempty Ω]
variable (L : Lab C v P)

/-- Meter the reel using a particular anchor. May include additional
cost for establishing the anchor if it's not already recoverable. -/
def raw (x : Reel C Ω α) (h : ℝ) (t : Test P α) (s : Clock) :=
  L.meter h ((x.shot s).cfg + send h x.port) x.port t - (x.shot s).q

def mount (x : Reel C Ω α) (h : ℝ) (t : Test P α) := limUnder horizon (L.raw x h t)

variable {x : Reel C Ω α} {h : ℝ} {t : Test P α}

omit [NumberField K] [Finite Ω] [Nonempty Ω] in
lemma mount_plug {X : Config O S K Ω} (hx : X.Valid) (h : ℝ) (p : Ω → α) :
    Plug h (X + send h p) p :=
  ⟨hx.add good_send, holds_record.add_left⟩

lemma raw_add (hx : x.Pulse) (h : ℝ) (t u : Test P α) :
    L.raw x h t ≤ᶠ[horizon] L.raw x h (t+u) := by
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (L.meter_add (mount_plug (hx.valid hs) h x.port) t u) le_rfl

lemma raw_plain (hx : x.Roll) (h : ℝ) (ht : tape t = 0) :
    Tendsto (L.raw x h t) horizon (𝓝 (x.price v (send h id + manifest (O := O) S K t))) := by
  apply (hx.tendsto v (good_send.add (good_manifest _ _ _))).congr'
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [raw, L.meter_plain (mount_plug (hx.valid hs) _ _) ht, stage,
    Shot.bill, Reel.trial_cfg, Reel.trial_q, map_add, pull_full, add_assoc]

lemma majorant (t : Test P α) :
    ∃ u : Test P α, tape u = 0 ∧ ∀ x : Reel C Ω α, x.Roll → ∀ h,
      L.raw x h t ≤ᶠ[horizon] L.raw x h u := by
  obtain ⟨u,hu,g⟩ := L.meter_majorant (Ω := Ω) t
  refine ⟨u,hu,fun x hx h => ?_⟩
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (by simpa using g (mount_plug (hx.valid hs) h x.port) 0) le_rfl

private lemma lim_between {f g k : Clock → ℝ} (hl : Light f) {a b : ℝ}
    (ha : Tendsto g horizon (𝓝 a)) (hb : Tendsto k horizon (𝓝 b))
    (lo : g ≤ᶠ[horizon] f) (hi : f ≤ᶠ[horizon] k) :
    Tendsto f horizon (𝓝 (limUnder horizon f)) := by
  have h : ∀ᶠ s in horizon, f s ∈ Set.Icc (a-1) (b+1) := by
    filter_upwards [lo, hi, ha.eventually (le_mem_nhds (sub_lt_self a zero_lt_one)),
      hb.eventually (ge_mem_nhds (lt_add_of_pos_right b zero_lt_one))]
      with _ l r u v
    exact ⟨le_trans u l,le_trans r v⟩
  obtain ⟨_,_,t⟩ := hl.compact isCompact_Icc h
  rwa [t.limUnder_eq]

lemma tendsto_mount (hx : x.Roll) (h : ℝ) (t : Test P α) :
    Tendsto (L.raw x h t) horizon (𝓝 (L.mount x h t)) := by
  obtain ⟨u,g,k⟩ := L.majorant (Ω := Ω) t
  exact lim_between (hx.light.map (fun s =>
    L.meter h (s.cfg + send h x.port) x.port t - s.q))
    (L.raw_plain hx h (map_zero _)) (L.raw_plain hx h g)
    (by simpa using L.raw_add hx.toPulse h 0 t) (k x hx h)

lemma mount_plain (hx : x.Roll) (h : ℝ) (ht : tape t = 0) :
    L.mount x h t = x.price v (send h id + manifest (O := O) S K t) :=
  tendsto_nhds_unique (L.tendsto_mount hx h t) (L.raw_plain hx h ht)

lemma mount_anchor (hx : x.Roll) (ha : x.Anchor h) {k} (hb : x.Anchor k) (t : Test P α) :
    L.mount x h t = L.mount x k t := by
  apply tendsto_nhds_unique (L.tendsto_mount hx h t)
  refine (L.tendsto_mount hx k t).congr' ?_
  filter_upwards [Clock.eventually_ge 0, ha, hb] with s hs a b
  have u := mount_plug (hx.valid hs) h x.port
  have r := mount_plug (hx.valid hs) k x.port
  let g := @good_send O S K _ Ω α h x.port
  let j := @good_send O S K _ Ω α k x.port
  have z := r.add g
  rw [add_right_comm] at z
  unfold raw
  rw [L.meter_same u (u.add j) b.add.cert,
    L.meter_anchor (u.add j) z, L.meter_same r (r.add g) a.add.cert, add_right_comm]

lemma mount_mono (hx : x.Roll) {u : Test P α}
    (g : t ≤ u) (d : ∀ r ∈ t, h ≤ r.depth) :
    L.mount x h t ≤ L.mount x h u := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hx h t) (L.tendsto_mount hx h u)
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (L.meter_mono (mount_plug (hx.valid hs) _ _) g d) le_rfl

lemma mount_chase (hx : x.Roll) {y : Reel C Ω α} (hy : y.Roll)
    {d : ℝ} (c : Reel.Chase x y (manifest (O := O) S K t) d) (ht : tape t = 0)
    (h : ℝ) (u : Test P α) :
    L.mount x h (t+u) = L.mount y h u + d := by
  apply tendsto_nhds_unique (L.tendsto_mount hx h (t+u))
  refine ((L.tendsto_mount hy h u).add_const d).congr' ?_
  filter_upwards [Clock.eventually_ge 0, c.recover,c.fee] with s hs m q
  have g := (mount_plug (hx.valid hs) h x.port).stage t
  unfold raw
  rw [q,c.port,L.meter_add_plain ht u (x := (x.shot s).cfg + send h x.port)]
  rw [L.meter_same (mount_plug (hy.valid hs) h x.port) g]
  · ring
  · rw [stage,add_right_comm (x.shot s).cfg]
    exact m.add_right _

lemma raw_eq_meter {s : Clock} {X : Config O S K Ω} (g : Plug h X x.port)
    (m : Match X ((x.shot s).cfg + send h x.port)) (hs : (x.shot s).cfg.Valid)
    (t : Test P α) :
    L.raw x h t s = L.meter h X x.port t - (x.shot s).q := by
  rw [L.meter_same g (mount_plug hs _ _) m]; rfl

variable [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β}

lemma mount_prod (hx : x.Roll) (hy : y.Roll) (h : ℝ) (t : Test P α) (u : Test P β) :
    L.mount (x.prod y) h (t.pull Prod.fst + u.pull Prod.snd) =
      L.mount x h t + L.mount y h u := by
  apply tendsto_nhds_unique (L.tendsto_mount (hx.prod hy) h _)
  refine ((L.tendsto_mount hx h t).add (L.tendsto_mount hy h u)).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  have g := mount_plug (hx.valid hs) h x.port
  have j := mount_plug (hy.valid hs) h y.port
  rw [L.raw_eq_meter ⟨g.valid.prod j.valid,Reel.prod_holds g.port j.port⟩ _
    ((hx.prod hy).valid hs)]
  · rw [Reel.prod_port, Reel.prod_shot, Shot.q_prod, L.meter_prod g j, add_sub_add_comm]
    rfl
  · rw [Reel.prod_port, Reel.prod_shot, Shot.cfg_prod, Mill.Config.prod, map_add, map_add, add_add_add_comm]
    exact (match_prod h x.port y.port).add_left _

lemma mount_iso {e E} (i : x.Iso y e E) (hy : y.Roll) (h : ℝ) (t : Test P β) :
    L.mount x h (t.pull e) = L.mount y h t := by
  apply tendsto_nhds_unique (L.tendsto_mount (i.roll hy) h _)
  refine (L.tendsto_mount hy h t).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  unfold raw
  rw [← L.meter_iso (mount_plug (hy.valid hs) h y.port) E _ i.port t,
    map_add, pull_send, ← i.port, i.shot, Shot.cfg_pull, Shot.q_pull]
  have eq : send h (e ∘ x.port) = (send h x.port : Config O S K Ω) :=
    record_congr _ (fun a b => e.injective.eq_iff)
  rw [eq]

lemma mount_bound (x : Reel C Ω α) (hx : x.Roll) (h : ℝ) (t : Test P α) :
    ∃ b, ∀ y : Reel C Ω α, y.Roll → x.Reaches y → L.mount y h t ≤ b := by
  obtain ⟨u,p,q⟩ := L.majorant (Ω := Ω) t
  refine ⟨L.mount x h u, fun y hy r => ?_⟩
  apply (le_of_tendsto_of_tendsto (L.tendsto_mount hy h t) (L.tendsto_mount hy h u)
    (q y hy h)).trans
  rw [L.mount_plain hx h p, L.mount_plain hy h p]
  exact hx.reaches_le hy r v (good_send.add (good_manifest _ _ _))

end Lab


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
