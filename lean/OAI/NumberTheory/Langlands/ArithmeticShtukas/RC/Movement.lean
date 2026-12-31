module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.StripEdge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Socket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Plays
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Light
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Law.Closed

/-! # From admitted solutions to sparks -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

variable {B : Ac.{0}} [Abel B] [Tensor B] [Measured B]
  {b : TFun N B} {P : Bench B} {X : P.H} {ι : Type}
variable [Abel M] [Measured M] {p : Stage c.wire m b} {k : Kit c q.g}
    {x : ι → Mor X X}

section
variable (p : Stage c.wire m b) (P : Bench B)

abbrev Stage.lo (X : P.H) := p.low.emb.toAF.seq (P.S.left X)

abbrev Stage.hi (b : Book P.H) := P.S.toBiAF.pre b.incl p.act.emb.toAF

structure Tinder (p : Stage c.wire m b) (P : Bench B) (k : Kit c q.g)
    {X : P.H} (x : ι → Mor X X) where
  page : Book P.H
  has : page.Records (k.p.book.incl.seq (p.lo P X))
  wrote (j : ι) : page.Has ((P.S.right (p.low.emb k.p.battery)).map (x j))
  owl : AF page.ac R.N
  L : Loom P.H R.N
  thread : PairThread L (p.hi P page).flip ((tensorBi _).pre owl (AF.id _)).flip

end

namespace Tinder

variable (t : Tinder p P k x)
open Loom

abbrev note := t.page.record _ t.has
abbrev shadow := t.note.seq t.owl
abbrev mark := t.note k.p.h
abbrev target := t.shadow k.p.h
abbrev source := t.page.incl t.mark

abbrev here (j : ι) : Mor t.mark t.mark := ⟨_,t.wrote j⟩
abbrev y (j : ι) : Mor t.target t.target := t.owl.map (t.here j)
abbrev z (j : ι) : Mor t.source t.source := t.page.incl.map (t.here j)

def tag (Y : N) : t.L.Tag (P.S t.source (p.act.emb (c.wire Y))) (t.target ⊗ₒ c.wire Y) :=
  t.thread.tag (c.wire Y) t.mark

theorem arrow {Y Z : N} (a : Mor (c.wire Y) (c.wire Z)) :
    Edge (t.tag Y) (t.tag Z)
      ((P.S.left t.source).map (p.act.emb.map a)) (t.target ◁ₐ a) := by
  have h : Edge (t.tag Y) (t.tag Z)
      (P.S.map (t.page.incl.map (aid t.mark)) (p.act.emb.map a))
      ((t.owl.map (aid t.mark)) ⊗ₐ a) :=
    t.thread.map a (aid t.mark)
  rw [AF.map_aid,AF.map_aid] at h
  exact h

theorem letter (Y : N) (j : ι) :
    Edge (t.tag Y) (t.tag Y)
      ((P.S.right (p.act.emb (c.wire Y))).map (t.z j)) (t.y j ▷ₐ c.wire Y) := by
  have h : Edge (t.tag Y) (t.tag Y)
      (P.S.map (t.z j) (p.act.emb.map (aid (c.wire Y)))) (t.y j ▷ₐ c.wire Y) :=
    t.thread.map (aid _) (t.here j)
  rw [AF.map_aid] at h
  exact h

variable (f : Flame k t.shadow)

theorem eps :
    Edge (t.tag k.atom.z) (t.tag k.atom.n)
      ((P.S.left t.source).map (p.tie.cast k.atom.e)) (turn f.ε) :=
  t.thread.string k.E (k.p.wires.incl.seq c.wire.toAF) t.note
    (p.tie.decode P.S X P.meas p.low.scales k.readsE) f.e.turn


theorem gate :
    Edge (t.tag U) (t.tag V)
      ((P.S.left t.source).map (p.tie.cast q.g)) f.γ := by
  rw [← turn_turn f.γ]
  exact t.thread.string k.G (k.p.wires.incl.seq c.wire.toAF) t.note
    (p.tie.decode P.S X P.meas p.low.scales k.readsG) f.gT.turn

theorem stable (j : ι) : f.Stable (t.y j) := by
  exact (((t.letter _ j).seq (t.eps f)).eq_iff ((t.eps f).seq (t.letter _ j))).mp (by
    change P.S.map _ _ ≫ₐ P.S.map _ _ = P.S.map _ _ ≫ₐ P.S.map _ _
    simp only [← BiAF.map_seq,Mor.seq_aid,Mor.aid_seq])

theorem glow [Fintype ι] {s : Strip i U V ι} (h : s.Plays (q.on p) P x) :
    s.Glows f t.y := by
  have w : s.Plays (q.within p) P t.z := h.within.amp (p.low.emb k.p.battery)
  exact Strip.OK.edge (a := (q.within p).post (P.S.left t.source)) (b := q.flick f)
    t.tag (fun a => t.arrow (q.x.cast a)) (t.gate f) w (t.letter _)

end Tinder

/-- Compatibility of a stage with the combined active-low generic law. -/
@[expose] def Corner.Aligned (c : Corner R m) (p : Stage c.wire m b) : Prop :=
  observe p.low.emb.toAF p.act.emb.toAF = observe c.emb.toAF R.nGen

namespace Tinder

theorem shines (t : Tinder p P k x) (obs : own t.owl = observeBi (p.hi P t.page))
    (mass : len _ X = 1) (al : c.Aligned p) : k.Shines t.shadow := by
  let lo := k.p.book.incl.seq p.low.emb.toAF
  let hi := p.act.emb.toAF
  let K := P.S.toBiAF.pre (lo.seq (P.S.left X)) hi
  let H := (tensorBi _).pre lo hi
  have ownEq : own t.shadow = observeBi K :=
    congrArg (fun L => TLaw.pull L t.note) obs
  let e : BiAI K (H.post (P.S.left X)) :=
    ⟨fun _ _ => P.S.assoc ..,fun _ _ => P.S.assoc_nat (aid X) _ _⟩
  have prod : observeBi H = observe (k.p.book.incl.seq c.emb.toAF) R.nGen :=
    congrArg (fun L => TLaw.pull L k.p.book.incl) al
  apply Kit.Shines.of_own
  rw [ownEq,observeBi_iso e,← prod]
  funext t
  rw [observeBi_post H (P.meas.left_scales X),mass,one_mul]

end Tinder

variable [Fintype ι] [CaptureAPI] [RankGenerationAPI] [LengthComplete R.N]
    (att : Attains R.N) (adm : Admits p.act.emb P)
    (mass : len _ X = 1) (al : c.Aligned p)

include att adm mass al

open Filter in
theorem tinder : ∃ t : Tinder p P k x, k.Shines t.shadow := by
  have has := Book.records (k.p.book.incl.seq (p.lo P X))
  have wrote : ∀ᶠ a in Book.filter P.H, ∀ j,
      a.Has ((P.S.right (p.low.emb k.p.battery)).map (x j)) :=
    eventually_all.mpr (fun _ => Book.has _)
  obtain ⟨page, h, w⟩ := (has.and wrote).exists
  have r : Realizable (observeBi (p.hi P page)) := Realizable.pull adm page.incl
  obtain ⟨owl, obs⟩ := att.realize r
  have e : observeBi (p.hi P page).flip =
      observeBi ((tensorBi _).pre owl (AF.id _)).flip :=
    funext (fun s => congrFun obs.symm s.swap)
  obtain ⟨L,⟨thread⟩⟩ := pairThread e
  let t : Tinder p P k x := ⟨page,h,w,owl,L,thread⟩
  exact ⟨t,t.shines obs mass al⟩

variable [Abel N] [Measured N] {κ : Type} {L : κ → Strip i U V ι}
    (play : ∀ j, (L j).Plays (q.on p) P x)

include play

theorem Kit.Burns.sparks {δ : ℝ} (burn : k.Burns δ) : q.Sparks L δ := by
  obtain ⟨t,shine⟩ := tinder (k := k) (x := x) att adm mass al
  obtain ⟨f,fuel⟩ := burn.fuel shine
  exact ⟨k,t.shadow,f,t.y,fuel,t.stable f,fun j => t.glow f (play j)⟩


/-- Main movement lemma. If compiled strips are soluble on a unit
admitted battery of the aligned stage, they admit approximate rational
solutions at every accuracy. -/
theorem Cue.movement [Fintype κ] [AllLengths R.N]
    (s : (Map.id R).Spec) (spec : ReflectsHere s)
    (sc : c.wire.Scales 1) (burn : ∀ δ, 0 < δ → ∃ k : Kit c q.g, k.Burns δ)
    {ink : ∀ j, Ink ι (c.rat (L j).Y)} (read : ∀ j, (L j).Reads q.prog (ink j)) :
    Ink.Soluble (tensorBi R.RatCat) ink := by
  refine Cue.soluble s spec sc read (fun δ h => ?_)
  obtain ⟨_,k⟩ := burn δ h
  exact k.sparks att adm mass al play

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
