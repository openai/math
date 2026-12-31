module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Wake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Ray

/-!
# Reading toward a terminal

There is a total readout vane even on a bad trajectory. The slot
on wires simply evaluates at an angle then applies the horizontal
wire functor. Define the raw wind relation by running the sky's
expansion code, using the given speaker for active horizontal cuts,
finally pushing by projection. Bestow validity, width lowering and
a useful shortcut for reading the wake only in the presence of a
forecast witness. This witness is an echo of the chamber into a
brew of terminal years (ultimately from FFV).

No speaker consistency needed separately; in particular target
widths in formulas are always literal. They are free parameters;
the echo can supply this whole range of widths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
open Filter WireSys Diagonal
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}} {G H : Stock K S}
    {s : Stage σ S} {I : Type} {U : UFrame I}
    (A : Cloud) (F : TFun K A.N)

/-- A pointwise answer device, for active horizontal cuts. -/
structure Speaker (G : Stock K S) (A : Cloud) (F : TFun K A.N) where
  call {d : ℝ} : (hd : 0 < d) → ∀ {X : K}, Sb (G.F X) → Sb (A.W.eval d (F X))

@[instance_reducible]
def bearing (i : s.I) : Slot s.root F where
  z := s.U.afterEval _ i F
  sq := {
    toAI := AI.refl F.toAF
    mul X Y := by
      change ((F.mul X Y).hom ≫ₐ F.map (aid _)) ≫ₐ aid _ =
        aid _ ⊗ₐ aid _ ≫ₐ (F.mul X Y).hom
      simp
    unit := by
      change (F.unit.hom ≫ₐ F.map (aid _)) ≫ₐ aid _ = F.unit.hom
      simp
  }

variable {A F} [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]

section

variable (g : Sky s G H) {d : ℝ} (hd : 0 < d) (U : UFrame I)
    (ζ : I → s.I) (p : I → Speaker G A F) {w : I → ℝ} (hw : ∀ i, 0 < w i)

abbrev listening (i : I) := (radio A (hw i)).pull (bearing A F (ζ i)).z

/-- Run a script. -/
def run (X) (x : Script s G X) (i) : (listening (F := F) ζ hw i).sys.pred X :=
  ((A.W.eval (w i)).map (F.map bip.snd)).push ((p i).call (hw i) (x (ζ i)))

def lead : (radio s.D hd).sys.Junction (fun i => (listening (F := F) ζ hw i).sys) where
  rel {X} a b := ∃ x, g.Desc d X a x ∧ run ζ p hw X x = b

@[instance_reducible]
def flare : Vane s.root F (radio s.D hd) (fun i => radio A (hw i)) where
  slot i := bearing A F (ζ i)
  gust := ⟨(lead g hd ζ p hw).saturate U⟩

theorem flare_line {X} {a x}
    (hx : g.Desc d (s.root X) a x) :
    (flare g hd U ζ p hw).Line (X := X) a (run ζ p hw _ x) := by
  change (flare ..).gust.rel _ (fun i => (radio A (hw i)).sys.pre (aid _) _)
  simp_rw [PP.pre_aid]
  exact Junction.saturate_rel (g := lead ..) ⟨_,hx,rfl⟩

end

/-- A family of lag rays through one donor, with a specified map on
regions. At every positive width, reading a global cut from the
ray is the same as running the speaker. -/
structure Bulb (σ : SpoolData K) (G : Stock K S) {I : Type}
    {A : Cloud} {F : TFun K A.N}
    (p : I → Speaker G A F) (q : I → ℝ)
    (loc : S.Region → A.S.Region) where
  pos (i) : 0 < q i
  rank (i) (X) : (A.scale (q i) (pos i)).W.rank (F X) = σ.mass X
  move (i : I) : S.Move → A.S.Move
  live (i : I) (d : ℝ) {X} : Sb (G.F X) → Sb (A.W.eval (q i * d) (F X))
  answer (i) {d : ℝ} (hd : 0 < d) {X} (x : Sb (G.F X)) :
    (p i).call (mul_pos (pos i) hd) x = live i d x

variable {p : I → Speaker G A F} {q : I → ℝ} {loc : S.Region → A.S.Region}
    (b : Bulb σ G p q loc) {ζ : I → s.I} (ha : Tendsto ζ U.f s.U.f)

namespace Bulb

@[instance_reducible]
def ray (i : I) : Ray σ G where
  B := A.scale (q i) (b.pos i)
  F := F
  rank := b.rank i
  region := loc
  move := b.move i
  live := b.live i

@[instance_reducible]
def light : Light s G U := ⟨ζ,ha,b.ray⟩

/-- Form of back reading needed here, only on global wires. -/
structure On (g : Sky s G H) (e : (b.light ha).Emb) : Prop where
  reads : g.Read (b.light ha) e
  back {d} (hd : 0 < d) {X} (a : Sb (s.D.W.eval d (s.root X))) (x : s.I → Sb (G.F X)) :
    g.exp.ex.Echoes (X := s.root X) a (fun i => g.w.cut d (x i)) →
      e.emb.Echoes (X := s.root X) a (fun i => b.live i d (x (ζ i)))

variable {d : ℝ} (hd : 0 < d) {w : I → ℝ} (hw : ∀ i, 0 < w i)
    (e : (b.light ha).Emb)

/-- Recipe using the echo witness. -/
abbrev wave : Gust (radio s.D hd) (listening (F := F) ζ hw) :=
  shortwave hd (P := fun _ => A) (hq := b.pos) e.emb hw

theorem wave_valid (h : ∀ᶠ i in U.f, w i = q i * d) :
    (wave b ha hd hw e).Valid U :=
  valid_shortwave _ _ _ h

section
omit [Serre.Available] [Brew]
include hd
omit [Wires.ExtensionKit] in
theorem shift_answer (i : I) {w : ℝ} (hw : 0 < w) (hw' : w = q i * d)
    {X} (x : Sb (G.F X)) :
    shiftCut (q i * d) ((p i).call hw x) = b.live i d x := by
  subst w
  rw [shiftCut_self]
  exact b.answer i hd _

theorem shift_run (i : I) (hi : w i = q i * d) (X) (x : Script s G X) :
    shiftCut (q i * d) (run ζ p hw X x i) = (b.light ha).page d X x i := by
  change shiftCut _ (((A.W.eval (w i)).map (F.map bip.snd)).push ((p i).call (hw i) (x (ζ i)))) =
    ((A.W.eval _).map (F.map bip.snd)).push (b.live i d (x (ζ i)))
  generalize_proofs wh
  revert wh
  rw [hi]
  intro _
  rw [shiftCut_self,b.answer i hd]

end
variable {b ha hd hw e}
    {g : Sky s G H}
    (on : b.On ha g e)
    (h : ∀ᶠ i in U.f, w i = q i * d)

include on h

theorem wave_run {X} {a x} (hx : g.Desc d X a x) :
    (wave b ha hd hw e).rel a (run ζ p hw X x) := by
  refine Eq.trans ?_ (on.reads.read hx).symm
  exact U.bsub_congr_ae (b.light ha).air _ _ (h.mono fun i hi => shift_run b ha hd hw i hi X x)

variable {t : Tie G H} (hg : g.Laws t)
include hg

theorem flare_eq : (flare g hd U ζ p hw).gust = wave b ha hd hw e := by
  have hv := wave_valid b ha hd hw e h
  refine congrArg Gust.mk (show _ = (wave b ha hd hw e).j from Junction.ext ?_)
  intro X a r
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hh⟩
    exact hv.close (wave_run on h hx) hh
  · intro hr
    obtain ⟨x,hx⟩ := hg.coverage d X a
    exact ⟨_,⟨_,hx,rfl⟩,hv.same (wave_run on h hx) hr⟩

theorem flare_valid : (flare g hd U ζ p hw).gust.Valid U := by
  rw [flare_eq on h hg]
  exact wave_valid b ha hd hw e h

theorem flare_back {X} {a : Sb (s.D.W.eval d (s.root X))} {x : s.I → Sb (G.F X)}
    (hx : g.exp.ex.Echoes a (fun i => g.w.cut d (x i))) :
    (flare g hd U ζ p hw).Line (X := X) a (fun i => (p i).call (hw i) (x (ζ i))) := by
  change (flare ..).gust.rel _ (fun i => (radio A (hw i)).sys.pre (aid _) _)
  simp_rw [PP.pre_aid]
  rw [flare_eq on h hg]
  refine Eq.trans ?_ (on.back hd a x hx)
  exact U.bsub_congr_ae (b.light ha).air _ _ (h.mono fun i hi => shift_answer b hd i _ hi _)

theorem flare_cut {X} (x : Sb (G.F X)) :
    (flare g hd U ζ p hw).Line (X := X) (g.w.cut d x) (fun i => (p i).call (hw i) x) :=
  flare_back on h hg (x := fun _ => x) (hg.expand_cut d x).symm

theorem flare_guards (r t') (le : loc r ≤ t') (ht : A.S.Bank t') :
    (flare g hd U ζ p hw).gust.Guards U (plot s r) (fun _ => t') := by
  rw [flare_eq on h hg]
  have hc := on.reads.carries (fun _ => r)
  let le' : ((b.light ha).field.S).Region := U.cls (fun _ => t')
  have hb : (b.light ha).field.S.Bank le' :=
    (U.store_bank ..).mpr (.of_forall fun _ => ht)
  have lc : U.cls (fun _ => loc r) ≤ le' := by
    change U.cls (fun _ => loc r) ≤ U.cls (fun _ => t')
    ultra
    exact .of_forall fun _ => le
  exact fun {_} p => guards_wave (P := fun _ => A) (hq := b.pos)
    e.emb hd hw h lc hc hb p

theorem flare_down {d' : ℝ} (hd' : 0 < d') (le : d' ≤ d)
    {w' : I → ℝ} (hw' : ∀ i, 0 < w' i)
    (h' : ∀ᶠ i in U.f, w' i = q i * d')
    {X : K} {Y : s.D.N} {Z : I → A.N}
    (f : s.D.W.Mat Y (s.root X)) (j : ∀ i, A.W.Mat (Z i) (F X))
    (l : (flare g hd U ζ p hw).Line (X := X) (s.D.W.coeff f d).range
      (fun i => (A.W.coeff (j i) (w i)).range)) :
    (flare g hd' U ζ p hw').Line (X := X) (s.D.W.coeff f d').range
      (fun i => (A.W.coeff (j i) (w' i)).range) := by
  change (flare ..).gust.rel _ (fun i => (radio A (hw i)).sys.pre (aid _) _) at l
  change (flare ..).gust.rel _ (fun i => (radio A (hw' i)).sys.pre (aid _) _)
  simp_rw [PP.pre_aid] at l ⊢
  rw [flare_eq on h hg] at l
  rw [flare_eq on h' hg]
  exact down_range (P := fun _ => A) (hq := b.pos) hd e.emb hw hd' le hw' h h' f j l

end Bulb
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
