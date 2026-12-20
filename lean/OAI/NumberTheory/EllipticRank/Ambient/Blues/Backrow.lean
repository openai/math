module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Rebound
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Listener
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Credits

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

/-- A cue bundle and active pin. -/
structure Bench where
  R : z.feed.sig.Wire
  x : z.Pool R
  play : z.Feed x
  a : z.C.Pin ⊤ R
  mem : a ∈ₕ z.rc x

namespace Bench
variable {z} (b : z.Bench) {S T : z.feed.sig.Wire}
open Filter

/-- Null tap lead. -/
def ZeroCue (f : z.Via b.R S) := z.C.act f b.a = 0

/-- Hyperdesks on this cue bundle. -/
@[internal] def Desks : NSA.Obj := ★[P:=z.p,x:=b.x](P.Row x)

@[internal] def Pass (d : b.Desks) (f : z.Via b.R S) : Prop :=
  ★[P:=z.p,x:=b.x](P.StepsTo x f d)

@[internal] def Off (d : b.Desks) (f : z.Via b.R S) : Prop :=
  ★[P:=z.p,x:=b.x](d.Vanish (P.hear x f))

/-- We say a desk is late if it's an admissible tap (`StepsTo`) at some pin-zero via. -/
def Late (d : b.Desks) : Prop :=
  ∃ (S : z.feed.sig.Wire) (f : z.Via b.R S), b.ZeroCue f ∧ b.Pass d f

/-- Filter basis: passing some null tap (Late) and silencing queried f. -/
def samples (f : z.Via b.R S) : Set b.Desks := {d | b.Late d ∧ b.Off d f}

/-- Recovery under factoring. -/
lemma off_comp (d) (f : z.Via b.R S) (g : z.Via S T)
    (h : b.Off d f) : b.Off d (g.comp f) := by
  pstd with h
  exact h.comp (fun a i => g (a i))

/-- Focus filter on desks: require late; require vanishing of any given pin-zero test.
 Proper by pairing tests and `steps` (reveal). -/
def rows : Filter b.Desks where
  sets := {E | ∃ (S : z.feed.sig.Wire) (f : z.Via b.R S), b.ZeroCue f ∧ b.samples f ⊆ E}
  univ_sets := ⟨b.R, 0, HX.act_zero_map _, Set.subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨S,f,n,h⟩ t
    exact ⟨S,f,n,h.trans t⟩
  inter_sets := by
    rintro _ _ ⟨S,f,n,h⟩ ⟨T,g,m,k⟩
    let := z.feed.sig.coherent
    refine ⟨_, f.pair g, ?_, ?_⟩
    · unfold ZeroCue at *
      rw [HX.act_pair,n,m,Pin.pair_zero]
    · rintro d ⟨l,w⟩
      refine ⟨h ⟨l,?_⟩, k ⟨l,?_⟩⟩
      · rw [←Knobs.Coherent.fst_pair f g]
        exact b.off_comp _ _ _ w
      · rw [←Knobs.Coherent.snd_pair f g]
        exact b.off_comp _ _ _ w

lemma late : ∀ᶠ d in b.rows, b.Late d :=
  ⟨b.R, 0, HX.act_zero_map _, fun _ h => h.1⟩

lemma off {f : z.Via b.R S} (n : b.ZeroCue f) :
    ∀ᶠ d in b.rows, b.Off d f :=
  ⟨_,f,n,fun _ h => h.2⟩

lemma carries {d} (l : b.Late d) :
    ★[P:=z.p,x:=b.x](P.Attends x d) := by
  obtain ⟨_,_,_,p⟩ := l
  pstd with p
  exact p.attends

variable [z.toPlayhouse.OffBook]

instance : b.rows.NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have e : ∅ ∈ b.rows := by rw [h]; exact Filter.mem_bot
  obtain ⟨S,f,n,s⟩ := e
  have : ∃ d, b.Pass d f ∧ b.Off d f := by
    have t := z.score
    pstd with t
    let := t.laws
    obtain ⟨d,p⟩ := P.steps _ f
    exact ⟨d,p,p.off⟩
  obtain ⟨d,p,u⟩ := this
  exact s (a := d) ⟨⟨S,f,n,p⟩,u⟩
