module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Backrow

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

namespace Bench
open Filter
variable {z} (b c : z.Bench)

/-- b≤c if c projects to b, with pins. -/
instance : Preorder z.Bench where
  le b c := ∃ f : z.Via c.R b.R, z.Projects c.x b.x f ∧ z.C.act f c.a = b.a
  le_refl b := ⟨_, z.projects_id _, HX.act_id _ _⟩
  le_trans := by
    rintro b c d ⟨g,p,a⟩ ⟨f,q,h⟩
    exact ⟨_, q.trans p, by rw [HX.act_comp,h,a]⟩

def tandem : z.Bench where
  R := Knobs.prod b.R c.R
  x := z.combine b.x c.x
  play := b.play.combine c.play
  a := b.a.pair c.a
  mem := by
    rw [z.rc_combine b.play c.play]
    simp [b.mem,c.mem]

instance : IsDirectedOrder z.Bench := by
  exact ⟨fun b c => ⟨b.tandem c, ⟨_,z.projects_fst ..,Pin.fst_pair ..⟩,
    ⟨_,z.projects_snd ..,Pin.snd_pair ..⟩⟩⟩

/-- Acquiring occurrence of any single lot. -/
lemma lot {k} {a : z.C.Pin ⊤ z.Sock} (h : a ∈ₕ z.cable k) :
    ∀ᶠ b : z.Bench in atTop, ∃ g, z.Projects b.x (z.lot k) g ∧ z.C.act g b.a = a :=
  eventually_ge_atTop (⟨_,_,z.feed_lot k,a,h⟩ : z.Bench)

instance [PrismAPI] [z.toPlayhouse.OffBook] : Nonempty z.Bench :=
  ⟨⟨_,_,z.feed_lot (z.cubeKey 0),0,Zone.zero_mem _⟩⟩
