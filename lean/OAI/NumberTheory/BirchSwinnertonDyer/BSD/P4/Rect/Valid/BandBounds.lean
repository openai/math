module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StarTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.BandSystem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StripBounds

/-!
# Inputs for Laurent subdivision and stability

See `StripBounds` for implementation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


namespace Valid
open Tail
variable {p : Cfg} {C : Type*} [Category* C] [Abelian C]
    {X : Raw p C} (x : Valid X) (v : p.V)
    {q : Scene → Prop} (l : q ≤ p.Ok)

lemma bl_speed : BandSpeed ((restrict l).obj (x.bl v)) := by
  intro s t f d e hn hd h
  let a : p.Plays := ⟨_,l _ s.property⟩
  let b : p.Plays := ⟨_,l _ t.property⟩
  filter_upwards [x.rate.speed v (show a ≤ b from f.le) hn hd h] with h k
  exact (x.bl_fits v x.spec (homOfLE (show a ≤ b from f.le))).allows k

lemma bl_root : RootStrict ((restrict l).obj (x.bl v)) :=
  fun {_ _} f e ↦ x.elem_fits v (homOfLE f.le) e

lemma bl_basic : (x.bl_root v l).Basic := by
  exact x.bl_basic_impl v l (x.bl_root v l)

lemma bl_insert {r A} (h : StableOn X r A) (a : ∀ s, q s → ↑s.face ⊆ A) :
    (x.bl_root v l).Insert p.span p.bw := by
  exact x.bl_insert_impl v l (x.bl_root v l) h a

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
