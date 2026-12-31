module

public import OAI.NumberTheory.Langlands.EN.Socket.View
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Finite cell API

Reading the subobjects of a cell as emitters, characterizing
push and pull, exactness of casting finite abelian groups.
-/

public section

namespace OAI.NumberTheory.Langlands.EN.Socket

open scoped Ac
open Arrows.Scene.Windows

variable {G : Geo finiteKit} (S : Socket G) [Env] [Control G] [Split G]
variable (h : ℝ) (T : Type) [Finite T] [AddCommGroup T]

theorem scan_le_scan {u u'} :
    S.scan h T u ≤ S.scan h T u' ↔ u ≤ u' :=
  S.view_le_view h _

theorem scan_injective : Function.Injective (S.scan h T) :=
  S.view_injective h _

theorem scan_bot : S.scan h T ⊥ = 0 := S.view_bot h _

theorem scan_top : S.scan h T ⊤ = Em.c G _ (max 0 h) := S.view_top h _

theorem scan_inf (u u') :
    S.scan h T (u ⊓ u') = S.scan h T u ⊓ S.scan h T u' :=
  S.view_inf h _ u u'

theorem scan_sup (u u') :
    S.scan h T (u ⊔ u') = S.scan h T u ⊔ S.scan h T u' :=
  S.view_sup h _ u u'

theorem scan_nonneg (u) : 0 ≤ S.scan h T u := S.view_nonneg h _ u

theorem scan_le (u) : S.scan h T u ≤ Em.c G _ (max 0 h) := S.view_le h _ u

theorem rk_scan (u) : rk (S.scan h T u) = (len S.W.D).sb u := S.rk_view h _ u

theorem len_cell : len S.W.D (S.W.eval h (S.cell T)) = max 0 h * rate G (.ofFinite T) :=
  S.len_box h (S.wireFor T)

theorem load_scan (u) : S.load h T (S.scan h T u) = u := S.capture_view h _ u

theorem scan_load {x} (lo : 0 ≤ x) (hi : x ≤ Em.c G _ (max 0 h)) :
    S.scan h T (S.load h T x) = x :=
  S.view_capture h _ lo hi

theorem scan_drop {a b t} (q : Step a b t) (u) :
    S.scan b T (S.W.drop a b t u) = shift (S.scan a T u) (-t) ⊔ 0 :=
  S.view_drop _ q u

theorem scan_trim {a b t} (q : Step a b t) (u) :
    S.scan a T (S.W.trim a b t u) = shift (S.scan b T u) t ⊓ Em.c G _ (max 0 a) :=
  S.view_trim _ q u

variable {T} {U V : Type} [Finite U] [AddCommGroup U] [Finite V] [AddCommGroup V]

theorem scan_push (f : T →+ U) (u) :
    S.scan h T ((S.castAt h f).push u) = (S.scan h U u).inverse
      (⟨f, trivial⟩ : ALab.Hom (.ofFinite T) (.ofFinite U)) 0 :=
  S.view_push_exact h (S.wireFor T) (S.wireFor U) ⟨f, trivial⟩ u

theorem scan_pull (f : T →+ U) (u) :
    S.scan h U ((S.castAt h f).pull u) = (S.scan h T u).forward
      (⟨f, trivial⟩ : ALab.Hom (.ofFinite T) (.ofFinite U)) (max 0 h) :=
  S.view_pull_exact h (S.wireFor T) (S.wireFor U) ⟨f, trivial⟩ u

theorem test_cast (f : T →+ U) (u v) :
    (S.castAt h f).push u ≤ v ↔
      Emit (.ofFinite U) ⟨f, trivial⟩ (S.scan h T v).state (S.scan h U u).state := by
  rw [castAt, castMap_def, eval_map_inc]
  exact (S.W.lens 0 h).test_exact (S.wireFor T) (S.wireFor U) ⟨f, trivial⟩ u v

theorem cast_short (f : T →+ U) (g : U →+ V) (hf : Function.Injective f)
    (hg : Function.Surjective g) (he : ∀ y, g y = 0 ↔ ∃ x, f x = y) :
    ShortExactA (S.castAt h g) (S.castAt h f) := by
  rw [castAt, castMap_def, eval_map_inc, castAt, castMap_def, eval_map_inc]
  exact (S.W.lens 0 h).shortExact_wire (S.wireFor T) (S.wireFor U) (S.wireFor V)
    { i := ⟨f, trivial⟩
      p := ⟨g, trivial⟩
      σ := ⟨Function.surjInv hg, trivial⟩
      injective := hf
      exact' := he
      sec := Function.rightInverse_surjInv hg }

theorem cast_monic (f : T →+ U) (hf : Function.Surjective f) : (S.castAt h f).Monic :=
  (S.cast_short h f.ker.subtype f Subtype.val_injective hf fun _ =>
    ⟨fun hy => ⟨⟨_, hy⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩).monic

theorem cast_epic (f : T →+ U) (hf : Function.Injective f) : (S.castAt h f).Epic :=
  (S.cast_short h f (QuotientAddGroup.mk' f.range) hf (QuotientAddGroup.mk'_surjective _)
    fun y => QuotientAddGroup.eq_zero_iff y).epic

theorem cast_exact (f : T →+ U) (g : U →+ V) (he : ∀ y, g y = 0 ↔ ∃ x, f x = y) :
    ExactA (S.castAt h g) (S.castAt h f) := by
  have hs := S.cast_short h f.range.subtype g.rangeRestrict Subtype.val_injective
    g.rangeRestrict_surjective (fun y => by
      rw [Subtype.ext_iff]
      change g y = 0 ↔ _
      rw [he]
      exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩)
  change ExactA (S.castAt h (g.range.subtype.comp g.rangeRestrict))
    (S.castAt h (f.range.subtype.comp f.rangeRestrict))
  rw [castAt_comp, castAt_comp,
    ExactA.epi_seq (S.cast_epic h _ Subtype.val_injective),
    ExactA.seq_mono (S.cast_monic h _ f.rangeRestrict_surjective)]
  exact hs.exact

theorem rk_cast (f : T →+ U) :
    (len S.W.D).rk (S.castAt h f) = max 0 h * rate G (.ofFinite f.range) := by
  change (len S.W.D).rk (S.castAt h (f.range.subtype.comp f.rangeRestrict)) = _
  rw [castAt_comp,
    (len _).rk_epic_seq (S.cast_epic h _ Subtype.val_injective),
    (len _).rk_monic (S.cast_monic h _ f.rangeRestrict_surjective),
    S.len_cell]

end OAI.NumberTheory.Langlands.EN.Socket
