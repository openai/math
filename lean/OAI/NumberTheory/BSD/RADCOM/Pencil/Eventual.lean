module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Eventual axioms

Per-datum eventual axioms for pencil modules, as used for
ultra-limits. There are no conditions on the stage domain and
support fields of the raw pens.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Filter

variable {ι : Type*} {T : Tower} {C : ι → Sheet}

section
variable (l : Filter ι) (F : ∀ i, Pen T (C i))

structure EvAct (D : Set (HMat ℕ)) : Prop where
  map_one {u} : u ∈ D → ∀ᶠ i in l, (F i).map u u 1 = ((F i).obj u).id
  map_add {u v s t} : u ∈ D → v ∈ D → s ∈ T.H (v-u) → t ∈ T.H (v-u) →
    ∀ᶠ i in l, (F i).map u v (s+t) = (F i).map u v s + (F i).map u v t
  map_comp {u v w s t} : u ∈ D → v ∈ D → w ∈ D →
    s ∈ T.H (v-u) → t ∈ T.H (w-v) →
    ∀ᶠ i in l, (F i).map v w t ⊚ (F i).map u v s = (F i).map u w (t*s)

structure EvLinear [∀ i, (C i).Linear KB] (D : Set (HMat ℕ)) : Prop where
  map_sca {u} : u ∈ D → ∀ a : KB,
    ∀ᶠ i in l, (F i).map u u (algebraMap KB T.A a) = ((F i).obj u).sca a

structure EvEx (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop extends EvAct l F D where
  domain : Domain S D
  exAt {u d s t} : u ∈ D → d.On S → d.Step → T.Pencil d s t →
    ∀ᶠ i in l, (F i).ExAt u d s t

end

variable {l : Filter ι} {F : ∀ i, Pen T (C i)} {D : Set (HMat ℕ)} {S : Finset ℕ}

theorem EvAct.of_eventually
    (act : ∀ᶠ i in l, (F i).Act)
    (mem : ∀ u ∈ D, ∀ᶠ i in l, u ∈ (F i).dom) :
    EvAct l F D where
  map_one hu := by
    filter_upwards [act, mem _ hu] with i h hi
    exact h.map_one hi
  map_add hu hv hs ht := by
    filter_upwards [act, mem _ hu, mem _ hv] with i h hi hj
    exact h.map_add hi hj hs ht
  map_comp hu hv hw hs ht := by
    filter_upwards [act, mem _ hu, mem _ hv, mem _ hw] with i h hi hj hk
    exact h.map_comp hi hj hk hs ht

theorem EvLinear.of_eventually [∀ i, (C i).Linear KB]
    (lin : ∀ᶠ i in l, (F i).Linear)
    (mem : ∀ u ∈ D, ∀ᶠ i in l, u ∈ (F i).dom) :
    EvLinear l F D where
  map_sca hu a := by
    filter_upwards [lin, mem _ hu] with i h hi
    exact h.map_sca hi a

theorem EvEx.of_eventually
    (ex : ∀ᶠ i in l, (F i).Ex)
    (domain : Domain S D)
    (supp : ∀ᶠ i in l, S ⊆ (F i).supp)
    (mem : ∀ u ∈ D, ∀ᶠ i in l, u ∈ (F i).dom) :
    EvEx l F S D where
  toEvAct := .of_eventually (ex.mono fun i h => h.toAct) mem
  domain := domain
  exAt hu on step pen := by
    filter_upwards [ex, supp, mem _ hu] with i h sub hi
    have lex := h.lexAt hi (on.mono sub) step pen
    exact ⟨lex.exact, lex.mono, h.epi hi (on.mono sub) step pen⟩

end OAI.NumberTheory.BSD.RADCOM.Pen
