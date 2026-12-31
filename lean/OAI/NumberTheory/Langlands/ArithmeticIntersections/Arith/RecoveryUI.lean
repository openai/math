module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Recover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StableUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Recovery and UI on a passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}

theorem ALim.stable_iff (l : ALim U R s) (u : UI U A) (X) :
    Stable U A X ↔
    (s.bundle (l.bundle u)).d (l.wideCut u X) ≠ ⊥ ∧
    Tendsto (fun i => (A i).d (X i)) U.f
      (𝓝 ((s.bundle (l.bundle u)).d (l.wideCut u X))) := by
  have := l.coherent_wide
  rw [stable_iff_gets (l.relaxes u) (Coherent.bounded _) (Coherent.usc _)]
  constructor
  · intro h
    exact ⟨h.ne, by simpa using h.tendsto⟩
  · rintro ⟨hn,t⟩
    exact ⟨rfl, hn, tendsto_nhds_unique (RankLimit.tendsto_val ..) (by simpa using t)⟩

namespace Bridge

variable {b : Bridge p A B} {X : ∀ i, (A i).Cut} {Y : B.Cut}

theorem Cut.recover_iff_stable (h : b.Cut X Y) :
    b.Recover X Y ↔ Stable U A X := by
  erw [p.core.stable_iff b.ui, ← h.d_eq, Bundle.d_ne_bot]
  exact ⟨fun r => ⟨r.rat,r.degree⟩, fun ⟨hr,hd⟩ => ⟨h,hr,hd⟩⟩

theorem Recover.stable (h : b.Recover X Y) : Stable U A X :=
  h.cut.recover_iff_stable.mp h

theorem Recover.ui (h : b.Recover X Y) :
    UI U (fun i => Bundle.of ((A i).sat (X i)).obj) ∧
    UI U (fun i => (A i).drop (X i)) := by
  have := p.coherent_src
  exact ((stable_iff b.ui).mp h.stable).2

theorem exists_recover_of_stable (b : Bridge p A B) (h : Stable U A X) :
    ∃ Y, b.Recover X Y := by
  have ht : Tight U A X := by
    apply (p.core.visible_wideCut_iff b.ui X).mp
    apply subset_closure
    exact Bundle.d_ne_bot.mp ((p.core.stable_iff b.ui X).mp h).1
  obtain ⟨Y, hy⟩ := b.exists_Cut_of_tight ht
  exact ⟨Y, hy.recover_iff_stable.mpr h⟩

variable {K Q : S.Bundle} {ι : Mor K.obj B.obj} {π : Mor B.obj Q.obj}
  {C E : ∀ i, (R i).Bundle} {f : ∀ i, Mor (C i).obj (A i).obj}
  {g : ∀ i, Mor (A i).obj (E i).obj}

/-- Complete a bridged bundle to a triple of bridges passing given short
exact sequences, if the generic cut passes. -/
theorem complete_short (b : Bridge p A B) (h : ShortExactA ι π)
    (hs : ∀ᶠ i in U.f, ShortExactA (f i) (g i))
    (hc : UI U C) (he : UI U E)
    (hx : b.Cut (fun i => ((A i).map (E i) (g i)).ker) (B.map Q π).ker) :
    ∃ (c : Bridge p C K) (e : Bridge p E Q),
      c.mor b f = ι ∧ b.mor e g = π := by
  let c := p.bridge hc
  let e := p.bridge he
  have hh := c.mor_short b e hs
  have hk : (b.mor e g).ker = π.ker := by
    rw [← B.sat_ker Q π, ← ((b.GenMor_mor e g).ker.unique hx), B.sat_ker]
  let i := hh.monic.iso h.monic (by rw [hh.exact.range, h.exact.range, hk])
  let j := hh.epic.iso h.epic hk
  refine ⟨c.via i, e.via j, ?_, ?_⟩
  · simpa [i] using c.via_mor b i (.refl (B.obj)) f
  · simpa [j] using b.via_mor e (.refl (B.obj)) j g

/-- In case the cut is recovered, the end-term UI assumptions are automatic. -/
theorem Recover.complete_short
    (hx : b.Recover (fun i => ((A i).map (E i) (g i)).ker) (B.map Q π).ker)
    (h : ShortExactA ι π) (hs : ∀ᶠ i in U.f, ShortExactA (f i) (g i)) :
    ∃ (c : Bridge p C K) (e : Bridge p E Q),
      c.mor b f = ι ∧ b.mor e g = π := by
  have := p.coherent_src
  have hp : Presents U C A E (fun i => ((A i).map (E i) (g i)).ker) := by
    filter_upwards [hs] with i hs
    exact ⟨_, _, hs, by rw [hs.exact.range, Bundle.fiber_ker]⟩
  obtain ⟨hc, he⟩ := hp.ui b.ui hx.stable
  exact b.complete_short h hs hc he hx.cut

theorem Recover.sat (hx : b.Recover X (B.map Q π).ker) (h : ShortExactA ι π) :
    ∃ (c : Bridge p (fun i => Bundle.of ((A i).sat (X i)).obj) K)
      (e : Bridge p (fun i => (A i).drop (X i)) Q),
      c.mor b (fun i => ((A i).sat (X i)).incl) = ι ∧
      b.mor e (fun i => ((A i).sat (X i)).proj) = π := by
  refine b.complete_short h (.of_forall fun _ => Sb.short _) hx.ui.1 hx.ui.2 (hx.cut.congr ?_)
  filter_upwards [hx.stable.rational] with i hr
  rw [← Bundle.fiber_ker, Sb.ker_proj, hr.fiber_sat]

section
variable {s : Map S L} {l : ALim U R s}

theorem exists_recover (b : Bridge l.pass A B) (hy : B.Rational Y) : ∃ X, b.Recover X Y :=
  let ⟨_, h⟩ := b.exists_Cut Y
  let ⟨_, hc, hd⟩ := h.lower
  ⟨_,hc,hy,hd⟩

/-- Any limiting bundle short exact sequence lifts to the components,
with middle bridge specified. -/
theorem lift_short (b : Bridge l.pass A B) (h : ShortExactA ι π) :
    ∃ (C E : ∀ i, (R i).Bundle) (c : Bridge l.pass C K) (e : Bridge l.pass E Q)
      (f : ∀ i, Mor (C i).obj (A i).obj) (g : ∀ i, Mor (A i).obj (E i).obj),
      c.mor b f = ι ∧ b.mor e g = π ∧ ∀ i, ShortExactA (f i) (g i) := by
  obtain ⟨X, hx⟩ := b.exists_recover (B.rational_ker Q π)
  obtain ⟨c,e,hc,he⟩ := hx.sat h
  exact ⟨_,_,_,_,_,_,hc,he, fun i => ((A i).sat (X i)).short⟩


/-- Every arrow between limiting bundles is represented by a roof. -/
theorem lift_mor (b : Bridge l.pass A B) (c : Bridge l.pass C K) (u : Mor B.obj K.obj) :
    ∃ (E : ∀ i, (R i).Bundle) (e : Bridge l.pass E B)
      (v : ∀ i, Mor (E i).obj (A i).obj) (w : ∀ i, Mor (E i).obj (C i).obj),
      e.mor b v = aid _ ∧ e.mor c w = u := by
  have h : ShortExactA (bip.lift (aid _) u) (bip.desc (-u) (aid _)) :=
    { monic := fun _ _ h => by simpa using congrArg (bip.fst.act ·) h
      exact := by
        intro y
        constructor
        · intro h
          have h' : u (bip.fst.act y) = bip.snd.act y := by
            simpa [neg_add_eq_zero] using h
          exact ⟨bip.fst.act y, by simp [h']⟩
        · rintro ⟨_,rfl⟩; simp
      epic := fun y => ⟨bip.pair 0 y, by simp⟩ }
  obtain ⟨E, _, e, _, v, _, hv, -, -⟩ :=
    (b.bip c).lift_short (K := B) (Q := K) h
  refine ⟨E, e, fun i => v i ≫ₐ bip.fst, fun i => v i ≫ₐ bip.snd, ?_, ?_⟩
  · rw [mor_seq _ (b.bip c), hv, mor_fst, bip.lift_fst]
  · rw [mor_seq _ (b.bip c), hv, mor_snd, bip.lift_snd]

end
end Bridge

theorem ALim.exists_bridge (l : ALim U R s) (D : T.Bundle) :
    ∃ A, Nonempty (Bridge l.pass A D) := by
  obtain ⟨X,⟨i⟩⟩ := l.cover D.inB
  exact ⟨_,⟨⟨UISeq.ui X, T.obj.iso i⟩⟩⟩

theorem Bridge.lift_arrow {l : ALim U R s} {K D : T.Bundle}
    (b : Bridge l.pass A K) (f : Mor D.obj K.obj) :
    ∃ (E : ∀ i, (R i).Bundle) (e : Bridge l.pass E D)
      (w : ∀ i, Mor (E i).obj (A i).obj), e.mor b w = f := by
  obtain ⟨C,⟨c⟩⟩ := l.exists_bridge D
  obtain ⟨E,e,_,w,-,hw⟩ := c.lift_mor b f
  exact ⟨_,_,_,hw⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
