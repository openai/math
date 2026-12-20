module

public import OAI.NumberTheory.BSD.C09.Mask.Pair
public import OAI.NumberTheory.BSD.C09.Mask.Absorb
public import OAI.NumberTheory.BSD.C09.Vol.SectionAPI
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.C03.Strong.Tens
import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Extracting the limiting masks

A dye is `Bright` if the amplifier is neutral, rank one, each mask is
clear and the pattern identities hold. All provisional dyes are bright.

Through the link pair, variable bright dyes yield a post-limit bright dye.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR ShaFiniteness Stage Obj Filter Topology

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}

namespace Dye

structure Bright (d : Dye T) : Prop where
  neutral : d.Q.Neutral
  rank : d.Q.rank = 1
  clear (w q) : (T.tape w ⊗ᵦ d.Q).Clear (d.m w q)
  pattern (w) : Pattern (d.m w)

omit [A.Tensor] in
private lemma push {X Y : A.Bundle} (e : X ≅ᵦ Y) {U}
    (h : X.Clear U) : Y.Clear (e.fiber.hom.map U) :=
  h.map e.hom (h.neutral.iso e)

private def switch (X Y Z : A.Bundle) : X ⊗ᵦ Y ⊗ᵦ Z ≅ᵦ Y ⊗ᵦ X ⊗ᵦ Z :=
  ((X.assoc Y Z).symm.trans ((X.braid Y).tens (.refl Z))).trans (Y.assoc X Z)

variable [A.Ambient] [T.Sound] [SectionAPI]

private lemma clear_diag (w v) (p : Profile G) :
    (T.tape w ⊗ᵦ T.tape v).Clear (T.diag w T v p) :=
  ((Arena.single T w).pair (Arena.single T v)).clear_diag
    (show Sum.inl () ≠ Sum.inr () by nofun) p

variable [A.Ntensor]

lemma Bright.edge {d : Dye T} (h : d.Bright) (w) (p) :
    (T.tape 1 ⊗ᵦ T.tape w ⊗ᵦ d.Q).Clear (edge p (T.K 1) (d.K w)) := by
  rw [d.edge_eq]
  exact push ((T.tape 1).assoc _ _)
    ((push ((T.tape w).braid _) (clear_diag w 1 p)).tens h.neutral.clear_top)

lemma Bright.patch {d : Dye T} (h : d.Bright) (c : Cell) (p : Profile G) :
    (d.patch c p).Bright where
  neutral := (T.neutral 1).tens h.neutral
  rank := by simp [Dye.patch,T.rank,h.rank]
  pattern w := d.patch_pattern c p w (h.pattern w)
  clear w q := by
    refine push (switch (T.tape w) (T.tape 1) d.Q).symm
      ((T.neutral 1).clear_top.tens (h.clear w q) |>.inf ?_)
    split
    · exact h.edge w p
    · exact (h.edge w p).neutral.clear_top

lemma mesh_bright (s : Cell → Profile G) (l : List Cell) :
    (mesh T s l).Bright := by
  induction l with
  | nil =>
    exact {
      neutral := A.neutral_unit
      rank := AC.Bundle.rank_unit
      clear w _ := ((T.neutral w).tens A.neutral_unit).clear_top
      pattern _ := Pattern.top
    }
  | cons c _ ih => exact ih.patch c _

end Dye

variable {B C : AC} [B.Tensor] [C.Tensor] {p : Path A B C}
  {X Y : Index → A.Bundle} {x y : C.Bundle}

def Pair.tens (r : Pair p X x) (s : Pair p Y y) :
    Pair p (fun i => X i ⊗ᵦ Y i) (x ⊗ᵦ y) :=
  ⟨_, r.pre.tens s.pre, r.post.tens s.post⟩

def Path.unit (p : Path A B C) : Pair p (fun _ => A.unit) C.unit :=
  ⟨_, p.P.unit, p.j.unitLink⟩

structure Carries (p : Path A B C) : Prop where
  neutral {X : Index → A.Bundle} {x : C.Bundle} (r : Pair p X x) (h : ∀ i, (X i).Neutral) : r.mid.Neutral
  ui {X : Index → A.Bundle} (h : ∀ i, (X i).Neutral) (hr : ∀ i, (X i).rank = 1) :
    AC.UI ultra X

namespace Carries

variable (g : Carries p)
include g

lemma descend (r : Pair p X x) (U : (i : Index) → (X i).Cut)
    (hu : ∀ i, (X i).Clear (U i)) :
    ∃ u, r.Match U u ∧ x.Clear u :=
  r.descend (g.neutral r fun i => (hu i).neutral) U (r.mid_deg_clear hu)

lemma post_neutral (r : Pair p X x) (h : ∀ i, (X i).Neutral) : x.Neutral := by
  obtain ⟨_,_,hu⟩ := g.descend r _ fun i => (h i).clear_top
  exact hu.neutral

lemma of_pre (h : ∀ i, (X i).Neutral) (hr : ∀ i, (X i).rank = 1) :
    ∃ z, Nonempty (Pair p X z) := by
  obtain ⟨b, ⟨l⟩⟩ := p.P.has (g.ui h hr)
  obtain ⟨z, ⟨r⟩⟩ := p.surj b
  exact ⟨z, ⟨⟨_, l, r⟩⟩⟩

end Carries

variable {S : Kernel C G}

structure Realizes (f : Frame p T S) (d : Index → Dye T) (e : Dye S) where
  amp : Pair p (fun i => (d i).Q) e.Q
  masks (w q) : ((f.tape w).tens amp).Match (fun i => (d i).m w q) (e.m w q)

lemma Pair.pass_pattern (r : Pair p X x)
    {m : (i : Index) → Portion → (X i).Cut} {n : Portion → x.Cut}
    (h : ∀ q, r.Match (fun i => m i q) (n q))
    (hm : ∀ i, Pattern (m i)) : Pattern n where
  inside hq := (h _).le (h _) fun i => (hm i).inside hq
  glue a b c := (h _).eq ((h _).inf (h _)) fun i => (hm i).glue a b c
  empty a := (h _).eq r.top fun i => (hm i).empty a

lemma Frame.realize_bright (f : Frame p T S) (g : Carries p)
    (d : Index → Dye T) (hd : ∀ i, (d i).Bright) :
    ∃ e : Dye S, e.Bright ∧ Nonempty (Realizes f d e) := by
  obtain ⟨x, ⟨r⟩⟩ := g.of_pre (fun i => (hd i).neutral) fun i => (hd i).rank
  choose m hm hc using fun w q =>
    g.descend ((f.tape w).tens r) _ fun i => (hd i).clear w q
  refine ⟨⟨x,m⟩, ⟨g.post_neutral r (fun i => (hd i).neutral), ?_, hc, ?_⟩, ⟨r, hm⟩⟩
  · exact tendsto_nhds_unique (r.tendsto_rank.congr (fun i => (hd i).rank)) tendsto_const_nhds
  · intro w
    exact ((f.tape w).tens r).pass_pattern (m:=fun i => (d i).m w)
      (hm w) (fun i => (hd i).pattern w)

end OAI.NumberTheory.BSD.C09.Mask
