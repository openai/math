module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.RelativeTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Quote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Calculator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI

/-!
# Orientation comparison with folded relative torsion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.CategoryTheory CategoryTheory Limits Category Probe SharedCat P3 Vol
open scoped ENNReal

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

variable {P : Probe.{0}} {p : ℕ}

open Fold Paired

local notation:max "η" p:max => Frac.ι (some p)

variable {R : ℤ → P.RAb} {s : Paired.Sums R} {B : ∀ n, Subobject (R n)}
  {S : ZMod 2 → P.RAb} {t : Paired.Sums S} {π : Shuttle R S}

variable (p) in
/-- The lanes of a fold are obtained by inverting p on
each parity product of lane lattices. -/
def Fits (B : ∀ n, Subobject (R n)) (π : Shuttle R S) : Prop :=
  ∃ e : ∀ i, Q p (tot (jar B) i) ≅ S i,
    ∀ i n hn, read B i n hn = η p _ ≫ (e i).hom ≫ π n i hn

variable (π s t) in
@[reassoc]
lemma terms_head (n i h) : π.terms s t n i h ≫ (s n).snd = (t i).snd ≫ π n i h :=
  (t i).map_snd ..

variable (π) in
private lemma cast_r {m n : ℤ} (i) (e : m=n)
    {h : (m:ZMod 2)=i} {k : (n:ZMod 2)=i} :
    π m i h ≫ eqToHom (congrArg R e) = π n i k := by subst n;simp

variable (π s t) in
@[reassoc]
lemma terms_echo (n : ℤ) (i : ZMod 2) (h : (n:ZMod 2)+1=i) :
    π.terms s t (n+1) i (by simp [h]) ≫ πecho s n =
      (t i).fst ≫ π n (i-1) (by simp [← h]) := by
  unfold Shuttle.terms Shuttle.bin Shuttle.reindex πecho
  rw [BinSum.map_fst_assoc, cast_r _ _ (add_sub_cancel_right ..)]

variable (p) in
structure Link (s : Paired.Sums R) (A : Jars s) (π : Shuttle R S)
    (t : Paired.Sums S) where
  e (i) : Q p (jars_tot s A i) ≅ (t i).pt
  eqn (n i h) : (F p).map (test s A n h) =
    (e i).hom ≫ π.terms s t n i h ≫ η p _

private lemma map_expand {X Y : P.RAb} {f : X ⟶ Y} {g : Q p X ⟶ Y}
    (w : f=η p _ ≫ g) :
    (F p).map f=g ≫ η p Y :=
  Frac.hom_ext (Frac.isLocal_obj _ _) (by rw [Frac.ι_map, w, assoc])

private lemma split_link (s : Paired.Sums R) (hf : Fits p B π)
    (t : Paired.Sums S) :
    ∃ (l : Link p s (split s B) π t)
      (τ : jars_tot s (split s B) 0 ≅ jars_tot s (split s B) 1),
      (F p).map τ.hom ≫ (l.e 1).hom = (l.e 0).hom ≫ slotSwap t := by
  obtain ⟨u, w⟩ := hf
  choose a l r using fun i => split_frame s B (i-1) i (by simp)
  let b i := (a i).image (F p)
  let e i := (b i).bin.mapIso (t i) (u _) (u _)
  have el i : (e i).hom ≫ (t i).fst =
      (F p).map (a i).fst ≫ (u _).hom := (b i).bin.map_fst ..
  have er i : (e i).hom ≫ (t i).snd =
      (F p).map (a i).snd ≫ (u _).hom := (b i).bin.map_snd ..
  let τ := (a 0).swap.bin.iso (a 1).bin
  have τl : τ.hom ≫ (a 1).fst = (a 0).snd := (BinSum.map_fst ..).trans (comp_id _)
  have τr : τ.hom ≫ (a 1).snd = (a 0).fst := (BinSum.map_snd ..).trans (comp_id _)
  have turn : (F p).map τ.hom ≫ (e 1).hom = (e 0).hom ≫ slotSwap t := by
    apply (t 1).hom_ext
    · erw [assoc, assoc, slotSwap_fst, el 1, er 0, ←assoc, ←Functor.map_comp, τl]; rfl
    · erw [assoc, assoc, slotSwap_snd, er 1, el 0, ←assoc, ←Functor.map_comp, τr]; rfl
  refine ⟨⟨e, fun m i hm => ?_⟩, τ, turn⟩
  rw [← assoc]
  apply map_expand
  obtain ⟨n, rfl⟩ : ∃ n, m=n+1 := ⟨m-1, by omega⟩
  have h : (n:ZMod 2)+1=i := by simpa using hm
  apply echo_ext s
  · rw [assoc, assoc, terms_echo _ _ _ _ _ h, ← assoc (e i).hom, el,
      assoc, Frac.ι_map_assoc, ← w, l]; rfl
  · rw [assoc, assoc, terms_head, ← assoc (e i).hom, er, assoc, Frac.ι_map_assoc, ← w, r]; rfl

section

variable {A : Jars s} (l : Link p s A π t)
include l

lemma Link.joint (c : ∀ n, Frac.IsLocal (some p) (s n).pt) : Joint (π.terms s t) := by
  intro i Z a b h
  rw [← cancel_mono (l.e i).inv]
  apply test_rational c
  intro n hn
  rw [l.eqn, assoc, assoc, Iso.inv_hom_id_assoc, ← assoc, h, assoc]

variable {d : Diff s} {i : ZMod 2}

private lemma advance (c : ∀ n, Frac.IsLocal (some p) (s n).pt) {δ}
    (w : StepsD p s d A i (i+1) rfl δ) (n : ℤ) (hn : (n:ZMod 2)=i) :
    δ ≫ (l.e (i+1)).hom ≫ π.terms s t (n+1) (i+1) (by simp [hn]) =
      (l.e i).hom ≫ π.terms s t n i hn ≫ d n := by
  have := (c (n+1)).isIso_ι
  specialize w n hn
  rw [l.eqn, Functor.map_comp, l.eqn] at w
  rw [← cancel_mono (η p _), assoc, assoc, w, assoc, assoc, Frac.ι_map, assoc, assoc]

private lemma walk (c : ∀ n, Frac.IsLocal (some p) (s n).pt) {δ} {D : ∀ i, (t i).pt ⟶ (t (i+1)).pt}
    (w : StepsD p s d A i (i+1) rfl δ)
    (v : Step (π.terms s t) (π.terms s t) .suc d D) :
    δ ≫ (l.e (i+1)).hom = (l.e i).hom ≫ D i := by
  apply l.joint c
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m=n+1 := ⟨m-1, by omega⟩
  have hn := forward _ _ rfl hm
  rw [assoc, advance _ c w n hn, assoc]
  exact congrArg (_ ≫ ·) (v.comm _ _ hn).symm

end

variable [P.Saturated]

variable {W : P.RAb} {d : Diff s} {L : Jars s} {w : W ⟶ (s 0).pt}
  {V : CochainComplex P.RAb ℤ} {k : Into s V}
  {b : Frac.obj (some p) W ⟶ Frac.obj (some p) (V.homology 1)}

namespace Dials

variable (h : Dials p s d B L w V k)
include h

private lemma link (hf : Fits p B π) (t : Paired.Sums S) :
    ∃ (l : Link p s (pad s L w) π t), ∃ σ,
      IsIso σ ∧ σ ≫ (l.e 1).hom = (l.e 0).hom ≫ slotSwap t ∧
      index σ = altSum p (pad s L w) (split s B) := by
  obtain ⟨z, τ, turn⟩ := split_link s hf t
  choose a ha sums using h.neighbors.compare
  let l : Link p s (pad s L w) π t :=
    ⟨fun i => a i ≪≫ z.e i, fun n i hn => by rw [← ha, z.eqn, Iso.trans_hom, assoc]⟩
  let σ := (a 0).hom ≫ (F p).map τ.hom ≫ (a 1).inv
  have eq : σ ≫ (a 1).hom = (a 0).hom ≫ (F p).map τ.hom := by simp [σ]
  refine ⟨l, σ, inferInstance, ?_, ?_⟩
  · simp only [l, Iso.trans_hom]
    rw [← assoc, eq, assoc, turn, assoc]
  have ca i : Comparable (a i).hom :=
    ⟨h.neighbors.left.total _, h.neighbors.right.total _, inferInstance⟩
  have cs : Comparable σ := ⟨(ca 0).left, (ca 1).left, inferInstance⟩
  have ct : Comparable ((F p).map τ.hom) := ⟨(ca 0).right, (ca 1).right, inferInstance⟩
  rw [altSum, (sums 0).tsum_eq, (sums 1).tsum_eq, eq_sub_iff_add_eq, ←index_comp cs (ca 1),
      eq, index_comp (ca 0) ct, ct.left.index_iso, add_zero]

lemma peg (hb : Focus p s d w V k b)
    {X : Pair P.RAb (ZMod 2)}
    {π : Shuttle R X.R} (hf : Fits p B π)
    (step : Step (π.terms s (std X.R)) (π.terms s (std X.R)) .suc d (X.blocks.d _)) :
    ∃ m : Peg V b X, m.rate = altSum p (pad s L w) (split s B) ∧
      (∀ i n hn,
        m.tooth i ≫ π.terms s (std X.R) n i hn ≫ η p _ =
          (F p).map (tot.π _ _ hn ≫ k n)) ∧
      m.tip ≫ (F p).map w = π.terms s (std X.R) 0 0 (by simp) ≫ η p _ := by
  obtain ⟨l, σ, iso, v, idx⟩ := h.link hf (std X.R)
  obtain ⟨t, t0, t1, a, f, g⟩ := h.pulse hb
  have d0 := X.complex'_d (std _) 0
  have d1 := X.complex'_d (std _) 1
  obtain ⟨m, eq, m0, m1, tip⟩ := t.peg (X := X) h.adm (h.padded_total _) (h.padded_total _)
    (r:=(l.e 0).hom) (s:=(l.e 1).hom)
    ((walk l (i:=0) h.rational t0 step).trans (congrArg (_ ≫ ·) d0.symm))
    ((walk l (i:=1) h.rational t1 step).trans (congrArg (_ ≫ ·) d1.symm)) v
  refine ⟨m, eq.trans idx, ?_, ?_⟩
  · intro i n hn
    rcases (show ∀ i : ZMod 2, i=0 ∨ i=1 by decide) i with rfl | rfl
    · rw [m0, assoc, ← l.eqn n 0 hn, ← Functor.map_comp, a]
    · rw [m1, assoc, ← l.eqn n 1 hn, ← Functor.map_comp, f]
  · erw [tip, assoc, ← Functor.map_comp, g, l.eqn, IsIso.inv_hom_id_assoc]

end Dials
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
