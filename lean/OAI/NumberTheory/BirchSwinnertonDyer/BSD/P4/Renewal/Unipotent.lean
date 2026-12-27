module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal.Crank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal.Worth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Close
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Through
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact


@[expose] public section
noncomputable section

/-!
## Split lattices
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Vol

variable {P : Probe.{0}} {p : ℕ} {x y : ℝ}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Adic
local notation "deg" => (fun n : ℤ => (n : ℝ))
variable {R : ℤ → P.RAb}

/-- Split terms, polynomially close on both components to a rapid
reference. -/
def Woven (p : ℕ) (s : Paired.Sums R) (B : ∀ n, Subobject (R n)) (L : Jars s) : Prop :=
  ∃ T H, Near p B T ∧ Near p B H ∧ weave s T H = L

variable {B : ∀ n, Subobject (R n)} {s : Paired.Sums R} {L : Jars s}

lemma Woven.near [P.Saturated] (a : Woven p s B L) :
    Near p L (split s B) := by
  obtain ⟨T,H,e,f,rfl⟩ := a
  refine Near.symm ⟨e.left.slot s,?_⟩
  have g := ((e.close.reindex (v := deg) (·-1) (by simp; exact (Poly.refl _).sub (.const ..))).push
    (fun n => (s n).inl)).sup (f.close.push (fun n => (s n).inr))
  exact g

private lemma scale_subobj {X Y : P.RAb} (p : ℕ) (i : ℤ) (b : BinSum X Y)
    (U : Subobject X) (V : Subobject Y) :
    b.subobj (scale p i U) (scale p i V) = scale p i (b.subobj U V) := by
  refine le_antisymm (sup_le ((push_scale_le ..).trans (scale_mono _ _ (b.mapsTo_inl ..)))
    ((push_scale_le ..).trans (scale_mono _ _ (b.mapsTo_inr ..)))) ?_
  rw [b.subobj_eq_pull (scale ..) _]
  refine le_inf ?_ ?_
  · rw [← Subobject.push_le_iff_le_pull]
    exact (push_scale_le ..).trans (scale_mono _ _ (b.mapsTo_fst ..))
  · rw [← Subobject.push_le_iff_le_pull]
    exact (push_scale_le ..).trans (scale_mono _ _ (b.mapsTo_snd ..))

private lemma one {X Y : P.RAb} (b : BinSum X Y)
    (U : Subobject X) (L : Subobject b.pt) (z : IsZero X) :
    b.subobj U (L.push b.snd) = L := by
  have := Subobject.subsingleton_of_isZero z
  rw [Subsingleton.elim U ⊥]
  have e := b.total
  rw [z.eq_of_tgt b.fst 0, zero_comp, zero_add] at e
  unfold BinSum.subobj
  rw [Subobject.push_bot, bot_sup_eq, ← Subobject.push_comp, e, Subobject.push_id]

lemma Woven.scaled (r : Rapid p B) (c : Close p deg (split s B) L)
    (low : IsZero (R (0-1))) (a : ℤ → ℤ)
    (h : Poly deg fun n => a n)
    (eq : ∀ n ≠ 0, L n = scale p (a n) (split s B n)) :
    Woven p s B L := by
  let H := fun n => (L n).push (s n).snd
  let T := fun n => scale p (a (n+1)) (B n)
  have k : Poly deg (fun n => a (n+1)) :=
    Poly.trans (by simp; exact (Poly.refl _).add (.const ..)) (h.comp (·+1))
  refine ⟨T, H, ⟨r, Close.scaled _ _ k⟩, ⟨r, ?_⟩, funext fun n => ?_⟩
  · simpa only [split,BinSum.push_snd] using c.push (fun n => (s n).snd)
  · by_cases hn : n=0
    · subst n; exact one _ _ _ low
    · simp only [weave,T,H,sub_add_cancel,eq _ hn,split,← scale_subobj,BinSum.push_snd]

variable {W : P.RAb}

structure Wired (p : ℕ) (s : Paired.Sums R) (d : Diff s)
    (B : ∀ n, Subobject (R n)) (L : Jars s) (w : W ⟶ (s 0).pt)
    (V : CochainComplex P.RAb ℤ) (k : Into s V) : Prop where
  rapid : Rapid p B
  low : IsZero (R (0-1))
  close : Close p deg (split s B) (pad s L w)
  scale : ∃ a : ℤ → ℤ, Poly deg (fun n => a n) ∧
    ∀ n ≠ 0, L n = scale p (a n) (split s B n)
  blank : L 0 = ⊥
  nil (n) : IsNilpotent (pivotMap s d n - 1)
  sq (n) : d n ≫ d (n+1) = 0
  mono (n) : Mono (k n)
  range (n) : imageSubobject (k n) = L n
  comm (n) : k n ≫ d n = V.d n (n+1) ≫ k (n+1)
  wire_mono : Mono w
  entry : imageSubobject (w ≫ d.column) ≤ L 1

variable {d : Diff s} {w : W ⟶ (s 0).pt}
  {V : CochainComplex P.RAb ℤ} {k : Into s V}

lemma Wired.woven (h : Wired p s d B L w V k) : Woven p s B (pad s L w) := by
  obtain ⟨a,b,c⟩ := h.scale
  exact .scaled h.rapid h.close h.low a b (fun n hn => by simpa [pad,hn] using c n hn)

variable {T H : ∀ n, Subobject (R n)}

lemma Wired.cranked [P.Saturated] (h : Wired p s d B L w V k)
    (a : Near p B T) (b : Near p B H) (c : weave s T H = pad s L w) :
    Cranked p s d T H w V k where
  near := b.symm.trans a
  nil := h.nil
  low := h.low
  sq := h.sq
  mono := h.mono
  comm := h.comm
  blank := (h.range _).trans h.blank
  lat n hn := by rw [c, pad, Function.update_of_ne hn, h.range]
  wire := by rw [c,pad,Function.update_self]
  wire_mono := h.wire_mono
  entry := h.entry.trans (h.range _).ge

variable [P.Saturated]

private lemma through {X Y : P.RAb} {f : X ⟶ Y} {A U : Subobject X} {D V : Subobject Y}
    (a : Level p A) (b : Level p U) (c : Level p D) (d : Level p V)
    (h : Through f A U D V) :
    value p A - value p U = value p D - value p V :=
  have := h.mono
  (value_through f a c b d h.standard h.actual h.shadow).symm

/-- Signed term differences for a weave against the split pairing. -/
lemma bill (s : Paired.Sums R) (a : Near p B T) (b : Near p B H) :
    altSum p (weave s T H) (split s B) = altSum p H T := by
  let M := weave s T B
  have mix : Woven p s B M := ⟨T,B,a,⟨a.left,.refl ..⟩,rfl⟩
  have mid := mix.near.left
  have full := (show Woven p s B (weave s T H) from ⟨_,_,a,b,rfl⟩).near.left
  have h := b.symm.delta
  have t := a.symm.delta
  rw [(h.trans t.symm).eq]
  have i : Delta p (weave s T H) M (altSum p H B) := Alt.congr h fun n =>
    through (b.right.level _) (b.left.level _) (full.level _) (mid.level _)
      (.of_joint (s n).inr inferInstance (BinSum.pull_inr ..).symm (BinSum.pull_inr ..).symm
        ⟨_,sup_comm _ _,sup_comm _ _⟩)

  have j : Delta p M (split s B) (-altSum p T B) :=
    (Alt.prev t).congr fun n =>
      through (a.right.level _) (a.left.level _) (mid.level _) ((a.left.slot s).level _)
        (.of_joint (s n).inl inferInstance (BinSum.pull_inl ..).symm (BinSum.pull_inl ..).symm
          ⟨_,rfl,rfl⟩)
  exact (i.trans j).eq

lemma cancel_paired (s : Paired.Sums R) (a : Near p B T) :
    altSum p (split s T) (split s B) = 0 :=
  (bill s a a).trans (Delta.refl ..).eq

end BSD.P4.Renewal

/-!
## Unipotent pricing
-/

namespace BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Vol

variable {P : Probe.{0}} {p : ℕ} {x y : ℝ}

open _root_.HomologicalComplex HomologicalComplex

variable [P.Saturated] {R : ℤ → P.RAb} {W : P.RAb}
  {s : Paired.Sums R} {d : Diff s}
  {B T H : ∀ n, Subobject (R n)} {L : Jars s}
  {w : W ⟶ (s 0).pt} {V : CochainComplex P.RAb ℤ} {k : Into s V}

local notation:max "F" => Frac.functor (some p) (C := P.RAb)
local notation:max "♭" => CategoryTheory.Functor.map F

lemma Wired.worth (h : Wired p s d B L w V k)
    (hp : p.Prime) (braced : Braced p W) :
    ∃ u : W ⟶ V.cycles 1, u ≫ V.iCycles 1 ≫ k 1 = w ≫ d.column ∧
      Worth p (coho V) (♭ (u ≫ V.homologyπ 1))
        (altSum p (pad s L w) (split s B)) := by
  obtain ⟨T,H,a,b,c⟩ := h.woven
  rw [← c,bill s a b]
  obtain ⟨K,f,g,m,i,inK,z,t⟩ := (h.cranked a b c).decomposition hp
  refine ⟨g ≫ cyclesMap f 1, ?_, ?_⟩
  · rw [assoc,cyclesMap_i_assoc,inK]
  · have r := (Worth.origin braced (g ≫ K.homologyπ 1) z).viaLES t.coho (IsSES.cokernel f).les
    rw [← Functor.map_comp, assoc, homologyπ_naturality, zero_add] at r
    simpa using r

lemma Woven.clay (h : Woven p s B L)
    (sq : ∀ n, d n ≫ d (n+1) = 0)
    (nil : ∀ n, IsNilpotent (pivotMap s d n - 1))
    (zw : IsZero (s 0).pt) (fit : Fits V d L k) (hp : p.Prime) :
    Clay p (coho V) (altSum p L (split s B)) := by
  have := Subobject.subsingleton_of_isZero zw
  obtain ⟨T,H,a,b,c⟩ := h
  rw [← c,bill s a b]
  have crank : Cranked p s d T H (𝟙 _) V k :=
    { near := b.symm.trans a
      nil := nil
      sq := sq
      low := zw.of_epi (s 0).fst
      mono := fit.mono
      comm := fit.comm
      blank := Subsingleton.elim ..
      lat n _ := by rw [fit.range, c]
      wire := Subsingleton.elim ..
      wire_mono := inferInstance
      entry := by rw [zw.eq_of_src (𝟙 _) 0, zero_comp, imageSubobject_zero]; exact bot_le }
  obtain ⟨K,f,g,m,i,_,z,t⟩ := crank.decomposition hp
  rw [← zero_add (altSum ..)]
  exact (t.coho.les_iff (IsSES.cokernel f).les).mp (.zero (fun n => by
    obtain rfl | hn := eq_or_ne n 1
    · exact zw.of_epi (g ≫ K.homologyπ 1)
    · exact z n hn))

end BSD.P4.Renewal

end OAI.NumberTheory.BirchSwinnertonDyer
