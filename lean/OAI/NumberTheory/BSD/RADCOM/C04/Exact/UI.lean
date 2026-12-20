module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.TableLink
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open OAI.NumberTheory.HeckeWeil.AR Sheet Filter Topology

universe u

variable {ι : Type u} (U : Ultrafilter ι)
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]

/-- Input to UI criterion. `c` is the scale relative to reference
`R` (it suffices to take `c = 1` for like-normalized families). -/
structure TestRF (P : GoodSet) (X : ∀ i, (W i).C.RF)
    (R : V.C.RF) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  refRF : R.IsRF P
  rank (j : SlotV) :
    Tendsto (fun i => (W i).r ((X i).obj j)) U (𝓝 (c * R.ρ * j.scale))
  laws : ∀ᶠ i in U, (X i).RFLaws P
  neutral (w) : ∀ᶠ i in U, (W i).Neutral ((X i).T w)
  bundle_S (B w) : ∀ᶠ i in U, (W i).Bundle ((X i).S B w)
  degree (B w) :
    Tendsto (fun i => (W i).d ((X i).S B w)) U (𝓝 (c * V.d (R.S B w)))
  ui (B w) : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U, ((W i).slope ((X i).S B w)).put (-t) ≤ ε
  two {p q : Nat.Primes} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q)
      {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Tendsto (fun i =>
      let f := (W i).η.arr (((X i).tape.rad p u (u+v)).copair ((X i).tape.rad q v (u+v)))
      f.tgt.rk - len f.im) U (𝓝 0)
  period {p : Nat.Primes} (hp : p ∈ P) {h : ℝ}
      {κ : Type} [Finite κ] {A : κ → Box} (part : Box.Period p h A) :
    Tendsto (fun i =>
      let f := ((W i).place p).redArr 1 ((X i).joint A (h * logPrime p))
      (W i).d f.tgt - (W i).charge f.im) U (𝓝 0)
  sharp (B) {p : Nat.Primes} (hp : p ∈ P) {u v : ℝ} (hu : u ≤ v) :
    ∀ᶠ i in U, ((W i).place p).Sharp ((X i).S B u) ((X i).S B v)
      (((X i).slot B).rad p u v) (B.lowDepth p (v-u)) (B.highDepth p (v-u))
  crossing {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
      {B A : Box} (align : Box.Aligned p d B A) (w) :
    ∀ᶠ i in U, (((W i).place p).redArr d ((X i).eval B w)).ker ≤
      (((W i).place p).redArr d ((X i).eval A w)).ker

variable {U} [Small.{1} ι] [UPTheory]

/-- Criterion conclusion. -/
structure PassRF (L : Ultra U W V) (P : GoodSet) (X : ∀ i, (W i).C.RF) : Prop where
  adm (j : SlotV) : Adm U W (fun i => (X i).obj j)
  valid (e : SlotE) :
    ∀ᶠ i in U, (X i).arr e :ₒ (X i).obj e.src ⟶ (X i).obj e.tgt
  rf {Y} (a : L.Cover X Y) : Y.IsRF P

class RFUITheory : Prop where
  criterion {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
      {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here] [V.Scaled]
      (L : Limit U W V)
      (lines : ∀ p : Nat.Primes, L.Lines (fun i => (W i).place p) (V.place p))
      {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ} :
    TestRF U P X R c → PassRF L.toUltra P X
  cross {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
      {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
      {L : Limit U W V}
      {P : GoodSet} {X : ∀ i, (W i).C.RF} {Y : V.C.RF}
      (a : L.Cover X Y) (hy : Y.WeakRF P)
      {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
      {B A : Box} (ha : Box.Cross p d B A)
      (lines : L.Lines (fun i => (W i).place p) (V.place p))
      {m : ∀ i, ℝ → (W i).C.Arr}
      (hm : ∀ᶠ i in U, (X i).IsCross p d B A (m i)) (w : ℝ) :
    (lines.red hd (a.pt (.slot B w))).Arr
      (lines.red hd (a.pt (.slot A w)))
      (fun i => m i w) (Y.cross p d B A w)

end OAI.NumberTheory.BSD.RADCOM.Coh
