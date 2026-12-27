module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport

/-!
# Local Lie coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P4.Basin
open Landing Soundings Rec Filling Filter Local

variable (B : Basin) (Y : Primary) {p : Nat.Primes}

open Tilt Reflex Graph Depth Log P3.Raw

private lemma adm_gem {R : P2.Realization} (X : Raw R.A) {T : R.sat.RAb}
    {f : T ⟶ (keel R p).rev.obj ((gem R).obj X)} (h : (keel R p).Tie f) :
    P3.Vol.Adm p T :=
  adm_of_tie (X:=R.W.extend.obj X) (fit:=((gem R).obj X).iseq) h

lemma torch_adm : P3.Vol.Adm p (Torch B.toContext p) :=
  adm_gem (Sheet.base B.toContext).lamp (B.win_tie p)

lemma rapid (r : ℝ) (h : Light ((B.refrain Y).stack.slot r).lane) :
    Parity.Rapid p (fun i => (keel B.R p).wt (((B.spire Y).slot r).lane i)) :=
  rapid_of_light _ _ ((B.song Y).motif.potent.stack.slot r) h

end BSD.P4.Basin

namespace BSD.P4.Graph.Quorum

open CategoryTheory Basin Tilt Log P3.Raw Landing Rec Reflex

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι]

/-- Local columns at the Lie object. -/
abbrev z (Q : Quorum B Y ι) (p) (i : ι) :
    Torch B.toContext p ⟶ (B.vista Y p).J :=
  B.win p ≫ (Q.present p).col i

/-- Local columns at the low residue stage. -/
abbrev w (Q : Quorum B Y ι) (p) :=
  shoe (B.vista Y p) r₀.ell (Q.z p)

lemma isSpun (Q : Quorum B Y ι) (p) : Spun p (Q.z p) :=
  Tilt.spun (keel B.R p) (Q.present p) B.torch_adm (B.win_tie p)

end BSD.P4.Graph.Quorum

namespace BSD.P4.Tilt

open SharedCat Adic Probe Landing Basin Graph Log P3.Raw Preadditive Subobject

variable {p : ℕ} {P : Probe} {X Y : P.RAb} {S T V : Subobject X}

/-- Bounded inclusion. -/
def Touch (p : ℕ) (S T : Subobject X) : Prop :=
  ∃ n : ℕ, scale p n S ≤ T

lemma Touch.trans (h : Touch p S T) (k : Touch p T V) : Touch p S V := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, k⟩ := k
  exact ⟨n+m, by rw [Nat.cast_add, ← scale_nat_nat]; exact (scale_mono _ _ h).trans k⟩

lemma Touch.push (h : Touch p S T) (f : X ⟶ Y) :
    Touch p (S.push f) (T.push f) :=
  h.imp fun _ g => by rw [scale_nat_push]; exact push_mono _ g

variable {D : Type*} [Category* D] [Preadditive D]

def Band (K : Keel P.RAb D p) : Prop :=
  ∀ {X Y : D} (f : X ⟶ Y), Touch p ((K.wt X).push (K.rev.map f)) (K.wt Y)

/-- Bounded mutual comparison with the reference lattice. -/
def Hilt (K : Keel P.RAb D p) {X : D} (S : Subobject (K.rev.obj X)) : Prop :=
  Touch p S (K.wt X) ∧ Touch p (K.wt X) S

lemma Hilt.move {K : Keel P.RAb D p} {X Y : D} {S : Subobject (K.rev.obj X)}
    (h : Hilt K S) (b : Band K) (f : X ⟶ Y) [IsIso f] :
    Hilt K (S.push (K.rev.map f)) := by
  refine ⟨(h.1.push _).trans (b _), ?_⟩
  simpa only [← push_comp, ← K.rev.map_comp, IsIso.inv_hom_id, K.rev.map_id, push_id]
    using ((b (inv f)).trans h.2).push (K.rev.map f)

private lemma touch_image {f : X ⟶ Y} {Z : P.RAb} {g : Z ⟶ Y}
    {n : ℕ} {a : X ⟶ Z} (e : a ≫ g = p^n • f) :
    Touch p (imageSubobject f) (imageSubobject g) :=
  ⟨n, by
    rw [scale_nat, ← push_top, ← push_comp, comp_nsmul, comp_id, ← e, push_comp]
    exact push_le_image ..⟩

section fixture

variable {ι : Type} [Fintype ι] {W L : P.RAb}

/-- Stitch calibrated columns. -/
private lemma touch_col (v : Fixture ι X Y) {w : W ⟶ X} {l : L ⟶ Y}
    {n : ℕ} {a : ι → (W ⟶ L)}
    (e : ∀ i, a i ≫ l = p^n • (w ≫ v.col i)) :
    Touch p (imageSubobject (biproduct.desc fun i => w ≫ v.col i)) (imageSubobject l) := by
  refine touch_image (a := biproduct.desc a) (n := n) ?_
  apply biproduct.hom_ext'
  intro i
  rw [comp_nsmul, biproduct.ι_desc_assoc, biproduct.ι_desc, e]

private lemma touch_row (v : Fixture ι X Y) {w : W ⟶ X} {l : L ⟶ Y}
    {n : ℕ} {a : ι → (L ⟶ W)}
    (e : ∀ i, a i ≫ w = p^n • (l ≫ v.row i)) :
    Touch p (imageSubobject l) (imageSubobject (biproduct.desc fun i => w ≫ v.col i)) := by
  refine touch_image (a := ∑ i, a i ≫ biproduct.ι (fun _ => W) i) (n := n) ?_
  rw [sum_comp]
  simp_rw [assoc, biproduct.ι_desc, ← assoc, e, nsmul_comp, assoc]
  rw [← Finset.smul_sum, ← comp_sum, v.total, comp_id]

end fixture

end BSD.P4.Tilt

namespace BSD.P4.Tilt

open Landing Graph Basin Log P3.Raw Preadditive

variable {R : P2.Realization} {ι : Type} [Fintype ι] {p : Nat.Primes} {X Y : Raw R.A}

-- As peal_clear, with common p-power denominator.
open Proj.Hom in
private lemma peal_scale (f : ι → (X.finite p ⟶ Y.finite p)) :
    ∃ k : ℕ, ∀ j, ∃ a : bell p X ⟶ bell p Y, peal p a = p.val ^ k • f j := by
  obtain ⟨k, h⟩ := R.clear_finite p
    (fun i : ι × Y.shape × X.shape => (f i.1).matrix i.2.1 i.2.2)
  exact ⟨k, fun j => Columns.lift_hom (R.fi p).subtype _ (fun i l =>
    ⟨⟨_, h (j, i, l)⟩, (entry_nsmul ..).symm⟩)⟩

private lemma lift_scale {W L : R.sat.RAb}
    {w : W ⟶ berg p X} {l : L ⟶ berg p Y}
    (hw : (keel R p).Tie (X := (gem R).obj X) w)
    (hl : (keel R p).Tie (X := (gem R).obj Y) l)
    (f : ι → (X.finite p ⟶ Y.finite p)) :
    ∃ (n : ℕ) (a : ι → (W ⟶ L)), ∀ i, a i ≫ l = p.val^n • (w ≫ bridgeF p (f i)) := by
  obtain ⟨n, h⟩ := peal_scale f
  choose g e using h
  refine ⟨n, fun i => hw.iso.hom ≫ (shell_tie p _).iso.inv ≫ powerFi p (g i) ≫
    (shell_tie p _).iso.hom ≫ hl.iso.inv, fun i => ?_⟩
  have eL : hl.iso.inv ≫ l = _ := (Iso.inv_comp_eq ..).mpr hl.iso_arrow.symm
  have eX : (shell_tie p X).iso.inv ≫ (shell p X).i = _ :=
    (Iso.inv_comp_eq ..).mpr (shell_tie p X).iso_arrow.symm
  erw [assoc _ _ l, assoc _ _ l, assoc _ _ l, assoc _ _ l, eL, Keel.Tie.iso_arrow, ← clang_shell,
    ← assoc _ (shell p X).i, eX, ← assoc, hw.iso_arrow, clang_eq p (e i), comp_nsmul]

lemma hilt {B : Basin} {V : Primary} (Q : Quorum B V ι) (p : Nat.Primes) :
    Hilt (keel B.R p) (X := (gem B.R).obj (B.pool.J V))
      (imageSubobject (biproduct.desc (Q.z p))) := by
  let h := shell_tie p (B.pool.J V)
  unfold Hilt
  erw [← h.wt_eq]
  constructor
  · obtain ⟨n, a, e⟩ := lift_scale (B.win_tie p) h (Q.apiece p).col
    exact touch_col (Q.present p) e
  · obtain ⟨n, a, e⟩ := lift_scale h (B.win_tie p) (Q.apiece p).row
    exact touch_row (Q.present p) e

end BSD.P4.Tilt

end OAI.NumberTheory.BirchSwinnertonDyer
