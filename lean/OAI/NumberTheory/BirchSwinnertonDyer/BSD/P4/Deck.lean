module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chord.Slip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Octave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PagesWin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RawScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport

/-!
# The bill at a finite pole

Apply the octave estimate, at the dressed rise that is the toll of
a bead. Integral section lifting at high degree makes both the
upper and lower estimates apply to restriction *from the page*.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Log P2 Rect WX SharedCat

section Division
variable {R : Realization} {X Y Z : Raw R.A}

lemma divide_raw (f : X ⟶ Y) {n : ℕ} (hn : n ≠ 0)
    (h : (Raw.baseChange (R.reduce n)).map f = 0) :
    ∃ g : X ⟶ Y, f.rational = n • g.rational := by
  let q := (n : ℚ)⁻¹ • f.rational
  have eq : n • q = f.rational := by
    dsimp only [q]
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul]
    simp [hn]
  obtain ⟨g,gq⟩ : ∃ g : X ⟶ Y, g.rational = q := by
    refine Columns.lift_hom _ _ (fun i j => R.W.mem_iAQ_iff.mp ?_)
    refine R.divide_iAQ (f.matrix i j) n hn (congrArg (fun a => a.matrix i j) h) _ ?_
    rw [← q.entry_nsmul, eq]
    rfl
  exact ⟨g, by rw [gq, eq]⟩


lemma divide_bill (β : Z.rational ⟶ X.rational)
    (g : Z ⟶ Y) (f : X ⟶ Y) (e : β ≫ f.rational = g.rational)
    (mono : IsIso f.rational) (split : IsSplitEpi g)
    {n p : ℕ} (hn : n ≠ 0)
    (h : (Raw.baseChange (R.reduce n)).map (p • f) = 0) :
    ∃ s : X ⟶ Z, n • (s.rational ≫ β) = p • 𝟙 _ := by
  obtain ⟨t, ht⟩ := divide_raw _ hn h
  refine ⟨t ≫ section_ g, (cancel_mono f.rational).mp ?_⟩
  rw [Preadditive.nsmul_comp, Category.assoc, e, ← Proj.Hom.rational_comp,
    Category.assoc, IsSplitEpi.id, Category.comp_id, ← ht,
    Proj.Hom.rational_nsmul, Preadditive.nsmul_comp, Category.id_comp]

end Division


lemma cut_split {C : Context} {W : WX C} {z : W.Tray} {d : W.T} {i : W.α}
    {X Y : Dress C} (hx : (z.leaf.box d).Sees i X) (hy : (z.box d).Sees i Y)
    (split : IsSplitEpi ((Γmap z.π).app d)) :
    IsSplitEpi (X.res Y) := by
  have r : (z.leaf.box d).Refines (z.box d) :=
    .of_subset rfl le_rfl (fun _ h => (List.not_mem_nil h).elim)
  have e : r.hom = (Γmap z.π).app d := by
    let k := (r.sendsG (.clear _))
    refine (k.hom_eq_res_same (ps := z.ps)).trans ?_
    refine congrArg (fun f => (Γmap f).app d) ?_
    exact (Category.id_comp _).symm.trans (QSlot.π_res _ [] ..)
  have : IsSplitEpi r.hom := e ▸ split
  rw [← hx.send_res hy r]
  exact .mk' ⟨hy.send hx (section_ r.hom), by
    change hy.send hx (section_ r.hom) ≫ hx.send hy r.hom = 𝟙 _
    rw [← Box.SeesG.send_comp, IsSplitEpi.id, Box.SeesG.send_id]⟩

namespace Bead

open Filter Scroll

abbrev width (p : Nat.Primes) (n : ℕ) : Rect.Caps :=
  Finsupp.single (.finite (ratPlace p)) n

variable {C : Context} (B : Bead C) (V : Primary) (τ : ℕ)

local notation "S" => master C
local notation "H" => hub C
local notation "N" => Backdrop.nominal C
local notation "w" => plus V B.hi
local notation "tray'" => tray C B.toSpec w τ
local notation "D" => B.dressD V τ
local notation "E" => Backdrop.dressE N V B.scene B.hi
local notation "W" => Backdrop.wide N V B.scene B.hi

lemma at_base : ((tray').box (S).datum).Film B.x D :=
  ⟨(hub_captures C B.toSpec w τ 0 ((H).beadBase_zero ..).symm).sees B.x,
    tray_solid ..⟩


/-- Relative width a corresponds to absolute twist at nominal + a. -/
abbrev floor (a : Rect.Caps) := (S).twist (nominal C + a)

lemma floor_eq (a : Rect.Caps) :
    floor (C := C) a = (S).datum + (S).twist a :=
  (map_add (S).twistMap ..).trans (congrArg (· + _) (S).twist_nominal)

lemma at_wide (a : Rect.Caps) :
    ((tray').box (floor a)).Film B.x (B.slip V τ a) := by
  let x := (B.at_base V τ).sees
  have z := x.addr.trans (B.tagAlong_zero V τ B.hi).symm
  refine ⟨⟨x.blank, B.slip_valid V τ a, ?_, ?_⟩, (B.at_base V τ).solid⟩
  · rw [show (B.slip V τ a).support = _ from B.slab_support]
    exact x.subset
  · have zw := congrArg TCell.w z
    have zp := congrArg TCell.ps z
    refine TCell.ext zw zp ?_
    let P := Rect.Packet.step B.scene B.slab
    change (H).stamp B.x (floor a) = (N).rect + P.pole a
    rw [floor_eq, TMap.add]
    apply congrArg₂
    · rw [← add_zero (N).rect, ← P.pole_zero]
      exact congrArg TCell.d z
    · rw [(S).twist_unary, stamp_unary]
      rfl


lemma width_nonneg (p : Nat.Primes) (n : ℕ) : 0 ≤ width p n :=
  Finsupp.single_nonneg.mpr (Nat.cast_nonneg _)

/-- At a specified finite pole the toll has the shape of a rung. -/
def rung (ht : τ ≤ 2) (p : Nat.Primes) (n : ℕ) :
    WX.Rung C D (B.slip V τ (width p n)) p n B.lo B.hi where
  short := (sub_le_iff_le_add'.mpr B.short).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le))
  «W» := H
  i := B.x
  x := ()
  l := (H).beadFibre (hub_light C) B.toSpec τ
  thin := show τ • Leg.band B.lo B.hi ≤ _ from
    nsmul_le_nsmul_left (Leg.band_nonneg.mpr B.lt.le) ht
  z := tray'
  cut := List.mem_singleton_self _
  «w» := ⟨(S).pole (width p n), map_nonneg (S).poleMap (width_nonneg p n)⟩
  width := Pole.uniform_single ..
  d := (S).datum
  e := floor (width p n)
  rise := by rw [floor_eq]; exact add_sub_cancel_right ..
  src := B.at_base V τ
  tgt := B.at_wide V τ _

/-- The slip is a quotient of the page, integrally at high degree.
Read both in the hub as well. -/
lemma at_page {a : Rect.Caps} (h : (W).High a) :
    ((tray').leaf.box (floor a)).Sees B.x (E a) := by
  let x := (B.at_wide V τ a).sees
  have zw := congrArg TCell.w x.addr
  have zd := congrArg TCell.d x.addr
  refine ⟨?_, (N).dressE_valid _ B.here _ h, x.subset, TCell.ext zw
    (uniformCuts_single _).symm zd⟩
  exact ((S).sheetSolid w).blank


lemma clip_split (ht : τ = 1 ∨ τ = 2) (p : Nat.Primes) :
    ∀ᶠ n in atTop, IsSplitEpi ((E (width p n)).res (B.slip V τ (width p n))) := by
  obtain ⟨r, hr⟩ := (S).hasDepth B.toSpec w (hub_bounded C)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (max (r - span (nominal C)) (W).ceil))] with n hn

  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  have hd : (S).Depth B.toSpec w (nominal C + width p n) := by
    apply hr
    rw [map_add, width, span_single]
    exact sub_le_iff_le_add'.mp h1
  have hi : (W).High (width p n) := by
    rwa [Wide.Data.High, width, Wide.deg_single]
  exact cut_split (B.at_page V τ hi) (B.at_wide V τ _).sees
    ((S).band_split _ _ hd ht (hub_loose C _))

/-- At a finite pole of width n, sufficiently large. The image of bill
is between p to powers tracking the two ends of the price spectrum,
up to O(1) powers. Integral lifts as maps. -/
public theorem bill_bounds (ht : τ = 1 ∨ τ = 2) (p : Nat.Primes) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      let a : Rect.Caps := Finsupp.single (.finite (ratPlace p)) n
      (n ≤ k * Real.exp B.lo * Real.log p.val →
        ∃ g : (W).E a ⟶ B.D V τ, g.rational = (p.val^k * p.val) • B.bill V τ a) ∧
      (k * Real.exp B.hi * Real.log p.val ≤ n →
        ∃ s : B.D V τ ⟶ (W).E a,
          p.val^k • (s.rational ≫ B.bill V τ a) = p.val • 𝟙 _) := by
  have small : τ ≤ 2 := by omega
  filter_upwards [B.clip_split V τ ht p] with n hn
  intro k
  let r := B.rung V τ small p n
  have h := width_nonneg p n
  constructor <;> intro hk

  · rw [← pow_succ]
    exact C.R.raw_scale _ _ _ (fun q m => r.upper q m k (by simpa using hk)) _
      (B.bill_toll _ _ h)
  · exact divide_bill _ _ _ (B.bill_toll _ _ h) (B.toll_iso _ _ h) hn
      (pow_ne_zero _ p.prop.ne_zero) (r.lower k (by simpa using hk))

end Bead
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
