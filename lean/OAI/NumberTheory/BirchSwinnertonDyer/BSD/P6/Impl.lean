module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tank.Effect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Tread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Plenty.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.MassAPI


noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6

open _root_.CategoryTheory CategoryTheory Limits P3 Vol Koszul SharedCat FM
open scoped ENNReal

section

variable {C : Type*} [Category* C] [Abelian C] (L : Len C ℝ≥0∞)

/-- Read a packet length as a rank. -/
lemma charge_eq (S : ShortComplex C) (p : S ⟶ S) :
    L.rk (kernel.ι S.g ≫ p.τ₂ ≫ cokernel.π S.f) =
      L (image (ShortComplex.homologyMap p)) := by
  have i : S.cyclesIsoKernel.inv ≫ S.iCycles = kernel.ι S.g := by simp
  have j : S.pOpcycles ≫ S.opcyclesIsoCokernel.hom = cokernel.π S.f := by simp
  rw [← i, Category.assoc, L.rk_epi_comp, ← j, ← Category.assoc p.τ₂,
    ← Category.assoc, L.rk_comp_mono, ← ShortComplex.π_homologyMap_ι,
    L.rk_epi_comp, L.rk_comp_mono, L.rk_eq_len_image]

variable {X Y Z : C} {u : X ⟶ X} {v : Y ⟶ Y} {w : Z ⟶ Z}

lemma coker_mono (a : X ⟶ Y) (b : Y ⟶ Z) (h : IsSES a b)
    (hu : Mono u) (hv : Mono v) (hw : Mono w)
    (ha : u ≫ a = a ≫ v) (hb : v ≫ b = b ≫ w) :
    L (cokernel u) ≤ L (cokernel v) := by
  have h' : IsSES (cokernel.map _ _ _ _ ha) (cokernel.map _ _ _ _ hb) :=
    IsSES.nine_right (.cokernel u) (.cokernel v) (.cokernel w) h h
      ha (cokernel.π_desc ..) hb (cokernel.π_desc ..)
  have := h'.mono
  exact L.len_le_of_mono (cokernel.map _ _ _ _ ha)

lemma coker_epi (a : X ⟶ Y) (h : Epi a)
    (ha : u ≫ a = a ≫ v) :
    L (cokernel v) ≤ L (cokernel u) := by
  have : Epi (cokernel.map _ _ _ _ ha) :=
    epi_of_epi_fac (show cokernel.π u ≫ _ = a ≫ cokernel.π v from cokernel.π_desc ..)
  exact L.len_le_of_epi (cokernel.map _ _ _ _ ha)

lemma chase {U V W : Test C}
    (f : U.Hom V) (g : V.Hom W)
    (h₁ : IsSES f.f₁ g.f₁) (h₂ : IsSES f.f₂ g.f₂)
    {V₀ W₀ : C} (g₀ : V₀ ⟶ W₀) (epi : Epi g₀)
    (b : V₀ ⟶ V.X₁) (c : W₀ ⟶ W.X₁)
    (bd : b ≫ V.d = 0) (bg : b ≫ g.f₁ = g₀ ≫ c)
    (hv : ∀ x, ap V.e x = 0 → ∃ y, ap V.d y = ap V.P₂ x)
    (hw : ∀ y, ap W.d y = 0 → ∃ z, ap c z = ap W.P₁ y)
    (x : El U.X₂) (hx : ap U.e x = 0) :
    ∃ y, ap U.d y = ap U.P₂ x := by
  obtain ⟨y,hy⟩ := hv (ap f.f₂ x) (by
    rw [← ap_comp, ← f.naturality_e, ap_comp, hx, map_zero])
  rw [← ap_comp, ← f.naturality_P₂, ap_comp] at hy
  obtain ⟨z,hz⟩ := hw (ap g.f₁ y) (by
    rw [← ap_comp, ← g.naturality_d, ap_comp, hy, ← ap_comp, h₂.zero, ap_zero])
  obtain ⟨z,rfl⟩ := surjective_ap g₀ z
  obtain ⟨u,hu⟩ := h₁.exact.ex_ap (ap V.P₁ y - ap b z) (by
    rw [map_sub, ← ap_comp, g.naturality_P₁, ap_comp, ← ap_comp b, bg, ap_comp, hz, sub_self])
  have := h₂.mono
  have e : ap U.d u = ap (U.P₂ ≫ U.P₂) x := by
    apply injective_ap f.f₂
    rw [← ap_comp, f.naturality_d, ap_comp, hu, map_sub, ← ap_comp b, bd, ap_zero, sub_zero,
      ← ap_comp, ← V.comm_d, ap_comp, hy, ← ap_comp, ← f.naturality_P₂, ap_comp, ap_comp]
  refine ⟨u - ap U.H x, ?_⟩
  rw [map_sub, e, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add, ← ap_sub,
    U.idem, ap_add, ap_comp, ap_comp, hx, map_zero, add_zero]

end

/-! ### Intertwinings in a flag -/

variable {P : Probe} [P.Saturated] (W : FlagBan ℝ P)
variable {X Y : RList} {a : RM W.obj X Y}

lemma flagOps_lo : flagOps W ⊆ preserves W.lo := fun _ h ↦ h.2

lemma flagOps_hi : flagOps W ⊆ preserves W.hi := fun _ h ↦ h.1

lemma inter_minor (ha : a.Supported (flagOps W))
    (ha' : a.Supported (preserves W.lo)) :
    RM.Inter (embed W) (a.minor W ha) (a.quotient ha') := by
  intro i j n
  let f := (show W.Pres W (a i j n) from ha i j n).lift
  change f.minor ≫ _ = _
  rw [← cancel_epi W.π, ← Category.assoc, ← f.sqπ, Category.assoc, π_embed,
    ← Category.assoc, f.sqι, Category.assoc]
  change W.ι ≫ a i j n ≫ W.lo.π = _
  rw [RM.inter_quotient ha', ← Category.assoc, ← π_embed, Category.assoc]

namespace Koszul.Run

variable {C : Type*} [Category* C] [Abelian C]
  (r : Run P C) (T : Target W.obj)
  (h : T.Supported (flagOps W))
  (hl : T.Supported (preserves W.lo))
  (hh : T.Supported (preserves W.hi))

def inject :
    (r.test (T.minor W h)).Hom (r.test (T.quotient hl)) :=
  ⟨r.sta T.X₁ _ (tame_embed W),
    r.sta T.X₂ _ (tame_embed W),
    r.sta T.X₃ _ (tame_embed W),
    (r.inter (ha := tame_embed W) (inter_minor W h.d hl.d) :),
    (r.inter (ha := tame_embed W) (inter_minor W h.e hl.e) :),
    (r.inter (ha := tame_embed W) (inter_minor W h.P₂ hl.P₂) :),
    (r.inter (ha := tame_embed W) (inter_minor W h.P₁ hl.P₁) :),
    (r.inter (ha := tame_embed W) (inter_minor W h.H hl.H) :)⟩

def project :
    (r.test (T.quotient hl)).Hom (r.test (T.quotient hh)) :=
  ⟨r.sta T.X₁ _ (tame_further W.lo_hi),
    r.sta T.X₂ _ (tame_further W.lo_hi),
    r.sta T.X₃ _ (tame_further W.lo_hi),
    (r.inter (ha := tame_further W.lo_hi) (RM.inter_further W.lo_hi hl.d hh.d) :),
    (r.inter (ha := tame_further W.lo_hi) (RM.inter_further W.lo_hi hl.e hh.e) :),
    (r.inter (ha := tame_further W.lo_hi) (RM.inter_further W.lo_hi hl.P₂ hh.P₂) :),
    (r.inter (ha := tame_further W.lo_hi) (RM.inter_further W.lo_hi hl.P₁ hh.P₁) :),
    (r.inter (ha := tame_further W.lo_hi) (RM.inter_further W.lo_hi hl.H hh.H) :)⟩

/-- The minor vanishes if we win on the lower quotient,
and also on the upper quotient one slot back. -/
lemma win_minor (hex : r.Exact)
    {X₀ : RList} (d₀ : RM W.obj X₀ T.X₁)
    (hl₀ : d₀.Supported (preserves W.lo)) (hh₀ : d₀.Supported (preserves W.hi))
    (z : T.d * d₀ = 0)
    (hlo : r.Win (T.quotient hl))
    (hhi : ∀ y, ap (r.act (T.d.quotient hh.d)) y = 0 →
      ∃ z, ap (r.act (d₀.quotient hh₀)) z = ap (r.act (T.P₁.quotient hh.P₁)) y) :
    r.Win (T.minor W h) := by
  have bd : r.act (d₀.quotient hl₀) ≫ r.act (T.d.quotient hl.d) = 0 := by
    have z' := ((RM.inter_quotient hl.d).mul (RM.inter_quotient hl₀)).unique .zero z
    rw [← r.mul, z', map_zero]
  exact chase (inject W r T h hl) (project W r T hl hh)
    (hex.flag W T.X₁) (hex.flag W T.X₂) _ (hex.flag W X₀).epi
    (r.act (d₀.quotient hl₀)) (r.act (d₀.quotient hh₀)) bd
    (r.inter (ha := tame_further W.lo_hi) (RM.inter_further W.lo_hi hl₀ hh₀) :) hlo hhi

lemma miss_inter {X Y : Ban ℝ P} {S : RList}
    {u : RM X S S} {v : RM Y S S} {a : X ⟶ Y} (ha : Tame a) (h : RM.Inter a u v) :
    miss (r.act u) ≫ r.sta S a ha = r.sta S a ha ≫ miss (r.act v) := by
  simp [miss, r.inter h]

/-- Uniform budget, paying just the original cokernel length
in the preceding degree. -/
lemma budget_minor {L : Len C ℝ≥0∞} (hex : r.Exact)
    (hf : r.Flat L) (hw : W.obj.Finite) :
    (r.test (T.minor W h)).mass L ≤ L (cokernel (miss (r.act T.P₁))) := by
  have hy := (W.Y_finite hw).rank_ne_top
  refine (budget hf hy (T.minor W h)).trans ?_
  have hl := h.mono (flagOps_lo W)
  have hh := h.mono (flagOps_hi W)
  apply le_trans _ (coker_epi L _ (hex.epi W.lo T.X₁)
    (r.miss_inter (.of_ocost_zero W.lo.ocost_π) (RM.inter_quotient hl.P₁)))
  exact coker_mono L _ _ (hex.flag W T.X₁)
    (hf.mono hy (T.minor W h).flat₁)
    (hf.mono (W.lo.finite_quot hw).rank_ne_top (T.quotient hl).flat₁)
    (hf.mono (W.hi.finite_quot hw).rank_ne_top (T.quotient hh).flat₁)
    (r.miss_inter (tame_embed W) (inter_minor W h.P₁ hl.P₁) :)
    (r.miss_inter (tame_further W.lo_hi) (RM.inter_further W.lo_hi hl.P₁ hh.P₁) :)

end Koszul.Run
end BSD.P6

namespace BSD.P6.Tank

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open P3 Vol Precision Germ SharedCat P4 Invariant Koszul Route
open scoped ENNReal

attribute [local irreducible] FlagBan.instPreadditive

/-! ### One-dimensional grid

For a single list use the grid with second depth zero.
This will give a quadratic (rather than cubic) budget.
-/

def line {X : RList} (h : X.Thin) : Grid X where
  a := X.d
  b _ := 0
  max_eq _ := by simp
  card := by
    obtain ⟨c,h⟩ := h
    refine ⟨c, fun m n => ?_⟩
    by_cases hn : 0 = n
    · simpa [← hn] using h m
    · simp [hn]

lemma gain {X : RList} (h : X.Thin) (i j : X) :
    (line h).stepGain i j ≤ RMat.gap X X 100 i j + RMat.gain X X i j := by
  have e : ((line h).penalty i j : ℝ) = RMat.gap X X 2 i j := by
    simp [Grid.penalty, line, RMat.gap]
  rw [Grid.stepGain, e, add_comm]
  gcongr
  exact RMat.gap_mono (by decide) _ _

section

variable {P : Probe} [P.Saturated]

lemma slope {V : Ban ℝ P} {b : PBase V Unit} {k : ℤ}
    {A : CochainComplex (PCat b) ℤ} {p : PMor k A A}
    (s : Seed A p) (n : ℤ) (h : ((A.X n).l ()).Thin) :
    (line h).Step (s.P n) :=
  ⟨10, by norm_num,
    ((pointMat_strong (s.delayed n)).tilt_strong (ramp 0 n).prop.2 (ramp 0 n).prop.1).of_le (gain h)⟩

/-! ### Length of a packet -/

lemma amount {W : Ban ℝ P}
    (T : Target W) (i : Index) (D : Disk)
    {Z : (i.site P).RAb} (e : T.packet i D ≅ Z) :
    ((realize i D).test T).mass (LengthInf.std _) = elen Z :=
  (charge_eq (LengthInf.std _) (T.panel i D)
    ((Depth.EntCat.complexify P ⋙ Depth.growth (O i D)).mapShortComplex.map T.arrow)).trans
      ((LengthInf.std _).iso' e)

end


/-! ### Use the whole target

On one and the same typical set, detect through degree k.
Then the chase kills every positive degree ≤ k on every minor.
Charge those slots to their respective preceding projectors.
-/

variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (X : Entries S)
    {k : ℤ}

def Computes (T : Aim B.R.W.arch k) : Prop :=
  ∀ d : Datum B, ∃ h : T.Supported (flagOps d.main),
    ∀ m (hm : m+1 ≤ k) i D, Nonempty
      (((T.target m hm).minor d.main (h.target m hm)).packet i D ≅ meter d S hs X i D (m+1))

def Outside (k : ℤ) : Prop :=
  ∀ n, n ≤ 0 ∨ k < n → ∀ (d : Datum B) i D, IsZero (meter d S hs X i D n)

lemma quiet (T : Aim B.R.W.arch k) (c : Computes B S hs X T)
    (out : Outside B S hs X k) {D} (hD : Plenty.Succeeds B.toContext T D) :
    ∀ (d : Datum B) i n, IsZero (meter d S hs X i D n) := by
  have mono (a) (h : B.Zone a) : B.RS a ≤ B.R.realSupport (footprint B) :=
    B.R.realSupport_mono (physical_mono (B.model.spread_mono h.subset))
  intro d i n
  by_cases hn : k < n
  · exact out n (.inr hn) d i D
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1+1 := ⟨n-2, by omega⟩
  have hm : m+1+1 ≤ k := by omega
  obtain ⟨h,e⟩ := c d
  apply LengthInf.faithful
  refine (amount _ i D (e _ hm i D).some).symm.trans ?_
  apply (Run.win_iff LengthInf.faithful).mp
  obtain ⟨hl,hlo⟩ := hD _ hm i d.main.lo (fun _ h _ ha _ => (d.main_pres (mono _ h ha)).2)
  obtain ⟨hh,hhi⟩ := hD m (by omega) i d.main.hi (fun _ h _ ha _ => (d.main_pres (mono _ h ha)).1)
  exact Run.win_minor d.main _ (T.target _ hm) (h.target _ hm) hl
    ((h.target _ hm).mono (flagOps_hi d.main))
    (exact_realize i D) (T.d m) ((h.mono (flagOps_lo d.main)).d m) hh.d
    (T.zero m) hlo hhi

lemma result (T : Aim B.R.W.arch k) (c : Computes B S hs X T)
    {s : Finset ℝ} (p : Plenty B.toContext s T)
    (out : Outside B S hs X k)
    (thin : ∀ n, (T.l n).Thin)
    (cheap : ∀ n, (line (thin n)).Step (T.P n)) :
    Effect (k+1) B S hs X := by
  let β (n : ℤ) := Potential.riesz (Jensen.ld (pivot (T.P (n-1))))
  have blue (n) : Blue (β n) 2 :=
    (cheap _).complex.blue_thin B.R.W.finite.complex.rank_ne_top (thin _)
  have := p.net_neBot
  obtain ⟨_,hl⟩ := p.loyal.exists
  obtain ⟨budget,detects⟩ := p.detect hl
  refine ⟨⟨_,budget,fun _ hd hμ => quiet B S hs X T c out (detects _ hd hμ)⟩, _,
    (Blue.sum (s := Finset.Ioc 0 k) (fun n _ => blue n)).budget, ?_⟩
  intro d i D
  refine ⟨fun n hn => out n (by omega) d i D, ?_⟩
  obtain ⟨h,e⟩ := c d
  rw [Measure.finsetSum_apply, volumeCost, tsum_eq_sum (s := Finset.Ioc 0 k)]
  · refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    have hm : m+1 ≤ k := (Finset.mem_Ioc.mp hn).2
    dsimp only [β]
    rw [add_sub_cancel_right, ← amount _ i D (e _ hm i D).some,
      ← defect i D (T.flat_P m) B.R.W.finite]
    exact Run.budget_minor d.main _ _ (h.target _ hm)
      (exact_realize i D) (flat i D) B.R.W.finite
  · exact fun n hn => (LengthInf.std _).zero'
      (out n (by rw [Finset.mem_Ioc] at hn; omega) d i D)

public theorem run : ∃ k, ∀ B S hs X, Effect k B S hs X := by
  let k : ℤ := (Epoch.boundary : ℤ) + 1
  refine ⟨k+1, fun B S hs X => ?_⟩
  obtain ⟨_,_,_,s,thin,⟨plenty⟩,c,out,_⟩ := Gear.gears k le_rfl (k.toNat+11) (by omega) B S hs X
  exact result B S hs X _ c plenty out thin (fun n => slope s n (thin n))

end BSD.P6.Tank

end OAI.NumberTheory.BirchSwinnertonDyer
