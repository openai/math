module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Breeze
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Uniformity of dynamic display on thin slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Filter Cloud Wires
open scoped Topology

private lemma dist_le {C : Ac.{0}} [Abel C] [Measured C] {X Y : C} (f g : Mor X Y) :
    dist f.range g.range ≤ 2 * (len C).rk (f - g) := by
  have k (f g : Mor X Y) : dist (f.range ⊔ g.range) g.range ≤ (len C).rk (f - g) := by
    rw [dist_comm, Sb.dist_eq, Length.sbDist, sup_eq_right.mpr le_sup_right, inf_eq_left.mpr le_sup_right,
      sub_le_iff_le_add]
    refine le_trans ((len C).sb_mono (sup_le ?_ le_sup_right))
      ((len C).sb_sup_le (f - g).range g.range)
    rintro _ ⟨x, rfl⟩
    exact Sb.mem_sup.mpr ⟨(f - g) x, ⟨x, rfl⟩, g x, ⟨x, rfl⟩, by simp⟩
  refine (dist_triangle _ (f.range ⊔ g.range) _).trans ?_
  rw [two_mul]
  refine add_le_add ?_ (k f g)
  rw [dist_comm, sup_comm, ← neg_sub g f, Length.rk_neg]
  exact k g f

variable [ExtensionKit.{0,0}]

/-- Padding the left slot. -/
private abbrev pad {H : Cloud} (K T Z : H.N)
    (f : H.W.Mat (T ⊗ₒ Z) (T ⊗ₒ Z)) : H.W.Mat ((K ⊗ₒ T) ⊗ₒ Z) ((K ⊗ₒ T) ⊗ₒ Z) :=
  H.W.wire.map (tAssoc _ _ _).hom ≫ₐ H.R.active.wl K f ≫ₐ H.W.wire.map (tAssoc _ _ _).inv

private lemma pad_cost {H : Cloud} (K T Z : H.N)
    (f : H.W.Mat (T ⊗ₒ Z) (T ⊗ₒ Z)) (g : H.W.Mat Z Z) (d : ℝ) :
    dist (H.W.coeff (pad K T Z f) d).range
      (H.W.coeff (H.R.active.wl (K ⊗ₒ T) g) d).range ≤
    2 * (H.W.rank K * H.W.crk d (f - H.R.active.wl T g)) := by
  have e : pad K T Z f - H.R.active.wl (K ⊗ₒ T) g =
      pad K T Z (f - H.R.active.wl T g) := by
    have e : H.R.active.wl K (f - H.R.active.wl T g) =
        H.R.active.wl K f - H.R.active.wl K (H.R.active.wl T g) :=
      map_sub (H.R.active.wlHom K _ _) _ _
    unfold pad
    rw [e, Mor.sub_seq, Mor.seq_sub]
    congr 1
    rw [← Mor.seq_assoc, ← Active.wl_assoc, Mor.seq_assoc, ← AF.map_seq]
    simp
  refine (dist_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← coeff_sub, e, pad, coeff_seq, coeff_seq]
  refine ((len H.C).rk_seq_le_right ..).trans (((len H.C).rk_seq_le_left ..).trans ?_)
  rw [Running.coeff_wl, Shot.rk_wl]
  exact le_rfl

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {P : Pod B D} {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {R : Rig S a U} {X : B.N} {d ε : ℝ}
local notation "Sea" => V.brew fun _ => B
local notation "Core" => U.brew fun _ => B
local notation "β" => U.bconst B

local notation "WL" => Active.wl (Running.active (Cloud.R Sea))
local notation "cr" => Wires.crk (Cloud.W Sea)
local notation "ks" => coeff (Cloud.W Sea)
variable {m : D.Pt → B.W.Mat X X} {K : I → (V.brew fun _ => B).N}

omit [ExtensionKit] [Blend] [B.Central] in
private lemma radius (w : S.GoodThin m) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ (a : Band D) (d : ℝ), 0 < d → ∀ (z : a.End) (t : ℝ), 0 < t →
      t < r → a.c * t < r * d →
      cr d (S.eval a.c (.fixed z) t m - WL (S.T t) ((V.bdiag B).mat (m z))) ≤ ε*d*t := by
  have hx := B.W.rank_nonneg X
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (w (half_pos hε))
  let δ := ε/2 / (B.W.rank X + 1)
  have pos : 0 < δ := div_pos (half_pos hε) (by linarith)
  refine ⟨min r δ, lt_min hr pos, ?_⟩
  intro a d hd z t ht hr h
  refine (hr' ⟨ht, (lt_min_iff.mp hr).1⟩ d hd a.pos z z.property.1).trans ?_
  have h' : B.W.rank X * a.c * t ≤ ε/2 * d := by
    calc
      _ = _ := mul_assoc ..
      _ ≤ B.W.rank X * (δ * d) := mul_le_mul_of_nonneg_left
        (h.le.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hd.le)) hx
      _ ≤ (B.W.rank X + 1) * (δ * d) := by gcongr; linarith
      _ = _ := by
        rw [← mul_assoc]
        unfold δ
        rw [mul_div_cancel₀ _ (by linarith)]
  exact mul_le_mul_of_nonneg_right (by linarith) ht.le

omit [ExtensionKit] [Blend] in
private lemma bmat_wl {C : I → Cloud} (X Y : (U.brew C).N)
    (f : ∀ i, (C i).W.Mat (U.pass C i Y) (U.pass C i Y)) :
    (U.brew C).R.active.wl X (U.bmat C Y Y f) =
      U.bmat C (X ⊗ₒ Y) (X ⊗ₒ Y)
        (fun i => (C i).R.active.wl (U.pass C i X) (f i)) := by
  rw [Active.wl, ← U.bmat_wire, ← U.bmat_wire, ← U.bmat_wr, ← U.bmat_seq, ← U.bmat_seq]
  rfl

open Sail

local notation "fibre" => fun (_ : I) => Sea
local notation "padAt" s:arg i:arg => K i ⊗ₒ S.T (Shot.t s i)

private lemma parked (h : R.Holds P) (s : Shot S a U K) (m : D.Pt → B.W.Mat X X) :
    (R.slot s).sp (R.static.sub ((sail m d).low U s.z)) =
      U.bsub fibre d (s.F (β X)) (fun i =>
        (ks (WL (padAt s i) ((V.bdiag B).mat (m (s.z i)))) d).range) := by
  rw [h.slot_static_sub]
  have b : (sail m d).low U s.z =
      ((Core).W.coeff (U.bmat _ (β X) (β X) (fun i => m (s.z i))) d).range := by
    rw [← U.bedge_coeff, ← U.bsub_range]
    rfl
  rw [b, Emb.sub_range, Shot.lcyl_range, Emb.arr_coeff, U.tint_bmat, ← Running.coeff_wl,
    bmat_wl, ← U.bedge_coeff, ← U.bsub_range]
  rfl

private lemma spinning (h : R.Holds P) (s : Shot S a U K) (hm : Split P m)
    {u} (hu : (sail m d).Lift R u) :
    (R.slot s).sp u =
      U.bsub fibre d (s.F (β X)) (fun i => (ks (s.cellEval i X X m) d).range) := by
  obtain ⟨v, hv, hs⟩ := hm.lift h d
  rw [hu.unique hv, hs, Script.slot, ← U.bedge_coeff, ← U.bsub_range]
  rfl

/-- If a whole family of sails (all widths) comes from one GoodThin polynomial idempotent,
slots are uniformly close to endpoint in the thin regime, over all bands. -/
lemma Sail.Split.thin (hm : Split P m) (w : S.GoodThin m) (hv : S.Regular) (hε : 0 < ε) :
    ∃ r > (0 : ℝ),
      ∀ {a : Band D} {d : ℝ}, 0 < d →
      ∀ {I : Type} {U : UFrame I} {R : Rig S a U}, R.Holds P →
      ∀ {u}, (sail m d).Lift R u →
      ∀ {K} (s : Shot S a U K),
        (∀ᶠ i in U.f, s.t i < r ∧ a.c * s.t i < r*d) →
        dist ((R.slot s).sp u) ((R.slot s).sp (R.static.sub ((R.ep s.z).sp u))) ≤
          ε*d*s.scale := by
  obtain ⟨r, hr, h⟩ := radius w (half_pos hε)
  refine ⟨r, hr, ?_⟩
  intro a d hd I U R hR u hu K s hs
  rw [hu.2, parked hR, spinning hR s hm hu, Sb.dist_eq]
  refine le_of_tendsto_of_tendsto (U.bsub_dist _ _ _ _ _) (s.tends.const_mul _) ?_
  filter_upwards [hs] with i hi
  rw [← Sb.dist_eq, (Sea).R.rank_tensor, hv.rank (s.tpos i)]
  refine (pad_cost _ _ _ _ _ _).trans ?_
  calc
    _ ≤ 2 * ((Sea).W.rank (K i) * (ε/2 * d * s.t i)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h a d hd _ _ (s.tpos i) hi.1 hi.2) ((Sea).W.rank_nonneg _)) (by norm_num)
    _ = _ := by ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
