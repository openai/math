module

public import OAI.NumberTheory.BSD.C08.Core.Red
public import OAI.NumberTheory.BSD.C08.Core.UPTensor
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.C08.Core.Cylinder
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Cylinders on germ lattices and tensor compatibility

`g.red` commutes with tensoring, in both intersection (box) and sum
(cross) forms. Moreover, crossing an arbitrary local cut with such a
specialization preserves intersections and scales directed gaps.
Applied also after shorter projection, this lets us cross a projected
intersection inequality.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD

section

-- If a map scales directed gaps, it's a lattice morphism.
variable {L M : Type*} [ValLat L] [ValLat M] [Strict M]
  (f : L → M) {c : ℝ}
  (h : ∀ x y, gap (f x) (f y) = c * gap x y)

include h

theorem mono_of_gap_scale : Monotone f := by
  intro x y hxy
  apply gap_eq_zero.mp
  rw [h, gap_of_le hxy, mul_zero]

theorem inf_of_gap_scale (x y) : f (x ⊓ y) = f x ⊓ f y := by
  have h' : gap (f x) (f (x ⊓ y)) = gap (f x) (f y) := by rw [h, h, gap_inf]
  have hm := mono_of_gap_scale f h
  rw [gap_of_ge (hm inf_le_left), gap_eq] at h'
  exact eq_of_len_eq (hm.map_inf_le _ _) (sub_right_inj.mp h')

theorem sup_of_gap_scale (x y) : f (x ⊔ y) = f x ⊔ f y := by
  have h' : gap (f x) (f y) = gap (f (x ⊔ y)) (f y) := by rw [h, h, gap_sup]
  have hm := mono_of_gap_scale f h
  rw [gap_eq_sup, gap_of_ge (hm le_sup_right)] at h'
  exact (eq_of_len_eq (hm.le_map_sup _ _) (sub_left_inj.mp h')).symm

end

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}

namespace PlaceEnv.Sample

variable (s : V.Sample) (B D : A.Bundle) (b : ℝ)

def cyl : s.Cut B b → s.Cut (B ⊗ᵦ D) b :=
  (V.place s.p).cyl _ B D

def cyl' : s.Cut D b → s.Cut (B ⊗ᵦ D) b :=
  (V.place s.p).cyl' _ B D

def cross (x : s.Cut B b) (y : s.Cut D b) : s.Cut (B ⊗ᵦ D) b :=
  s.cyl B D b x ⊔ s.cyl' B D b y

end PlaceEnv.Sample

namespace Rot.Germ

variable {G : PhaseGroup} {R : Rot V G}
  (g : R.Germ) (B D : A.Bundle) {b : ℝ}

def cyl (x : g.Red B b) : g.Red (B ⊗ᵦ D) b :=
  g.pack _ b fun s => s.cyl B D b (x.rep s)

def cyl' (y : g.Red D b) : g.Red (B ⊗ᵦ D) b :=
  g.pack _ b fun s => s.cyl' B D b (y.rep s)

def cross (x : g.Red B b) (y : g.Red D b) : g.Red (B ⊗ᵦ D) b :=
  g.cyl B D x ⊔ g.cyl' B D y

def box (x : g.Red B b) (y : g.Red D b) : g.Red (B ⊗ᵦ D) b :=
  g.cyl B D x ⊓ g.cyl' B D y

end Rot.Germ

namespace PlaceEnv.Sample

variable (s : V.Sample) (B D : A.Bundle) (b : ℝ)

open ShaFiniteness.Stage.Obj

theorem red_rect (X : B.Cut) (Y : D.Cut) :
    s.red (B ⊗ᵦ D) b (X ⊗ₛ ⊤ ⊓ ⊤ ⊗ₛ Y) =
      s.red (B ⊗ᵦ D) b (X ⊗ₛ ⊤) ⊓ s.red (B ⊗ᵦ D) b (⊤ ⊗ₛ Y) := by
  rw [← tensRight_cut, ← tensLeft_cut]
  exact (V.place s.p).spec_rect _ B D X Y

theorem red_tens_top (X : B.Cut) :
    s.red (B ⊗ᵦ D) b (X ⊗ₛ ⊤) = s.cyl B D b (s.red B b X) := by
  rw [← tensRight_cut]
  exact (V.place s.p).spec_cyl _ B D X

theorem red_top_tens (Y : D.Cut) :
    s.red (B ⊗ᵦ D) b (⊤ ⊗ₛ Y) = s.cyl' B D b (s.red D b Y) := by
  rw [← tensLeft_cut]
  exact (V.place s.p).spec_cyl' _ B D Y

theorem proj_cyl {c : ℝ} (h : c ≤ b) (x) :
    s.proj (B ⊗ᵦ D) h (s.cyl B D b x) = s.cyl B D c (s.proj B h x) :=
  (V.place s.p).shorter_cyl (mul_le_mul_of_nonneg_right h s.delta_pos.le) B D x

theorem proj_cyl' {c : ℝ} (h : c ≤ b) (y) :
    s.proj (B ⊗ᵦ D) h (s.cyl' B D b y) = s.cyl' B D c (s.proj D h y) :=
  (V.place s.p).shorter_cyl' (mul_le_mul_of_nonneg_right h s.delta_pos.le) B D y

variable [AC.BarePlace.EvalGap]

theorem len_cyl (x) :
    s.len (B ⊗ᵦ D) b (s.cyl B D b x) = D.rank * s.len B b x := by
  rw [len, cyl, AC.BarePlace.Eval.len_cyl, mul_div_assoc, len]

theorem len_cyl' (y) :
    s.len (B ⊗ᵦ D) b (s.cyl' B D b y) = B.rank * s.len D b y := by
  rw [len, cyl', AC.BarePlace.Eval.len_cyl', mul_div_assoc, len]

theorem gap_cyl (x x') :
    s.gap (B ⊗ᵦ D) b (s.cyl B D b x) (s.cyl B D b x') = D.rank * s.gap B b x x' := by
  unfold gap cyl
  rw [AC.BarePlace.Eval.gap_cyl, mul_div_assoc]

theorem gap_cyl' (y y') :
    s.gap (B ⊗ᵦ D) b (s.cyl' B D b y) (s.cyl' B D b y') = B.rank * s.gap D b y y' := by
  unfold gap cyl'
  rw [AC.BarePlace.Eval.gap_cyl', mul_div_assoc]

theorem d1_cyl (x x') :
    s.d1 (B ⊗ᵦ D) b (s.cyl B D b x) (s.cyl B D b x') = D.rank * s.d1 B b x x' := by
  unfold d1 cyl
  rw [AC.BarePlace.Eval.d1_cyl, mul_div_assoc]

theorem d1_cyl' (y y') :
    s.d1 (B ⊗ᵦ D) b (s.cyl' B D b y) (s.cyl' B D b y') = B.rank * s.d1 D b y y' := by
  unfold d1 cyl'
  rw [AC.BarePlace.Eval.d1_cyl', mul_div_assoc]

theorem gap_cross_red_left (X : B.Cut) (y y') :
    s.gap (B ⊗ᵦ D) b (s.cross B D b (s.red B b X) y) (s.cross B D b (s.red B b X) y') =
      (B.rank - HeckeWeil.AR.len X) * s.gap D b y y' :=
  congrArg (· / s.delta)
    ((V.place s.p).eval_gap_cross_spec_left s.e _ B D X y y') |>.trans (mul_div_assoc ..)

theorem gap_cross_red_right (x x') (Y : D.Cut) :
    s.gap (B ⊗ᵦ D) b (s.cross B D b x (s.red D b Y)) (s.cross B D b x' (s.red D b Y)) =
      s.gap B b x x' * (D.rank - HeckeWeil.AR.len Y) :=
  congrArg (· / s.delta)
    ((V.place s.p).eval_gap_cross_spec_right s.e _ B D x x' Y) |>.trans (div_mul_eq_mul_div ..).symm

end PlaceEnv.Sample

namespace Rot.Germ

variable {G : PhaseGroup} {R : Rot V G}
  (g : R.Germ) (B D : A.Bundle)

theorem exact_cyl (b : ℝ) (x : B.UP) (y : D.UP) :
    g.Exact b ((B.upRect D).left x) ((B.upRect D).right y) := by
  obtain ⟨X, rfl⟩ := B.up_surj x
  obtain ⟨Y, rfl⟩ := D.up_surj y
  rw [exact_iff_inf, ← B.up_tens_top, ← B.up_top_tens, ← AC.Bundle.up_inf]
  simp only [red_up, PlaceEnv.Sample.red_rect, pack_inf]

variable [AC.BarePlace.EvalGap] {b : ℝ}

theorem cyl_pack (x : ∀ s : V.Sample, s.Cut B b) :
    g.cyl B D (g.pack B b x) = g.pack (B ⊗ᵦ D) b (fun s => s.cyl B D b (x s)) := by
  rw [cyl, pack_eq_iff]
  simp only [PlaceEnv.Sample.d1_cyl]
  have h := (g.pack_eq_iff _ _).mp (g.pack B b x).pack_rep
  simpa only [mul_zero] using h.const_mul D.rank

theorem cyl'_pack (y : ∀ s : V.Sample, s.Cut D b) :
    g.cyl' B D (g.pack D b y) = g.pack (B ⊗ᵦ D) b (fun s => s.cyl' B D b (y s)) := by
  rw [cyl', pack_eq_iff]
  simp only [PlaceEnv.Sample.d1_cyl']
  have h := (g.pack_eq_iff _ _).mp (g.pack D b y).pack_rep
  simpa only [mul_zero] using h.const_mul B.rank

theorem cross_pack (x : ∀ s : V.Sample, s.Cut B b) (y : ∀ s : V.Sample, s.Cut D b) :
    g.cross B D (g.pack B b x) (g.pack D b y) =
      g.pack (B ⊗ᵦ D) b (fun s => s.cross B D b (x s) (y s)) := by
  rw [cross, cyl_pack, cyl'_pack, ← pack_sup]
  rfl

section

variable (x x' : g.Red B b) (y y' : g.Red D b)

theorem len_cyl : len (g.cyl B D x) = D.rank * len x := by
  rw [cyl]
  apply tendsto_nhds_unique (g.pack_len ..)
  simp only [PlaceEnv.Sample.len_cyl]
  simpa only [Red.pack_rep] using (g.pack_len B b x.rep).const_mul D.rank

theorem gap_cyl :
    gap (g.cyl B D x) (g.cyl B D x') = D.rank * gap x x' := by
  rw [cyl, cyl]
  apply tendsto_nhds_unique (g.pack_gap ..)
  simp only [PlaceEnv.Sample.gap_cyl]
  simpa only [Red.pack_rep] using (g.pack_gap B b x.rep x'.rep).const_mul D.rank

theorem len_cyl' : len (g.cyl' B D y) = B.rank * len y := by
  rw [cyl']
  apply tendsto_nhds_unique (g.pack_len ..)
  simp only [PlaceEnv.Sample.len_cyl']
  simpa only [Red.pack_rep] using (g.pack_len D b y.rep).const_mul B.rank

theorem gap_cyl' :
    gap (g.cyl' B D y) (g.cyl' B D y') = B.rank * gap y y' := by
  rw [cyl', cyl']
  apply tendsto_nhds_unique (g.pack_gap ..)
  simp only [PlaceEnv.Sample.gap_cyl']
  simpa only [Red.pack_rep] using (g.pack_gap D b y.rep y'.rep).const_mul B.rank

theorem dist_cyl :
    dist (g.cyl B D x) (g.cyl B D x') = D.rank * dist x x' := by
  simp only [dist_eq_d1, d1_eq, gap_cyl, mul_add]

theorem cyl_mono : Monotone (g.cyl B D (b := b)) :=
  mono_of_gap_scale _ (g.gap_cyl B D)

theorem cyl_inf : g.cyl B D (x ⊓ x') = g.cyl B D x ⊓ g.cyl B D x' :=
  inf_of_gap_scale _ (g.gap_cyl B D) _ _

theorem cyl_sup : g.cyl B D (x ⊔ x') = g.cyl B D x ⊔ g.cyl B D x' :=
  sup_of_gap_scale _ (g.gap_cyl B D) _ _

theorem cyl_bot : g.cyl B D (b := b) ⊥ = ⊥ :=
  (eq_of_len_eq bot_le (by simp [len_cyl])).symm

theorem cyl_top : g.cyl B D (b := b) ⊤ = ⊤ := by
  apply eq_of_len_eq le_top
  rw [len_cyl, len_top_Red, len_top_Red, AC.Bundle.rank_tens]
  ring

theorem dist_cyl' :
    dist (g.cyl' B D y) (g.cyl' B D y') = B.rank * dist y y' := by
  simp only [dist_eq_d1, d1_eq, gap_cyl', mul_add]

theorem cyl'_mono : Monotone (g.cyl' B D (b := b)) :=
  mono_of_gap_scale _ (g.gap_cyl' B D)

theorem cyl'_inf : g.cyl' B D (y ⊓ y') = g.cyl' B D y ⊓ g.cyl' B D y' :=
  inf_of_gap_scale _ (g.gap_cyl' B D) _ _

theorem cyl'_sup : g.cyl' B D (y ⊔ y') = g.cyl' B D y ⊔ g.cyl' B D y' :=
  sup_of_gap_scale _ (g.gap_cyl' B D) _ _

theorem cyl'_bot : g.cyl' B D (b := b) ⊥ = ⊥ :=
  (eq_of_len_eq bot_le (by simp [len_cyl'])).symm

theorem cyl'_top : g.cyl' B D (b := b) ⊤ = ⊤ := by
  apply eq_of_len_eq le_top
  rw [len_cyl', len_top_Red, len_top_Red, AC.Bundle.rank_tens]
  ring

theorem gap_cross_le :
    gap (g.cross B D x y) (g.cross B D x' y') ≤ D.rank * gap x x' + B.rank * gap y y' := by
  rw [← gap_cyl, ← gap_cyl']
  exact gap_sup_le ..

theorem gap_box_le :
    gap (g.box B D x y) (g.box B D x' y') ≤ D.rank * gap x x' + B.rank * gap y y' := by
  rw [← gap_cyl, ← gap_cyl']
  exact gap_inf_le ..

variable {x x' y y'}

theorem cross_mono (hx : x ≤ x') (hy : y ≤ y') : g.cross B D x y ≤ g.cross B D x' y' :=
  sup_le_sup (g.cyl_mono B D hx) (g.cyl'_mono B D hy)

theorem box_mono (hx : x ≤ x') (hy : y ≤ y') : g.box B D x y ≤ g.box B D x' y' :=
  inf_le_inf (g.cyl_mono B D hx) (g.cyl'_mono B D hy)

end

section

variable (X : B.UP) (y y' : g.Red D b)

theorem gap_cross_red_left :
    gap (g.cross B D (g.red b X) y) (g.cross B D (g.red b X) y') =
      (B.rank - len X) * gap y y' := by
  obtain ⟨X, rfl⟩ := B.up_surj X
  obtain ⟨y, rfl⟩ := g.pack_surj D b y
  obtain ⟨y', rfl⟩ := g.pack_surj D b y'
  rw [red_up, cross_pack, cross_pack]
  apply tendsto_nhds_unique (g.pack_gap ..)
  simp only [PlaceEnv.Sample.gap_cross_red_left]
  exact (tendsto_const_nhds.sub ((B.up_len X).comp g.tendsto_n)).mul (g.pack_gap ..)

theorem cross_inf_red_left :
    g.cross B D (g.red b X) (y ⊓ y') =
      g.cross B D (g.red b X) y ⊓ g.cross B D (g.red b X) y' :=
  inf_of_gap_scale _ (g.gap_cross_red_left B D X) _ _

end

section

variable (x x' : g.Red B b) (Y : D.UP)

theorem gap_cross_red_right :
    gap (g.cross B D x (g.red b Y)) (g.cross B D x' (g.red b Y)) =
      gap x x' * (D.rank - len Y) := by
  obtain ⟨x, rfl⟩ := g.pack_surj B b x
  obtain ⟨x', rfl⟩ := g.pack_surj B b x'
  obtain ⟨Y, rfl⟩ := D.up_surj Y
  rw [red_up, cross_pack, cross_pack]
  apply tendsto_nhds_unique (g.pack_gap ..)
  simp only [PlaceEnv.Sample.gap_cross_red_right]
  exact (g.pack_gap ..).mul (tendsto_const_nhds.sub ((D.up_len Y).comp g.tendsto_n))

theorem cross_inf_red_right :
    g.cross B D (x ⊓ x') (g.red b Y) =
      g.cross B D x (g.red b Y) ⊓ g.cross B D x' (g.red b Y) :=
  inf_of_gap_scale (fun z => g.cross B D z (g.red b Y))
    (fun _ _ => (g.gap_cross_red_right ..).trans (mul_comm ..)) _ _

end

theorem red_left (b : ℝ) (x : B.UP) :
    g.red b ((B.upRect D).left x) = g.cyl B D (g.red b x) := by
  obtain ⟨X, rfl⟩ := B.up_surj x
  simp only [← B.up_tens_top, red_up, cyl_pack, PlaceEnv.Sample.red_tens_top]

theorem red_right (b : ℝ) (y : D.UP) :
    g.red b ((B.upRect D).right y) = g.cyl' B D (g.red b y) := by
  obtain ⟨Y, rfl⟩ := D.up_surj y
  simp only [← B.up_top_tens, red_up, cyl'_pack, PlaceEnv.Sample.red_top_tens]

section

variable (b : ℝ) (x x' : B.UP) (y y' : D.UP)

theorem red_cross :
    g.red b ((B.upRect D).cross x y) = g.cross B D (g.red b x) (g.red b y) := by
  rw [Rect.cross_eq_sup, (g.exact_cyl ..).red_sup, red_left, red_right]
  rfl

theorem red_box :
    g.red b ((B.upRect D).box x y) = g.box B D (g.red b x) (g.red b y) := by
  rw [Rect.box_eq_inf, (g.exact_cyl ..).red_inf, red_left, red_right]
  rfl

theorem gap_red_cross_le :
    gap (g.red b ((B.upRect D).cross x y)) (g.red b ((B.upRect D).cross x' y')) ≤
      D.rank * gap (g.red b x) (g.red b x') + B.rank * gap (g.red b y) (g.red b y') := by
  rw [red_cross, red_cross]
  exact g.gap_cross_le ..

end

variable {c : ℝ} (h : c ≤ b)

theorem proj_cyl (x : g.Red B b) :
    g.proj h (g.cyl B D x) = g.cyl B D (g.proj h x) := by
  obtain ⟨x, rfl⟩ := g.pack_surj B b x
  simp only [cyl_pack, proj_pack, PlaceEnv.Sample.proj_cyl]

theorem proj_cyl' (y : g.Red D b) :
    g.proj h (g.cyl' B D y) = g.cyl' B D (g.proj h y) := by
  obtain ⟨y, rfl⟩ := g.pack_surj D b y
  simp only [cyl'_pack, proj_pack, PlaceEnv.Sample.proj_cyl']

theorem proj_cross (x : g.Red B b) (y : g.Red D b) :
    g.proj h (g.cross B D x y) = g.cross B D (g.proj h x) (g.proj h y) := by
  rw [cross, proj_sup, proj_cyl, proj_cyl']
  rfl

theorem proj_red_cross_inf_le (x x' x'' : B.UP) (y : D.UP)
    (hx : g.proj h (g.red b x ⊓ g.red b x') ≤ g.red c x'') :
    g.proj h (g.red b ((B.upRect D).cross x y) ⊓ g.red b ((B.upRect D).cross x' y)) ≤
      g.red c ((B.upRect D).cross x'' y) := by
  simp only [red_cross, ← cross_inf_red_right, proj_cross, proj_red]
  exact g.cross_mono B D hx le_rfl

theorem proj_red_cross_inf_le' (x : B.UP) (y y' y'' : D.UP)
    (hy : g.proj h (g.red b y ⊓ g.red b y') ≤ g.red c y'') :
    g.proj h (g.red b ((B.upRect D).cross x y) ⊓ g.red b ((B.upRect D).cross x y')) ≤
      g.red c ((B.upRect D).cross x y'') := by
  simp only [red_cross, ← cross_inf_red_left, proj_cross, proj_red]
  exact g.cross_mono B D le_rfl hy

end Rot.Germ
end OAI.NumberTheory.BSD
