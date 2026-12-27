module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Swell

/-!
# Calibration

At the arch place the finite-band squares of the prefix diagrams
intertwine through forward Betti band expansion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

open P4 Wide Laurent
variable {V : Type} {h : V → ℝ} {s : Sea T h}
  {X : Sounding C s} {x : Caps s} {p j : Cut T}
variable {X' : Sounding C s} {y : Caps s} {p' : Cut T}
  {M : Buoy X} {M' : Buoy X'}
variable {B : Type} {W : Weather T}

namespace Buoy

@[reassoc] theorem raw_tail (M : Buoy X) (v : s.Channel) (k j) :
    M.raw v k j ≫ (M.area v).tail k = M.raw v k j := by
  refine comp_mask_eq.mpr (fun i y z => ?_)
  rw [M.raw_mat]
  exact fun h => ((M.coordsAt _ i).incl_mid h).1

end Buoy

namespace Glass
variable (G : Glass B X X') (M : Buoy X) (M' : Buoy X')

@[reassoc] theorem tail_polar_take (b) (k j) :
    (M.area s.arch).tail k.val ≫ G.polar M M' b ≫ M'.take s.arch k j =
    M.take s.arch k j ≫ G.color b k j := by
  refine lit_ext (fun i => ?_)
  simp only [comp_mat,tail_lit,polar_mat,Buoy.take_mat,color,dotMap_lit,← DSeq.mat_comp,lit_eq]
  exact Band.Hom.laurent_proj ..

@[reassoc] theorem color_raw (b) (k j) :
    G.color b k j ≫ M'.raw s.arch k j =
    M.raw s.arch k j ≫ G.polar M M' b ≫ (M'.area s.arch).pref j := by
  have e : (M.raw s.arch k j ≫ G.polar M M' b) ≫ (M'.area s.arch).tail k =
      M.raw s.arch k j ≫ G.polar M M' b := by
    refine comp_mask_eq.mpr (fun i y z => ?_)
    rw [comp_mat,Buoy.raw_mat,polar_mat,← DSeq.mat_comp]
    intro ne
    exact (((M.coordsAt s.arch i).incl_allows _ _).comp
      (((G.fits b i).refl _).laurent _ _)) ne le_rfl
  have a := M.raw s.arch k j ≫= G.tail_polar_take M M' b k j
  rw [Buoy.raw_tail_assoc,Buoy.raw_take_assoc] at a
  rw [← a,Category.assoc,Category.assoc,Buoy.take_raw]
  rw [Category.assoc] at e
  rw [reassoc_of% e]

end Glass

namespace Swell
variable (U : Swell W M M') {Z : Sounding C s}

private theorem after (G : Glass B X' Z) (N : Buoy Z)
    (o : W.Open p p') (j) (b) :
    (U.band s.arch p p' j ≫ G.color b (-p') j).red =
    (M.raw s.arch (-p) j ≫ U.spot s.arch ≫
      G.polar M' N b ≫ N.take s.arch (-p') j).red := by
  rw [band,Category.assoc,Category.assoc,← G.tail_polar_take _ N,← Buoy.raw_tail]
  simp only [red_comp,Category.assoc]
  rw [masked_image_assoc (U.spot_pw s.arch)]
  exact fun i _ _ a _ c => (o i).deep a c

private theorem before (G : Glass B Z X) (N : Buoy Z)
    (p p' : Cut T) (hj : W.base ≤ j) (b) :
    (G.color b (-p) j ≫ U.band s.arch p p' j).red =
    (N.raw s.arch (-p) j ≫ G.polar N M b ≫
      U.spot s.arch ≫ M'.take s.arch (-p') j).red := by
  rw [band,G.color_raw_assoc N,← Buoy.pref_take]
  simp only [red_comp]
  rw [pref_pref_assoc (U.spot_pw s.arch) (W.safe hj)]

end Swell

/-- Calibrated pair of models, coefficient and scalar. -/
structure Beacon (B : Type) (C : Type*) [Category* C] [Preadditive C] [CostCat C]
    (s : Sea T h) where
  X : Sounding C s
  Z : Sounding C s
  M : Buoy X
  N : Buoy Z
  G : Glass B X Z

namespace Beacon
variable (R : Beacon B C s)

abbrev reindex (e : J → I) : Beacon B C (s.reindex e) :=
  ⟨_,_,R.M.reindex e,R.N.reindex e,R.G.reindex e⟩

abbrev polar := R.G.polar R.M R.N

end Beacon

variable [Fintype B]

/-- A swell that calibrates against scalar swells with
constant integral coefficients. -/
structure Wave (A : Type) [Fintype A] (W : Weather T) (R R' : Beacon B C s) where
  coeff : Swell W R.M R'.M
  scalar : A → Swell W R.N R'.N
  m : A → B → B → ℤ
  square (c : B) :
    coeff.spot s.arch ≫ R'.polar c =
    ∑ b, ∑ a, m a c b • (R.polar b ≫ (scalar a).spot s.arch)

namespace Wave
variable {A : Type} [Fintype A] {R R' : Beacon B C s} (U : Wave A W R R')

theorem band_square (o : W.Open p p') (hj : W.base ≤ j) (c) :
    (U.coeff.band s.arch p p' j ≫ R'.G.color c (-p') j).red =
    (∑ b, ∑ a, U.m a c b • (R.G.color b (-p) j ≫
      (U.scalar a).band s.arch p p' j)).red := by
  have hz {X Y : Panel C T} (f : X ⟶ Y) (n : ℤ) :
      (n • f).red = n • f.red := reduce.map_zsmul ..
  rw [U.coeff.after _ R'.N o, ← Category.assoc _ (R'.G.polar _ _ _),U.square]
  simp only [Preadditive.sum_comp,Preadditive.comp_sum,Preadditive.zsmul_comp,
    Preadditive.comp_zsmul,red_sum,hz,Category.assoc,Swell.before _ R.G R.M _ _ hj,Beacon.polar]

theorem peek (e : W.Swings x y) (hx : R.X.High x) (hy : R'.X.High y)
    (hj : W.base ≤ j) (h : R.M.Past j) (h' : R'.M.Past j) (c) :
    (U.coeff.lift hx hy ≫ R'.G.peek hy j c).red =
    (∑ b, ∑ a, U.m a c b • (R.G.peek hx j b ≫
      (U.scalar a).band s.arch x.a y.a j)).red := by
  have o : W.Open x.a y.a := fun i => by simpa using e i (s.arch i)
  rw [Glass.peek,Sounding.readA,red_comp,red_comp, ← Category.assoc,
    U.coeff.read s.arch x.pick_arch y.pick_arch e hx hy hj h h',
    Category.assoc,← red_comp,U.band_square o hj c, ← red_comp]
  simp only [Preadditive.comp_sum,Preadditive.comp_zsmul,Glass.peek,Sounding.readA,
    Category.assoc]

end Wave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
