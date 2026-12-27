module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Aim.Harbor
import OAI.NumberTheory.BirchSwinnertonDyer.Cross

/-!
# Arrival at anchored system

Anchor is given by moving temperatures, first on a single geometry,
then system-wide. In particular the permutation facts are inherited
from the representatives, after adding a common sufficiently large
temperature.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter
open CAT CategoryTheory MonoidalCategory _root_.Filter Filter Topology
open P2.Count (Scale)

variable {P : Places} {G : Rig} {σ : Scale}

namespace Wind

variable {X : Raw G} [X.Geo] (W : Wind X) (B : Assignment G σ)
  {A D : Label σ}

lemma ride_label_act (a) (e : A ≅ D) (x : B.point X A) :
    W.ride a (B.act e x) = B.act e (W.ride a x) :=
  W.ride_act ..

lemma ride_label_ten (a) (x : B.point X A) (y : B.point X D) :
    W.ride a (B.ten x y) = B.ten (W.ride a x) (W.ride a y) := by
  rw [Assignment.ten, Assignment.ten, W.ride_act, W.ride_ten]

lemma label_ten_rep {x : B.point W.coast A} {y : B.point W.coast D} {f g}
    (hx : W.Rep x f) (hy : W.Rep y g) :
    W.Rep (B.ten x y) (fun t => B.ten (f t) (g t)) :=
  (hx.ten hy).act _

lemma shear_lim {x : B.point W.coast A} {y : B.point W.coast D} {f g}
    (hx : W.Rep x f) (hy : W.Rep y g) (p : Label.Map A D) :
    Tendsto (fun t => displacement (X := B.dev X) (f t) p (g t))
      (transverseFilter : Filter ℝ)
      (𝓝 (displacement (X := B.dev W.coast) x p y)) :=
  let h := W.label_ten_rep B hx hy
  (h.act (B.F.mapIso (Label.S p))).dist_lim h

def candle (t : ℝ) (A) : B.point W.coast A := W.ride t 0

lemma candle_zero (A) : W.candle B 0 A = 0 := W.pi_zero _

lemma candle_spin (A) (t) :
    (W.tau _).shift t 0 = W.candle B t A :=
  W.tau_zero ..

lemma candle_ray (A) : Ray (fun t => W.candle B t A) ((W.dir (B.F.obj A)).speed) := by
  intro s t _ _
  dsimp only
  rw [← W.candle_spin, ← W.candle_spin, Splitter.line, W.tau_speed]

lemma candle_centered (t) (A) : Centered (W.candle B t A) :=
  W.ride_centered _ centered_zero

lemma candle_coherent (t) :
    Device.Coherent (X := B.dev W.coast) (W.candle B t) where
  act {a b} e := by
    change B.act e (W.candle B t a) = W.candle B t b
    rw [candle,← W.ride_label_act,B.act_zero]; rfl
  tensor a b := by
    change W.candle B t (a ⊗ b) = B.ten (W.candle B t a) (W.candle B t b)
    unfold candle
    rw [← W.ride_label_ten,B.ten_zero_zero]

lemma coil (c : ℝ → (B.dev X).Family) (h : Device.Coil (Set.Ici 0) c)
    (hc : ∀ t, 0 ≤ t → ∀ A, W.flow 0 t = (c t A : B.point X A)) :
    Device.Coil (X := B.dev W.coast) Set.univ (W.candle B) := by
  have rep (a) (A) : W.Rep (W.candle B a A) (fun t => c (t+a) A) := by
    apply (W.rep_ride a (0 : B.point X A)).congr
    apply transverse_le
    filter_upwards [eventually_ge_atTop (-a)] with t ht
    exact hc _ (by linarith) A
  refine ⟨fun t _ => W.candle_coherent B t,?_,?_⟩
  · intro s u _ _ e A D g
    have k := W.label_ten_rep B (rep s A) (rep u D)
    refine ((k.act (B.F.mapIso (Label.control g))).congr ?_).unique k
    apply transverse_le
    filter_upwards [eventually_ge_atTop (-u)] with t ht
    exact h.control (show 0 ≤ t+s by linarith) (show 0 ≤ t+u by linarith)
      (by linarith) g
  · intro s _ A D E p q x
    obtain ⟨f,hf⟩ := W.exists_rep (x : B.point W.coast A)
    apply le_of_tendsto_of_tendsto (W.shear_lim B hf (rep s E) _)
      ((W.shear_lim B hf (rep s D) p).const_mul 4)
    apply transverse_le
    filter_upwards [eventually_ge_atTop (-s)] with t ht
    exact h.ea _ (show 0 ≤ t+s by linarith) p q (f t)

end Wind

/-- One-site progress record: anchors in the geometry Y, and the
continuation map to Y. -/
structure Tile (B : PRE P G σ) (j : Option P) (Y : Raw G) [Y.Geo] where
  c (t : ℝ) (A) : B.point Y A
  spin (A) : Splitter (B.point Y A)
  pi {A} : B.st j A → B.point Y A
  c_zero (A) : c 0 A = 0
  coil : Device.Coil (X := B.dev Y) Set.univ c
  ray_c (A) : Ray (fun t => c t A) (√A.rate)
  centered_c (t A) : Centered (c t A)
  spin_zero (A t) : (spin A).shift t 0 = c t A
  obeys (L : Law) : (B.site j).Obeys L → Y.Obeys L
  pi_zero (A) : pi (0 : B.st j A) = 0
  dist_le {A} (x y : B.st j A) : dist (pi x) (pi y) ≤ dist x y
  dist_limit {A} (x y : B.st j A) :
    Tendsto (fun t => dist ((B.hot j A).flow x t) ((B.hot j A).flow y t))
      atTop (𝓝 (dist (pi x) (pi y)))
  centered {A} {x : B.st j A} : Centered x → Centered (pi x)
  pi_act {A D} (e : A ≅ D) (x : B.st j A) :
    pi (B.act e x) = B.act e (pi x)
  pi_ten {A D} (x : B.st j A) (y : B.st j D) :
    pi (B.ten x y) = B.ten (pi x) (pi y)
  pi_flow {A} (x : B.st j A) {t} (ht : 0 ≤ t) :
    pi ((B.hot j A).flow x t) = (spin A).shift t (pi x)

variable {B : PRE P G σ}

def tile_at (j) (W : Wind (B.site j))
    (h : ∀ A, W.dir (B.F.obj A) = B.hot j A) :
    Tile B j W.coast where
  c := W.candle B.toAssignment
  spin A := W.tau (B.F.obj A)
  pi := W.ride 0
  c_zero := W.candle_zero _
  coil := W.coil B.toAssignment _ (B.coil j) (fun t ht A => by
    rw [Wind.flow, h, B.hot_flow _ ht])
  ray_c A := by
    rw [← B.hot_speed j, ← h]
    exact W.candle_ray ..
  centered_c := W.candle_centered _
  spin_zero := W.candle_spin _
  obeys _ := W.obeys
  pi_zero _ := W.pi_zero _
  dist_le _ _ := W.dist_ride_le ..
  dist_limit x y := by
    rw [← h]
    exact W.dist_pi x y
  centered := W.ride_centered 0
  pi_act := W.ride_label_act _ 0
  pi_ten := W.ride_label_ten _ 0
  pi_flow x _ ht := by
    rw [← h]
    exact W.pi_flow x ht

namespace Course
variable (b : Course B)

lemma here_heat (A) : b.here.dir (B.F.obj A) = B.hot none A := by
  refine Direction.ext _ _ 0 (fun t ht => ?_)
  rw [B.hot_flow _ ht, B.c_eq_scale ht, ← b.label]
  exact b.here_zero ..

lemma there_heat (v : P) (A) : (b.there v).dir (B.F.obj A) = B.hot (some v) A := by
  refine Direction.ext _ _ 0 (fun t ht => ?_)
  rw [B.hot_flow _ ht, ← B.R_c, B.c_eq_scale ht, ← b.label]
  exact b.there_zero ..

def tile : (j : Option P) → Tile B j (b.port.site j)
  | none => tile_at none b.here b.here_heat
  | some v => tile_at (some v) (b.there v) (b.there_heat v)

lemma h_c (t) (A) : b.port.h ((b.tile none).c t A) = 0 :=
  le_antisymm ((b.h_ride t (0 : B.st none A)).trans_eq (B.h_zero _)) (b.port.h_nonneg _)

lemma R_c (v : P) (t) (A) :
    b.port.R v ((b.tile none).c t A) = (b.tile (some v)).c t A := by
  rw [← Tile.spin_zero, ← Tile.spin_zero]
  exact (b.through_tau v t (0 : b.here.coast.pt (B.F.obj A))).trans
    (congrArg ((b.tile (some v)).spin A |>.shift t) (b.port.R_zero v _))

abbrev result : Anchored P G σ where
  toHSystem := b.port
  toAssignment := B.toAssignment
  c j := (b.tile j).c
  c_zero j := (b.tile j).c_zero
  coil j := (b.tile j).coil
  ray_c j := (b.tile j).ray_c
  centered_c j _ _ := (b.tile j).centered_c _
  h_c _ := b.h_c _
  R_c := b.R_c
  spin j := (b.tile j).spin
  spin_zero j := (b.tile j).spin_zero

def journey : Journey B b.result where
  obeys j := (b.tile j).obeys
  outDense := b.port_dense
  pi j := (b.tile j).pi
  pi_zero j := (b.tile j).pi_zero
  dist_le j := (b.tile j).dist_le
  dist_limit j := (b.tile j).dist_limit
  centered j := (b.tile j).centered
  pi_act j := (b.tile j).pi_act
  pi_ten j := (b.tile j).pi_ten
  pi_flow j := (b.tile j).pi_flow
  pi_scale s x := (b.here.scale_pi s x).symm
  norm x := b.here.norm_pi x
  height x := b.h_ride 0 x
  pi_special x v := b.agree v x

lemma travel : Travel b :=
  ⟨b.result,⟨b.journey⟩,fun f h => ⟨b.retain f h⟩⟩

end Course
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter
