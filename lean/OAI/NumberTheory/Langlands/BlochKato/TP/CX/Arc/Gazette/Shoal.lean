module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Peel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.OpenSource
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Afloat

/-!
# Entry projections

An archived row motion gives imaging in the sense of `Landing`.
Here we construct Gazette issues from Ships on an amplified fleet.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette

open Filter Studio Scale Fabric
open scoped Classical Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {I : Batch}

variable {E : Point} {T : Zoom E} {p : ℕ}
  {F : ℕ → Fabric E.R (Paint K)} {B : Type} [Fintype B]
  (g : Gazette K E p) (L : Peel T I F g.F B)
  {J Δ : Type}

local notation "P" => fixed T I F

variable {x y z : ℕ} {a : Seam K}
  {c : Set (HD I K)} {k : Set (Paint K)}
  (hc : Cart c (fun _ _ => k))

local notation "bar(" x "," y "," a ")" => seam x y (HS.const I a)

private lemma bar_nonneg (ha : Postcard a) : (0 : HD I K) ≤ bar(x,y,a) := by
  apply seam_nonneg
  ultra with n i
  exact ha.nonneg

lemma bar_cart (ha : Postcard a) (x y) :
    Cart ({bar(x,y,a)} : Set (HD I K)) (fun _ _ => {seam x y a}) :=
  .singleton ((HS.draw_const a).seam x y) (bar_nonneg ha)

def Landing (v : Roll P J) (m : g.Medium J) : Prop :=
  ∀ x y, x ≠ y → ∀ a (ha : Postcard a), ∀ i j,
    L.Images (bar_cart ha x y) (draw_tax g.S x)
      (v.move x y (HS.const I a) (tax g.S x) i j) (fun n => m x y a n i j)

variable (b : B)

/-- From port to pier. -/
def land (x : ℕ) :
    ((P).slot c (port g.S x)).H 1 →ₗ[T.target.R] Wire T (g.pier x k) :=
  L.read hc (draw_port _ _) b

def publish (δ : Δ) :
    Ship P (J × Δ) g.S →ₗ[T.target.R] g.Issue T J :=
  LinearMap.pi fun x => LinearMap.pi fun i =>
    (g.land L .empty b x).comp ((LinearMap.proj (i,δ)).comp (LinearMap.proj x :
      Ship P (J × Δ) g.S →ₗ[T.target.R] Wharf P (J × Δ) g.S x ∅))

lemma land_incident (s : Ship P (J × Δ) g.S) (δ : Δ) (i : J) :
    g.land L hc b x (incident (s x) c (i,δ)) =
      send T (g.edge x k) ((g.publish L b δ s) x i) :=
  L.read_res .empty hc (draw_port g.S x) b (Set.empty_subset _) (Set.empty_subset _) (s x (i,δ))

lemma rise_land (w) (d e : ℝ) :
    send T (g.rise x k d e) (g.land L hc b x w) =
      L.read hc (draw_float ..) b (((P).up c (port_le_float g.S x d e)).H 1 w) :=
  (L.read_up hc (draw_port ..) (draw_float ..) b (port_le_float ..) w).symm

lemma faint {t : Roll P MonoT} {m : g.Medium MonoT} (ht : g.Landing L t m)
    (ne : x ≠ z) {w : Wharf P J g.S x c} (hw : Wiped t z w) (i : J) :
    g.Faint T m x z k (g.land L hc b x (w i)) := by
  intro d e hd he
  obtain ⟨dry,hw⟩ := hw d e hd he
  refine ⟨by rw [rise_land,dry,map_zero], fun a ha => ?_⟩
  let v : HD I K := bar(x,z,a)
  let u : Paint K := seam x z a
  have hu : Cart (insert v c) (fun _ _ => insert u k) :=
    hc.insert ((HS.draw_const a).seam x z) (bar_nonneg ha)
  have sub : {u} ⊆ insert u k := by simp
  have h := (ht _ _ ne _ ha ((),()) ((),())).cut hu (by simp [v]) sub
  have hread := h.read (draw_port ..) (draw_float ..) b (port_tax_le_float g.S x d e)
    (((P).res (Set.subset_insert v c) _).H 1 (w i))
  calc
    _ = L.read hu (draw_float ..) b (test g.S t x z c (HS.const I a) d e w i) := by
      refine Eq.trans ?_ hread.symm
      rw [L.read_res hc hu _ b _ (Set.subset_insert u k)]
      rw [← send_comp]
      rfl
    _ = 0 := by rw [hw _ ha, Pi.zero_apply, map_zero]

variable (ha : Postcard a)

def load :
    ((P).slot {bar(x,y,a)} (cellar g.S x y)).H 1 →ₗ[T.target.R] Wire T (g.bag x y a) :=
  L.read (bar_cart ha x y) (draw_cellar ..) b

lemma land_up (w : Cell P J g.S x y {bar(x,y,a)}) (i) :
    g.land L (bar_cart ha x y) b y (wUp g.S x y _ w i) =
      send T (g.leaf x y a) (g.load L b ha (w i)) :=
  L.read_up (bar_cart ha x y) (draw_cellar ..) (draw_port ..) b (cellar_le g.S x y) (w i)

lemma publish_detect {s : Ship P (J × Δ) g.S}
    (dot : ∀ i, s x i ∈ (T.fleetSpin I F).dot ∅ (port g.S x) 1) {d e : ℝ}
    (h : ∀ δ b, g.intake T x d e (g.publish L b δ s) = 0) :
    Dry (s x) d e := by
  rintro ⟨i,δ⟩
  have hw := ((T.fleetSpin I F).dots_up ∅ (port_le_float g.S x d e) 1).maps (dot (i,δ))
  rw [← (Spin.mem_dot ..).mp hw]
  apply L.separate .empty (draw_float ..)
  intro b
  rw [← g.rise_land L]
  exact congrFun (h δ b) i

variable [Fintype J] [Fintype Δ] [DecidableEq Δ]

lemma land_move {v : Roll P J} {m : g.Medium J} (hv : g.Landing L v m) (ne : x ≠ y)
    (w : Cell P (J × Δ) g.S x y {bar(x,y,a)}) (δ : Δ) (i : J) :
    g.land L (bar_cart ha x y) b x (wMove g.S (v.right Δ) x y _ w (i,δ)) =
      ∑ j, send T (g.root m x y a i j) (g.load L b ha (w (j,δ))) := by
  rw [wMove, Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Roll.right, Op.mr_apply]
  rw [Finset.sum_eq_single δ _ (by simp), ite_eq_left rfl]
  · exact (hv _ _ ne _ ha i j).read (draw_cellar ..) (draw_port ..) b
      (cellar_tax_le g.S x y) (w (j,δ))
  · intro _ _ h
    simp [h.symm]

lemma publish_matched {v : Roll P J} {m : g.Medium J} (hv : g.Landing L v m)
    {t : Roll P MonoT} {r : g.Medium MonoT} (ht : g.Landing L t r)
    {A : Finset ℕ} (hz : z ∉ A) {s : Ship P (J × Δ) g.S}
    {need : ℕ → ℕ → Seam K → Prop}
    (af : Afloat A z (v.right Δ) t (T.fleetSpin I F) need s) (δ : Δ)
    (x) (hx : x ∈ A) (y) (hy : y ∈ A) (ne : x ≠ y) (a)
    (h : Postcard a) (e : need x y a) :
    g.Matched T z m r (g.publish L b δ s) x y a := by
  obtain ⟨w,mx,my⟩ := af.edges x y a hx hy ne h e
  refine ⟨fun j => g.load L b h (w (j,δ)), fun i => ⟨?_,?_⟩⟩
  · have f := g.faint L (bar_cart h _ _) b ht (ne_of_mem_of_not_mem hx hz) mx (i,δ)
    rwa [Pi.sub_apply, map_sub, land_incident, g.land_move L b h hv ne] at f
  · have f := g.faint L (bar_cart h _ _) b ht (ne_of_mem_of_not_mem hy hz) my (i,δ)
    rwa [Pi.sub_apply, map_sub, land_incident, land_up] at f

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette
