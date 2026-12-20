module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Hem
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Crochet
public import OAI.NumberTheory.EllipticRank.QBar.Flat
public import OAI.NumberTheory.RankCircuits.Rectangle.Crop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open HX NSA Growth
open Square.Params
open scoped Classical

namespace Hem
variable (z : Sheets true)

variable [Bound z] {x y w : ℝˢ} {A : z.mat}

/-- Vertical map. Branch on internal envelope instead of Pass:
trim along complement there, put zero outside. Thus legal family and correct on Pass. -/
def vx (x y : ℝˢ) (A : z.mat) : z.V x ⟶ₕ z.V y :=
  if h : Ready z x y A then
    Crochet.baste _ _ _ _ (reserve z h).1 (reserve z h).2
  else 0

@[legal] theorem legal_vx : Legal (vx z) := by unfold vx; legal

lemma vx_map (h : z.Pass x y A) :
    vx z x y A = (z.v x).map _ _ (track_pass z h) := by
  rw [vx,dite_eq_left (ready z h)]
  exact Crochet.baste_eq ..

/-- Reduction preserves needed trim properties using zero heights. -/
lemma reserve_red {p : HPrime} (hp : z.Has p) (h : Ready z x y A) :
    z.Q.red p (z.v y) ⊓ z.Q.red p (tail z y) = ⊥ ∧
    (z.Q.red p (z.v x)).image (z.track A) ≤ z.Q.red p (z.v y) ⊔ z.Q.red p (tail z y) := by
  have v : z.Q.ht (z.v y) = 0 := Bound.height y
  have t : z.Q.ht (tail z y) = 0 :=
    le_antisymm ((z.Q.ht_image_le ..).trans (Bound.height _).le) (z.Q.ht_nonneg _)
  rw [← z.Q.red_sup v t hp,← z.Q.red_inf v t hp,(reserve z h).1,z.Q.red_bot]
  exact ⟨rfl,z.Q.red_carries _ _ _ _ (reserve z h).2⟩

/-- Same construction with reduced zones. -/
def vy₂ (p : HPrime) (x y : ℝˢ) (A : z.mat) : z.V₂ x p ⟶ₕ z.V₂ y p :=
  if h : z.Has p ∧ Ready z x y A then
    Crochet.baste _ _ _ _ (reserve_red z h.1 h.2).1 (reserve_red z h.1 h.2).2
  else 0

/-- Crop the latter. -/
def vy (p : HPrime) (x y : ℝˢ) (A : z.mat) : z.Vy x p ⟶ₕ z.Vy y p :=
  (vy₂ z p x y A).crop (z.B/2) z.B

@[legal] theorem legal_vy₂ : Legal (vy₂ z) := by unfold vy₂; legal
@[legal] theorem legal_vy : Legal (vy z) := by unfold vy; legal

lemma vy₂_map {p} (hp : z.Has p) (h : z.Pass x y A) :
    vy₂ z p x y A =
      (z.Q.red p (z.v x)).map _ _ (z.Q.red_carries _ _ _ _ (track_pass z h)) := by
  rw [vy₂,dite_eq_left (And.intro hp (ready z h))]
  exact Crochet.baste_eq ..

/-- Weld yields radix isomorphism (surjectivity plus dimension). -/
lemma radix {m : ℕˢ}
    (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (p : 0 < m) (d : x + y =ₐ[z.sharp.v] w) (e : z.logSize m =ₐ[z.sharp.v] x) :
    ((vx z x w 1).copair (vx z y w (z.natMat m))).Bijective := by
  rw [vx_map z (show z.Pass x w 1 from ⟨hx,hw,z.ok_one,by trop⟩),
    vx_map z (show z.Pass y w (z.natMat m) from ⟨hy,hw,z.ok_natMat m,by trop⟩)]
  apply Hom.Surjective.bijective
  · rw [Hom.surjective_iff]
    intro c
    have h : (z.v w).val c ∈ₕ z.v x ⊔ (z.v y).image (z.track (z.natMat m)) := by
      rw [weld z (by trop) (by trop) p e (by trop) d]
      exact Zone.val_mem ..
    obtain ⟨a,ha,b,hb,k⟩ := Zone.mem_sup.mp h
    obtain ⟨b,bm,rfl⟩ := Zone.mem_image.mp hb
    refine ⟨.pair ((z.v x).obj.view a ha) ((z.v y).obj.view b bm),?_⟩
    rw [← (z.v w).val_inj]
    rw [Hom.copair_apply,Obj.El.fst_pair,Obj.El.snd_pair,Zone.val_add,Zone.val_map,Zone.val_map]
    simpa only [Zone.val_view,z.track_one,act_id]
  · change ((z.v x).obj ×ₕ (z.v y).obj).dim ≤ (z.v w).obj.dim
    simp only [Obj.dim_prod, Zone.dim_obj, dim_weld z (by trop) (by trop) (by trop) d,le_refl]
